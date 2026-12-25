#!/usr/bin/env python3
"""Generate Figure 2: Four-Tier Complexity Hierarchy and Pullback Cuts."""

# Standard Library
import argparse
import math
import pathlib
import sys

# Third Party
import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt
from matplotlib.lines import Line2D

HERE = pathlib.Path(__file__).resolve().parent
DEFAULT_PNG = HERE / 'complexity_and_rote.png'
DEFAULT_OUT = HERE / 'complexity_and_rote.out'

PHI = (1.0 + math.sqrt(5.0)) / 2.0
F5 = ('01', '23', '4', '21', '0')
PI3 = ('1', '0', '2', '0', '0')
G_FIB = ('01', '0', '1', '0', '0')
G_RF = ('01', '10', '', '11', '00')
FIB = ('01', '0')


def t_inv(y):
    """Inverse of the 3-IET T on J \\ {1/2, (1 + phi)/2}."""
    if y < 0.5:
        return y + PHI
    if y < (1.0 + PHI) / 2.0:
        return y - 1.0
    return y - (1.0 + PHI)


def iet_letter(x):
    """5-interval coding readout on J."""
    if x < -0.5:
        return '2'
    if x < (PHI - 1.0) / 2.0:
        return '0'
    if x < PHI / 2.0:
        return '4'
    if x < PHI:
        return '1'
    return '3'


def iet_step(x):
    """Forward 3-IET T on J."""
    if x < -0.5:
        return x + PHI * PHI
    if x < (PHI - 1.0) / 2.0:
        return x + 1.0
    return x - PHI


def build_figure(png_path, out_path):
    """Render Figure 3 at 300 DPI and emit exact factor-complexity receipt."""
    # Generate sufficiently long prefixes for exact counts up to n = 60
    b5 = '0'
    for _ in range(16):
        b5 = ''.join(F5[int(c)] for c in b5)
    pi3_b5 = ''.join(PI3[int(c)] for c in b5)
    gfib_b5 = ''.join(G_FIB[int(c)] for c in b5)
    grf_b5 = ''.join(G_RF[int(c)] for c in b5)
    fib = '0'
    for _ in range(20):
        fib = ''.join(FIB[int(c)] for c in fib)

    ns = list(range(0, 61))
    p_b5 = [len({b5[i:i + n] for i in range(len(b5) - n + 1)}) for n in ns]
    p_pi3 = [
        len({pi3_b5[i:i + n] for i in range(len(pi3_b5) - n + 1)}) for n in ns
    ]
    p_grf = [
        len({grf_b5[i:i + n] for i in range(len(grf_b5) - n + 1)}) for n in ns
    ]
    p_gfib = [
        len({gfib_b5[i:i + n] for i in range(len(gfib_b5) - n + 1)})
        for n in ns
    ]
    p_fib = [len({fib[i:i + n] for i in range(len(fib) - n + 1)}) for n in ns]

    for n in ns:
        assert p_b5[n] == 4 * n + 1
        assert p_pi3[n] == 2 * n + 1
        assert p_grf[n] == (1 if n == 0 else 2 * n)
        assert p_gfib[n] == n + 1
        assert p_fib[n] == n + 1

    # Compute exact pullback cuts for n = 1..5
    base_cuts = [-0.5, (PHI - 1.0) / 2.0]
    ref_cuts = [PHI / 2.0, PHI]
    e_lo = -PHI * PHI / 2.0
    e_hi = PHI ** 3 / 2.0

    fig, (ax1, ax2) = plt.subplots(
        1, 2, figsize=(14.5, 5.9), dpi=300,
        gridspec_kw={'width_ratios': [1.05, 1.05], 'wspace': 0.16},
    )
    fig.patch.set_facecolor('#ffffff')

    # ==== PANEL (a): Four-Tier Exact Factor Complexity Hierarchy ====
    sub = list(range(0, 61, 4))
    ax1.plot(ns, [4 * n + 1 for n in ns], color='#93c5fd', lw=2.2, zorder=1)
    ax1.scatter(
        sub, [p_b5[n] for n in sub], s=38, color='#1d4ed8', marker='o',
        label=r'$b_5$: $p(n) = 4n + 1$ (Thm 1)', zorder=4,
    )

    ax1.plot(ns, [2 * n + 1 for n in ns], color='#c4b5fd', lw=2.0, zorder=1)
    ax1.scatter(
        sub, [p_pi3[n] for n in sub], s=42, color='#6d28d9', marker='^',
        label=r'$\pi_3(b_5)$: $p(n) = 2n + 1$ (Prop 8)', zorder=4,
    )

    ax1.plot(
        ns[1:], [2 * n for n in ns[1:]], color='#fdba74', lw=1.8,
        linestyle='--', zorder=1,
    )
    sub_r = list(range(2, 61, 4))
    ax1.scatter(
        sub_r, [p_grf[n] for n in sub_r], s=32, color='#c2410c', marker='D',
        label=r'$g_{\mathrm{rf}}(b_5)$: $p(n) = 2n$ ($n\geq 1$, Prop 12)',
        zorder=5,
    )

    ax1.plot(ns, [n + 1 for n in ns], color='#99f6e4', lw=2.2, zorder=1)
    ax1.scatter(
        sub, [p_gfib[n] for n in sub], s=34, color='#0f766e', marker='s',
        label=r'$g_{\mathrm{fib}}(b_5)$: $p(n) = n + 1$ (Thm 2)', zorder=4,
    )

    ax1.set_xlim(-1.5, 62.5)
    ax1.set_ylim(-5.0, 256.0)
    ax1.set_xlabel(r'Factor length $n$', fontsize=10.5)
    ax1.set_ylabel(r'Distinct length-$n$ factors $p(n)$', fontsize=10.5)
    ax1.set_title(
        r'(a) Exact Four-Tier Complexity Hierarchy ($0 \leq n \leq 60$)',
        fontsize=11.4, fontweight='bold', pad=10, color='#0f1c2e',
    )
    ax1.grid(True, linestyle=':', alpha=0.45, color='#94a3b8')
    ax1.spines['top'].set_visible(False)
    ax1.spines['right'].set_visible(False)
    ax1.legend(
        loc='upper left', fontsize=8.3, frameon=True,
        facecolor='#ffffff', edgecolor='#cbd5e1', framealpha=0.96,
    )

    # Zoomed inset distinguishing 2n + 1 vs 2n in empty upper-left wedge
    ax_in = ax1.inset_axes([0.07, 0.45, 0.36, 0.29])
    ns_s = list(range(0, 8))
    ax_in.plot(
        ns_s, [p_pi3[n] for n in ns_s], '-^', color='#6d28d9', lw=1.4,
        markersize=4.5, label=r'$2n+1$',
    )
    ax_in.plot(
        ns_s, [p_grf[n] for n in ns_s], '--D', color='#c2410c', lw=1.3,
        markersize=3.8, label=r'$2n$ ($p(0)=1$)',
    )
    ax_in.plot(
        ns_s, [p_gfib[n] for n in ns_s], '-s', color='#0f766e', lw=1.3,
        markersize=3.6, label=r'$n+1$',
    )
    ax_in.set_xlim(-0.3, 7.3)
    ax_in.set_ylim(0.0, 16.5)
    ax_in.set_xticks([0, 2, 4, 6])
    ax_in.set_yticks([0, 5, 10, 15])
    ax_in.tick_params(labelsize=7.3)
    ax_in.set_title(r'Zoom $n \leq 7$: $2n+1$ vs $2n$', fontsize=7.8, pad=3)
    ax_in.grid(True, linestyle=':', alpha=0.45)
    ax_in.legend(loc='upper left', fontsize=6.8, frameon=True, framealpha=0.94)

    # ==== PANEL (b): Non-Colliding Backward Cut Points T^{-k}(C_5) ====
    ax2.set_xlim(e_lo - 0.16, e_hi + 1.50)
    ax2.set_ylim(0.10, 5.65)
    ax2.spines['top'].set_visible(False)
    ax2.spines['right'].set_visible(False)
    ax2.spines['left'].set_visible(False)
    ax2.set_yticks([])
    ax2.set_xlabel(
        r'Position in $J = (-\varphi^2/2,\; \varphi^3/2)$', fontsize=10.5,
    )
    ax2.set_title(
        r'(b) Non-Colliding Backward Cuts $T^{-k}(C_5)$ ($2n$ Base + $2n$ '
        'Refinement)',
        fontsize=11.1, fontweight='bold', pad=10, color='#0f1c2e',
    )

    k_colors = ['#1d4ed8', '#0f766e', '#d97706', '#7c3aed', '#dc2626']
    n2_cuts = []
    for n in range(1, 6):
        y = 5.25 - (n - 1) * 0.94
        ax2.plot([e_lo, e_hi], [y, y], color='#94a3b8', lw=2.8, zorder=1)
        ax2.plot(
            [e_lo, e_lo], [y - 0.14, y + 0.14], color='#0f172a', lw=1.6,
            zorder=2,
        )
        ax2.plot(
            [e_hi, e_hi], [y - 0.14, y + 0.14], color='#0f172a', lw=1.6,
            zorder=2,
        )
        all_cuts = []
        for k in range(n):
            col = k_colors[k]
            for c0 in base_cuts:
                pt = c0
                for _ in range(k):
                    pt = t_inv(pt)
                all_cuts.append(pt)
                ax2.scatter(
                    [pt], [y], s=32, color=col, marker='s',
                    edgecolor='#ffffff', linewidth=0.5, zorder=4,
                )
            for c0 in ref_cuts:
                pt = c0
                for _ in range(k):
                    pt = t_inv(pt)
                all_cuts.append(pt)
                ax2.scatter(
                    [pt], [y], s=30, color=col, marker='o',
                    edgecolor='#ffffff', linewidth=0.5, zorder=4,
                )
        assert len(all_cuts) == 4 * n
        if n == 2:
            n2_cuts = sorted(all_cuts)
        wt = 'bold' if n == 2 else 'normal'
        ax2.text(
            e_hi + 0.12, y,
            rf'$n={n}$: {4 * n} cuts $\to$ {4 * n + 1} words',
            ha='left', va='center', fontsize=8.5, fontweight=wt,
            color='#1e293b',
        )

    # Label the 9 two-letter factors cleanly above n = 2 bar
    y_n2 = 5.25 - 1 * 0.94
    bounds = [e_lo] + n2_cuts + [e_hi]
    n2_words = []
    for idx in range(len(bounds) - 1):
        mid = 0.5 * (bounds[idx] + bounds[idx + 1])
        w2 = iet_letter(mid) + iet_letter(iet_step(mid))
        n2_words.append(w2)
        dy = 0.25 if idx % 2 == 0 else 0.44
        ax2.text(
            mid, y_n2 + dy, w2,
            ha='center', va='center', fontsize=8.0, fontweight='bold',
            color='#0f766e', zorder=5,
        )
    assert n2_words == ['21', '23', '04', '01', '42', '12', '10', '30', '34']

    # Clean two-row legend below bars
    handles = [
        Line2D(
            [0], [0], marker='s', color='none', markerfacecolor='#334155',
            markersize=6.2, label=r'Base 3-IET cuts ($\pi_3$: $2n+1$)',
        ),
        Line2D(
            [0], [0], marker='o', color='none', markerfacecolor='#334155',
            markersize=6.0, label=r'Refinement cuts ($b_5$: $4n+1$)',
        ),
    ]
    for k in range(5):
        handles.append(
            Line2D(
                [0], [0], marker='o', color='none',
                markerfacecolor=k_colors[k], markersize=5.8,
                label=rf'$T^{{-{k}}}(C_5)$',
            )
        )
    ax2.legend(
        handles=handles, loc='lower center', ncol=3, fontsize=7.6,
        frameon=True, facecolor='#ffffff', edgecolor='#cbd5e1',
        bbox_to_anchor=(0.45, 0.01), columnspacing=1.0, handletextpad=0.4,
    )

    fig.savefig(png_path, dpi=300, bbox_inches='tight', pad_inches=0.10)
    plt.close(fig)

    receipt = [
        f'FIGURE: {png_path.name}',
        'DPI: 300',
        'MAX_N: 60',
        f'N2_WORDS: {" ".join(n2_words)}',
        f'P_B5_60: {p_b5[60]}',
        f'P_PI3_60: {p_pi3[60]}',
        f'P_GRF_60: {p_grf[60]}',
        f'P_GFIB_60: {p_gfib[60]}',
        'ALL_FOUR_TIERS_EXACT: PASS',
    ]
    out_path.write_text('\n'.join(receipt) + '\n', encoding='utf-8')


def parse_args(argv):
    parser = argparse.ArgumentParser(
        description='Build Figure 2 (complexity_and_rote.png) at 300 DPI.'
    )
    parser.add_argument(
        '-o', '--output', type=pathlib.Path, default=DEFAULT_PNG,
        help='Output PNG path.',
    )
    parser.add_argument(
        '-r', '--receipt', type=pathlib.Path, default=DEFAULT_OUT,
        help='Output text receipt path.',
    )
    return parser.parse_args(argv)


def main(argv=None):
    args = parse_args(sys.argv[1:] if argv is None else argv)
    build_figure(args.output, args.receipt)
    return 0


if __name__ == '__main__':
    raise SystemExit(main())
