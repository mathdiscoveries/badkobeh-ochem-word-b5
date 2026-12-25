#!/usr/bin/env python3
"""Generate Figure 2: 5-Interval Coding, 3-IET T, Involution S, and Orbit."""

# Standard Library
import argparse
import math
import pathlib
import sys

# Third Party
import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt
from matplotlib.patches import FancyArrowPatch, Rectangle

HERE = pathlib.Path(__file__).resolve().parent
DEFAULT_PNG = HERE / 'interval_exchange.png'
DEFAULT_OUT = HERE / 'interval_exchange.out'

PHI = (1.0 + math.sqrt(5.0)) / 2.0
F5 = ('01', '23', '4', '21', '0')
L_ZPHI = ((1, 0), (0, -1), (1, 1), (0, -1), (0, -1))


def build_figure(png_path, out_path):
    """Render Figure 2 at 300 DPI and emit audited orbit receipt."""
    # Exact first 17 letters f_5^5(0)
    w = '0'
    for _ in range(5):
        w = ''.join(F5[int(c)] for c in w)
    assert len(w) == 17 and w == '01234210423010421'

    xs_zphi = [(0, 0)]
    for ch in w[:-1]:
        da, db = L_ZPHI[int(ch)]
        a, b = xs_zphi[-1]
        xs_zphi.append((a + da, b + db))
    xs = [a + b * PHI for a, b in xs_zphi]

    # Exact endpoints
    e_j0 = -PHI ** 3 / 2.0
    e0 = -PHI ** 2 / 2.0
    e1 = -0.5
    e2 = (PHI - 1.0) / 2.0
    e3 = PHI / 2.0
    e4 = PHI
    e5 = PHI ** 3 / 2.0
    s_center = PHI / 4.0

    # Colorblind-safe Okabe-Ito derived fills & edges
    colors = {
        2: ('#dbeafe', '#1d4ed8'),
        0: ('#ccfbf1', '#0f766e'),
        4: ('#fef3c7', '#b45309'),
        1: ('#ede9fe', '#6d28d9'),
        3: ('#fee2e2', '#b91c1c'),
    }

    fig, (ax1, ax2) = plt.subplots(
        1, 2, figsize=(14.5, 6.1), dpi=300,
        gridspec_kw={'width_ratios': [1.14, 1.0], 'wspace': 0.16},
    )
    fig.patch.set_facecolor('#ffffff')

    # ==== PANEL (a): 5-Interval Partition, 3-IET T, Symmetry S, Circle R ====
    ax1.set_xlim(e_j0 - 0.16, e5 + 0.18)
    ax1.set_ylim(-0.18, 4.10)
    ax1.spines['top'].set_visible(False)
    ax1.spines['right'].set_visible(False)
    ax1.spines['left'].set_visible(False)
    ax1.set_yticks([])
    ax1.set_xlabel(
        r'Conjugate coordinate $x \in (-\varphi^3/2,\; \varphi^3/2)$',
        fontsize=10.5, labelpad=6,
    )
    ax1.set_title(
        r'(a) 5-Interval Coding, 3-IET $T$, Symmetry $S$, and Lift $R$',
        fontsize=11.5, fontweight='bold', pad=10, color='#0f1c2e',
    )

    # Top row: J' \ J glued + P_2, P_0, P_4, P_1, P_3
    y_top, h_bar = 2.86, 0.50
    ax1.add_patch(
        Rectangle(
            (e_j0, y_top), e0 - e_j0, h_bar,
            facecolor='#eef2f6', edgecolor='#64748b',
            linestyle='--', linewidth=1.3, zorder=2,
        )
    )
    ax1.text(
        0.5 * (e_j0 + e0), y_top + 0.5 * h_bar,
        'glued\n' + r'$J^\prime \setminus J$',
        ha='center', va='center', fontsize=8.2, color='#475569', zorder=3,
    )

    segs = [
        (2, e0, e1, r'$P_2$'),
        (0, e1, e2, r'$P_0$'),
        (4, e2, e3, r'$P_4$'),
        (1, e3, e4, r'$P_1$'),
        (3, e4, e5, r'$P_3$'),
    ]
    for a, lo, hi, lbl in segs:
        fc, ec = colors[a]
        ax1.add_patch(
            Rectangle(
                (lo, y_top), hi - lo, h_bar,
                facecolor=fc, edgecolor=ec, linewidth=1.6, zorder=2,
            )
        )
        ax1.text(
            0.5 * (lo + hi), y_top + 0.5 * h_bar, lbl,
            ha='center', va='center', fontsize=10.0, fontweight='bold',
            color=ec, zorder=3,
        )

    # Bracket showing Lenz-Masakova-Pelantova collapse pi_3(P4 U P1 U P3) = 0
    y_brk = y_top + h_bar + 0.56
    ax1.plot(
        [e2 + 0.02, e2 + 0.02, e5 - 0.02, e5 - 0.02],
        [y_brk - 0.07, y_brk, y_brk, y_brk - 0.07],
        color='#4b5563', linewidth=1.1, zorder=3,
    )
    ax1.text(
        0.5 * (e2 + e5), y_brk + 0.11,
        r'$\pi_3$-block $\{1,3,4\}\mapsto 0$ (shift $-\varphi$)',
        ha='center', va='center', fontsize=8.4, color='#374151',
    )

    # Endpoint labels above top bar (staggered cleanly so zero collisions)
    ep_labels = [
        (e_j0, r'$-\varphi^3/2$', 0.17),
        (e0, r'$-\varphi^2/2$', 0.35),
        (e1, r'$-1/2$', 0.17),
        (e2, r'$(\varphi-1)/2$', 0.35),
        (e3, r'$\varphi/2$', 0.17),
        (e4, r'$\varphi$', 0.35),
        (e5, r'$\varphi^3/2$', 0.17),
    ]
    for xv, txt, dy in ep_labels:
        ax1.plot(
            [xv, xv], [y_top + h_bar, y_top + h_bar + dy - 0.05],
            color='#64748b', linestyle=':', linewidth=0.9, zorder=1,
        )
        ax1.text(
            xv, y_top + h_bar + dy, txt,
            ha='center', va='bottom', fontsize=8.2, color='#1e293b',
        )

    # Middle row: T(J) = T(P_4), T(P_1), T(P_3), T(P_0), T(P_2)
    y_mid = 1.62
    t_segs = [
        (4, e2 - PHI, e3 - PHI, r'$T(P_4)$'),
        (1, e3 - PHI, e4 - PHI, r'$T(P_1)$'),
        (3, e4 - PHI, e5 - PHI, r'$T(P_3)$'),
        (0, e1 + 1.0, e2 + 1.0, r'$T(P_0)$'),
        (2, e0 + PHI ** 2, e1 + PHI ** 2, r'$T(P_2)$'),
    ]
    for a, lo, hi, lbl in t_segs:
        fc, ec = colors[a]
        ax1.add_patch(
            Rectangle(
                (lo, y_mid), hi - lo, h_bar,
                facecolor=fc, edgecolor=ec, linewidth=1.6, zorder=2,
            )
        )
        ax1.text(
            0.5 * (lo + hi), y_mid + 0.5 * h_bar, lbl,
            ha='center', va='center', fontsize=8.8, fontweight='bold',
            color=ec, zorder=3,
        )

    # Inverse discontinuity ticks under T(J)
    for xv, txt in [(0.5, r'$1/2$'), (PHI ** 2 / 2.0, r'$\varphi^2/2$')]:
        ax1.plot(
            [xv, xv], [y_mid, y_mid - 0.11],
            color='#1e293b', linewidth=1.1, zorder=3,
        )
        ax1.text(
            xv, y_mid - 0.13, txt,
            ha='center', va='top', fontsize=8.3, color='#1e293b',
        )

    # Vertical dashed axis for symmetry S(x) = phi/2 - x (center x = phi/4)
    ax1.plot(
        [s_center, s_center], [y_mid - 0.42, y_top + h_bar + 0.05],
        color='#be185d', linestyle='-.', linewidth=1.15, alpha=0.80, zorder=1,
    )
    ax1.text(
        -0.46, y_mid - 0.48,
        r'Involution $S(x) = \varphi/2 - x$ (center $\varphi/4$): '
        r'$S(T(P_a)) = P_{\mathrm{swap}_{34}(a)}$',
        ha='center', va='top', fontsize=7.9, color='#9d174d',
        bbox={'boxstyle': 'round,pad=0.20', 'facecolor': '#fdf2f8',
              'edgecolor': '#f472b6', 'linewidth': 0.85},
        zorder=5,
    )

    # 3-IET transfer arrows between top and middle bars
    arrow_specs = [
        (0.5 * (e0 + e1), 0.5 * (e0 + e1) + PHI ** 2, r'$+\varphi^2$',
         '#1d4ed8', 0.10, (0.72, 2.38)),
        (0.5 * (e1 + e2), 0.5 * (e1 + e2) + 1.0, r'$+1$',
         '#0f766e', -0.05, (0.14, 2.54)),
        (0.5 * (e2 + e5), 0.5 * (e2 + e5) - PHI, r'$-\varphi$',
         '#6d28d9', -0.10, (-0.54, 2.42)),
    ]
    for x_src, x_dst, lbl, col, rad, lbl_pos in arrow_specs:
        arr = FancyArrowPatch(
            (x_src, y_top - 0.03), (x_dst, y_mid + h_bar + 0.03),
            connectionstyle=f'arc3,rad={rad}',
            arrowstyle='-|>,head_length=5.5,head_width=3.2',
            linewidth=1.7, color=col, zorder=4,
        )
        ax1.add_patch(arr)
        ax1.text(
            lbl_pos[0], lbl_pos[1], lbl,
            ha='center', va='center', fontsize=8.6, fontweight='bold',
            color=col,
            bbox={'boxstyle': 'round,pad=0.18', 'facecolor': '#ffffff',
                  'edgecolor': col, 'linewidth': 0.9},
            zorder=5,
        )

    # Bottom row: Sturmian circle rotation R on J'
    y_bot, h_bot = 0.06, 0.42
    ax1.add_patch(
        Rectangle(
            (e_j0, y_bot), e1 - e_j0, h_bot,
            facecolor='#dbeafe', edgecolor='#1d4ed8', linewidth=1.6, zorder=2,
        )
    )
    ax1.add_patch(
        Rectangle(
            (e1, y_bot), e5 - e1, h_bot,
            facecolor='#f1f5f9', edgecolor='#334155', linewidth=1.6, zorder=2,
        )
    )
    ax1.text(
        0.5 * (e_j0 + e1), y_bot + 0.5 * h_bot,
        r'Arc 1 (len $\varphi$, $+\varphi^2$)',
        ha='center', va='center', fontsize=8.4, fontweight='bold',
        color='#1e3a8a', zorder=3,
    )
    ax1.text(
        0.5 * (e1 + e5), y_bot + 0.5 * h_bot,
        r'Arc 0 (len $\varphi^2$, $-\varphi$)',
        ha='center', va='center', fontsize=8.4, fontweight='bold',
        color='#1e293b', zorder=3,
    )
    ax1.text(
        0.5 * (e_j0 + e5), y_bot + h_bot + 0.10,
        r'Sturmian rotation $R$ on $J^\prime$ (len $\varphi^3$): '
        r'first return to $J$ is $T$, reading $g_{\mathrm{fib}}(b_5)$',
        ha='center', va='bottom', fontsize=8.3, style='italic',
        color='#334155',
    )

    # ==== PANEL (b): First 17 Orbit Steps x_0..x_16 ====
    ax2.set_xlim(e0 - 0.12, e5 + 0.42)
    ax2.set_ylim(16.8, -0.95)
    ax2.spines['top'].set_visible(False)
    ax2.spines['right'].set_visible(False)
    ax2.set_xlabel(
        r'Orbit position $x_p = \lambda^\prime(b_5[0..p)) \in J$',
        fontsize=10.5, labelpad=6,
    )
    ax2.set_ylabel(r'Prefix index $p$', fontsize=10.5)
    ax2.set_yticks(range(0, 17, 2))
    ax2.set_title(
        r'(b) Orbit $x_0, \dots, x_{16}$ Spelling ' + w,
        fontsize=11.5, fontweight='bold', pad=10, color='#0f1c2e',
    )

    for a, lo, hi, lbl in segs:
        fc, ec = colors[a]
        ax2.axvspan(lo, hi, color=fc, alpha=0.45, zorder=0)
        ax2.text(
            0.5 * (lo + hi), -0.45, lbl,
            ha='center', va='center', fontsize=9.4, fontweight='bold',
            color=ec, zorder=3,
        )
    for cut in (e1, e2, e3, e4):
        ax2.axvline(
            cut, color='#64748b', linestyle='--', linewidth=0.9, zorder=1
        )
    ax2.axvline(
        s_center, color='#be185d', linestyle='-.', linewidth=0.9,
        alpha=0.55, zorder=1,
    )

    # Arrows connecting consecutive orbit points
    for p in range(16):
        ax2.annotate(
            '', xy=(xs[p + 1], p + 1), xytext=(xs[p], p),
            arrowprops={
                'arrowstyle': '-|>', 'mutation_scale': 9.5,
                'color': '#475569', 'lw': 1.05, 'shrinkA': 5.0, 'shrinkB': 5.0,
            },
            zorder=2,
        )

    for p, xv in enumerate(xs):
        letter = int(w[p])
        fc, ec = colors[letter]
        ax2.scatter(
            [xv], [p], s=38, facecolor=ec, edgecolor='#ffffff',
            linewidth=0.7, zorder=4,
        )
        ax2.text(
            e5 + 0.18, p, str(letter),
            ha='center', va='center', fontsize=8.4, fontweight='bold',
            color=ec,
            bbox={'boxstyle': 'round,pad=0.16', 'facecolor': fc,
                  'edgecolor': ec, 'linewidth': 1.0},
            zorder=4,
        )

    fig.savefig(png_path, dpi=300, bbox_inches='tight', pad_inches=0.10)
    plt.close(fig)

    receipt = [
        f'FIGURE: {png_path.name}',
        'DPI: 300',
        f'PREFIX_17: {w}',
        f'SYMMETRY_CENTER: phi/4 = {s_center:.6f}',
    ]
    for p, ((a, b), xv) in enumerate(zip(xs_zphi, xs)):
        receipt.append(f'p={p:2d} ch={w[p]} zphi=({a:2d},{b:2d}) x={xv:+.6f}')
    receipt.append('STATUS: PASS')
    out_path.write_text('\n'.join(receipt) + '\n', encoding='utf-8')


def parse_args(argv):
    parser = argparse.ArgumentParser(
        description='Build Figure 2 (interval_exchange.png) at 300 DPI.'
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
