#!/usr/bin/env python3
"""Generate Figure 3: Sharp 2nd-Order Critical Exponent & Fibonacci Decay."""

# Standard Library
import argparse
import math
import pathlib
import sys

# Third Party
import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt
import numpy as np

HERE = pathlib.Path(__file__).resolve().parent
DEFAULT_PNG = HERE / 'sharp_critical_exponent.png'
DEFAULT_OUT = HERE / 'sharp_critical_exponent.out'

PHI = (1.0 + math.sqrt(5.0)) / 2.0
CRIT = (5.0 + math.sqrt(5.0)) / 4.0
DEF_INF = (7.0 - math.sqrt(5.0)) / 4.0
F5 = ('01', '23', '4', '21', '0')


def parikh5(w):
    c = [0, 0, 0, 0, 0]
    for ch in w:
        c[int(ch)] += 1
    return tuple(c)


def e_l_of(c, d):
    if (c == '0' and d == '3') or (c == '3' and d == '0'):
        return '1'
    return ''


def e_r_of(a, b):
    if (a == '0' and b == '4') or (a == '4' and b == '0'):
        return '0'
    if (a == '1' and b == '3') or (a == '3' and b == '1'):
        return '2'
    return ''


def step_m(v):
    return (v[0] + v[4], v[0] + v[3], v[1] + v[3], v[1], v[2])


def step_summary(summary):
    x, y, s, t, pu, pz = summary
    el = e_l_of(x[2], y[2])
    er = e_r_of(s[0], t[0])
    lam, rho = len(el), len(er)
    fx = ''.join(F5[int(c)] for c in x)
    fy = ''.join(F5[int(c)] for c in y)
    fs = ''.join(F5[int(c)] for c in s)
    ft = ''.join(F5[int(c)] for c in t)
    x2 = fx[len(fx) - lam - 3:len(fx) - lam]
    y2 = fy[len(fy) - lam - 3:len(fy) - lam]
    s2 = fs[rho:rho + 3]
    t2 = ft[rho:rho + 3]
    pu2 = step_m(pu)
    mpz = step_m(pz)
    extra = parikh5(el + er)
    pz2 = tuple(mpz[i] + extra[i] for i in range(5))
    return (x2, y2, s2, t2, pu2, pz2)


def census_records(prefix_len=400000, max_p=20000):
    """Exact record-exponent census on b_5[0..prefix_len) for p <= max_p."""
    w = '0'
    while len(w) < prefix_len:
        w = ''.join(F5[int(c)] for c in w)
    w = w[:prefix_len]
    records = []
    best_num, best_den = 0, 1
    arr = np.frombuffer(w.encode('ascii'), dtype=np.uint8)
    for p in range(1, max_p + 1):
        eq = arr[:-p] == arr[p:]
        if not eq.any():
            continue
        # Only compute exact max run length if a run >= current best could fit
        need = (best_num * p) // best_den - p
        if need < 1:
            need = 1
        # Fast filter: look for True blocks
        if p <= 200 or eq.sum() >= need:
            # Find longest consecutive True run in eq
            padded = np.empty(eq.size + 2, dtype=np.bool_)
            padded[0] = False
            padded[-1] = False
            padded[1:-1] = eq
            diff = np.diff(padded.view(np.int8))
            starts = np.flatnonzero(diff == 1)
            ends = np.flatnonzero(diff == -1)
            m = int((ends - starts).max())
            num = p + m
            if num * best_den > best_num * p:
                best_num, best_den = num, p
                records.append((p, m, num / p))
    return records


def build_figure(png_path, out_path):
    """Render Figure 4 at 300 DPI and write audited numerical receipt."""
    seed = ('123', '301', '421', '104', parikh5('01'), parikh5('0'))
    orb = [seed]
    for _ in range(36):
        orb.append(step_summary(orb[-1]))

    ks = list(range(3, 28))
    ps = [sum(orb[k][4]) for k in ks]
    ms = [sum(orb[k][5]) for k in ks]
    exps = [(p + m) / p for p, m in zip(ps, ms)]

    # Exact census records for p <= 20,000 in 400,000 letters
    records = census_records(prefix_len=400000, max_p=20000)
    assert records[-1][0] == 14328 and records[-1][1] == 11591

    # Exact Fibonacci closed form on k = 6 + 6j (j = 0..5)
    fib_num = [0, 1]
    for _ in range(50):
        fib_num.append(fib_num[-1] + fib_num[-2])

    fig, (ax1, ax2) = plt.subplots(
        1, 2, figsize=(14.6, 5.9), dpi=300,
        gridspec_kw={'width_ratios': [1.02, 1.08], 'wspace': 0.18},
    )
    fig.patch.set_facecolor('#ffffff')

    # ==== PANEL (a): Strict Approach Under Sharp 2nd-Order Envelope ====
    p_grid = np.geomspace(8.0, 2.0e6, 400)
    sharp_env = CRIT - DEF_INF / (2.0 * p_grid)

    ax1.axhline(
        CRIT, color='#b91c1c', linestyle='--', lw=1.6, zorder=2,
        label=r'Exact $E(b_5) = E^*(b_5) = (5+\sqrt{5})/4 \approx 1.809017$',
    )
    ax1.plot(
        p_grid, sharp_env, color='#0f766e', linestyle='-', lw=1.8, zorder=2,
        label=r'Sharp 2nd-order bound: $E(b_5) - (7-\sqrt{5})/(8p)$',
    )
    ax1.plot(ps, exps, color='#94a3b8', linestyle=':', lw=1.1, zorder=1)

    rec_p = [r[0] for r in records if r[0] >= 10]
    rec_e = [r[2] for r in records if r[0] >= 10]
    ax1.scatter(
        rec_p, rec_e, s=78, facecolors='none', edgecolors='#0f766e',
        linewidths=1.4, label=r'Exact census records ($p \leq 20{,}000$)',
        zorder=3,
    )

    p_other = [p for k, p in zip(ks, ps) if k % 6 != 0]
    e_other = [e for k, e in zip(ks, exps) if k % 6 != 0]
    p_min = [p for k, p in zip(ks, ps) if k % 6 == 0]
    e_min = [e for k, e in zip(ks, exps) if k % 6 == 0]

    ax1.scatter(
        p_other, e_other, s=28, color='#2563eb', marker='o', zorder=4,
        label=r'Iterates of run 010 (ctx 123,421; $k = 3..27$)',
    )
    ax1.scatter(
        p_min, e_min, s=56, color='#dc2626', marker='D',
        edgecolor='#ffffff', linewidth=0.6, zorder=5,
        label=r'Extremal branch $k = 6 + 6j$ (optimal)',
    )

    ax1.annotate(
        'k = 6: p = 44, |w| = 79\n' + r'$79/44 \approx 1.795455$',
        xy=(44, 79 / 44), xytext=(120, 1.734),
        fontsize=8.2, color='#1e293b',
        bbox={'boxstyle': 'round,pad=0.28', 'facecolor': '#f8fafc',
              'edgecolor': '#475569', 'linewidth': 0.9},
        arrowprops={'arrowstyle': '-|>', 'color': '#475569', 'lw': 1.1},
    )
    ax1.annotate(
        'k = 24: p = 257,114\n' + r'$D_{24} \approx 1.190983$',
        xy=(257114, 465123 / 257114), xytext=(3600, 1.766),
        fontsize=8.2, color='#991b1b',
        bbox={'boxstyle': 'round,pad=0.28', 'facecolor': '#fef2f2',
              'edgecolor': '#dc2626', 'linewidth': 0.9},
        arrowprops={'arrowstyle': '-|>', 'color': '#dc2626', 'lw': 1.1},
    )

    ax1.set_xscale('log')
    ax1.set_xlim(7.5, 2.0e6)
    ax1.set_ylim(1.682, 1.816)
    ax1.set_xlabel(r'Period $p$ (log scale)', fontsize=10.5)
    ax1.set_ylabel(r'Repetition exponent $|w|/p = 1 + m/p$', fontsize=10.5)
    ax1.set_title(
        r'(a) Approach to $E(b_5)$ Strictly Below Sharp Envelope',
        fontsize=11.3, fontweight='bold', pad=10, color='#0f1c2e',
    )
    ax1.grid(True, which='both', linestyle=':', alpha=0.38, color='#94a3b8')
    ax1.spines['top'].set_visible(False)
    ax1.spines['right'].set_visible(False)
    ax1.legend(
        loc='lower right', bbox_to_anchor=(0.985, 0.03), fontsize=7.5, frameon=True,
        facecolor='#ffffff', edgecolor='#cbd5e1', framealpha=0.96,
    )

    # ==== PANEL (b): Second-Order Excess D_k - (7 - sqrt(5))/4 ====
    # Exact residue classes for k = 6..36
    styles = {
        0: ('#dc2626', 'D', 52,
            r'$k \equiv 0$: $\frac{1}{2}\varphi^{-(11+6j)} \to 0^+$'),
        4: ('#2563eb', 'o', 34, r'$k \equiv 4$: plateau $\approx 0.3090$'),
        5: ('#0f766e', 's', 34, r'$k \equiv 5$: plateau $= 0.5000$'),
        3: ('#7c3aed', '^', 38, r'$k \equiv 3$: plateau $\approx 0.6180$'),
        1: ('#d97706', 'v', 38, r'$k \equiv 1$: plateau $\approx 1.3090$'),
        2: ('#475569', 'P', 38, r'$k \equiv 2$: plateau $\approx 2.1180$'),
    }

    receipt_rows = []
    for rem in (0, 4, 5, 3, 1, 2):
        col, mk, sz, lbl = styles[rem]
        px, ey = [], []
        for k in range(6, 37):
            if k % 6 != rem:
                continue
            pk = sum(orb[k][4])
            mk_val = sum(orb[k][5])
            if rem == 0:
                j = (k - 6) // 6
                ea = -fib_num[12 + 6 * j]
                eb = fib_num[11 + 6 * j]
                assert ea == -4 * mk_val - 4 and eb == 2 * pk + 1
                excess = 0.5 * (PHI ** (-(11 + 6 * j)))
                receipt_rows.append(
                    f'j={j} k={k:2d} p={pk:9d} m={mk_val:9d} '
                    f'E_j=({ea},{eb}) excess={excess:.6e}'
                )
            else:
                dk = pk * PHI - 2.0 * mk_val
                excess = dk - DEF_INF
            px.append(pk)
            ey.append(excess)
        ax2.plot(
            px, ey, color=col, lw=1.15, alpha=0.65,
            linestyle='-' if rem == 0 else ':', zorder=2,
        )
        ax2.scatter(
            px, ey, s=sz, color=col, marker=mk, edgecolor='#ffffff',
            linewidth=0.5, label=lbl, zorder=4 if rem != 0 else 5,
        )

    # Annotate exact Fibonacci closed form along k = 6 + 6j (upper-right)
    ax2.annotate(
        r'Exact Fibonacci law (Prop 15):' '\n'
        r'$E_j = -F_{12+6j} + F_{11+6j}\varphi = \varphi^{-(11+6j)}$' '\n'
        r'($j=0: \varphi^{-11}/2 \approx 2.51\times 10^{-3}$' '\n'
        r'$j=5: \varphi^{-41}/2 \approx 1.35\times 10^{-9}$)',
        xy=(14328, 0.5 * (PHI ** (-23))),
        xytext=(2.5e4, 1.8e-3),
        fontsize=8.0, color='#991b1b',
        bbox={'boxstyle': 'round,pad=0.30', 'facecolor': '#fef2f2',
              'edgecolor': '#dc2626', 'linewidth': 0.9},
        arrowprops={'arrowstyle': '-|>', 'color': '#dc2626', 'lw': 1.15},
    )

    ax2.set_xscale('log')
    ax2.set_yscale('log')
    ax2.set_xlim(25.0, 2.0e8)
    ax2.set_ylim(1.5e-10, 8.0)
    ax2.set_xlabel(r'Period $p_k$ (log scale)', fontsize=10.5)
    ax2.set_ylabel(
        r'Second-order excess $D_k - (7-\sqrt{5})/4 = E_k/2$ (log)',
        fontsize=10.2,
    )
    ax2.set_title(
        r'(b) Exact Fibonacci Decay $\frac{1}{2}\varphi^{-(11+6j)}$ vs. '
        '5 Plateaus',
        fontsize=11.1, fontweight='bold', pad=10, color='#0f1c2e',
    )
    ax2.grid(True, which='both', linestyle=':', alpha=0.38, color='#94a3b8')
    ax2.spines['top'].set_visible(False)
    ax2.spines['right'].set_visible(False)
    ax2.legend(
        loc='lower left', bbox_to_anchor=(0.015, 0.03), fontsize=7.5, frameon=True,
        facecolor='#ffffff', edgecolor='#cbd5e1', framealpha=0.96,
    )

    fig.savefig(png_path, dpi=300, bbox_inches='tight', pad_inches=0.10)
    plt.close(fig)

    receipt = [
        f'FIGURE: {png_path.name}',
        'DPI: 300',
        f'CENSUS_RECORDS_COUNT: {len(records)}',
        f'CENSUS_MAX_RECORD: p={records[-1][0]} m={records[-1][1]} '
        f'w={records[-1][0] + records[-1][1]} exp={records[-1][2]:.6f}',
        'FIBONACCI_EXTREMAL_BRANCH:',
        *receipt_rows,
        'STATUS: PASS',
    ]
    out_path.write_text('\n'.join(receipt) + '\n', encoding='utf-8')


def parse_args(argv):
    parser = argparse.ArgumentParser(
        description='Build Figure 3 (sharp_critical_exponent.png) at 300 DPI.'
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
