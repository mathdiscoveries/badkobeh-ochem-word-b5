#!/usr/bin/env python3
"""Generate 1:1 print-scale 300-DPI Page-1 Hero Graphic for Badkobeh--Ochem b_5 draft3.

Designed directly at placed print dimensions (6.30 in x 1.55 in, 4.06:1 aspect ratio;
placed at width=0.93\\linewidth = 6.30 in -> exact 1.00x font scale) so every label,
tick, and annotation renders at >= 8.0 pt in the final PDF.
"""

# Standard Library
import math
from pathlib import Path

# Third Party
import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt
from matplotlib.gridspec import GridSpec
from matplotlib.patches import FancyArrowPatch, Rectangle
import numpy as np

OUTDIR = Path(__file__).resolve().parent

# hughes-article.cls house palette
NAVY = '#1B4F72'
DARK = '#163A54'
GOLD = '#D49B1A'
AMBER = '#8A5A00'
GREEN = '#1E6B45'
RED = '#A62626'
TINT = '#DCE9F1'
PALE = '#F4F7FA'
RULE = '#A6BCCB'
MUTED = '#4A5568'
INK = '#1A1A1A'

PHI = (1.0 + math.sqrt(5.0)) / 2.0
CRIT = (5.0 + math.sqrt(5.0)) / 4.0
DEF_INF = (7.0 - math.sqrt(5.0)) / 4.0
F5 = ('01', '23', '4', '21', '0')

plt.rcParams.update({
    'font.family': 'DejaVu Sans',
    'font.size': 8.0,
    'text.color': INK,
    'axes.labelcolor': INK,
    'xtick.color': MUTED,
    'ytick.color': MUTED,
    'mathtext.fontset': 'stix',
    'axes.spines.top': False,
    'axes.spines.right': False,
})


def generate_b5_prefix(iters=5):
    w = '0'
    for _ in range(iters):
        w = ''.join(F5[int(c)] for c in w)
    return w


def main():
    w5 = generate_b5_prefix(5)
    assert w5 == '01234210423010421'

    # Exact endpoints of J = (-phi^2/2, phi^3/2)
    e0 = -PHI ** 2 / 2.0
    e1 = -0.5
    e2 = (PHI - 1.0) / 2.0
    e3 = PHI / 2.0
    e4 = PHI
    e5 = PHI ** 3 / 2.0

    # Exact 1:1 print dimensions: 6.30 in x 1.55 in (1890 x 465 px at 300 DPI)
    fig = plt.figure(figsize=(6.30, 1.55), dpi=300, facecolor='white')
    gs = GridSpec(
        1, 3, figure=fig,
        width_ratios=[1.26, 0.94, 1.08],
        left=0.018, right=0.988, top=0.81, bottom=0.23, wspace=0.34,
    )

    # ------------------------------------------------------------------
    # Panel (a): 3-IET Partition of J = (-phi^2/2, phi^3/2)
    # ------------------------------------------------------------------
    ax_a = fig.add_subplot(gs[0])
    ax_a.set(xlim=(e0 - 0.14, e5 + 0.14), ylim=(-0.66, 2.38))
    ax_a.axis('off')
    ax_a.set_title(r'(a) 3-IET Coding on $J$', fontsize=8.2,
                   fontweight='bold', color=DARK, pad=5)

    y_top, h = 1.54, 0.42
    y_bot = 0.14

    # Distinct, high-contrast, grayscale-safe fills matching house palette
    seg_styles = {
        2: (NAVY, 'white'),
        0: (GOLD, INK),
        4: ('#DCE9F1', DARK),
        1: ('#C2D8E6', DARK),
        3: ('#E7EFEA', GREEN),
    }

    top_segs = [
        (2, e0, e1, r'$P_2$'),
        (0, e1, e2, r'$P_0$'),
        (4, e2, e3, r'$P_4$'),
        (1, e3, e4, r'$P_1$'),
        (3, e4, e5, r'$P_3$'),
    ]
    for idx, lo, hi, lbl in top_segs:
        fc, tc = seg_styles[idx]
        ax_a.add_patch(Rectangle(
            (lo, y_top), hi - lo, h,
            facecolor=fc, edgecolor=DARK, linewidth=0.65, zorder=3,
        ))
        ax_a.text(
            0.5 * (lo + hi), y_top + 0.5 * h, lbl,
            ha='center', va='center', fontsize=8.0, fontweight='bold',
            color=tc, zorder=4,
        )

    # Endpoint labels above top bar (outer endpoints of J)
    ax_a.text(e0, y_top + h + 0.06, r'$-\varphi^2/2$',
              ha='left', va='bottom', fontsize=8.0, color=MUTED)
    ax_a.text(e5, y_top + h + 0.06, r'$\varphi^3/2$',
              ha='right', va='bottom', fontsize=8.0, color=MUTED)

    # Bottom bar: T(J) = T(P_4 U P_1 U P_3) | T(P_0) | T(P_2)
    bot_segs = [
        (4, e2 - PHI, e3 - PHI, r'$P_4$'),
        (1, e3 - PHI, e4 - PHI, r'$P_1$'),
        (3, e4 - PHI, e5 - PHI, r'$P_3$'),
        (0, e1 + 1.0, e2 + 1.0, r'$P_0$'),
        (2, e0 + PHI ** 2, e1 + PHI ** 2, r'$P_2$'),
    ]
    for idx, lo, hi, lbl in bot_segs:
        fc, tc = seg_styles[idx]
        ax_a.add_patch(Rectangle(
            (lo, y_bot), hi - lo, h,
            facecolor=fc, edgecolor=DARK, linewidth=0.65, alpha=0.92, zorder=3,
        ))
        ax_a.text(
            0.5 * (lo + hi), y_bot + 0.5 * h, lbl,
            ha='center', va='center', fontsize=8.0, fontweight='bold',
            color=tc, zorder=4,
        )

    # Three translation arrows between top bar and bottom bar
    x_p2_src = 0.5 * (e0 + e1)
    x_p2_dst = x_p2_src + PHI ** 2
    x_p0_src = 0.5 * (e1 + e2)
    x_p0_dst = x_p0_src + 1.0
    x_p413_src = 0.5 * (e2 + e5)
    x_p413_dst = x_p413_src - PHI

    # Arrow for P4 U P1 U P3 (-phi)
    ax_a.add_patch(FancyArrowPatch(
        (x_p413_src, y_top - 0.02), (x_p413_dst, y_bot + h + 0.02),
        arrowstyle='-|>,head_length=3.5,head_width=2.0',
        color=GREEN, lw=1.15, connectionstyle='arc3,rad=0.05', zorder=5,
    ))
    ax_a.text(
        -0.55, 1.06,
        r'$-\varphi$', ha='center', va='center', fontsize=8.0,
        fontweight='bold', color=GREEN,
        bbox=dict(boxstyle='round,pad=0.06', fc='white', ec='none', alpha=0.90),
        zorder=6,
    )

    # Arrow for P0 (+1)
    ax_a.add_patch(FancyArrowPatch(
        (x_p0_src, y_top - 0.02), (x_p0_dst, y_bot + h + 0.02),
        arrowstyle='-|>,head_length=3.5,head_width=2.0',
        color=AMBER, lw=1.15, connectionstyle='arc3,rad=-0.04', zorder=5,
    ))
    ax_a.text(
        0.30, 0.80,
        r'$+1$', ha='center', va='center', fontsize=8.0,
        fontweight='bold', color=AMBER,
        bbox=dict(boxstyle='round,pad=0.06', fc='white', ec='none', alpha=0.92),
        zorder=6,
    )

    # Arrow for P2 (+phi^2)
    ax_a.add_patch(FancyArrowPatch(
        (x_p2_src, y_top - 0.02), (x_p2_dst, y_bot + h + 0.02),
        arrowstyle='-|>,head_length=3.5,head_width=2.0',
        color=NAVY, lw=1.15, connectionstyle='arc3,rad=-0.05', zorder=5,
    ))
    ax_a.text(
        1.52, 1.04,
        r'$+\varphi^2$', ha='center', va='center', fontsize=8.0,
        fontweight='bold', color=NAVY,
        bbox=dict(boxstyle='round,pad=0.06', fc='white', ec='none', alpha=0.90),
        zorder=6,
    )

    # Bottom orbit word string
    ax_a.text(
        0.5 * (e0 + e5), -0.36,
        r'$b_5 = 0123421042301\ldots$',
        ha='center', va='center', fontsize=8.0, color=DARK,
    )

    # ------------------------------------------------------------------
    # Panel (b): Exact Factor Complexity Hierarchy
    # ------------------------------------------------------------------
    ax_b = fig.add_subplot(gs[1])
    ns = np.arange(1, 21)
    ax_b.grid(axis='y', color=RULE, alpha=0.45, lw=0.5)
    ax_b.set_axisbelow(True)

    ax_b.plot(ns, 4 * ns + 1, color=NAVY, lw=1.8, zorder=4)
    ax_b.plot(ns, 2 * ns, color=GOLD, lw=1.8, zorder=4)
    ax_b.plot(ns, ns + 1, color=GREEN, lw=1.8, zorder=4)

    # Direct clean labels (all >= 8.0pt, zero overlap)
    ax_b.text(8.8, 60, r'$b_5:\;4n+1$', fontsize=8.0, fontweight='bold',
              color=NAVY, ha='center', va='bottom')
    ax_b.text(19.8, 43.0, r'$g_{\mathrm{rf}}:\;2n$', fontsize=8.0,
              fontweight='bold', color=AMBER, ha='right', va='bottom')
    ax_b.text(19.8, 2.0, r'$g_{\mathrm{fib}}:\;n+1$', fontsize=8.0,
              fontweight='bold', color=GREEN, ha='right', va='bottom')

    ax_b.set(
        xlim=(0.5, 20.6),
        ylim=(0, 88),
        xticks=[1, 10, 20],
        yticks=[0, 40, 80],
    )
    ax_b.set_xlabel(r'Factor length $n$', fontsize=8.0, labelpad=1.5)
    ax_b.set_ylabel(r'$p(n)$', fontsize=8.0, labelpad=1.5)
    ax_b.spines[['left', 'bottom']].set_color(RULE)
    ax_b.tick_params(length=2, labelsize=8.0, pad=1.5)
    ax_b.set_title('(b) Factor Complexity', fontsize=8.2,
                   fontweight='bold', color=DARK, pad=5)

    # ------------------------------------------------------------------
    # Panel (c): Near-Record Exponents Converging to (5+sqrt(5))/4
    # ------------------------------------------------------------------
    ax_c = fig.add_subplot(gs[2])
    ax_c.grid(axis='y', color=RULE, alpha=0.45, lw=0.5)
    ax_c.set_axisbelow(True)

    # Exact near-record repetitions (p, |w|) from Table / result page
    near_records = [
        (11, 19),
        (44, 79),
        (116, 209),
        (305, 551),
        (798, 1443),
        (2090, 3780),
        (3383, 6119),
        (14328, 25919),
        (257114, 465123),
    ]
    extremal_p = {44, 798, 14328, 257114}

    p_grid = np.geomspace(9.0, 4.0e5, 300)
    sharp_env = CRIT - DEF_INF / (2.0 * p_grid)

    ax_c.axhline(CRIT, color=RED, ls='--', lw=1.15, zorder=2)
    ax_c.plot(p_grid, sharp_env, color=NAVY, lw=1.25, zorder=3)

    other_pts = [(p, w / p) for p, w in near_records if p not in extremal_p]
    ext_pts = [(p, w / p) for p, w in near_records if p in extremal_p]

    ax_c.scatter(
        [p for p, _ in other_pts], [e for _, e in other_pts],
        s=14, facecolor='white', edgecolor=NAVY, linewidth=0.9, zorder=4,
    )
    ax_c.scatter(
        [p for p, _ in ext_pts], [e for _, e in ext_pts],
        s=20, facecolor=GOLD, edgecolor=DARK, linewidth=0.7, zorder=5,
    )

    ax_c.text(
        13.0, CRIT + 0.005, r'$(5+\sqrt{5})/4 \approx 1.809$',
        fontsize=8.0, fontweight='bold', color=RED, ha='left', va='bottom',
    )
    ax_c.text(
        3.2e5, 1.732, 'unattained ceiling',
        fontsize=8.0, color=MUTED, ha='right', va='bottom',
    )

    ax_c.set_xscale('log')
    ax_c.set(
        xlim=(8.0, 4.5e5),
        ylim=(1.715, 1.835),
        xticks=[10, 1000, 100000],
        xticklabels=[r'$10$', r'$10^3$', r'$10^5$'],
        yticks=[1.72, 1.76, 1.80],
    )
    ax_c.set_xlabel(r'Period $p$ (log)', fontsize=8.0, labelpad=1.5)
    ax_c.set_ylabel(r'$|w|/p$', fontsize=8.0, labelpad=1.5)
    ax_c.spines[['left', 'bottom']].set_color(RULE)
    ax_c.tick_params(length=2, labelsize=8.0, pad=1.5)
    ax_c.minorticks_off()
    ax_c.set_title('(c) Critical Exponent', fontsize=8.2,
                   fontweight='bold', color=DARK, pad=5)

    out_png = OUTDIR / 'hero_badkobeh_ochem_b5.png'
    fig.savefig(out_png, dpi=300, facecolor='white')
    plt.close(fig)

    out_log = OUTDIR / 'hero_badkobeh_ochem_b5.out'
    out_log.write_text(
        'hero_badkobeh_ochem_b5.png generated (6.30x1.55 in = 1:1 print scale, 1890x465 px, 300 DPI)\n'
        f'w5={w5}\n'
        f'crit={CRIT:.9f}, def_inf={DEF_INF:.9f}, extremal_count={len(ext_pts)}, total_points={len(near_records)}\n',
        encoding='utf-8',
    )
    print(out_log.read_text(encoding='utf-8').strip())


if __name__ == '__main__':
    main()
