"""Generate mechanism_geometry.png (closing phase f(a) and odd section polytope P_1)."""

# Standard Library
from math import cos, pi, sin
from pathlib import Path

# Third Party
import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt
from matplotlib.patches import Polygon

NAVY = '#1B365D'
TEAL = '#00798C'
CRIMSON = '#C1292E'
AMBER = '#B45309'
SLATE = '#475569'
GRID = '#E2E8F0'


def main() -> None:
    plt.rcParams.update({
        'font.family': 'sans-serif',
        'font.sans-serif': ['DejaVu Sans', 'Helvetica', 'Arial'],
        'axes.edgecolor': SLATE,
        'axes.linewidth': 0.8,
        'xtick.color': '#1E293B',
        'ytick.color': '#1E293B',
    })
    fig, (ax1, ax2) = plt.subplots(
        1, 2, figsize=(7.80, 1.96), dpi=300,
        gridspec_kw={'wspace': 0.30})
    fig.patch.set_facecolor('white')

    # Panel A: Closing edge potential f(a) = sin^2(a) (even) vs cos^2(a) (odd)
    xs = [-pi / 2 + pi * i / 200 for i in range(201)]
    y_even = [sin(x) ** 2 for x in xs]
    y_odd = [cos(x) ** 2 for x in xs]

    ax1.plot(xs, y_even, color=TEAL, lw=1.6, zorder=4,
             label=r'Even $n$: $f(a)=\sin^2 a$ (vanishes at $0$)')
    ax1.plot(xs, y_odd, color=CRIMSON, lw=1.6, ls='--', zorder=4,
             label=r'Odd $n$: $f(a)=\cos^2 a$ (barrier at $0$)')
    ax1.axvspan(-pi / 4, pi / 4, color='#FEE2E2', alpha=0.45, zorder=1)
    ax1.scatter([0.0], [0.0], color=TEAL, s=26, zorder=5)
    ax1.scatter([0.0], [1.0], color=CRIMSON, s=26, zorder=5)
    ax1.annotate(r'$\cos^2 a \geq 1/2$', xy=(0.0, 0.56), ha='center',
                 fontsize=6.5, color=CRIMSON, fontweight='bold')
    ax1.set_xlim(-pi / 2, pi / 2)
    ax1.set_ylim(-0.08, 1.38)
    ax1.set_xticks([-pi / 2, -pi / 4, 0, pi / 4, pi / 2])
    ax1.set_xticklabels([r'$-\pi/2$', r'$-\pi/4$', r'$0$',
                         r'$\pi/4$', r'$\pi/2$'], fontsize=6.8)
    ax1.set_yticks([0.0, 0.5, 1.0])
    ax1.grid(True, color=GRID, lw=0.6, zorder=0)
    ax1.spines['top'].set_visible(False)
    ax1.spines['right'].set_visible(False)
    ax1.set_xlabel(r'Path-angle sum $a = \sum_{i\neq k}\delta_i$', fontsize=7.3)
    ax1.set_ylabel(r'Closing factor $f(a)$', fontsize=7.3)
    ax1.set_title('A. Angular closing frustration by parity',
                  fontsize=7.6, fontweight='bold', color=NAVY)
    ax1.legend(fontsize=6.0, frameon=False, loc='upper center',
               bbox_to_anchor=(0.5, 1.01), handlelength=2.2)

    # Panel B: Odd section polytope P_1 for n = 3 in free coords (z_1, z_3)
    tri = Polygon([(0.0, 0.0), (1.0, 0.0), (0.5, 0.5)],
                  closed=True, facecolor='#DBEAFE', edgecolor=NAVY,
                  linewidth=1.5, zorder=3)
    ax2.add_patch(tri)
    ax2.scatter([0.0, 1.0, 0.5], [0.0, 0.0, 0.5], color=NAVY, s=22, zorder=5)
    ax2.scatter([0.5], [0.25], color=AMBER, s=30, marker='D', zorder=6,
                label=r'Interior point $(1/2,\,1/4)$')
    ax2.scatter([0.0], [0.0], color=TEAL, s=56, facecolors='none',
                edgecolors=TEAL, linewidths=1.6, zorder=6,
                label=r'Even $n$: shell min. $x=0$ (schematic)')
    ax2.text(0.50, 0.09, r'$P_1$: area $V_1 = 1/4$', ha='center', va='center',
             fontsize=6.8, fontweight='bold', color=NAVY, zorder=5)
    ax2.text(0.18, 0.30, r'$z_3 \leq z_1$', ha='center', va='center',
             fontsize=6.4, color=SLATE, rotation=34)
    ax2.text(0.82, 0.30, r'$z_3 \leq 1-z_1$', ha='center', va='center',
             fontsize=6.4, color=SLATE, rotation=-34)
    ax2.text(0.50, 0.535, r'$(1/2,\,1/2)$', ha='center', va='bottom',
             fontsize=6.3, color=NAVY)

    ax2.set_xlim(-0.08, 1.08)
    ax2.set_ylim(-0.07, 0.80)
    ax2.set_xticks([0.0, 0.25, 0.5, 0.75, 1.0])
    ax2.set_yticks([0.0, 0.25, 0.5])
    ax2.grid(True, color=GRID, lw=0.6, zorder=1)
    ax2.spines['top'].set_visible(False)
    ax2.spines['right'].set_visible(False)
    ax2.set_xlabel(r'Free coordinate $z_1$ ($z_2 = 1 - z_1$)', fontsize=7.3)
    ax2.set_ylabel(r'Free coordinate $z_3$', fontsize=7.3)
    ax2.set_title(r'B. Section polytope $P_1$ ($n=3$) vs. even origin',
                  fontsize=7.6, fontweight='bold', color=NAVY)
    ax2.legend(fontsize=6.0, frameon=False, loc='upper left',
               bbox_to_anchor=(0.0, 1.01))

    out = Path(__file__).resolve().parent / 'mechanism_geometry.png'
    fig.savefig(out, dpi=300, bbox_inches='tight', pad_inches=0.06)
    plt.close(fig)


if __name__ == '__main__':
    main()
