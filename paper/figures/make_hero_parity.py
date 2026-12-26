"""Generate hero_parity.png (parity dichotomy of (lambda_n, m_n) + Z_n(t) ratios)."""

# Standard Library
import json
from pathlib import Path

# Third Party
import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt
from matplotlib.ticker import FixedFormatter, FixedLocator, NullFormatter

NAVY = '#1B365D'
TEAL = '#00798C'
CRIMSON = '#C1292E'
AMBER = '#B45309'
SLATE = '#475569'
GRID = '#E2E8F0'


def main() -> None:
    root = Path(__file__).resolve().parent.parent
    vals = json.loads((root / 'numbers.json').read_text())['values']

    plt.rcParams.update({
        'font.family': 'sans-serif',
        'font.sans-serif': ['DejaVu Sans', 'Helvetica', 'Arial'],
        'axes.edgecolor': SLATE,
        'axes.linewidth': 0.8,
        'xtick.color': '#1E293B',
        'ytick.color': '#1E293B',
    })
    fig, (ax1, ax2) = plt.subplots(
        1, 2, figsize=(8.80, 1.72), dpi=300,
        gridspec_kw={'wspace': 0.28})
    fig.patch.set_facecolor('white')

    # Panel A: Parity dichotomy of (lambda_n, m_n) for n = 3..10
    ns_even = [4, 6, 8, 10]
    ns_odd = [3, 5, 7, 9]
    lam_even = [(n - 1) / 2 for n in ns_even]
    lam_odd = [n / 2 for n in ns_odd]

    ax1.plot(ns_odd, lam_odd, '-s', color=CRIMSON, lw=1.3, ms=4.8, zorder=4,
             label=r'Odd $n$: $\lambda_n=n/2$, $m_n=n$')
    ax1.plot(ns_even, lam_even, '-o', color=TEAL, lw=1.3, ms=4.8, zorder=4,
             label=r'Even $n$: $\lambda_n=(n-1)/2$, $m_n=1$')

    for n, y in zip(ns_odd, lam_odd):
        ax1.annotate(f'm={n}', xy=(n, y), xytext=(0, 6.0),
                     textcoords='offset points', ha='center', va='bottom',
                     fontsize=6.2, fontweight='bold', color=CRIMSON)
    for n, y in zip(ns_even, lam_even):
        ax1.annotate('m=1', xy=(n, y), xytext=(0, -9.5),
                     textcoords='offset points', ha='center', va='top',
                     fontsize=6.2, fontweight='bold', color=TEAL)

    ax1.set_xlim(2.5, 10.6)
    ax1.set_ylim(0.50, 5.45)
    ax1.set_xticks(range(3, 11))
    ax1.set_yticks([1, 2, 3, 4, 5])
    ax1.grid(True, color=GRID, lw=0.6, zorder=1)
    ax1.spines['top'].set_visible(False)
    ax1.spines['right'].set_visible(False)
    ax1.set_xlabel(r'Cycle length $n$', fontsize=7.5)
    ax1.set_ylabel(r'RLCT $\lambda_n$', fontsize=7.5)
    ax1.set_title(r'A. Parity split of $(\lambda_n, m_n)$',
                  fontsize=7.6, fontweight='bold', color=NAVY)
    ax1.legend(fontsize=6.2, frameon=False, loc='upper left')

    # Panel B: Rescaled Laplace ratio Z_n(t) / (C_n t^{-lambda_n} (log t)^{m_n-1})
    exp_keys = [(2.0, 'e2'), (2.5, 'e25'), (3.0, 'e3'), (3.5, 'e35'),
                (4.0, 'e4'), (4.5, 'e45'), (5.0, 'e5'), (5.5, 'e55')]
    styles = [
        ('3', CRIMSON, 's', r'$n=3$ (odd, $m_3=3$, $C_3\approx 6.22$)'),
        ('4', TEAL, 'o', r'$n=4$ (even, $m_4=1$, $C_4\approx 202.0$)'),
        ('5', AMBER, '^', r'$n=5$ (odd, $m_5=5$, $C_5\approx 29.58$)'),
    ]
    ax2.axhline(1.0, color=NAVY, lw=1.0, ls='--', zorder=2)
    ts = [10.0 ** p for p, _ in exp_keys]
    for key, col, mk, lbl in styles:
        rs = [float(vals[f'ratio_n{key}_{ek}']['raw']) for _, ek in exp_keys]
        ax2.plot(ts, rs, f'-{mk}', color=col, lw=1.3, ms=3.5, zorder=4,
                 label=lbl)

    ax2.set_xscale('log')
    ax2.set_xlim(80, 4.5e5)
    ax2.set_ylim(0.38, 1.08)
    ax2.xaxis.set_major_locator(FixedLocator([1e2, 1e3, 1e4, 1e5]))
    ax2.xaxis.set_major_formatter(
        FixedFormatter([r'$10^2$', r'$10^3$', r'$10^4$', r'$10^5$']))
    ax2.xaxis.set_minor_formatter(NullFormatter())
    ax2.set_yticks([0.4, 0.6, 0.8, 1.0])
    ax2.grid(True, color=GRID, lw=0.6, zorder=1)
    ax2.spines['top'].set_visible(False)
    ax2.spines['right'].set_visible(False)
    ax2.set_xlabel(r'Inverse temperature $t$', fontsize=7.5)
    ax2.set_ylabel(r'$Z_n(t)\,/\,(C_n\,t^{-\lambda_n}(\log t)^{m_n-1})$',
                   fontsize=6.9)
    ax2.set_title('B. Transfer-operator convergence to exact constants',
                  fontsize=7.6, fontweight='bold', color=NAVY)
    ax2.legend(fontsize=5.9, frameon=False, loc='lower right')

    out = Path(__file__).resolve().parent / 'hero_parity.png'
    fig.savefig(out, dpi=300, bbox_inches='tight', pad_inches=0.06)
    plt.close(fig)


if __name__ == '__main__':
    main()
