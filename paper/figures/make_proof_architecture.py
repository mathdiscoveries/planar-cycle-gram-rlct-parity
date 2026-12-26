"""Generate proof_architecture.png (proof flow and all 11 Lean compared theorems)."""

# Standard Library
from pathlib import Path

# Third Party
import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt
from matplotlib.patches import FancyArrowPatch, FancyBboxPatch

NAVY = '#1B365D'
TEAL = '#00798C'
CRIMSON = '#C1292E'
GREEN = '#0F766E'
AMBER = '#B45309'
SLATE = '#475569'
CARD = '#F8FAFC'


def card(ax, x, y, w, h, title, lines, color):
    ax.add_patch(FancyBboxPatch(
        (x, y), w, h, boxstyle='round,pad=0.004,rounding_size=0.015',
        facecolor=CARD, edgecolor=color, linewidth=1.2, zorder=2))
    hdr = 0.095
    ax.add_patch(FancyBboxPatch(
        (x, y + h - hdr), w, hdr,
        boxstyle='round,pad=0.004,rounding_size=0.015',
        facecolor=color, edgecolor=color, linewidth=1.0, zorder=3))
    ax.text(x + w / 2, y + h - hdr / 2, title, ha='center', va='center',
            fontsize=6.7, fontweight='bold', color='white', zorder=4)
    step = (h - hdr - 0.020) / len(lines)
    for i, (text, is_code) in enumerate(lines):
        ax.text(x + w / 2, y + h - hdr - 0.010 - (i + 0.5) * step, text,
                ha='center', va='center',
                fontsize=5.15 if is_code else 5.9,
                family='monospace' if is_code else 'sans-serif',
                color='#334155' if is_code else '#0F172A',
                zorder=4)


def arrow(ax, start, end, style='solid', color=SLATE):
    ax.add_patch(FancyArrowPatch(
        start, end, arrowstyle='-|>,head_length=3.8,head_width=2.3',
        color=color, linewidth=1.1, linestyle=style, zorder=5))


def main() -> None:
    plt.rcParams.update({
        'font.family': 'sans-serif',
        'font.sans-serif': ['DejaVu Sans', 'Helvetica', 'Arial'],
    })
    fig, ax = plt.subplots(figsize=(8.80, 2.40), dpi=300)
    fig.patch.set_facecolor('white')
    ax.set_xlim(0, 1)
    ax.set_ylim(0, 1)
    ax.axis('off')

    # Column 1: Section 2 (KL + Exact Reduction)
    card(ax, 0.008, 0.24, 0.232, 0.46, 'Sec. 2: Exact Reduction', [
        ('C04 (Lem. 5): Gaussian KL', False),
        ('lemma_gaussian_kl_identity', True),
        ('C05 (Prop. 6): Sector integral', False),
        ('theorem_exact_integral_reduction', True),
    ], NAVY)

    # Column 2 Top: Even Branch (C07 -> C08)
    card(ax, 0.268, 0.535, 0.232, 0.375, 'Sec. 3–4: Even Cycles', [
        ('C07 (Prop. 8): Gaussian limit', False),
        ('theorem_angular_bounds_even', True),
        (r'C08 (Prop. 9): $O(t^{-1/4})$ rate', False),
        ('theorem_even_cycle_expansion', True),
    ], TEAL)

    # Column 2 Bottom: Odd Branch (C06 -> C09, C10)
    card(ax, 0.268, 0.015, 0.232, 0.49, 'Sec. 3–5: Odd Cycles', [
        ('C06 (Prop. 7): Exp. decay', False),
        ('theorem_angular_bounds_odd', True),
        ('C09 (Prop. 10): Section vol. limit', False),
        ('theorem_odd_cycle_leading_const', True),
        (r'C10 (Prop. 11): Poly + $O(t^{-\rho})$', False),
        ('theorem_odd_cycle_poly_expansion', True),
    ], CRIMSON)

    # Column 3: Unified Expansion & Mellin-Gamma (C11)
    card(ax, 0.526, 0.22, 0.212, 0.50, 'Sec. 6: Mellin Bridge', [
        ('Unified expansion:', False),
        (r'$Z_n = t^{-\lambda_n} P(\log t) + O(t^{-\lambda_n-\rho})$', False),
        (r'C11 (Prop. 12): $\Gamma(s)\zeta_n(s)$', False),
        ('theorem_mellin_gamma_identity', True),
    ], AMBER)

    # Column 4: Main Theorems 2-4 (C01, C02, C03)
    card(ax, 0.785, 0.09, 0.208, 0.78, 'Main Results (3 of 3)', [
        ('C01 (Thm. 2): Laplace limit', False),
        ('theorem_laplace_asymptotic', True),
        ('C02 (Thm. 3): RLCT supremum', False),
        ('theorem_rlct_supremum', True),
        (r'C03 (Thm. 4): Pole of order $m_n$', False),
        ('theorem_zeta_meromorphic_pole', True),
    ], GREEN)

    # Arrows
    arrow(ax, (0.242, 0.55), (0.266, 0.70))
    arrow(ax, (0.242, 0.39), (0.266, 0.27))
    arrow(ax, (0.502, 0.70), (0.524, 0.57))
    arrow(ax, (0.502, 0.27), (0.524, 0.39))
    arrow(ax, (0.740, 0.60), (0.783, 0.69))
    arrow(ax, (0.740, 0.52), (0.783, 0.50))
    arrow(ax, (0.783, 0.41), (0.740, 0.37), style='--', color=GREEN)
    arrow(ax, (0.740, 0.29), (0.783, 0.22), color=AMBER)
    ax.text(0.761, 0.435, r'$K^{-a}$', ha='center', va='bottom',
            fontsize=5.0, color=GREEN, fontweight='bold', zorder=6)
    ax.text(0.761, 0.198, 'Mellin', ha='center', va='top',
            fontsize=4.9, color=AMBER, fontweight='bold', zorder=6)

    ax.text(0.50, 0.975,
            'All 11 compared theorems (3 main, 8 supporting) proved in pure-kernel Lean 4 (126 Verify.lean queries)',
            ha='center', va='top', fontsize=7.0, fontweight='bold', color=NAVY)

    out = Path(__file__).resolve().parent / 'proof_architecture.png'
    fig.savefig(out, dpi=300, bbox_inches='tight', pad_inches=0.05)
    plt.close(fig)


if __name__ == '__main__':
    main()
