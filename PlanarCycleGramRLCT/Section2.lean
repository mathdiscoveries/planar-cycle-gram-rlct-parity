/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import PlanarCycleGramRLCT.Defs
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Section 2: Uniform Angular Bounds (`H(v, h)` and `H_∞(h)`)

Proves:
- Jordan inequality bounds on `sincFun` and `|sin² x - x²| ≤ x⁴` for all `x : ℝ`.
- Multi-dimensional product and Gaussian integrals on `Fin d → ℝ` and polynomial-weighted
  Gaussian integrability.
- `theorem_angular_bounds_odd` (Eq. (2)): uniform exponential decay `H(v, h) ≤ C exp(-c v²)`
  for odd `n ≥ 3`.
- Exact Gaussian integral `H_∞(h) = π^{d/2} / √(1 + ‖h‖²)` via explicit Householder reflection
  and uniform convergence rate `|H(v, h) - H_∞(h)| ≤ C min(1, v⁻²)` (`theorem_angular_bounds_even`,
  Eq. (3)) for even `n ≥ 4`.
-/

@[expose] public section

namespace PlanarCycleGramRLCT

open MeasureTheory

/-! ### Elementary Trigonometric and Exponential Inequalities -/

/-- For all `x : ℝ` with `|x| ≤ π / 2`, `(2 / π) * |x| ≤ |sin x|`. -/
public lemma abs_sin_ge_two_div_pi {x : ℝ} (hx : |x| ≤ Real.pi / 2) :
    2 / Real.pi * |x| ≤ |Real.sin x| := by
  by_cases h0 : 0 ≤ x
  · rw [abs_of_nonneg h0] at hx ⊢
    rw [abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi h0 (by linarith [Real.pi_pos]))]
    exact Real.mul_le_sin h0 hx
  · push Not at h0
    have hnx : 0 ≤ -x := by linarith
    have hnx_le : -x ≤ Real.pi / 2 := by rwa [abs_of_neg h0] at hx
    have hsin : |Real.sin x| = Real.sin (-x) := by
      rw [← abs_neg, ← Real.sin_neg,
        abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hnx (by linarith [Real.pi_pos]))]
    rw [abs_of_neg h0, hsin]
    exact Real.mul_le_sin hnx hnx_le

/-- For `|x| ≤ π / 2`, `4 / π² ≤ sincFun(x)²`. -/
public lemma sincFun_sq_ge_of_abs_le {x : ℝ} (hx : |x| ≤ Real.pi / 2) :
    4 / Real.pi ^ 2 ≤ (sincFun x) ^ 2 := by
  unfold sincFun
  by_cases hx0 : x = 0
  · simp only [hx0, ↓reduceIte, one_pow]
    rw [div_le_one (sq_pos_of_pos Real.pi_pos)]
    nlinarith [Real.pi_gt_three]
  · simp only [hx0, ↓reduceIte]
    have hpos : 0 < |x| := abs_pos.mpr hx0
    have h1 : 2 / Real.pi ≤ |Real.sin x| / |x| :=
      (le_div_iff₀ hpos).mpr (abs_sin_ge_two_div_pi hx)
    have h2 : (2 / Real.pi) ^ 2 ≤ (|Real.sin x| / |x|) ^ 2 :=
      pow_le_pow_left₀ (by positivity) h1 2
    have h3 : (|Real.sin x| / |x|) ^ 2 = (Real.sin x / x) ^ 2 := by
      rw [div_pow, div_pow, sq_abs, sq_abs]
    rw [h3] at h2
    calc 4 / Real.pi ^ 2 = (2 / Real.pi) ^ 2 := by ring
      _ ≤ (Real.sin x / x) ^ 2 := h2

/-- For all `x : ℝ`, `(sincFun x)² ≤ 1`. -/
public lemma sincFun_sq_le_one (x : ℝ) : (sincFun x) ^ 2 ≤ 1 := by
  unfold sincFun
  split_ifs with hx0
  · norm_num
  · have h : |Real.sin x / x| ≤ 1 := by
      rw [abs_div, div_le_one (abs_pos.mpr hx0)]
      exact Real.abs_sin_le_abs
    have h2 : |Real.sin x / x| ^ 2 ≤ 1 ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h 2
    simpa [sq_abs] using h2

/-- `sincFun` is measurable. -/
public lemma measurable_sincFun : Measurable sincFun := by
  unfold sincFun
  exact Measurable.ite (measurableSet_singleton 0) measurable_const
    (Real.continuous_sin.measurable.div measurable_id)

/-- `angBox d v h` is measurable (in fact closed). -/
public lemma measurableSet_angBox (d : ℕ) (v : ℝ) (h : Fin d → ℝ) :
    MeasurableSet (angBox d v h) := by
  have heq : angBox d v h = ⋂ i : Fin d, {w : Fin d → ℝ | |h i * w i| ≤ Real.pi * v / 2} := by
    ext w; simp [angBox]
  rw [heq]
  exact MeasurableSet.iInter fun i =>
    (isClosed_le ((continuous_const.mul (continuous_apply i)).abs) continuous_const).measurableSet

/-- `angPot n d v h` is measurable in `w`. -/
public lemma measurable_angPot (n d : ℕ) (v : ℝ) (h : Fin d → ℝ) :
    Measurable (fun w : Fin d → ℝ => angPot n d v h w) := by
  unfold angPot closingTrig
  have hterm : ∀ i : Fin d, Measurable (fun w : Fin d → ℝ => h i * w i / v) := fun i => by
    fun_prop
  refine (Finset.measurable_sum Finset.univ fun i _ =>
    ((continuous_apply i).pow 2).measurable.mul
      ((measurable_sincFun.comp (hterm i)).pow_const 2)).add ?_
  refine measurable_const.mul ?_
  split_ifs
  · exact (Real.continuous_sin.measurable.comp
      (Finset.measurable_sum Finset.univ fun i _ => hterm i)).pow_const 2
  · exact (Real.continuous_cos.measurable.comp
      (Finset.measurable_sum Finset.univ fun i _ => hterm i)).pow_const 2

/-- Elementary Taylor lower bound `x - x³ / 6 ≤ sin x` for all `x ≥ 0`. -/
lemma sin_ge_sub_cube_div_six {x : ℝ} (hx : 0 ≤ x) :
    x - x ^ 3 / 6 ≤ Real.sin x := by
  have hcos : ∀ t : ℝ, 0 ≤ t → 0 ≤ Real.cos t - 1 + t ^ 2 / 2 := by
    intro t ht
    have hm : MonotoneOn (fun u => Real.cos u - 1 + u ^ 2 / 2) (Set.Ici 0) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
      · exact (Real.continuous_cos.sub continuous_const |>.add
          ((continuous_pow 2).div_const 2)).continuousOn
      · exact ((Real.differentiable_cos.sub (differentiable_const 1)).add
          ((differentiable_pow 2).div_const 2)).differentiableOn
      · intro u hu
        have hu0 : 0 ≤ u := le_of_lt (by simpa [interior_Ici] using hu)
        have hd : HasDerivAt (fun s => Real.cos s - 1 + s ^ 2 / 2) (-Real.sin u + u) u := by
          have h1 := (Real.hasDerivAt_cos u).sub_const (1 : ℝ)
          have h2 := (hasDerivAt_pow 2 u).div_const (2 : ℝ)
          have h3 := h1.add h2
          convert h3 using 1
          norm_num
        rw [hd.deriv]
        linarith [Real.sin_le hu0]
    have h0 := hm (show (0 : ℝ) ∈ Set.Ici 0 from le_rfl) ht ht
    simpa using h0
  have hm2 : MonotoneOn (fun u => Real.sin u - u + u ^ 3 / 6) (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact (Real.continuous_sin.sub continuous_id |>.add
        ((continuous_pow 3).div_const 6)).continuousOn
    · exact ((Real.differentiable_sin.sub differentiable_id).add
        ((differentiable_pow 3).div_const 6)).differentiableOn
    · intro u hu
      have hu0 : 0 ≤ u := le_of_lt (by simpa [interior_Ici] using hu)
      have hd : HasDerivAt (fun s => Real.sin s - s + s ^ 3 / 6)
          (Real.cos u - 1 + u ^ 2 / 2) u := by
        have h1 := (Real.hasDerivAt_sin u).sub (hasDerivAt_id u)
        have h2 := (hasDerivAt_pow 3 u).div_const (6 : ℝ)
        have h3 := h1.add h2
        convert h3 using 1
        · funext s; simp
        · norm_num; ring
      rw [hd.deriv]
      exact hcos u hu0
  have h0 := hm2 (show (0 : ℝ) ∈ Set.Ici 0 from le_rfl) hx hx
  simp only [Real.sin_zero, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    zero_div, add_zero] at h0
  linarith

/-- For every `x : ℝ`, `|sin² x - x²| ≤ x⁴`. -/
public lemma abs_sin_sq_sub_sq_le (x : ℝ) :
    |(Real.sin x) ^ 2 - x ^ 2| ≤ x ^ 4 := by
  have hnonneg : ∀ y : ℝ, 0 ≤ y → |(Real.sin y) ^ 2 - y ^ 2| ≤ y ^ 4 := by
    intro y hy
    have hsin_le : (Real.sin y) ^ 2 ≤ y ^ 2 := by
      have h1 : |Real.sin y| ≤ |y| := Real.abs_sin_le_abs
      have h2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
      simpa [sq_abs] using h2
    rw [abs_of_nonpos (by linarith)]
    by_cases hy1 : y ≤ 1
    · have hlb : 0 ≤ y - y ^ 3 / 6 := by nlinarith
      have hsin_ge := sin_ge_sub_cube_div_six hy
      have hsq : (y - y ^ 3 / 6) ^ 2 ≤ (Real.sin y) ^ 2 :=
        pow_le_pow_left₀ hlb hsin_ge 2
      nlinarith [sq_nonneg (y ^ 3)]
    · push Not at hy1
      have hsin0 : 0 ≤ (Real.sin y) ^ 2 := sq_nonneg _
      have hy24 : y ^ 2 ≤ y ^ 4 := by
        have : 1 ≤ y ^ 2 := by nlinarith
        nlinarith [sq_nonneg y]
      linarith
  by_cases hx : 0 ≤ x
  · exact hnonneg x hx
  · push Not at hx
    have h := hnonneg (-x) (by linarith)
    have hpow : (-x) ^ 4 = x ^ 4 := by ring
    simpa [Real.sin_neg, hpow] using h

/-- For all `A B m : ℝ` with `m ≤ A` and `m ≤ B`,
`|exp(-A) - exp(-B)| ≤ exp(-m) * |A - B|`. -/
public lemma abs_exp_neg_sub_le {A B m : ℝ} (hA : m ≤ A) (hB : m ≤ B) :
    |Real.exp (-A) - Real.exp (-B)| ≤ Real.exp (-m) * |A - B| := by
  have hstep : ∀ x y : ℝ, m ≤ x → x ≤ y →
      Real.exp (-x) - Real.exp (-y) ≤ Real.exp (-m) * (y - x) := by
    intro x y hmx hxy
    have h1 : 1 - (y - x) ≤ Real.exp (-(y - x)) := by
      linarith [Real.add_one_le_exp (-(y - x))]
    have h2 : 1 - Real.exp (-(y - x)) ≤ y - x := by linarith
    have hfac : Real.exp (-x) - Real.exp (-y) =
        Real.exp (-x) * (1 - Real.exp (-(y - x))) := by
      rw [mul_sub, mul_one, ← Real.exp_add]
      congr 2; ring
    rw [hfac]
    have hexp_le : Real.exp (-x) ≤ Real.exp (-m) := Real.exp_le_exp.mpr (by linarith)
    calc Real.exp (-x) * (1 - Real.exp (-(y - x)))
        ≤ Real.exp (-x) * (y - x) := mul_le_mul_of_nonneg_left h2 (Real.exp_nonneg _)
      _ ≤ Real.exp (-m) * (y - x) := mul_le_mul_of_nonneg_right hexp_le (by linarith)
  rcases le_total A B with hAB | hBA
  · have hpos : 0 ≤ Real.exp (-A) - Real.exp (-B) := by
      linarith [Real.exp_le_exp.mpr (show -B ≤ -A by linarith)]
    rw [abs_of_nonneg hpos, abs_sub_comm, abs_of_nonneg (by linarith)]
    exact hstep A B hA hAB
  · have hpos : 0 ≤ Real.exp (-B) - Real.exp (-A) := by
      linarith [Real.exp_le_exp.mpr (show -A ≤ -B by linarith)]
    rw [abs_sub_comm, abs_of_nonneg hpos, abs_of_nonneg (by linarith)]
    exact hstep B A hB hBA

/-- For `u ≥ 0` and `a > 0`, `u ≤ (2 / a) * exp((a / 2) * u)`. -/
lemma self_le_mul_exp_half {a u : ℝ} (ha : 0 < a) (_hu : 0 ≤ u) :
    u ≤ (2 / a) * Real.exp (a / 2 * u) := by
  have h := Real.add_one_le_exp (a / 2 * u)
  have h1 : a / 2 * u ≤ Real.exp (a / 2 * u) := by linarith
  have h2 := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ 2 / a by positivity)
  have h3 : (2 / a) * (a / 2 * u) = u := by field_simp
  linarith

/-- For `u ≥ 0` and `a > 0`, `u² ≤ (8 / a²) * exp((a / 2) * u)`. -/
lemma sq_le_mul_exp_half {a u : ℝ} (ha : 0 < a) (hu : 0 ≤ u) :
    u ^ 2 ≤ (8 / a ^ 2) * Real.exp (a / 2 * u) := by
  have h0 : 0 ≤ a / 2 * u := by positivity
  have hq := Real.quadratic_le_exp_of_nonneg h0
  have hq2 : (a / 2 * u) ^ 2 / 2 ≤ Real.exp (a / 2 * u) := by linarith
  have hq3 : a ^ 2 / 8 * u ^ 2 ≤ Real.exp (a / 2 * u) := by linarith
  have hq4 := mul_le_mul_of_nonneg_left hq3 (show (0 : ℝ) ≤ 8 / a ^ 2 by positivity)
  have hq5 : (8 / a ^ 2) * (a ^ 2 / 8 * u ^ 2) = u ^ 2 := by field_simp
  linarith

/-! ### Multi-Dimensional Product and Gaussian Integrals on `Fin d → ℝ` -/

/-- Product integrability on `Fin d → ℝ` by induction using `piFinSuccAbove`. -/
public lemma integrable_pi_prod_fin : ∀ (d : ℕ) (f : Fin d → ℝ → ℝ),
    (∀ i : Fin d, Integrable (f i)) →
    Integrable (fun w : Fin d → ℝ => ∏ i : Fin d, f i (w i))
  | 0, _, _ => by
      simp only [Finset.univ_eq_empty, Finset.prod_empty]
      exact integrable_const 1
  | d + 1, f, hf => by
      have hmp := MeasureTheory.volume_preserving_piFinSuccAbove
        (fun _ : Fin (d + 1) => ℝ) (0 : Fin (d + 1))
      have ih := integrable_pi_prod_fin d (fun i => f i.succ) (fun i => hf i.succ)
      have hprod : Integrable (fun p : ℝ × (Fin d → ℝ) =>
          f 0 p.1 * ∏ i : Fin d, f i.succ (p.2 i)) :=
        (hf 0).mul_prod ih
      have hcomp := hmp.integrable_comp_emb
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) => ℝ) 0).measurableEmbedding
        |>.mpr hprod
      refine hcomp.congr (Filter.Eventually.of_forall fun w => ?_)
      simp [Fin.prod_univ_succ, Fin.tail]

/-- Product integral factorization on `Fin d → ℝ` by induction using `piFinSuccAbove`. -/
public lemma integral_pi_prod_fin : ∀ (d : ℕ) (f : Fin d → ℝ → ℝ),
    (∫ w : Fin d → ℝ, ∏ i : Fin d, f i (w i)) = ∏ i : Fin d, ∫ x : ℝ, f i x
  | 0, _ => by
      simp [Measure.real, volume]
  | d + 1, f => by
      have hmp := MeasureTheory.volume_preserving_piFinSuccAbove
        (fun _ : Fin (d + 1) => ℝ) (0 : Fin (d + 1))
      have ih := integral_pi_prod_fin d (fun i => f i.succ)
      let g : ℝ × (Fin d → ℝ) → ℝ := fun p => f 0 p.1 * ∏ i : Fin d, f i.succ (p.2 i)
      have hrew : ∀ w : Fin (d + 1) → ℝ,
          (∏ i : Fin (d + 1), f i (w i)) =
            g (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) => ℝ) 0 w) := fun w => by
        simp [g, Fin.prod_univ_succ, Fin.tail]
      simp_rw [hrew]
      rw [hmp.integral_comp' (g := g)]
      dsimp only [g]
      rw [Measure.volume_eq_prod,
        MeasureTheory.integral_prod_mul (f := f 0) (g := fun y : Fin d → ℝ => ∏ i : Fin d, f i.succ (y i)),
        ih, Fin.prod_univ_succ]

/-- Product Gaussian integrability on `Fin d → ℝ`. -/
public lemma integrable_pi_exp_neg_mul_sum_sq (d : ℕ) {a : ℝ} (ha : 0 < a) :
    Integrable (fun w : Fin d → ℝ => Real.exp (-a * ∑ i : Fin d, w i ^ 2)) := by
  have heq : (fun w : Fin d → ℝ => Real.exp (-a * ∑ i : Fin d, w i ^ 2)) =
      (fun w : Fin d → ℝ => ∏ i : Fin d, Real.exp (-a * w i ^ 2)) := by
    ext w; rw [Finset.mul_sum, Real.exp_sum]
  rw [heq]
  exact integrable_pi_prod_fin d (fun _ x => Real.exp (-a * x ^ 2))
    fun _ => by simpa [neg_mul] using integrable_exp_neg_mul_sq ha

/-- Exact value of the isotropic `d`-dimensional Gaussian integral on `Fin d → ℝ`. -/
public lemma integral_pi_exp_neg_mul_sum_sq (d : ℕ) {a : ℝ} (_ha : 0 < a) :
    (∫ w : Fin d → ℝ, Real.exp (-a * ∑ i : Fin d, w i ^ 2)) =
      (Real.sqrt (Real.pi / a)) ^ d := by
  have heq : (fun w : Fin d → ℝ => Real.exp (-a * ∑ i : Fin d, w i ^ 2)) =
      (fun w : Fin d → ℝ => ∏ i : Fin d, Real.exp (-a * w i ^ 2)) := by
    ext w; rw [Finset.mul_sum, Real.exp_sum]
  rw [heq, integral_pi_prod_fin d (fun _ x => Real.exp (-a * x ^ 2))]
  have h1 : (∫ x : ℝ, Real.exp (-a * x ^ 2)) = Real.sqrt (Real.pi / a) := by
    exact integral_gaussian a
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, h1]

/-- Integrability of `(∑ w_i²) * exp(-a ∑ w_i²)` on `Fin d → ℝ`. -/
public lemma integrable_pi_sum_sq_mul_exp (d : ℕ) {a : ℝ} (ha : 0 < a) :
    Integrable (fun w : Fin d → ℝ => (∑ i : Fin d, w i ^ 2) *
      Real.exp (-a * ∑ i : Fin d, w i ^ 2)) := by
  refine Integrable.mono' ((integrable_pi_exp_neg_mul_sum_sq d (half_pos ha)).const_mul (2 / a))
    ?_ ?_
  · exact ((continuous_finsetSum _ fun i _ => (continuous_apply i).pow 2).mul
      (Real.continuous_exp.comp (continuous_const.mul
        (continuous_finsetSum _ fun i _ => (continuous_apply i).pow 2)))).aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun w => ?_
    set u := ∑ i : Fin d, w i ^ 2
    have hu : 0 ≤ u := Finset.sum_nonneg fun i _ => sq_nonneg _
    rw [Real.norm_of_nonneg (mul_nonneg hu (Real.exp_nonneg _))]
    have h1 := self_le_mul_exp_half ha hu
    calc u * Real.exp (-a * u)
        ≤ (2 / a * Real.exp (a / 2 * u)) * Real.exp (-a * u) :=
          mul_le_mul_of_nonneg_right h1 (Real.exp_nonneg _)
      _ = 2 / a * Real.exp (-(a / 2) * u) := by
          rw [mul_assoc, ← Real.exp_add]; congr 2; ring

/-- Integrability of `(∑ w_i²)² * exp(-a ∑ w_i²)` on `Fin d → ℝ`. -/
public lemma integrable_pi_sum_sq_sq_mul_exp (d : ℕ) {a : ℝ} (ha : 0 < a) :
    Integrable (fun w : Fin d → ℝ => (∑ i : Fin d, w i ^ 2) ^ 2 *
      Real.exp (-a * ∑ i : Fin d, w i ^ 2)) := by
  refine Integrable.mono' ((integrable_pi_exp_neg_mul_sum_sq d (half_pos ha)).const_mul (8 / a ^ 2))
    ?_ ?_
  · exact (((continuous_finsetSum _ fun i _ => (continuous_apply i).pow 2).pow 2).mul
      (Real.continuous_exp.comp (continuous_const.mul
        (continuous_finsetSum _ fun i _ => (continuous_apply i).pow 2)))).aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun w => ?_
    set u := ∑ i : Fin d, w i ^ 2
    have hu : 0 ≤ u := Finset.sum_nonneg fun i _ => sq_nonneg _
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg u) (Real.exp_nonneg _))]
    have h1 := sq_le_mul_exp_half ha hu
    calc u ^ 2 * Real.exp (-a * u)
        ≤ (8 / a ^ 2 * Real.exp (a / 2 * u)) * Real.exp (-a * u) :=
          mul_le_mul_of_nonneg_right h1 (Real.exp_nonneg _)
      _ = 8 / a ^ 2 * Real.exp (-(a / 2) * u) := by
          rw [mul_assoc, ← Real.exp_add]; congr 2; ring

/-! ### Universal Potential Lower Bounds and Odd-Cycle Bound (Eq. (2)) -/

/-- Path-only lower bound `angPot n d v h w ≥ (4 / π²) ∑ w_i²` on `angBox d v h`. -/
public lemma angPot_ge_path_bound (n d : ℕ) {v : ℝ} (hv : 0 < v)
    (h w : Fin d → ℝ) (hw : w ∈ angBox d v h) :
    4 / Real.pi ^ 2 * (∑ i : Fin d, w i ^ 2) ≤ angPot n d v h w := by
  unfold angPot
  have htrig : 0 ≤ v ^ 2 * closingTrig n (∑ i : Fin d, h i * w i / v) := by
    apply mul_nonneg (sq_nonneg v)
    unfold closingTrig; split_ifs <;> exact sq_nonneg _
  have hsum : 4 / Real.pi ^ 2 * (∑ i : Fin d, w i ^ 2) ≤
      ∑ i : Fin d, w i ^ 2 * (sincFun (h i * w i / v)) ^ 2 := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    have hi : |h i * w i / v| ≤ Real.pi / 2 := by
      rw [abs_div, abs_of_pos hv, div_le_iff₀ hv]
      linarith [hw i]
    calc 4 / Real.pi ^ 2 * w i ^ 2 = w i ^ 2 * (4 / Real.pi ^ 2) := mul_comm _ _
      _ ≤ w i ^ 2 * (sincFun (h i * w i / v)) ^ 2 :=
        mul_le_mul_of_nonneg_left (sincFun_sq_ge_of_abs_le hi) (sq_nonneg _)
  linarith

/-- Nonnegativity of `angInt`. -/
public lemma angInt_nonneg (n d : ℕ) (v : ℝ) (h : Fin d → ℝ) :
    0 ≤ angInt n d v h :=
  setIntegral_nonneg_of_ae (Filter.Eventually.of_forall fun _ => Real.exp_nonneg _)

/-- `exp (-angPot n d v h ·)` is integrable on `angBox d v h` for all `v > 0`. -/
public lemma integrableOn_exp_neg_angPot (n d : ℕ) {v : ℝ} (hv : 0 < v) (h : Fin d → ℝ) :
    IntegrableOn (fun w => Real.exp (-angPot n d v h w)) (angBox d v h) := by
  have ha : (0 : ℝ) < 4 / Real.pi ^ 2 := by positivity
  refine (integrable_pi_exp_neg_mul_sum_sq d ha).integrableOn.mono'
    (Real.continuous_exp.measurable.comp (measurable_angPot n d v h).neg).aestronglyMeasurable ?_
  refine (ae_restrict_mem (measurableSet_angBox d v h)).mono fun w hw => ?_
  rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
  exact Real.exp_le_exp.mpr (by linarith [angPot_ge_path_bound n d hv h w hw])

/-- Universal upper bound `angInt n d v h ≤ (π³ / 4)^{d/2}` for all `n, d, v > 0, h`. -/
public lemma angInt_le_const (n d : ℕ) {v : ℝ} (hv : 0 < v) (h : Fin d → ℝ) :
    angInt n d v h ≤ (Real.sqrt (Real.pi / (4 / Real.pi ^ 2))) ^ d := by
  have ha : (0 : ℝ) < 4 / Real.pi ^ 2 := by positivity
  calc angInt n d v h
      ≤ ∫ w in angBox d v h, Real.exp (-(4 / Real.pi ^ 2) * ∑ i : Fin d, w i ^ 2) := by
        apply setIntegral_mono_on (integrableOn_exp_neg_angPot n d hv h)
          (integrable_pi_exp_neg_mul_sum_sq d ha).integrableOn
          (measurableSet_angBox d v h)
        intro w hw
        exact Real.exp_le_exp.mpr (by linarith [angPot_ge_path_bound n d hv h w hw])
    _ ≤ ∫ w : Fin d → ℝ, Real.exp (-(4 / Real.pi ^ 2) * ∑ i : Fin d, w i ^ 2) :=
        setIntegral_le_integral (integrable_pi_exp_neg_mul_sum_sq d ha)
          (Filter.Eventually.of_forall fun _ => Real.exp_nonneg _)
    _ = (Real.sqrt (Real.pi / (4 / Real.pi ^ 2))) ^ d :=
        integral_pi_exp_neg_mul_sum_sq d ha

/-- Pointwise odd-cycle potential lower bound (Eq. (2) exponent estimate):
for odd `n`, `d ≥ 1`, `v > 0`, `h ∈ [0, 1]^d`, and `w ∈ D(v, h)`,
`angPot n d v h w ≥ (2 / π²) ∑ w_i² + (1 / (8 d)) v²`. -/
public lemma angPot_odd_ge {n d : ℕ} (hodd : Odd n) (hd : 1 ≤ d) {v : ℝ} (hv : 0 < v)
    {h : Fin d → ℝ} (hh : ∀ i, 0 ≤ h i ∧ h i ≤ 1) {w : Fin d → ℝ} (hw : w ∈ angBox d v h) :
    2 / Real.pi ^ 2 * (∑ i : Fin d, w i ^ 2) + 1 / (8 * (d : ℝ)) * v ^ 2 ≤
      angPot n d v h w := by
  have hnotEven : ¬ Even n := Nat.not_even_iff_odd.mpr hodd
  have hdpos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hpath := angPot_ge_path_bound n d hv h w hw
  set S := ∑ i : Fin d, w i ^ 2
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hhalf : 4 / Real.pi ^ 2 * S = 2 / Real.pi ^ 2 * S + 2 / Real.pi ^ 2 * S := by ring
  by_cases hS : S ≤ (Real.pi * v) ^ 2 / (16 * (d : ℝ))
  · have hcs : (∑ i : Fin d, h i * w i) ^ 2 ≤ (∑ i : Fin d, h i ^ 2) * S :=
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ h w
    have hh_sq : ∑ i : Fin d, h i ^ 2 ≤ (d : ℝ) := by
      calc ∑ i : Fin d, h i ^ 2
          ≤ ∑ _i : Fin d, (1 : ℝ) := Finset.sum_le_sum fun i _ => by
            have ⟨h0, h1⟩ := hh i; nlinarith
        _ = (d : ℝ) := by simp
    have hhw_sq : (∑ i : Fin d, h i * w i) ^ 2 ≤ (Real.pi * v / 4) ^ 2 := by
      have h1 : (∑ i : Fin d, h i * w i) ^ 2 ≤ (d : ℝ) * S :=
        le_trans hcs (mul_le_mul_of_nonneg_right hh_sq hS0)
      have h2 : (d : ℝ) * S ≤ (d : ℝ) * ((Real.pi * v) ^ 2 / (16 * (d : ℝ))) :=
        mul_le_mul_of_nonneg_left hS hdpos.le
      have h3 : (d : ℝ) * ((Real.pi * v) ^ 2 / (16 * (d : ℝ))) = (Real.pi * v / 4) ^ 2 := by
        field_simp; ring
      linarith
    have habs_hw : |∑ i : Fin d, h i * w i| ≤ Real.pi * v / 4 :=
      abs_le_of_sq_le_sq hhw_sq (by positivity)
    have habs_ang : |∑ i : Fin d, h i * w i / v| ≤ Real.pi / 4 := by
      rw [← Finset.sum_div, abs_div, abs_of_pos hv, div_le_iff₀ hv]
      linarith
    have hcos_ge : Real.sqrt 2 / 2 ≤ Real.cos (∑ i : Fin d, h i * w i / v) := by
      have hle := Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _)
        (by linarith [Real.pi_pos]) habs_ang
      rw [Real.cos_abs, Real.cos_pi_div_four] at hle
      exact hle
    have hcos_sq : (1 : ℝ) / 2 ≤ (Real.cos (∑ i : Fin d, h i * w i / v)) ^ 2 := by
      have hsq := pow_le_pow_left₀ (by positivity) hcos_ge 2
      have hval : (Real.sqrt 2 / 2) ^ 2 = 1 / 2 := by
        rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
      linarith
    have hsum : 4 / Real.pi ^ 2 * S ≤ ∑ i : Fin d, w i ^ 2 * (sincFun (h i * w i / v)) ^ 2 := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i _
      have hi : |h i * w i / v| ≤ Real.pi / 2 := by
        rw [abs_div, abs_of_pos hv, div_le_iff₀ hv]
        linarith [hw i]
      calc 4 / Real.pi ^ 2 * w i ^ 2 = w i ^ 2 * (4 / Real.pi ^ 2) := mul_comm _ _
        _ ≤ w i ^ 2 * (sincFun (h i * w i / v)) ^ 2 :=
          mul_le_mul_of_nonneg_left (sincFun_sq_ge_of_abs_le hi) (sq_nonneg _)
    have h2pi_nn : 0 ≤ 2 / Real.pi ^ 2 * S := by positivity
    have hc_le : 1 / (8 * (d : ℝ)) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      linarith
    have hv_term : 1 / (8 * (d : ℝ)) * v ^ 2 ≤ v ^ 2 * (Real.cos (∑ i : Fin d, h i * w i / v)) ^ 2 := by
      have h1 : 1 / (8 * (d : ℝ)) * v ^ 2 ≤ 1 / 2 * v ^ 2 :=
        mul_le_mul_of_nonneg_right hc_le (sq_nonneg v)
      have h2 : 1 / 2 * v ^ 2 ≤ v ^ 2 * (Real.cos (∑ i : Fin d, h i * w i / v)) ^ 2 := by
        nlinarith [sq_nonneg v]
      linarith
    unfold angPot closingTrig
    simp only [hnotEven, ↓reduceIte]
    linarith
  · push Not at hS
    have h1 : 1 / (8 * (d : ℝ)) * v ^ 2 ≤ 2 / Real.pi ^ 2 * S := by
      have hmul := mul_le_mul_of_nonneg_left (le_of_lt hS)
        (show (0 : ℝ) ≤ 2 / Real.pi ^ 2 by positivity)
      have hsimp : 2 / Real.pi ^ 2 * ((Real.pi * v) ^ 2 / (16 * (d : ℝ))) =
          1 / (8 * (d : ℝ)) * v ^ 2 := by
        field_simp; ring
      linarith
    linarith

/-- **Section 2, Eq. (2) (Uniform Angular Bound for Odd Cycles):** For odd `n ≥ 3`, `H(v, h)`
decays uniformly like `C exp(-c v²)` over all `v > 0` and `h ∈ [0, 1]^{n-1}`. -/
public theorem theorem_angular_bounds_odd (n : ℕ) (hn : 3 ≤ n) (hodd : Odd n) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ v : ℝ, 0 < v → ∀ h : Fin (n - 1) → ℝ, (∀ i, 0 ≤ h i ∧ h i ≤ 1) →
        angInt n (n - 1) v h ≤ C * Real.exp (-c * v ^ 2) := by
  set d := n - 1
  have hd : 1 ≤ d := by omega
  have hdpos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  set a : ℝ := 2 / Real.pi ^ 2
  have ha : 0 < a := by positivity
  set c : ℝ := 1 / (8 * (d : ℝ))
  have hc : 0 < c := by positivity
  set C : ℝ := (Real.sqrt (Real.pi / a)) ^ d
  have hC : 0 < C := by positivity
  refine ⟨c, C, hc, hC, fun v hv h hh => ?_⟩
  have hdom : Integrable (fun w : Fin d → ℝ =>
      Real.exp (-c * v ^ 2) * Real.exp (-a * ∑ i : Fin d, w i ^ 2)) :=
    (integrable_pi_exp_neg_mul_sum_sq d ha).const_mul _
  calc angInt n d v h
      ≤ ∫ w in angBox d v h, Real.exp (-c * v ^ 2) * Real.exp (-a * ∑ i : Fin d, w i ^ 2) := by
        apply setIntegral_mono_on (integrableOn_exp_neg_angPot n d hv h)
          hdom.integrableOn (measurableSet_angBox d v h)
        intro w hw
        have hpot := angPot_odd_ge hodd hd hv hh hw
        rw [← Real.exp_add]
        exact Real.exp_le_exp.mpr (by linarith)
    _ ≤ ∫ w : Fin d → ℝ, Real.exp (-c * v ^ 2) * Real.exp (-a * ∑ i : Fin d, w i ^ 2) :=
        setIntegral_le_integral hdom
          (Filter.Eventually.of_forall fun _ => mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _))
    _ = Real.exp (-c * v ^ 2) * ∫ w : Fin d → ℝ, Real.exp (-a * ∑ i : Fin d, w i ^ 2) :=
        integral_const_mul _ _
    _ = C * Real.exp (-c * v ^ 2) := by
        rw [integral_pi_exp_neg_mul_sum_sq d ha, mul_comm]

/-! ### Exact Gaussian Integral `H_∞(h)` via Explicit Householder Reflection -/

/-- Explicit Householder reflection on `Fin d → ℝ` along a vector `u`. -/
noncomputable def householderMap {d : ℕ} (u : Fin d → ℝ) : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ) where
  toFun w i := w i - (2 * (∑ j : Fin d, u j * w j) / (∑ j : Fin d, u j ^ 2)) * u i
  map_add' x y := by
    ext i
    simp only [Pi.add_apply]
    have hsum : ∑ j : Fin d, u j * (x j + y j) =
        (∑ j : Fin d, u j * x j) + ∑ j : Fin d, u j * y j := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [hsum]; ring
  map_smul' c x := by
    ext i
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    have hsum : ∑ j : Fin d, u j * (c * x j) = c * ∑ j : Fin d, u j * x j := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [hsum]; ring

lemma householderMap_involutive {d : ℕ} {u : Fin d → ℝ}
    (hu : ∑ j : Fin d, u j ^ 2 ≠ 0) (w : Fin d → ℝ) :
    householderMap u (householderMap u w) = w := by
  ext i
  set N := ∑ j : Fin d, u j ^ 2
  set S := ∑ j : Fin d, u j * w j
  set c := 2 * S / N
  have hS' : ∑ j : Fin d, u j * (householderMap u w j) = -S := by
    have h1 : ∀ j : Fin d, u j * householderMap u w j = u j * w j - c * u j ^ 2 := fun j => by
      change u j * (w j - c * u j) = u j * w j - c * u j ^ 2
      ring
    simp_rw [h1, Finset.sum_sub_distrib, ← Finset.mul_sum]
    change S - c * N = -S
    simp only [c]
    field_simp [hu]
    ring
  change (w i - c * u i) - 2 * (∑ j : Fin d, u j * householderMap u w j) / N * u i = w i
  rw [hS']
  simp only [c]
  ring

lemma householderMap_symm_dot {d : ℕ} (u a b : Fin d → ℝ) :
    ∑ i : Fin d, a i * householderMap u b i = ∑ i : Fin d, householderMap u a i * b i := by
  set N := ∑ j : Fin d, u j ^ 2
  set Sa := ∑ j : Fin d, u j * a j
  set Sb := ∑ j : Fin d, u j * b j
  set ca := 2 * Sa / N
  set cb := 2 * Sb / N
  have hL : ∑ i : Fin d, a i * householderMap u b i = (∑ i : Fin d, a i * b i) - cb * Sa := by
    have h1 : ∀ i : Fin d, a i * householderMap u b i = a i * b i - cb * (u i * a i) := fun i => by
      change a i * (b i - cb * u i) = a i * b i - cb * (u i * a i)
      ring
    simp_rw [h1, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rfl
  have hR : ∑ i : Fin d, householderMap u a i * b i = (∑ i : Fin d, a i * b i) - ca * Sb := by
    have h1 : ∀ i : Fin d, householderMap u a i * b i = a i * b i - ca * (u i * b i) := fun i => by
      change (a i - ca * u i) * b i = a i * b i - ca * (u i * b i)
      ring
    simp_rw [h1, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rfl
  rw [hL, hR]
  simp only [ca, cb]
  ring

lemma householderMap_preserves_sum_sq {d : ℕ} {u : Fin d → ℝ}
    (hu : ∑ j : Fin d, u j ^ 2 ≠ 0) (w : Fin d → ℝ) :
    ∑ i : Fin d, (householderMap u w i) ^ 2 = ∑ i : Fin d, w i ^ 2 := by
  have h1 : ∑ i : Fin d, (householderMap u w i) ^ 2 =
      ∑ i : Fin d, householderMap u w i * householderMap u w i :=
    Finset.sum_congr rfl fun i _ => sq _
  rw [h1, householderMap_symm_dot, householderMap_involutive hu]
  exact Finset.sum_congr rfl fun i _ => (sq _).symm

/-- Householder linear equivalence preserving Lebesgue `volume` on `Fin d → ℝ`. -/
noncomputable def householderEquiv {d : ℕ} {u : Fin d → ℝ} (hu : ∑ j : Fin d, u j ^ 2 ≠ 0) :
    (Fin d → ℝ) ≃ₗ[ℝ] (Fin d → ℝ) :=
  LinearEquiv.ofLinearMap (householderMap u) (householderMap u)
    (LinearMap.ext fun w => householderMap_involutive hu w)
    (LinearMap.ext fun w => householderMap_involutive hu w)

lemma abs_det_householderEquiv {d : ℕ} {u : Fin d → ℝ} (hu : ∑ j : Fin d, u j ^ 2 ≠ 0) :
    |LinearMap.det (householderEquiv hu).toLinearMap| = 1 := by
  have hcomp : (householderEquiv hu).toLinearMap.comp (householderEquiv hu).toLinearMap =
      LinearMap.id :=
    LinearMap.ext fun w => householderMap_involutive hu w
  have hdet_sq : (LinearMap.det (householderEquiv hu).toLinearMap) ^ 2 = 1 := by
    rw [sq, ← LinearMap.det_comp, hcomp, LinearMap.det_id]
  have h1 : |LinearMap.det (householderEquiv hu).toLinearMap| ^ 2 = 1 ^ 2 := by
    rw [sq_abs, hdet_sq, one_pow]
  nlinarith [abs_nonneg (LinearMap.det (householderEquiv hu).toLinearMap)]

/-- Exact evaluation of `H_∞(h) = π^{d/2} / √(1 + ‖h‖²)` for every `d : ℕ` and `h : Fin d → ℝ`. -/
public lemma angIntLimit_eq (d : ℕ) (h : Fin d → ℝ) :
    angIntLimit d h = Real.pi ^ ((d : ℝ) / 2) / Real.sqrt (1 + ∑ i : Fin d, h i ^ 2) := by
  have hpi_pow : (Real.sqrt Real.pi) ^ d = Real.pi ^ ((d : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul Real.pi_nonneg]
    congr 1; ring
  by_cases hh : ∑ i : Fin d, h i ^ 2 = 0
  · have hzero : ∀ i : Fin d, h i = 0 := fun i => by
      have := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (h j))).mp hh i
        (Finset.mem_univ i)
      exact sq_eq_zero_iff.mp this
    rw [hh, add_zero, Real.sqrt_one, div_one]
    unfold angIntLimit
    simp_rw [hzero, zero_mul, Finset.sum_const_zero, zero_pow (by norm_num : 2 ≠ 0), sub_zero]
    have h1 := integral_pi_exp_neg_mul_sum_sq d one_pos
    simp only [neg_mul, one_mul, div_one] at h1
    rw [h1, hpi_pow]
  · have hpos : 0 < ∑ i : Fin d, h i ^ 2 :=
      lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Ne.symm hh)
    have hd : 0 < d := by
      by_contra h0; push Not at h0
      have hd0 : d = 0 := Nat.eq_zero_of_le_zero h0
      subst hd0; simp at hh
    let i0 : Fin d := ⟨0, hd⟩
    set r : ℝ := Real.sqrt (∑ i : Fin d, h i ^ 2)
    have hr_pos : 0 < r := Real.sqrt_pos.mpr hpos
    have hr_sq : r ^ 2 = ∑ i : Fin d, h i ^ 2 := Real.sq_sqrt hpos.le
    set σ : ℝ := if h i0 ≤ 0 then 1 else -1
    have hσ_sq : σ ^ 2 = 1 := by simp only [σ]; split_ifs <;> norm_num
    have hσ_neg : σ * h i0 ≤ 0 := by
      simp only [σ]; split_ifs with hle
      · linarith
      · push Not at hle; linarith
    let u : Fin d → ℝ := fun i => h i - if i = i0 then σ * r else 0
    have hu_sq : ∑ i : Fin d, u i ^ 2 = 2 * r * (r - σ * h i0) := by
      have h1 : ∀ i : Fin d, u i ^ 2 =
          h i ^ 2 - (if i = i0 then 2 * σ * r * h i0 - r ^ 2 else 0) := by
        intro i; simp only [u]
        split_ifs with hi
        · subst hi
          calc (h i0 - σ * r) ^ 2 = h i0 ^ 2 - 2 * σ * r * h i0 + σ ^ 2 * r ^ 2 := by ring
            _ = h i0 ^ 2 - (2 * σ * r * h i0 - r ^ 2) := by rw [hσ_sq]; ring
        · ring
      simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_ite_eq']
      simp only [Finset.mem_univ, ↓reduceIte, ← hr_sq]
      ring
    have hu_pos : 0 < ∑ i : Fin d, u i ^ 2 := by
      rw [hu_sq]; nlinarith
    have hu_ne : ∑ i : Fin d, u i ^ 2 ≠ 0 := ne_of_gt hu_pos
    have hRh : householderMap u h = fun i => if i = i0 then σ * r else 0 := by
      ext i
      have hu_dot_h : ∑ j : Fin d, u j * h j = r * (r - σ * h i0) := by
        have h1 : ∀ j : Fin d, u j * h j =
            h j ^ 2 - if j = i0 then σ * r * h i0 else 0 := by
          intro j; simp only [u]
          split_ifs with hj
          · subst hj; ring
          · ring
        simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_ite_eq']
        simp only [Finset.mem_univ, ↓reduceIte, ← hr_sq]
        ring
      change h i - 2 * (∑ j : Fin d, u j * h j) / (∑ j : Fin d, u j ^ 2) * u i =
        if i = i0 then σ * r else 0
      rw [hu_dot_h, hu_sq]
      have hfac : 2 * (r * (r - σ * h i0)) / (2 * r * (r - σ * h i0)) = 1 := by
        have hne : 2 * r * (r - σ * h i0) ≠ 0 := by nlinarith
        rw [show 2 * (r * (r - σ * h i0)) = 2 * r * (r - σ * h i0) by ring]
        exact div_self hne
      rw [hfac, one_mul]
      simp only [u]; split_ifs <;> ring
    have hdet_abs : |LinearMap.det (householderMap u)| = 1 :=
      abs_det_householderEquiv hu_ne
    have hdet_ne : LinearMap.det (householderMap u) ≠ 0 := by
      intro h0; rw [h0, abs_zero] at hdet_abs; norm_num at hdet_abs
    have hmap_vol : Measure.map (householderMap u) (volume : Measure (Fin d → ℝ)) = volume := by
      ext s hs
      rw [Measure.map_apply (householderMap u).continuous_of_finiteDimensional.measurable hs,
        Measure.addHaar_preimage_linearMap volume hdet_ne s, abs_inv, hdet_abs]
      simp
    have hme : MeasurableEmbedding (householderMap u) :=
      (householderEquiv hu_ne).toContinuousLinearEquiv.toHomeomorph.measurableEmbedding
    have hchange : angIntLimit d h =
        ∫ w : Fin d → ℝ,
          Real.exp (-(∑ i : Fin d, (householderMap u w i) ^ 2) -
            (∑ i : Fin d, h i * householderMap u w i) ^ 2) := by
      unfold angIntLimit
      conv_lhs => rw [← hmap_vol]
      exact hme.integral_map (fun w : Fin d → ℝ =>
        Real.exp (-(∑ i : Fin d, w i ^ 2) - (∑ i : Fin d, h i * w i) ^ 2))
    rw [hchange]
    have hint_eq : (fun w : Fin d → ℝ =>
        Real.exp (-(∑ i : Fin d, (householderMap u w i) ^ 2) -
          (∑ i : Fin d, h i * householderMap u w i) ^ 2)) =
        (fun w : Fin d → ℝ =>
          ∏ i : Fin d, Real.exp (-(if i = i0 then 1 + r ^ 2 else 1) * w i ^ 2)) := by
      ext w
      have hnorm : ∑ i : Fin d, (householderMap u w i) ^ 2 = ∑ i : Fin d, w i ^ 2 :=
        householderMap_preserves_sum_sq hu_ne w
      have hdot : ∑ i : Fin d, h i * householderMap u w i = σ * r * w i0 := by
        rw [householderMap_symm_dot, hRh]
        simp
      rw [hnorm, hdot, ← Real.exp_sum]
      congr 1
      have hsplit : ∑ i : Fin d, -(if i = i0 then 1 + r ^ 2 else 1) * w i ^ 2 =
          -(∑ i : Fin d, w i ^ 2) - r ^ 2 * w i0 ^ 2 := by
        have h2 : ∀ i : Fin d, -(if i = i0 then 1 + r ^ 2 else 1) * w i ^ 2 =
            -(w i ^ 2) - (if i = i0 then r ^ 2 * w i0 ^ 2 else 0) := by
          intro i; split_ifs with hi
          · subst hi; ring
          · ring
        simp_rw [h2, Finset.sum_sub_distrib, Finset.sum_neg_distrib, Finset.sum_ite_eq']
        simp only [Finset.mem_univ, ↓reduceIte]
      rw [hsplit]
      have hsq : (σ * r * w i0) ^ 2 = r ^ 2 * w i0 ^ 2 := by
        calc (σ * r * w i0) ^ 2 = σ ^ 2 * (r ^ 2 * w i0 ^ 2) := by ring
          _ = r ^ 2 * w i0 ^ 2 := by rw [hσ_sq, one_mul]
      rw [hsq]
    rw [hint_eq, integral_pi_prod_fin d
      (fun i x => Real.exp (-(if i = i0 then 1 + r ^ 2 else 1) * x ^ 2))]
    have hgauss : ∀ i : Fin d,
        (∫ x : ℝ, Real.exp (-(if i = i0 then 1 + r ^ 2 else 1) * x ^ 2)) =
          if i = i0 then Real.sqrt Real.pi / Real.sqrt (1 + r ^ 2) else Real.sqrt Real.pi := by
      intro i
      split_ifs with hi
      · rw [integral_gaussian (1 + r ^ 2), Real.sqrt_div Real.pi_nonneg]
      · simpa using integral_gaussian 1
    simp_rw [hgauss]
    have hfinprod : (∏ i : Fin d,
        if i = i0 then Real.sqrt Real.pi / Real.sqrt (1 + r ^ 2) else Real.sqrt Real.pi) =
        (Real.sqrt Real.pi) ^ d / Real.sqrt (1 + r ^ 2) := by
      rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const]
      have hf1 : (Finset.univ.filter fun i : Fin d => i = i0).card = 1 := by
        simp [Finset.filter_eq']
      have hf2 : (Finset.univ.filter fun i : Fin d => ¬ i = i0).card = d - 1 := by
        rw [Finset.filter_ne', Finset.card_erase_of_mem (Finset.mem_univ i0),
          Finset.card_univ, Fintype.card_fin]
      rw [hf1, hf2, pow_one, div_mul_eq_mul_div, ← pow_succ']
      have hd1 : d - 1 + 1 = d := by omega
      rw [hd1]
    rw [hfinprod, hpi_pow, hr_sq]

/-- Integrability of the limiting Gaussian integrand `exp(-|w|² - (h · w)²)`. -/
public lemma integrable_angIntLimit (d : ℕ) (h : Fin d → ℝ) :
    Integrable (fun w : Fin d → ℝ =>
      Real.exp (-(∑ i : Fin d, w i ^ 2) - (∑ i : Fin d, h i * w i) ^ 2)) := by
  refine (integrable_pi_exp_neg_mul_sum_sq d one_pos).mono' ?_ ?_
  · exact (Real.continuous_exp.comp
      (((continuous_finsetSum _ fun i _ => (continuous_apply i).pow 2).neg).sub
        ((continuous_finsetSum _ fun i _ => continuous_const.mul (continuous_apply i)).pow 2))).aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun w => ?_
    rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
    exact Real.exp_le_exp.mpr (by nlinarith [sq_nonneg (∑ i : Fin d, h i * w i)])

/-! ### Helper Bounds for Even-Cycle Uniform Convergence Rate (Eq. (3)) -/

/-- Inside-box difference bound for even `n`: `|∫_{D(v, h)} (e^{-F} - e^{-F_∞})| ≤ (1 + d²) I₄ / v²`. -/
lemma angInt_box_diff_bound {n d : ℕ} (heven : Even n) {v : ℝ} (hv : 0 < v)
    {h : Fin d → ℝ} (hh : ∀ i, 0 ≤ h i ∧ h i ≤ 1) :
    |∫ w in angBox d v h, (Real.exp (-angPot n d v h w) -
        Real.exp (-(∑ i : Fin d, w i ^ 2) - (∑ i : Fin d, h i * w i) ^ 2))| ≤
      ((1 + (d : ℝ) ^ 2) * ∫ w : Fin d → ℝ, (∑ i : Fin d, w i ^ 2) ^ 2 *
          Real.exp (-(4 / Real.pi ^ 2) * ∑ i : Fin d, w i ^ 2)) * (v ^ 2)⁻¹ := by
  have ha : (0 : ℝ) < 4 / Real.pi ^ 2 := by positivity
  have hBox_meas : MeasurableSet (angBox d v h) := measurableSet_angBox d v h
  have hfV_int := integrableOn_exp_neg_angPot n d hv h
  have hfInf_int := integrable_angIntLimit d h
  have hdom : Integrable (fun w : Fin d → ℝ =>
      ((1 + (d : ℝ) ^ 2) * (v ^ 2)⁻¹) *
        ((∑ i : Fin d, w i ^ 2) ^ 2 *
          Real.exp (-(4 / Real.pi ^ 2) * ∑ i : Fin d, w i ^ 2))) :=
    (integrable_pi_sum_sq_sq_mul_exp d ha).const_mul _
  have hpt : ∀ w ∈ angBox d v h,
      |Real.exp (-angPot n d v h w) -
          Real.exp (-(∑ i : Fin d, w i ^ 2) - (∑ i : Fin d, h i * w i) ^ 2)| ≤
        ((1 + (d : ℝ) ^ 2) * (v ^ 2)⁻¹) *
          ((∑ i : Fin d, w i ^ 2) ^ 2 *
            Real.exp (-(4 / Real.pi ^ 2) * ∑ i : Fin d, w i ^ 2)) := by
    intro w hw
    set S := ∑ i : Fin d, w i ^ 2
    have hS0 : 0 ≤ S := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hA : 4 / Real.pi ^ 2 * S ≤ angPot n d v h w :=
      angPot_ge_path_bound n d hv h w hw
    have hB : 4 / Real.pi ^ 2 * S ≤ S + (∑ i : Fin d, h i * w i) ^ 2 := by
      have h4pi : 4 / Real.pi ^ 2 ≤ 1 := by
        rw [div_le_one (sq_pos_of_pos Real.pi_pos)]
        nlinarith [Real.pi_gt_three]
      nlinarith [sq_nonneg (∑ i : Fin d, h i * w i)]
    have hexp_diff :
        |Real.exp (-angPot n d v h w) -
            Real.exp (-(∑ i : Fin d, w i ^ 2) - (∑ i : Fin d, h i * w i) ^ 2)| ≤
          Real.exp (-(4 / Real.pi ^ 2) * S) *
            |angPot n d v h w - (S + (∑ i : Fin d, h i * w i) ^ 2)| := by
      have h1 : Real.exp (-(∑ i : Fin d, w i ^ 2) - (∑ i : Fin d, h i * w i) ^ 2) =
          Real.exp (-(S + (∑ i : Fin d, h i * w i) ^ 2)) := by congr 1; ring
      rw [h1]
      simpa [neg_mul] using abs_exp_neg_sub_le hA hB
    have hpot_diff :
        |angPot n d v h w - (S + (∑ i : Fin d, h i * w i) ^ 2)| ≤
          (1 + (d : ℝ) ^ 2) * (v ^ 2)⁻¹ * S ^ 2 := by
      unfold angPot closingTrig
      simp only [heven, ↓reduceIte]
      have hdecomp :
          (∑ i : Fin d, w i ^ 2 * (sincFun (h i * w i / v)) ^ 2) +
              v ^ 2 * (Real.sin (∑ i : Fin d, h i * w i / v)) ^ 2 -
              (S + (∑ i : Fin d, h i * w i) ^ 2) =
            (∑ i : Fin d, (w i ^ 2 * (sincFun (h i * w i / v)) ^ 2 - w i ^ 2)) +
              (v ^ 2 * (Real.sin (∑ i : Fin d, h i * w i / v)) ^ 2 -
                (∑ i : Fin d, h i * w i) ^ 2) := by
        simp only [S, Finset.sum_sub_distrib]; ring
      rw [hdecomp]
      have hpath_term :
          |∑ i : Fin d, (w i ^ 2 * (sincFun (h i * w i / v)) ^ 2 - w i ^ 2)| ≤
            (v ^ 2)⁻¹ * S ^ 2 := by
        calc |∑ i : Fin d, (w i ^ 2 * (sincFun (h i * w i / v)) ^ 2 - w i ^ 2)|
            ≤ ∑ i : Fin d, |w i ^ 2 * (sincFun (h i * w i / v)) ^ 2 - w i ^ 2| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ i : Fin d, (v ^ 2)⁻¹ * w i ^ 4 := by
              apply Finset.sum_le_sum; intro i _
              by_cases hhi : h i = 0
              · simp [hhi, sincFun]; positivity
              · by_cases hwi : w i = 0
                · simp [hwi]
                · have hxne : h i * w i / v ≠ 0 := by
                    intro h0
                    have hmul := (div_eq_zero_iff.mp h0).resolve_right hv.ne'
                    exact (mul_eq_zero.mp hmul).elim hhi hwi
                  have hrew : w i ^ 2 * (sincFun (h i * w i / v)) ^ 2 - w i ^ 2 =
                      (v / h i) ^ 2 *
                        ((Real.sin (h i * w i / v)) ^ 2 - (h i * w i / v) ^ 2) := by
                    unfold sincFun
                    simp only [hxne, ↓reduceIte]
                    field_simp [hhi, hv.ne', hwi]
                  rw [hrew, abs_mul, abs_of_nonneg (sq_nonneg _)]
                  have hsin4 := abs_sin_sq_sub_sq_le (h i * w i / v)
                  have hhi_sq : h i ^ 2 ≤ 1 := by
                    have ⟨h0, h1⟩ := hh i; nlinarith
                  calc (v / h i) ^ 2 * |(Real.sin (h i * w i / v)) ^ 2 - (h i * w i / v) ^ 2|
                      ≤ (v / h i) ^ 2 * (h i * w i / v) ^ 4 :=
                        mul_le_mul_of_nonneg_left hsin4 (sq_nonneg _)
                    _ = (v ^ 2)⁻¹ * h i ^ 2 * w i ^ 4 := by
                        field_simp [hhi, hv.ne']
                    _ ≤ (v ^ 2)⁻¹ * 1 * w i ^ 4 := by
                        have : 0 ≤ (v ^ 2)⁻¹ * w i ^ 4 := by positivity
                        nlinarith
                    _ = (v ^ 2)⁻¹ * w i ^ 4 := by ring
          _ = (v ^ 2)⁻¹ * ∑ i : Fin d, w i ^ 4 := (Finset.mul_sum _ _ _).symm
          _ ≤ (v ^ 2)⁻¹ * S ^ 2 := by
              apply mul_le_mul_of_nonneg_left _ (by positivity)
              have hsq_term : ∀ i : Fin d, w i ^ 4 = (w i ^ 2) ^ 2 := fun i => by ring
              simp_rw [hsq_term]
              exact Finset.sum_sq_le_sq_sum_of_nonneg fun i _ => sq_nonneg (w i)
      have hclose_term :
          |v ^ 2 * (Real.sin (∑ i : Fin d, h i * w i / v)) ^ 2 -
              (∑ i : Fin d, h i * w i) ^ 2| ≤ (d : ℝ) ^ 2 * (v ^ 2)⁻¹ * S ^ 2 := by
        rw [← Finset.sum_div]
        set u := ∑ i : Fin d, h i * w i
        have hrew : v ^ 2 * (Real.sin (u / v)) ^ 2 - u ^ 2 =
            v ^ 2 * ((Real.sin (u / v)) ^ 2 - (u / v) ^ 2) := by
          field_simp [hv.ne']
        rw [hrew, abs_mul, abs_of_nonneg (sq_nonneg v)]
        have hsin4 := abs_sin_sq_sub_sq_le (u / v)
        have hcs : u ^ 2 ≤ (∑ i : Fin d, h i ^ 2) * S :=
          Finset.sum_mul_sq_le_sq_mul_sq Finset.univ h w
        have hh_sq : ∑ i : Fin d, h i ^ 2 ≤ (d : ℝ) := by
          calc ∑ i : Fin d, h i ^ 2
              ≤ ∑ _i : Fin d, (1 : ℝ) := Finset.sum_le_sum fun i _ => by
                have ⟨h0, h1⟩ := hh i; nlinarith
            _ = (d : ℝ) := by simp
        have hu2 : u ^ 2 ≤ (d : ℝ) * S :=
          le_trans hcs (mul_le_mul_of_nonneg_right hh_sq hS0)
        have hu4 : u ^ 4 ≤ (d : ℝ) ^ 2 * S ^ 2 := by
          have h2 := pow_le_pow_left₀ (sq_nonneg u) hu2 2
          calc u ^ 4 = (u ^ 2) ^ 2 := by ring
            _ ≤ ((d : ℝ) * S) ^ 2 := h2
            _ = (d : ℝ) ^ 2 * S ^ 2 := by ring
        calc v ^ 2 * |(Real.sin (u / v)) ^ 2 - (u / v) ^ 2|
            ≤ v ^ 2 * (u / v) ^ 4 := mul_le_mul_of_nonneg_left hsin4 (sq_nonneg v)
          _ = (v ^ 2)⁻¹ * u ^ 4 := by field_simp [hv.ne']
          _ ≤ (v ^ 2)⁻¹ * ((d : ℝ) ^ 2 * S ^ 2) :=
              mul_le_mul_of_nonneg_left hu4 (by positivity)
          _ = (d : ℝ) ^ 2 * (v ^ 2)⁻¹ * S ^ 2 := by ring
      calc |(∑ i : Fin d, (w i ^ 2 * (sincFun (h i * w i / v)) ^ 2 - w i ^ 2)) +
              (v ^ 2 * (Real.sin (∑ i : Fin d, h i * w i / v)) ^ 2 -
                (∑ i : Fin d, h i * w i) ^ 2)|
          ≤ |∑ i : Fin d, (w i ^ 2 * (sincFun (h i * w i / v)) ^ 2 - w i ^ 2)| +
              |v ^ 2 * (Real.sin (∑ i : Fin d, h i * w i / v)) ^ 2 -
                (∑ i : Fin d, h i * w i) ^ 2| := abs_add_le _ _
        _ ≤ (v ^ 2)⁻¹ * S ^ 2 + (d : ℝ) ^ 2 * (v ^ 2)⁻¹ * S ^ 2 :=
            add_le_add hpath_term hclose_term
        _ = (1 + (d : ℝ) ^ 2) * (v ^ 2)⁻¹ * S ^ 2 := by ring
    calc |Real.exp (-angPot n d v h w) -
            Real.exp (-(∑ i : Fin d, w i ^ 2) - (∑ i : Fin d, h i * w i) ^ 2)|
        ≤ Real.exp (-(4 / Real.pi ^ 2) * S) *
            ((1 + (d : ℝ) ^ 2) * (v ^ 2)⁻¹ * S ^ 2) :=
          le_trans hexp_diff (mul_le_mul_of_nonneg_left hpot_diff (Real.exp_nonneg _))
      _ = ((1 + (d : ℝ) ^ 2) * (v ^ 2)⁻¹) * (S ^ 2 * Real.exp (-(4 / Real.pi ^ 2) * S)) := by
          ring
  calc |∫ w in angBox d v h, (Real.exp (-angPot n d v h w) -
          Real.exp (-(∑ i : Fin d, w i ^ 2) - (∑ i : Fin d, h i * w i) ^ 2))|
      ≤ ∫ w in angBox d v h, |Real.exp (-angPot n d v h w) -
          Real.exp (-(∑ i : Fin d, w i ^ 2) - (∑ i : Fin d, h i * w i) ^ 2)| := by
        simpa [Real.norm_eq_abs] using
          norm_integral_le_integral_norm
            (f := fun w => Real.exp (-angPot n d v h w) -
              Real.exp (-(∑ i : Fin d, w i ^ 2) - (∑ i : Fin d, h i * w i) ^ 2))
            (μ := volume.restrict (angBox d v h))
    _ ≤ ∫ w in angBox d v h,
          ((1 + (d : ℝ) ^ 2) * (v ^ 2)⁻¹) *
            ((∑ i : Fin d, w i ^ 2) ^ 2 *
              Real.exp (-(4 / Real.pi ^ 2) * ∑ i : Fin d, w i ^ 2)) :=
        setIntegral_mono_on (hfV_int.sub hfInf_int.integrableOn).abs
          hdom.integrableOn hBox_meas hpt
    _ ≤ ∫ w : Fin d → ℝ,
          ((1 + (d : ℝ) ^ 2) * (v ^ 2)⁻¹) *
            ((∑ i : Fin d, w i ^ 2) ^ 2 *
              Real.exp (-(4 / Real.pi ^ 2) * ∑ i : Fin d, w i ^ 2)) :=
        setIntegral_le_integral hdom (Filter.Eventually.of_forall fun _ => by positivity)
    _ = ((1 + (d : ℝ) ^ 2) * ∫ w : Fin d → ℝ, (∑ i : Fin d, w i ^ 2) ^ 2 *
          Real.exp (-(4 / Real.pi ^ 2) * ∑ i : Fin d, w i ^ 2)) * (v ^ 2)⁻¹ := by
        rw [integral_const_mul]; ring

/-- Outside-box Gaussian tail bound: `|∫_{D(v, h)ᶜ} e^{-F_∞}| ≤ (4 / π²) I₂ / v²`. -/
lemma angInt_tail_bound {d : ℕ} {v : ℝ} (hv : 0 < v)
    {h : Fin d → ℝ} (hh : ∀ i, 0 ≤ h i ∧ h i ≤ 1) :
    |∫ w in (angBox d v h)ᶜ,
        Real.exp (-(∑ i : Fin d, w i ^ 2) - (∑ i : Fin d, h i * w i) ^ 2)| ≤
      (4 / Real.pi ^ 2 * ∫ w : Fin d → ℝ, (∑ i : Fin d, w i ^ 2) *
          Real.exp (-1 * ∑ i : Fin d, w i ^ 2)) * (v ^ 2)⁻¹ := by
  have htail_nn : 0 ≤ ∫ w in (angBox d v h)ᶜ,
      Real.exp (-(∑ i : Fin d, w i ^ 2) - (∑ i : Fin d, h i * w i) ^ 2) :=
    setIntegral_nonneg_of_ae (Filter.Eventually.of_forall fun _ => Real.exp_nonneg _)
  rw [abs_of_nonneg htail_nn]
  have hdom : Integrable (fun w : Fin d → ℝ =>
      (4 / Real.pi ^ 2 * (v ^ 2)⁻¹) *
        ((∑ i : Fin d, w i ^ 2) * Real.exp (-1 * ∑ i : Fin d, w i ^ 2))) :=
    (integrable_pi_sum_sq_mul_exp d one_pos).const_mul _
  have hpt : ∀ w ∈ (angBox d v h)ᶜ,
      Real.exp (-(∑ i : Fin d, w i ^ 2) - (∑ i : Fin d, h i * w i) ^ 2) ≤
        (4 / Real.pi ^ 2 * (v ^ 2)⁻¹) *
          ((∑ i : Fin d, w i ^ 2) * Real.exp (-1 * ∑ i : Fin d, w i ^ 2)) := by
    intro w hw
    simp only [Set.mem_compl_iff, angBox, Set.mem_ofPred_eq, not_forall, not_le] at hw
    rcases hw with ⟨i, hi⟩
    have hhi_le : |h i * w i| ≤ |w i| := by
      rw [abs_mul, abs_of_nonneg (hh i).1]
      exact mul_le_of_le_one_left (abs_nonneg _) (hh i).2
    have hwi_gt : Real.pi * v / 2 < |w i| := lt_of_lt_of_le hi hhi_le
    have hwi_sq : (Real.pi * v / 2) ^ 2 ≤ w i ^ 2 := by
      have hsq := pow_le_pow_left₀ (by positivity) hwi_gt.le 2
      simpa [sq_abs] using hsq
    have hsum_ge : (Real.pi * v / 2) ^ 2 ≤ ∑ j : Fin d, w j ^ 2 :=
      le_trans hwi_sq (Finset.single_le_sum (fun j _ => sq_nonneg (w j)) (Finset.mem_univ i))
    have h1_le : (1 : ℝ) ≤ (4 / Real.pi ^ 2 * (v ^ 2)⁻¹) * (∑ j : Fin d, w j ^ 2) := by
      have hmul := mul_le_mul_of_nonneg_left hsum_ge
        (show (0 : ℝ) ≤ 4 / Real.pi ^ 2 * (v ^ 2)⁻¹ by positivity)
      have hsimp : 4 / Real.pi ^ 2 * (v ^ 2)⁻¹ * (Real.pi * v / 2) ^ 2 = 1 := by
        field_simp [Real.pi_ne_zero, hv.ne']
        norm_num
      linarith
    have hf_le : Real.exp (-(∑ j : Fin d, w j ^ 2) - (∑ j : Fin d, h j * w j) ^ 2) ≤
        Real.exp (-1 * ∑ j : Fin d, w j ^ 2) :=
      Real.exp_le_exp.mpr (by nlinarith [sq_nonneg (∑ j : Fin d, h j * w j)])
    calc Real.exp (-(∑ j : Fin d, w j ^ 2) - (∑ j : Fin d, h j * w j) ^ 2)
        ≤ 1 * Real.exp (-1 * ∑ j : Fin d, w j ^ 2) := by linarith
      _ ≤ ((4 / Real.pi ^ 2 * (v ^ 2)⁻¹) * (∑ j : Fin d, w j ^ 2)) *
            Real.exp (-1 * ∑ j : Fin d, w j ^ 2) :=
          mul_le_mul_of_nonneg_right h1_le (Real.exp_nonneg _)
      _ = (4 / Real.pi ^ 2 * (v ^ 2)⁻¹) *
            ((∑ j : Fin d, w j ^ 2) * Real.exp (-1 * ∑ j : Fin d, w j ^ 2)) := by ring
  calc ∫ w in (angBox d v h)ᶜ,
        Real.exp (-(∑ i : Fin d, w i ^ 2) - (∑ i : Fin d, h i * w i) ^ 2)
      ≤ ∫ w in (angBox d v h)ᶜ,
          (4 / Real.pi ^ 2 * (v ^ 2)⁻¹) *
            ((∑ i : Fin d, w i ^ 2) * Real.exp (-1 * ∑ i : Fin d, w i ^ 2)) :=
        setIntegral_mono_on (integrable_angIntLimit d h).integrableOn hdom.integrableOn
          (measurableSet_angBox d v h).compl hpt
    _ ≤ ∫ w : Fin d → ℝ,
          (4 / Real.pi ^ 2 * (v ^ 2)⁻¹) *
            ((∑ i : Fin d, w i ^ 2) * Real.exp (-1 * ∑ i : Fin d, w i ^ 2)) :=
        setIntegral_le_integral hdom (Filter.Eventually.of_forall fun w =>
          mul_nonneg (by positivity)
            (mul_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Real.exp_nonneg _)))
    _ = (4 / Real.pi ^ 2 * ∫ w : Fin d → ℝ, (∑ i : Fin d, w i ^ 2) *
          Real.exp (-1 * ∑ i : Fin d, w i ^ 2)) * (v ^ 2)⁻¹ := by
        rw [integral_const_mul]; ring

/-- **Section 2, Eq. (3) (Gaussian Limit and Uniform Rate for Even Cycles):** For even `n ≥ 4`,
`H_∞(h) = π^{(n-1)/2} / √(1 + |h|²)` and `|H(v, h) - H_∞(h)| ≤ C min(1, v⁻²)` uniformly. -/
public theorem theorem_angular_bounds_even (n : ℕ) (hn : 4 ≤ n) (heven : Even n) :
    (∀ h : Fin (n - 1) → ℝ,
      angIntLimit (n - 1) h =
        Real.pi ^ (((n : ℝ) - 1) / 2) / Real.sqrt (1 + ∑ i : Fin (n - 1), h i ^ 2)) ∧
    ∃ C : ℝ, 0 < C ∧
      ∀ v : ℝ, 0 < v → ∀ h : Fin (n - 1) → ℝ, (∀ i, 0 ≤ h i ∧ h i ≤ 1) →
        |angInt n (n - 1) v h - angIntLimit (n - 1) h| ≤ C * min 1 (v ^ (-2 : ℝ)) := by
  set d := n - 1
  have hd_cast : (d : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  constructor
  · intro h
    rw [angIntLimit_eq d h, hd_cast]
  · set A0 : ℝ := (Real.sqrt (Real.pi / (4 / Real.pi ^ 2))) ^ d
    set B0 : ℝ := Real.pi ^ ((d : ℝ) / 2)
    set C0 : ℝ := A0 + B0
    set I4 : ℝ := ∫ w : Fin d → ℝ, (∑ i : Fin d, w i ^ 2) ^ 2 *
      Real.exp (-(4 / Real.pi ^ 2) * ∑ i : Fin d, w i ^ 2)
    set I2 : ℝ := ∫ w : Fin d → ℝ, (∑ i : Fin d, w i ^ 2) *
      Real.exp (-1 * ∑ i : Fin d, w i ^ 2)
    set C1 : ℝ := (1 + (d : ℝ) ^ 2) * I4 + 4 / Real.pi ^ 2 * I2
    set C : ℝ := max C0 C1 + 1
    have hC_pos : 0 < C := by
      have hA0 : 0 ≤ A0 := by positivity
      have hB0 : 0 ≤ B0 := by positivity
      have hC0 : 0 ≤ C0 := add_nonneg hA0 hB0
      have hle : C0 ≤ max C0 C1 := le_max_left _ _
      linarith
    refine ⟨C, hC_pos, fun v hv h hh => ?_⟩
    by_cases hv1 : v ≤ 1
    · have hv_inv : (1 : ℝ) ≤ v ^ (-2 : ℝ) := by
        rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hv.le, Real.rpow_natCast]
        rw [one_le_inv₀ (sq_pos_of_pos hv)]
        nlinarith
      rw [min_eq_left hv_inv, mul_one]
      have hH_nn : 0 ≤ angInt n d v h := angInt_nonneg n d v h
      have hH_le : angInt n d v h ≤ A0 := angInt_le_const n d hv h
      have hL_nn : 0 ≤ angIntLimit d h := by rw [angIntLimit_eq d h]; positivity
      have hL_le : angIntLimit d h ≤ B0 := by
        rw [angIntLimit_eq d h]
        refine div_le_self (Real.rpow_nonneg Real.pi_nonneg _) ?_
        have h1 : (1 : ℝ) ≤ 1 + ∑ i : Fin d, h i ^ 2 := by
          linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => sq_nonneg (h i)]
        simpa using Real.sqrt_le_sqrt h1
      have hC0_le : A0 + B0 ≤ C := by
        have : C0 ≤ max C0 C1 := le_max_left _ _
        linarith
      rw [abs_le]
      constructor <;> linarith
    · push Not at hv1
      have hv_inv_eq : v ^ (-2 : ℝ) = (v ^ 2)⁻¹ := by
        rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hv.le, Real.rpow_natCast]
      have hv_inv_le : v ^ (-2 : ℝ) ≤ 1 := by
        rw [hv_inv_eq, inv_le_one₀ (sq_pos_of_pos hv)]
        nlinarith
      rw [min_eq_right hv_inv_le, hv_inv_eq]
      have hBox_meas := measurableSet_angBox d v h
      have hfV_int := integrableOn_exp_neg_angPot n d hv h
      have hfInf_int := integrable_angIntLimit d h
      have hsplit_inf : angIntLimit d h =
          (∫ w in angBox d v h,
              Real.exp (-(∑ i : Fin d, w i ^ 2) - (∑ i : Fin d, h i * w i) ^ 2)) +
            ∫ w in (angBox d v h)ᶜ,
              Real.exp (-(∑ i : Fin d, w i ^ 2) - (∑ i : Fin d, h i * w i) ^ 2) :=
        (MeasureTheory.integral_add_compl hBox_meas hfInf_int).symm
      have hdiff_eq : angInt n d v h - angIntLimit d h =
          (∫ w in angBox d v h, (Real.exp (-angPot n d v h w) -
              Real.exp (-(∑ i : Fin d, w i ^ 2) - (∑ i : Fin d, h i * w i) ^ 2))) -
            ∫ w in (angBox d v h)ᶜ,
              Real.exp (-(∑ i : Fin d, w i ^ 2) - (∑ i : Fin d, h i * w i) ^ 2) := by
        rw [hsplit_inf]
        unfold angInt
        rw [MeasureTheory.integral_sub hfV_int hfInf_int.integrableOn]
        ring
      rw [hdiff_eq]
      have hbox := angInt_box_diff_bound heven hv hh
      have htail := angInt_tail_bound hv hh
      have hC1_le : C1 ≤ C := by
        have : C1 ≤ max C0 C1 := le_max_right _ _
        linarith
      calc |(∫ w in angBox d v h, (Real.exp (-angPot n d v h w) -
              Real.exp (-(∑ i : Fin d, w i ^ 2) - (∑ i : Fin d, h i * w i) ^ 2))) -
            ∫ w in (angBox d v h)ᶜ,
              Real.exp (-(∑ i : Fin d, w i ^ 2) - (∑ i : Fin d, h i * w i) ^ 2)|
          ≤ |∫ w in angBox d v h, (Real.exp (-angPot n d v h w) -
              Real.exp (-(∑ i : Fin d, w i ^ 2) - (∑ i : Fin d, h i * w i) ^ 2))| +
            |∫ w in (angBox d v h)ᶜ,
              Real.exp (-(∑ i : Fin d, w i ^ 2) - (∑ i : Fin d, h i * w i) ^ 2)| :=
            abs_sub _ _
        _ ≤ ((1 + (d : ℝ) ^ 2) * I4) * (v ^ 2)⁻¹ + (4 / Real.pi ^ 2 * I2) * (v ^ 2)⁻¹ :=
            add_le_add hbox htail
        _ = C1 * (v ^ 2)⁻¹ := by simp only [C1]; ring
        _ ≤ C * (v ^ 2)⁻¹ := mul_le_mul_of_nonneg_right hC1_le (by positivity)

end PlanarCycleGramRLCT
