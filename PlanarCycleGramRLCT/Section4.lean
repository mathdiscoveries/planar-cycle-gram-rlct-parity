/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import PlanarCycleGramRLCT.Defs
public import PlanarCycleGramRLCT.Section1
public import PlanarCycleGramRLCT.Section2
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Function.Jacobian

/-!
# Section 4: Odd Cycles and Their Leading Constant

Proves the section-polytope positivity (`0 < sectionVol n k`), the exact cone change of variables
for Eq. (5), the uniform `exp(-|m|)` bound on `G(m, h) = e^m H(e^m, h)`, and
`theorem_odd_cycle_leading_const` (Eq. (6)) for every odd `n ≥ 3`.
-/

open MeasureTheory Filter Topology

namespace PlanarCycleGramRLCT

/-! ### Part 1: Scaled Odd-Cycle Integrand `oddG` and Exponential Decay -/

/-- Scaled odd-cycle integrand `G(m, h) = e^m H(e^m, h)`. -/
public noncomputable def oddG (n : ℕ) (m : ℝ) (h : Fin (n - 1) → ℝ) : ℝ :=
  Real.exp m * angInt n (n - 1) (Real.exp m) h

/-- `oddG` is nonnegative. -/
public lemma oddG_nonneg (n : ℕ) (m : ℝ) (h : Fin (n - 1) → ℝ) : 0 ≤ oddG n m h :=
  mul_nonneg (Real.exp_nonneg m) (angInt_nonneg n (n - 1) (Real.exp m) h)

/-- Elementary bound `y^2 / 2 ≤ exp y` for `y ≥ 0`. -/
public lemma sq_div_two_le_exp {y : ℝ} (hy : 0 ≤ y) : y ^ 2 / 2 ≤ Real.exp y := by
  have h := Real.sum_le_exp_of_nonneg hy 3
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, Nat.cast_one,
    Nat.cast_ofNat, pow_zero, pow_one, div_one, zero_add] at h
  linarith

/-- Elementary polynomial-vs-exponential bound: `(1 + u)^d ≤ (2 * d)^d * exp(u / 2)` for `d ≥ 1`
and `u ≥ 0`. -/
public lemma one_add_pow_le_exp_half {d : ℕ} (hd : 1 ≤ d) {u : ℝ} (hu : 0 ≤ u) :
    (1 + u) ^ d ≤ (2 * (d : ℝ)) ^ d * Real.exp (u / 2) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  have h2d_ge : (1 : ℝ) ≤ 2 * (d : ℝ) := by
    have : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have h1 : 1 + u ≤ 2 * (d : ℝ) * (1 + u / (2 * (d : ℝ))) := by
    have hmul : 2 * (d : ℝ) * (1 + u / (2 * (d : ℝ))) = 2 * (d : ℝ) + u := by
      field_simp [hd_pos.ne']
    linarith
  have h2 : 1 + u / (2 * (d : ℝ)) ≤ Real.exp (u / (2 * (d : ℝ))) := by
    linarith [Real.add_one_le_exp (u / (2 * (d : ℝ)))]
  have h3 : 1 + u ≤ 2 * (d : ℝ) * Real.exp (u / (2 * (d : ℝ))) :=
    h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
  calc (1 + u) ^ d
      ≤ (2 * (d : ℝ) * Real.exp (u / (2 * (d : ℝ)))) ^ d :=
        pow_le_pow_left₀ (by linarith) h3 d
    _ = (2 * (d : ℝ)) ^ d * (Real.exp (u / (2 * (d : ℝ)))) ^ d := mul_pow _ _ _
    _ = (2 * (d : ℝ)) ^ d * Real.exp ((d : ℝ) * (u / (2 * (d : ℝ)))) := by
        rw [← Real.exp_nat_mul]
    _ = (2 * (d : ℝ)) ^ d * Real.exp (u / 2) := by
        congr 2; field_simp [hd_pos.ne']

/-- For any `c > 0`, `exp m * exp(-c * exp(2 * m)) ≤ max 1 (2 / c^2) * exp(-|m|)` for all `m : ℝ`. -/
public lemma exp_mul_exp_neg_exp_le {c : ℝ} (hc : 0 < c) (m : ℝ) :
    Real.exp m * Real.exp (-c * Real.exp (2 * m)) ≤ max 1 (2 / c ^ 2) * Real.exp (-|m|) := by
  by_cases hm : m ≤ 0
  · rw [abs_of_nonpos hm, neg_neg]
    have hle1 : Real.exp (-c * Real.exp (2 * m)) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      nlinarith [Real.exp_pos (2 * m)]
    have h1 : Real.exp m * Real.exp (-c * Real.exp (2 * m)) ≤ 1 * Real.exp m := by
      nlinarith [Real.exp_pos m]
    exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_nonneg m))
  · push Not at hm
    rw [abs_of_pos hm]
    have hy : 0 ≤ c * Real.exp (2 * m) := by positivity
    have hsq := sq_div_two_le_exp hy
    have hinv : Real.exp (-c * Real.exp (2 * m)) ≤ (2 / c ^ 2) * Real.exp (-4 * m) := by
      rw [neg_mul, Real.exp_neg]
      have hpos : 0 < (c * Real.exp (2 * m)) ^ 2 / 2 := by positivity
      have h1 : (Real.exp (c * Real.exp (2 * m)))⁻¹ ≤ ((c * Real.exp (2 * m)) ^ 2 / 2)⁻¹ :=
        inv_anti₀ hpos hsq
      have h2 : ((c * Real.exp (2 * m)) ^ 2 / 2)⁻¹ = (2 / c ^ 2) * Real.exp (-4 * m) := by
        rw [mul_pow, ← Real.exp_nat_mul]
        have he4 : Real.exp (-4 * m) = (Real.exp ((2 : ℕ) * (2 * m)))⁻¹ := by
          rw [← Real.exp_neg]; congr 1; push_cast; ring
        rw [he4]
        field_simp [hc.ne', (Real.exp_pos _).ne']
      linarith
    have hmul : Real.exp m * Real.exp (-c * Real.exp (2 * m)) ≤
        (2 / c ^ 2) * Real.exp (-3 * m) := by
      calc Real.exp m * Real.exp (-c * Real.exp (2 * m))
          ≤ Real.exp m * ((2 / c ^ 2) * Real.exp (-4 * m)) :=
            mul_le_mul_of_nonneg_left hinv (Real.exp_nonneg m)
        _ = (2 / c ^ 2) * (Real.exp m * Real.exp (-4 * m)) := by ring
        _ = (2 / c ^ 2) * Real.exp (-3 * m) := by
            rw [← Real.exp_add]; congr 2; ring
    have hexp_le : Real.exp (-3 * m) ≤ Real.exp (-m) :=
      Real.exp_le_exp.mpr (by linarith)
    calc Real.exp m * Real.exp (-c * Real.exp (2 * m))
        ≤ (2 / c ^ 2) * Real.exp (-3 * m) := hmul
      _ ≤ (2 / c ^ 2) * Real.exp (-m) :=
          mul_le_mul_of_nonneg_left hexp_le (by positivity)
      _ ≤ max 1 (2 / c ^ 2) * Real.exp (-m) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_nonneg (-m))

/-- **Section 5, Eq. (7a) (Uniform Exponential Decay of `oddG`):** For odd `n ≥ 3`, there exists
`C > 0` such that `|G(m, h)| ≤ C exp(-|m|)` uniformly for all `m : ℝ` and `h ∈ [0, 1]^{n-1}`. -/
public lemma oddG_abs_le_exp_neg_abs {n : ℕ} (hn : 3 ≤ n) (hodd : Odd n) :
    ∃ C : ℝ, 0 < C ∧
      ∀ m : ℝ, ∀ h : Fin (n - 1) → ℝ, (∀ j, 0 ≤ h j ∧ h j ≤ 1) →
        |oddG n m h| ≤ C * Real.exp (-|m|) := by
  obtain ⟨c, C0, hc, hC0, hbd⟩ := theorem_angular_bounds_odd n hn hodd
  refine ⟨C0 * max 1 (2 / c ^ 2), by positivity, fun m h hh => ?_⟩
  rw [abs_of_nonneg (oddG_nonneg n m h)]
  unfold oddG
  have h1 := hbd (Real.exp m) (Real.exp_pos m) h hh
  have he2 : Real.exp m ^ 2 = Real.exp (2 * m) := by
    rw [← Real.exp_nat_mul]; congr 1 <;> (push_cast; ring)
  rw [he2] at h1
  calc Real.exp m * angInt n (n - 1) (Real.exp m) h
      ≤ Real.exp m * (C0 * Real.exp (-c * Real.exp (2 * m))) :=
        mul_le_mul_of_nonneg_left h1 (Real.exp_nonneg m)
    _ = C0 * (Real.exp m * Real.exp (-c * Real.exp (2 * m))) := by ring
    _ ≤ C0 * (max 1 (2 / c ^ 2) * Real.exp (-|m|)) :=
        mul_le_mul_of_nonneg_left (exp_mul_exp_neg_exp_le hc m) hC0.le
    _ = C0 * max 1 (2 / c ^ 2) * Real.exp (-|m|) := by ring

/-- `m ↦ exp(-a * |m|)` is integrable on `ℝ` for every `a > 0`. -/
public lemma integrable_exp_neg_mul_abs {a : ℝ} (ha : 0 < a) :
    Integrable (fun m : ℝ => Real.exp (-a * |m|)) volume := by
  rw [← integrableOn_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ))]
  refine IntegrableOn.union ?_ ?_
  · have h1 : IntegrableOn (fun m : ℝ => Real.exp (a * m)) (Set.Iic (0 : ℝ)) := by
      have hpos := integrableOn_exp_neg_mul_Ioi_pos ha
      have hneg := (Measure.measurePreserving_neg volume).integrableOn_comp_preimage
        (Homeomorph.neg ℝ).measurableEmbedding (s := Set.Ioi (0 : ℝ))
        (f := fun x : ℝ => Real.exp (-a * x)) |>.mpr hpos
      have hpre : Neg.neg ⁻¹' Set.Ioi (0 : ℝ) = Set.Iio (0 : ℝ) := by
        ext x; simp
      rw [hpre, IntegrableOn, Measure.restrict_congr_set Iio_ae_eq_Iic] at hneg
      refine hneg.congr (Filter.Eventually.of_forall fun m => ?_)
      simp [Function.comp_apply]
    refine h1.congr_fun (fun m hm => ?_) measurableSet_Iic
    rw [abs_of_nonpos hm]; ring_nf
  · refine (integrableOn_exp_neg_mul_Ioi_pos ha).congr_fun (fun m hm => ?_) measurableSet_Ioi
    rw [abs_of_pos hm]

/-- Half-Gaussian integral `∫_ℝ exp(m) * exp(-exp(2*m)) dm = √π / 2`. -/
public lemma integral_exp_mul_exp_neg_exp_two :
    (∫ m : ℝ, Real.exp m * Real.exp (-Real.exp (2 * m))) = Real.sqrt Real.pi / 2 := by
  have hg : (∫ v : ℝ, Real.exp (-v ^ 2)) = Real.sqrt Real.pi := by
    have h := integral_gaussian (1 : ℝ)
    simp only [neg_mul, one_mul, div_one] at h
    exact h
  have hg_int : Integrable (fun v : ℝ => Real.exp (-v ^ 2)) volume := by
    have h := integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1)
    simpa [neg_mul] using h
  have hIoi_eq : (∫ v in Set.Ioi (0 : ℝ), Real.exp (-v ^ 2)) = Real.sqrt Real.pi / 2 := by
    have hsplit := integral_add_compl (s := Set.Ioi (0 : ℝ)) measurableSet_Ioi hg_int
    have hcompl : (Set.Ioi (0 : ℝ))ᶜ = Set.Iic (0 : ℝ) := Set.compl_Ioi
    rw [hcompl, hg] at hsplit
    have hsymm : (∫ v in Set.Iic (0 : ℝ), Real.exp (-v ^ 2)) =
        ∫ v in Set.Ioi (0 : ℝ), Real.exp (-v ^ 2) := by
      rw [← Measure.restrict_congr_set Iio_ae_eq_Iic]
      have hpre : Neg.neg ⁻¹' Set.Ioi (0 : ℝ) = Set.Iio (0 : ℝ) := by ext x; simp
      rw [← hpre]
      have hmp := (Measure.measurePreserving_neg (volume : Measure ℝ)).setIntegral_preimage_emb
        (Homeomorph.neg ℝ).measurableEmbedding (fun v : ℝ => Real.exp (-v ^ 2)) (Set.Ioi (0 : ℝ))
      rw [← hmp]
      refine setIntegral_congr_fun (measurable_neg measurableSet_Ioi) fun v _ => ?_
      show Real.exp (-v ^ 2) = Real.exp (-((-v) ^ 2))
      rw [neg_sq]
    linarith
  have hcov := MeasureTheory.integral_image_eq_integral_abs_deriv_smul
    MeasurableSet.univ
    (fun m _ => (Real.hasDerivAt_exp m).hasDerivWithinAt)
    Real.exp_injective.injOn
    (fun v : ℝ => Real.exp (-v ^ 2))
  have himg : Real.exp '' Set.univ = Set.Ioi (0 : ℝ) := by
    ext v
    simp only [Set.mem_image, Set.mem_univ, true_and, Set.mem_Ioi]
    exact ⟨fun ⟨m, hm⟩ => hm ▸ Real.exp_pos m, fun hv => ⟨Real.log v, Real.exp_log hv⟩⟩
  rw [himg, Measure.restrict_univ, hIoi_eq] at hcov
  rw [hcov]
  refine integral_congr_ae (Filter.Eventually.of_forall fun m => ?_)
  have he2 : Real.exp m ^ 2 = Real.exp (2 * m) := by
    rw [← Real.exp_nat_mul]; congr 1 <;> (push_cast; ring)
  simp only [smul_eq_mul, abs_of_pos (Real.exp_pos m), he2]

/-! ### Part 2: Indexing & Geometry of `liftSection` and `sectionPolytope` -/

/-- `k ≠ cycNext k` whenever `n ≥ 2`. -/
public lemma cycNext_ne_self {n : ℕ} (hn : 2 ≤ n) (k : Fin n) : k ≠ cycNext k := by
  have hk := k.isLt
  intro h
  have hv := congrArg Fin.val h
  unfold cycNext at hv
  split_ifs at hv <;> dsimp only at hv <;> omega

/-- The value of `cycNext i` as a natural number. -/
lemma cycNext_val {n : ℕ} (i : Fin n) :
    (cycNext i).val = if i.val + 1 < n then i.val + 1 else 0 := by
  unfold cycNext
  split_ifs <;> rfl

/-- `omitIdx k j` is never equal to `k`. -/
public lemma omitIdx_ne {n : ℕ} (k : Fin n) (j : Fin (n - 1)) : omitIdx k j ≠ k := by
  have hk := k.isLt; have hj := j.isLt
  intro h
  have hv := congrArg Fin.val h
  unfold omitIdx at hv
  split_ifs at hv <;> dsimp only at hv <;> omega

/-- `unomitIdx k (omitIdx k j) _ = j`. -/
public lemma unomitIdx_omitIdx {n : ℕ} (k : Fin n) (j : Fin (n - 1)) :
    unomitIdx k (omitIdx k j) (omitIdx_ne k j) = j := by
  have hk := k.isLt; have hj := j.isLt
  apply Fin.ext
  by_cases h : j.val < k.val
  · have h1 : (omitIdx k j).val = j.val := by simp [omitIdx, h]
    have h2 : (omitIdx k j).val < k.val := by omega
    unfold unomitIdx
    rw [dif_pos h2]
    exact h1
  · have h1 : (omitIdx k j).val = j.val + 1 := by simp [omitIdx, h]
    have h2 : ¬ (omitIdx k j).val < k.val := by omega
    unfold unomitIdx
    rw [dif_neg h2]
    show (omitIdx k j).val - 1 = j.val
    omega

/-- `omitIdx k (unomitIdx k i hi) = i`. -/
public lemma omitIdx_unomitIdx {n : ℕ} (k : Fin n) {i : Fin n} (hi : i ≠ k) :
    omitIdx k (unomitIdx k i hi) = i := by
  have hk := k.isLt; have hi_lt := i.isLt
  have hne : i.val ≠ k.val := fun h => hi (Fin.ext h)
  apply Fin.ext
  by_cases h : i.val < k.val
  · have h1 : (unomitIdx k i hi).val = i.val := by simp [unomitIdx, h]
    have h2 : (unomitIdx k i hi).val < k.val := by omega
    unfold omitIdx
    rw [dif_pos h2]
    exact h1
  · have h1 : (unomitIdx k i hi).val = i.val - 1 := by simp [unomitIdx, h]
    have h2 : ¬ (unomitIdx k i hi).val < k.val := by omega
    unfold omitIdx
    rw [dif_neg h2]
    show (unomitIdx k i hi).val + 1 = i.val
    omega

/-- `omitIdx k` agrees with `Fin.succAbove` after identifying `n = (n - 1) + 1`. -/
lemma omitIdx_eq_succAbove {d : ℕ} (k : Fin (d + 1)) (j : Fin d) :
    omitIdx k j = k.succAbove j := by
  have hk := k.isLt; have hj := j.isLt
  apply Fin.ext
  unfold omitIdx Fin.succAbove
  split_ifs with h1 h2 h2
  · rfl
  · exfalso; exact h2 (Fin.lt_def.mpr h1)
  · exfalso; exact h1 (Fin.lt_def.mp h2)
  · rfl

/-- `liftSection k y` at `omitIdx (cycNext k) j` equals `y j`. -/
public lemma liftSection_apply_omitIdx {n : ℕ} (k : Fin n) (y : Fin (n - 1) → ℝ) (j : Fin (n - 1)) :
    liftSection k y (omitIdx (cycNext k) j) = y j := by
  unfold liftSection
  rw [dif_neg (omitIdx_ne (cycNext k) j), unomitIdx_omitIdx]

/-- `liftSection k y` at `cycNext k` equals `1 - y (unomitIdx (cycNext k) k _)`. -/
public lemma liftSection_apply_cycNext {n : ℕ} (hn : 2 ≤ n) (k : Fin n) (y : Fin (n - 1) → ℝ) :
    liftSection k y (cycNext k) = 1 - y (unomitIdx (cycNext k) k (cycNext_ne_self hn k)) := by
  unfold liftSection
  rw [dif_pos rfl, dif_neg (cycNext_ne_self hn k)]

/-- `edgeSum (liftSection k y) k = 1` identically for `n ≥ 2`. -/
public lemma liftSection_edgeSum_self {n : ℕ} (hn : 2 ≤ n) (k : Fin n) (y : Fin (n - 1) → ℝ) :
    edgeSum (liftSection k y) k = 1 := by
  unfold edgeSum
  have hk_ne : k ≠ cycNext k := cycNext_ne_self hn k
  have h1 : liftSection k y k = y (unomitIdx (cycNext k) k hk_ne) := by
    unfold liftSection; rw [dif_neg hk_ne]
  rw [h1, liftSection_apply_cycNext hn k y]
  ring

/-- `liftSection k` is continuous in `y`. -/
public lemma continuous_liftSection {n : ℕ} (k : Fin n) (i : Fin n) :
    Continuous (fun y : Fin (n - 1) → ℝ => liftSection k y i) := by
  unfold liftSection
  split_ifs <;> fun_prop

/-- `sectionPolytope n k` is closed, hence measurable. -/
public lemma isClosed_sectionPolytope (n : ℕ) (k : Fin n) :
    IsClosed (sectionPolytope n k) := by
  have heq : sectionPolytope n k =
      (⋂ i : Fin n, {y : Fin (n - 1) → ℝ | 0 ≤ liftSection k y i}) ∩
      (⋂ i : Fin n, {y : Fin (n - 1) → ℝ | edgeSum (liftSection k y) i ≤ 1}) := by
    ext y; simp [sectionPolytope]
  rw [heq]
  refine (isClosed_iInter fun i =>
    isClosed_le continuous_const (continuous_liftSection k i)).inter ?_
  refine isClosed_iInter fun i => isClosed_le ?_ continuous_const
  unfold edgeSum
  exact (continuous_liftSection k i).add (continuous_liftSection k (cycNext i))

/-- `sectionPolytope n k` is measurable. -/
public lemma measurableSet_sectionPolytope (n : ℕ) (k : Fin n) :
    MeasurableSet (sectionPolytope n k) :=
  (isClosed_sectionPolytope n k).measurableSet

/-- `sectionPolytope n k` is contained in the unit cube `[0, 1]^{n-1}`. -/
public lemma sectionPolytope_subset_unitCube {n : ℕ} (k : Fin n) :
    sectionPolytope n k ⊆ Set.univ.pi fun _ : Fin (n - 1) => Set.Icc (0 : ℝ) 1 := by
  intro y hy j _
  have hnn := hy.1 (omitIdx (cycNext k) j)
  have hnn2 := hy.1 (cycNext (omitIdx (cycNext k) j))
  have hle := hy.2 (omitIdx (cycNext k) j)
  rw [liftSection_apply_omitIdx] at hnn
  unfold edgeSum at hle
  rw [liftSection_apply_omitIdx] at hle
  exact ⟨hnn, by linarith⟩

/-- `sectionPolytope n k` has finite Lebesgue measure (at most `1`). -/
public lemma volume_sectionPolytope_lt_top (n : ℕ) (k : Fin n) :
    volume (sectionPolytope n k) < ⊤ := by
  refine lt_of_le_of_lt (measure_mono (sectionPolytope_subset_unitCube k)) ?_
  exact (isCompact_univ_pi fun _ => isCompact_Icc).measure_lt_top

/-- Explicit interior center of `sectionPolytope n k`: `1/2` at index `k`, `1/4` elsewhere. -/
public noncomputable def sectionCenter (n : ℕ) (k : Fin n) : Fin (n - 1) → ℝ :=
  fun j => if omitIdx (cycNext k) j = k then (1 : ℝ) / 2 else 1 / 4

/-- Value of `liftSection k (sectionCenter n k)` at every vertex `i`. -/
public lemma liftSection_sectionCenter {n : ℕ} (hn : 3 ≤ n) (k : Fin n) (i : Fin n) :
    liftSection k (sectionCenter n k) i =
      if i = k ∨ i = cycNext k then (1 : ℝ) / 2 else 1 / 4 := by
  by_cases h1 : i = cycNext k
  · subst h1
    rw [liftSection_apply_cycNext (by omega : 2 ≤ n) k]
    simp only [sectionCenter, omitIdx_unomitIdx, ↓reduceIte, or_true]
    norm_num
  · unfold liftSection
    rw [dif_neg h1]
    simp only [sectionCenter, omitIdx_unomitIdx, h1, or_false]

/-- For `n ≥ 3` and `i ≠ k`, at least one endpoint of edge `i` lies outside `{k, cycNext k}`. -/
lemma exists_endpoint_not_in_edge {n : ℕ} (hn : 3 ≤ n) {k i : Fin n} (hik : i ≠ k) :
    (i ≠ k ∧ i ≠ cycNext k) ∨ (cycNext i ≠ k ∧ cycNext i ≠ cycNext k) := by
  by_cases h1 : i = cycNext k
  · right
    subst h1
    have hk := k.isLt
    have e1 := cycNext_val k
    have e2 := cycNext_val (cycNext k)
    constructor
    · intro heq
      have hv := congrArg Fin.val heq
      split_ifs at e1 e2 <;> omega
    · intro heq
      have hv := congrArg Fin.val heq
      split_ifs at e1 e2 <;> omega
  · left
    exact ⟨hik, h1⟩

/-- Every `y` in the `1/8`-cube around `sectionCenter n k` lies in `sectionPolytope n k`. -/
public lemma cube_subset_sectionPolytope {n : ℕ} (hn : 3 ≤ n) (k : Fin n) :
    (Set.univ.pi fun j : Fin (n - 1) =>
      Set.Icc (sectionCenter n k j - 1 / 8) (sectionCenter n k j + 1 / 8)) ⊆
    sectionPolytope n k := by
  intro y hy
  have hdev : ∀ i : Fin n,
      |liftSection k y i - liftSection k (sectionCenter n k) i| ≤ 1 / 8 := by
    intro i
    by_cases h1 : i = cycNext k
    · subst h1
      rw [liftSection_apply_cycNext (by omega : 2 ≤ n) k,
        liftSection_apply_cycNext (by omega : 2 ≤ n) k]
      set j0 := unomitIdx (cycNext k) k (cycNext_ne_self (by omega : 2 ≤ n) k)
      have hj := hy j0 trivial
      rw [show (1 - y j0) - (1 - sectionCenter n k j0) = -(y j0 - sectionCenter n k j0) by ring,
        abs_neg, abs_le]
      exact ⟨by linarith [hj.1], by linarith [hj.2]⟩
    · unfold liftSection
      rw [dif_neg h1, dif_neg h1]
      set j0 := unomitIdx (cycNext k) i h1
      have hj := hy j0 trivial
      rw [abs_le]
      exact ⟨by linarith [hj.1], by linarith [hj.2]⟩
  have hbound : ∀ i : Fin n,
      liftSection k y i ≥ 1 / 8 ∧
      liftSection k y i ≤ if i = k ∨ i = cycNext k then 5 / 8 else 3 / 8 := by
    intro i
    have hd := abs_le.mp (hdev i)
    have hc := liftSection_sectionCenter hn k i
    split_ifs at hc ⊢ <;> constructor <;> linarith
  refine ⟨fun i => by linarith [(hbound i).1], fun i => ?_⟩
  by_cases hik : i = k
  · subst hik; rw [liftSection_edgeSum_self (by omega : 2 ≤ n) i y]
  · unfold edgeSum
    have hb1 := (hbound i).2
    have hb2 := (hbound (cycNext i)).2
    rcases exists_endpoint_not_in_edge hn hik with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hc1 : ¬ (i = k ∨ i = cycNext k) := by tauto
      rw [if_neg hc1] at hb1
      split_ifs at hb2 <;> linarith
    · have hc2 : ¬ (cycNext i = k ∨ cycNext i = cycNext k) := by tauto
      rw [if_neg hc2] at hb2
      split_ifs at hb1 <;> linarith

/-- Every section polytope `P_k` has strictly positive `(n-1)`-dimensional volume for `n ≥ 3`. -/
public lemma sectionVol_pos {n : ℕ} (hn : 3 ≤ n) (k : Fin n) : 0 < sectionVol n k := by
  unfold sectionVol
  refine ENNReal.toReal_pos ?_ (volume_sectionPolytope_lt_top n k).ne
  have hsub := cube_subset_sectionPolytope hn k
  have hcube : volume (Set.univ.pi fun j : Fin (n - 1) =>
      Set.Icc (sectionCenter n k j - 1 / 8) (sectionCenter n k j + 1 / 8)) =
      ENNReal.ofReal ((1 / 4 : ℝ) ^ (n - 1)) := by
    show (Measure.pi fun _ : Fin (n - 1) => (volume : Measure ℝ)) _ = _
    rw [Measure.pi_pi]
    have hterm : ∀ j : Fin (n - 1),
        volume (Set.Icc (sectionCenter n k j - 1 / 8) (sectionCenter n k j + 1 / 8)) =
          ENNReal.ofReal (1 / 4) := fun j => by
      rw [Real.volume_Icc]
      congr 1; ring
    simp_rw [hterm]
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ENNReal.ofReal_pow (by positivity)]
  have hpos : (0 : ENNReal) < ENNReal.ofReal ((1 / 4 : ℝ) ^ (n - 1)) :=
    ENNReal.ofReal_pos.mpr (by positivity)
  have hle := measure_mono (μ := volume) hsub
  rw [hcube] at hle
  exact (lt_of_lt_of_le hpos hle).ne'

/-- `oddConst n > 0` for every `n ≥ 3`. -/
public lemma oddConst_pos {n : ℕ} (hn : 3 ≤ n) : 0 < oddConst n := by
  unfold oddConst
  have hsum : 0 < ∑ k : Fin n, sectionVol n k := by
    have hne : (Finset.univ : Finset (Fin n)).Nonempty :=
      ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    exact Finset.sum_pos (fun k _ => sectionVol_pos hn k) hne
  have h1 : (0 : ℝ) < (2 * (n : ℝ)) ^ ((n : ℝ) / 2) := Real.rpow_pos_of_pos (by positivity) _
  have h2 : (0 : ℝ) < Real.pi ^ (1 - (n : ℝ) / 2) := Real.rpow_pos_of_pos Real.pi_pos _
  positivity

/-- For `n ≥ 3` and `i ≠ k`, `edgeSum (liftSection k (sectionCenter n k)) i < 1`. -/
public lemma edgeSum_sectionCenter_lt_one {n : ℕ} (hn : 3 ≤ n) {k i : Fin n} (hik : i ≠ k) :
    edgeSum (liftSection k (sectionCenter n k)) i < 1 := by
  unfold edgeSum
  rw [liftSection_sectionCenter hn k i, liftSection_sectionCenter hn k (cycNext i)]
  rcases exists_endpoint_not_in_edge hn hik with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have hc : ¬ (i = k ∨ i = cycNext k) := by tauto
    rw [if_neg hc]
    split_ifs <;> norm_num
  · have hc : ¬ (cycNext i = k ∨ cycNext i = cycNext k) := by tauto
    rw [if_neg hc]
    split_ifs <;> norm_num

/-- For `n ≥ 3` and `i ≠ k`, the boundary facet `{y | edgeSum (liftSection k y) i = 1}` has
Lebesgue measure zero. -/
public lemma volume_edgeSum_eq_one_zero {n : ℕ} (hn : 3 ≤ n) {k i : Fin n} (hik : i ≠ k) :
    volume {y : Fin (n - 1) → ℝ | edgeSum (liftSection k y) i = 1} = 0 := by
  let liftLin : (Fin (n - 1) → ℝ) →ₗ[ℝ] (Fin n → ℝ) :=
    { toFun := fun y r =>
        if hr : r = cycNext k then
          if hk : k = cycNext k then 0 else -y (unomitIdx (cycNext k) k hk)
        else y (unomitIdx (cycNext k) r hr)
      map_add' := fun x y => by
        ext r
        by_cases hr : r = cycNext k
        · by_cases hk : k = cycNext k
          · simp only [Pi.add_apply, dif_pos hr, dif_pos hk, add_zero]
          · simp only [Pi.add_apply, dif_pos hr, dif_neg hk, neg_add]
        · simp only [Pi.add_apply, dif_neg hr]
      map_smul' := fun c x => by
        ext r
        by_cases hr : r = cycNext k
        · by_cases hk : k = cycNext k
          · simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, dif_pos hr, dif_pos hk,
              mul_zero]
          · simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, dif_pos hr, dif_neg hk,
              mul_neg]
        · simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, dif_neg hr] }
  let c0 : Fin n → ℝ := fun r => if r = cycNext k then (if k = cycNext k then 0 else 1) else 0
  have hdecomp : ∀ y r, liftSection k y r = liftLin y r + c0 r := fun y r => by
    unfold liftSection
    simp only [liftLin, c0, LinearMap.coe_mk, AddHom.coe_mk]
    split_ifs <;> ring
  let L : (Fin (n - 1) → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun y => liftLin y i + liftLin y (cycNext i)
      map_add' := fun x y => by simp [map_add]; ring
      map_smul' := fun c x => by simp [map_smul]; ring }
  let c : ℝ := c0 i + c0 (cycNext i)
  have hedge : ∀ y, edgeSum (liftSection k y) i = L y + c := fun y => by
    unfold edgeSum
    rw [hdecomp y i, hdecomp y (cycNext i)]
    simp only [L, c, LinearMap.coe_mk, AddHom.coe_mk]; ring
  by_cases hne : ({y : Fin (n - 1) → ℝ | edgeSum (liftSection k y) i = 1}).Nonempty
  · obtain ⟨y1, hy1⟩ := hne
    simp only [Set.mem_ofPred_eq, hedge] at hy1
    have hset : {y : Fin (n - 1) → ℝ | edgeSum (liftSection k y) i = 1} =
        (fun y => y - y1) ⁻¹' (LinearMap.ker L : Set (Fin (n - 1) → ℝ)) := by
      ext y
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, SetLike.mem_coe, LinearMap.mem_ker,
        map_sub, hedge]
      constructor <;> intro h <;> linarith
    have hker_ne : LinearMap.ker L ≠ ⊤ := by
      intro htop
      have hmem : sectionCenter n k - y1 ∈ LinearMap.ker L := by rw [htop]; trivial
      simp only [LinearMap.mem_ker, map_sub] at hmem
      have hlt := edgeSum_sectionCenter_lt_one hn hik
      rw [hedge] at hlt
      linarith
    rw [hset, (measurePreserving_sub_right volume y1).measure_preimage
      (LinearMap.ker L).closed_of_finiteDimensional.measurableSet.nullMeasurableSet]
    exact Measure.addHaar_submodule volume (LinearMap.ker L) hker_ne
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, measure_empty]

/-- For a.e. `y ∈ sectionPolytope n k`, every `i ≠ k` satisfies `edgeSum (liftSection k y) i < 1`. -/
public lemma ae_strict_edgeSum_sectionPolytope {n : ℕ} (hn : 3 ≤ n) (k : Fin n) :
    ∀ᵐ y ∂volume.restrict (sectionPolytope n k),
      ∀ j : Fin (n - 1), edgeSum (liftSection k y) (omitIdx k j) < 1 := by
  have hnull : volume (⋃ j : Fin (n - 1),
      {y : Fin (n - 1) → ℝ | edgeSum (liftSection k y) (omitIdx k j) = 1}) = 0 :=
    measure_iUnion_null fun j => volume_edgeSum_eq_one_zero hn (omitIdx_ne k j)
  have hae : ∀ᵐ y ∂volume, y ∉ ⋃ j : Fin (n - 1),
      {y : Fin (n - 1) → ℝ | edgeSum (liftSection k y) (omitIdx k j) = 1} :=
    compl_mem_ae_iff.mpr hnull
  filter_upwards [ae_restrict_mem (measurableSet_sectionPolytope n k),
    ae_restrict_of_ae hae] with y hy hnot j
  have hle := hy.2 (omitIdx k j)
  have hne : edgeSum (liftSection k y) (omitIdx k j) ≠ 1 := fun heq =>
    hnot (Set.mem_iUnion.mpr ⟨j, heq⟩)
  exact lt_of_le_of_ne hle hne

/-! ### Part 3: Two-Step Cone Change of Variables (Eq. (5)) -/

/-- Scalar dilation on `Fin m → ℝ` scales Lebesgue integrals by `p^m` for `p > 0`. -/
public lemma integral_comp_smul_fin {m : ℕ} {p : ℝ} (hp : 0 < p) (g : (Fin m → ℝ) → ℝ) :
    (∫ x : Fin m → ℝ, g x) = p ^ m * ∫ y : Fin m → ℝ, g (p • y) := by
  let T : (Fin m → ℝ) ≃ₗ[ℝ] (Fin m → ℝ) :=
    LinearEquiv.piCongrRight fun _ => LinearEquiv.smulOfNeZero ℝ ℝ p hp.ne'
  have hT_det : LinearMap.det T.toLinearMap = p ^ m := by
    have hm : LinearMap.toMatrix' T.toLinearMap = Matrix.diagonal (fun _ : Fin m => p) := by
      ext i j
      simp [T, Matrix.diagonal, LinearMap.toMatrix'_apply, Pi.single_apply]
    rw [← LinearMap.det_toMatrix', hm, Matrix.det_diagonal, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin]
  have hT_det_ne : LinearMap.det T.toLinearMap ≠ 0 := by
    rw [hT_det]; exact (pow_pos hp m).ne'
  have hT_meas : Measurable (T : (Fin m → ℝ) → (Fin m → ℝ)) :=
    T.toContinuousLinearEquiv.continuous.measurable
  have hT_map : Measure.map T volume = ENNReal.ofReal (p ^ m)⁻¹ • volume := by
    ext u hu
    rw [Measure.map_apply hT_meas hu, Measure.smul_apply, smul_eq_mul,
      Measure.addHaar_preimage_linearEquiv volume T u, LinearEquiv.det_coe_symm, hT_det,
      abs_inv, abs_of_pos (pow_pos hp m)]
  have hT_me : MeasurableEmbedding T :=
    T.toContinuousLinearEquiv.toHomeomorph.measurableEmbedding
  have h1 : (∫ y : Fin m → ℝ, g (T y)) = (p ^ m)⁻¹ * ∫ x : Fin m → ℝ, g x := by
    rw [← hT_me.integral_map, hT_map, integral_smul_measure, smul_eq_mul,
      ENNReal.toReal_ofReal (inv_nonneg.mpr (pow_pos hp m).le)]
  have hTeq : ∀ y : Fin m → ℝ, T y = p • y := fun y => by
    ext i; simp [T]
  simp_rw [hTeq] at h1
  rw [h1]
  field_simp [(pow_pos hp m).ne']

/-- Shear measurable equivalence `(p, x) ↦ (p - x j_k, x)` on `ℝ × (Fin (n - 1) → ℝ)`. -/
noncomputable def shearProdEquiv {n : ℕ} (j0 : Fin (n - 1)) :
    (ℝ × (Fin (n - 1) → ℝ)) ≃ᵐ (ℝ × (Fin (n - 1) → ℝ)) where
  toFun s := (s.1 - s.2 j0, s.2)
  invFun s := (s.1 + s.2 j0, s.2)
  left_inv s := by ext <;> simp
  right_inv s := by ext <;> simp
  measurable_toFun := by
    have h1 : Measurable fun s : ℝ × (Fin (n - 1) → ℝ) => s.1 := measurable_fst
    have h3 : Measurable fun s : ℝ × (Fin (n - 1) → ℝ) => s.2 := measurable_snd
    have h2 : Measurable fun s : ℝ × (Fin (n - 1) → ℝ) => s.2 j0 :=
      measurable_pi_iff.mp h3 j0
    exact (h1.sub h2).prodMk h3
  measurable_invFun := by
    have h1 : Measurable fun s : ℝ × (Fin (n - 1) → ℝ) => s.1 := measurable_fst
    have h3 : Measurable fun s : ℝ × (Fin (n - 1) → ℝ) => s.2 := measurable_snd
    have h2 : Measurable fun s : ℝ × (Fin (n - 1) → ℝ) => s.2 j0 :=
      measurable_pi_iff.mp h3 j0
    exact (h1.add h2).prodMk h3

/-- `shearProdEquiv j0` preserves Lebesgue measure on `ℝ × (Fin (n - 1) → ℝ)`. -/
lemma volume_preserving_shearProdEquiv {n : ℕ} (j0 : Fin (n - 1)) :
    MeasurePreserving (shearProdEquiv j0) volume volume := by
  refine ⟨(shearProdEquiv j0).measurable, ?_⟩
  ext s hs
  rw [Measure.map_apply (shearProdEquiv j0).measurable hs, Measure.volume_eq_prod,
    Measure.prod_apply_symm ((shearProdEquiv j0).measurable hs), Measure.prod_apply_symm hs]
  refine lintegral_congr fun x => ?_
  have hpre : (fun p : ℝ => (p, x)) ⁻¹' (shearProdEquiv j0 ⁻¹' s) =
      (fun p : ℝ => p - x j0) ⁻¹' ((fun p : ℝ => (p, x)) ⁻¹' s) := rfl
  show volume ((fun p : ℝ => (p, x)) ⁻¹' (shearProdEquiv j0 ⁻¹' s)) =
    volume ((fun p : ℝ => (p, x)) ⁻¹' s)
  rw [hpre]
  exact (measurePreserving_sub_right volume (x j0)).measure_preimage
    (measurable_prodMk_right hs).nullMeasurableSet

/-- Combined volume-preserving shear `(p, x) ↦ q` sending `(p, p • y) ↦ p • liftSection k y`. -/
public noncomputable def sectorShearEquiv {n : ℕ} (hn : 2 ≤ n) (k : Fin n) :
    (ℝ × (Fin (n - 1) → ℝ)) ≃ᵐ (Fin n → ℝ) :=
  let d := n - 1
  have hnd : n = d + 1 := by omega
  let e_fin : Fin n ≃ Fin (d + 1) := finCongr hnd
  let k_next : Fin (d + 1) := e_fin (cycNext k)
  let j0 : Fin d := unomitIdx (cycNext k) k (cycNext_ne_self hn k)
  (shearProdEquiv j0).trans
    ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) => ℝ) k_next).symm.trans
      (MeasurableEquiv.piCongrLeft (fun _ => ℝ) e_fin.symm))

/-- `sectorShearEquiv` preserves Lebesgue measure. -/
public lemma volume_preserving_sectorShearEquiv {n : ℕ} (hn : 2 ≤ n) (k : Fin n) :
    MeasurePreserving (sectorShearEquiv hn k) volume volume := by
  let d := n - 1
  have hnd : n = d + 1 := by omega
  let e_fin : Fin n ≃ Fin (d + 1) := finCongr hnd
  let k_next : Fin (d + 1) := e_fin (cycNext k)
  let j0 : Fin d := unomitIdx (cycNext k) k (cycNext_ne_self hn k)
  have h1 := volume_preserving_shearProdEquiv (n := n) j0
  have h2 :=
    (MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (d + 1) => ℝ) k_next).symm _
  have h3 := MeasureTheory.volume_measurePreserving_piCongrLeft (fun _ : Fin n => ℝ) e_fin.symm
  exact h3.comp (h2.comp h1)

/-- Coordinates of `sectorShearEquiv hn k s`: the entry at `cycNext k` is `s.1 - s.2 j_k`, and
every other entry is the matching entry of `s.2`. -/
public lemma sectorShearEquiv_apply {n : ℕ} (hn : 2 ≤ n) (k : Fin n) (s : ℝ × (Fin (n - 1) → ℝ))
    (i : Fin n) :
    sectorShearEquiv hn k s i =
      if hi : i = cycNext k then
        s.1 - s.2 (unomitIdx (cycNext k) k (cycNext_ne_self hn k))
      else s.2 (unomitIdx (cycNext k) i hi) := by
  let d := n - 1
  have hnd : n = d + 1 := by omega
  let e_fin : Fin n ≃ Fin (d + 1) := finCongr hnd
  let k_next : Fin (d + 1) := e_fin (cycNext k)
  let j0 : Fin d := unomitIdx (cycNext k) k (cycNext_ne_self hn k)
  let f : Fin (d + 1) → ℝ := Fin.insertNth (α := fun _ => ℝ) k_next (s.1 - s.2 j0) s.2
  have hval : sectorShearEquiv hn k s i = f (e_fin i) := by
    have h := Equiv.piCongrLeft_apply_apply (P := fun _ : Fin n => ℝ) (e := e_fin.symm) f
      (e_fin i)
    rw [Equiv.symm_apply_apply] at h
    exact h
  rw [hval]
  by_cases hi : i = cycNext k
  · rw [dif_pos hi]
    have hk : e_fin i = k_next := congrArg e_fin hi
    rw [hk]
    exact Fin.insertNth_apply_same (α := fun _ => ℝ) k_next (s.1 - s.2 j0) s.2
  · rw [dif_neg hi]
    set j : Fin d := unomitIdx (cycNext k) i hi
    have hsucc : k_next.succAbove j = e_fin i := by
      have h1 : omitIdx k_next j = k_next.succAbove j := omitIdx_eq_succAbove k_next j
      have h2 : (omitIdx k_next j).val = (omitIdx (cycNext k) j).val := by
        have hk := (cycNext k).isLt; have hj := j.isLt
        unfold omitIdx
        have hkn : k_next.val = (cycNext k).val := rfl
        split_ifs <;> dsimp only at * <;> omega
      have h3 : (omitIdx (cycNext k) j).val = i.val :=
        congrArg Fin.val (omitIdx_unomitIdx (cycNext k) hi)
      apply Fin.ext
      change (k_next.succAbove j).val = (e_fin i).val
      rw [← h1, h2, h3]; rfl
    rw [← hsucc]
    exact Fin.insertNth_apply_succAbove (α := fun _ => ℝ) k_next (s.1 - s.2 j0) s.2 j

/-- Explicit formula for `sectorShearEquiv hn k (p, p • y) = p • liftSection k y`. -/
public lemma sectorShearEquiv_smul {n : ℕ} (hn : 2 ≤ n) (k : Fin n) (p : ℝ) (y : Fin (n - 1) → ℝ) :
    sectorShearEquiv hn k (p, p • y) = p • liftSection k y := by
  ext i
  rw [sectorShearEquiv_apply, Pi.smul_apply, smul_eq_mul]
  by_cases hi : i = cycNext k
  · rw [dif_pos hi, hi, liftSection_apply_cycNext hn k y]
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  · rw [dif_neg hi]
    show p * y (unomitIdx (cycNext k) i hi) = p * liftSection k y i
    unfold liftSection
    rw [dif_neg hi]

/-- `sectorShearEquiv hn k (p, x)` has `edgeSum ... k = p`. -/
public lemma sectorShearEquiv_edgeSum_k {n : ℕ} (hn : 2 ≤ n) (k : Fin n) (p : ℝ) (x : Fin (n - 1) → ℝ) :
    edgeSum (sectorShearEquiv hn k (p, x)) k = p := by
  unfold edgeSum
  rw [sectorShearEquiv_apply hn k (p, x) k, sectorShearEquiv_apply hn k (p, x) (cycNext k),
    dif_neg (cycNext_ne_self hn k), dif_pos rfl]
  show x _ + (p - x _) = p
  ring

/-- Membership characterization: for `p > 0`, `p • liftSection k y ∈ radialSector n k ↔ y ∈ sectionPolytope n k`. -/
public lemma smul_liftSection_mem_radialSector_iff {n : ℕ} (hn : 2 ≤ n) (k : Fin n)
    {p : ℝ} (hp : 0 < p) (y : Fin (n - 1) → ℝ) :
    p • liftSection k y ∈ radialSector n k ↔ y ∈ sectionPolytope n k := by
  have hedge_smul : ∀ i : Fin n, edgeSum (p • liftSection k y) i = p * edgeSum (liftSection k y) i :=
    fun i => by unfold edgeSum; simp [mul_add]
  simp only [radialSector, sectionPolytope, Set.mem_ofPred_eq, Pi.smul_apply, smul_eq_mul,
    hedge_smul, liftSection_edgeSum_self hn k y, mul_one]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨fun i => nonneg_of_mul_nonneg_right (h1 i) hp,
      fun i => le_of_mul_le_mul_left (by linarith [h2 i]) hp⟩
  · rintro ⟨h1, h2⟩
    exact ⟨fun i => mul_nonneg hp.le (h1 i),
      fun i => by nlinarith [h2 i]⟩

/-- Exact cone change-of-variables identity on `radialSector n k`:
`∫ q in Q_k, Φ q = ∫ p in (0, ∞), p^{n-1} ∫ y in P_k, Φ (p • liftSection k y)`. -/
public lemma integral_radialSector_eq_cone {n : ℕ} (hn : 2 ≤ n) (k : Fin n)
    {Φ : (Fin n → ℝ) → ℝ} (hΦ : IntegrableOn Φ (radialSector n k)) :
    (∫ q in radialSector n k, Φ q) =
      ∫ p in Set.Ioi (0 : ℝ), p ^ (n - 1) *
        ∫ y in sectionPolytope n k, Φ (p • liftSection k y) := by
  let S := sectorShearEquiv hn k
  have hS_mp := volume_preserving_sectorShearEquiv hn k
  have hΦ_ind : Integrable ((radialSector n k).indicator Φ) volume :=
    (integrable_indicator_iff (measurableSet_radialSector n k)).mpr hΦ
  rw [← integral_indicator (measurableSet_radialSector n k)]
  rw [← hS_mp.integral_comp' (g := (radialSector n k).indicator Φ)]
  have hcomp_int : Integrable (fun s : ℝ × (Fin (n - 1) → ℝ) =>
      (radialSector n k).indicator Φ (S s)) volume :=
    hS_mp.integrable_comp_emb S.measurableEmbedding |>.mpr hΦ_ind
  rw [Measure.volume_eq_prod, MeasureTheory.integral_prod _ hcomp_int]
  have hzero_neg : ∀ p : ℝ, p ≤ 0 →
      (∫ x : Fin (n - 1) → ℝ, (radialSector n k).indicator Φ (S (p, x))) = 0 := by
    intro p hp
    by_cases hlt : p < 0
    · refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun x => ?_)
      have hnot : S (p, x) ∉ radialSector n k := by
        intro hmem
        have hnn : 0 ≤ edgeSum (S (p, x)) k := add_nonneg (hmem.1 k) (hmem.1 (cycNext k))
        rw [sectorShearEquiv_edgeSum_k hn k p x] at hnn
        linarith
      exact Set.indicator_of_notMem hnot _
    · have hp0 : p = 0 := le_antisymm hp (not_lt.mp hlt)
      subst hp0
      have hnull : ∀ᵐ x : Fin (n - 1) → ℝ ∂volume, S (0, x) ∉ radialSector n k := by
        -- On `Q_k`, `edgeSum q k = 0` forces `q k = 0` and `q (cycNext k) = 0`,
        -- hence `x j0 = 0`, which is a proper hyperplane of measure zero.
        let j0 : Fin (n - 1) := unomitIdx (cycNext k) k (cycNext_ne_self hn k)
        let L : (Fin (n - 1) → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj j0
        have hker_ne : LinearMap.ker L ≠ ⊤ := by
          intro htop
          have hmem : Pi.single j0 (1 : ℝ) ∈ LinearMap.ker L := by rw [htop]; trivial
          simp [L] at hmem
        have hae : ∀ᵐ x ∂volume, x ∉ (LinearMap.ker L : Set (Fin (n - 1) → ℝ)) :=
          compl_mem_ae_iff.mpr (Measure.addHaar_submodule volume _ hker_ne)
        filter_upwards [hae] with x hx hmem
        have hsum0 : edgeSum (S (0, x)) k = 0 := sectorShearEquiv_edgeSum_k hn k 0 x
        unfold edgeSum at hsum0
        have hqk0 : S (0, x) k = 0 := by linarith [hmem.1 k, hmem.1 (cycNext k)]
        -- Check `S (0, x) k = x j0`:
        have hSk : S (0, x) k = x j0 := by
          have h := sectorShearEquiv_apply hn k (0, x) k
          rw [dif_neg (cycNext_ne_self hn k)] at h
          exact h
        rw [hSk] at hqk0
        exact hx hqk0
      refine integral_eq_zero_of_ae ?_
      filter_upwards [hnull] with x hx
      exact Set.indicator_of_notMem hx _
  have houter_int : Integrable (fun p : ℝ =>
      ∫ x : Fin (n - 1) → ℝ, (radialSector n k).indicator Φ (S (p, x))) volume :=
    hcomp_int.integral_prod_left
  have hsplit := integral_add_compl (s := Set.Ioi (0 : ℝ)) measurableSet_Ioi houter_int
  have hcompl_zero : (∫ p in (Set.Ioi (0 : ℝ))ᶜ,
      ∫ x : Fin (n - 1) → ℝ, (radialSector n k).indicator Φ (S (p, x))) = 0 := by
    rw [Set.compl_Ioi]
    exact setIntegral_eq_zero_of_forall_eq_zero fun p hp => hzero_neg p hp
  rw [hcompl_zero, add_zero] at hsplit
  rw [← hsplit]
  refine setIntegral_congr_fun measurableSet_Ioi fun p hp => ?_
  rw [integral_comp_smul_fin hp (fun x => (radialSector n k).indicator Φ (S (p, x)))]
  congr 1
  rw [← integral_indicator (measurableSet_sectionPolytope n k)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  show (radialSector n k).indicator Φ (sectorShearEquiv hn k (p, p • y)) =
    (sectionPolytope n k).indicator (fun y => Φ (p • liftSection k y)) y
  rw [sectorShearEquiv_smul hn k p y]
  by_cases hy : y ∈ sectionPolytope n k
  · rw [Set.indicator_of_mem hy,
      Set.indicator_of_mem ((smul_liftSection_mem_radialSector_iff hn k hp y).mpr hy)]
  · rw [Set.indicator_of_notMem hy,
      Set.indicator_of_notMem (fun h => hy ((smul_liftSection_mem_radialSector_iff hn k hp y).mp h))]

/-! ### Part 4: Pointwise Limit of `oddG` and Dominated Convergence (Eqs. (5)–(6)) -/

/-- `|sincFun x ^ 2 - 1| ≤ x ^ 2` for every `x : ℝ`. -/
public lemma abs_sincFun_sq_sub_one_le (x : ℝ) : |sincFun x ^ 2 - 1| ≤ x ^ 2 := by
  by_cases hx : x = 0
  · subst hx; simp [sincFun]
  · unfold sincFun
    rw [if_neg hx, div_pow]
    have hx2 : 0 < x ^ 2 := sq_pos_of_ne_zero hx
    have hdiff : Real.sin x ^ 2 / x ^ 2 - 1 = (Real.sin x ^ 2 - x ^ 2) / x ^ 2 := by
      field_simp [hx]
    rw [hdiff, abs_div, abs_of_pos hx2]
    have hbd := abs_sin_sq_sub_sq_le x
    rw [div_le_iff₀ hx2]
    calc |Real.sin x ^ 2 - x ^ 2| ≤ x ^ 4 := hbd
      _ = x ^ 2 * x ^ 2 := by ring

/-- A property holding almost everywhere in the second factor holds almost everywhere on the
product. -/
lemma ae_prod_of_ae_snd' {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [SFinite ν] {p : β → Prop} (h : ∀ᵐ y ∂ν, p y) :
    ∀ᵐ s ∂μ.prod ν, p s.2 :=
  Measure.quasiMeasurePreserving_snd.ae h

/-- Pointwise limit `oddG n m (h_t) → π^{(n-1)/2} e^m e^{-e^{2m}}` as `h_t → 0` (odd `n ≥ 3`). -/
lemma tendsto_oddG_of_tendsto_zero {n : ℕ} (hn : 3 ≤ n) (hodd : Odd n) (m : ℝ)
    {h_seq : ℝ → Fin (n - 1) → ℝ}
    (hh_bound : ∀ᶠ L in atTop, ∀ j : Fin (n - 1), 0 ≤ h_seq L j ∧ h_seq L j ≤ 1)
    (hh_zero : ∀ j : Fin (n - 1), Tendsto (fun L => h_seq L j) atTop (nhds 0)) :
    Tendsto (fun L => oddG n m (h_seq L)) atTop
      (nhds (Real.pi ^ (((n : ℝ) - 1) / 2) * Real.exp m * Real.exp (-Real.exp (2 * m)))) := by
  set v : ℝ := Real.exp m
  have hv : 0 < v := Real.exp_pos m
  have hd_cast : (((n - 1) : ℕ) : ℝ) = (n : ℝ) - 1 := by
    have : 1 ≤ n := by omega
    rw [Nat.cast_sub this, Nat.cast_one]
  -- Evaluate the limiting Gaussian integral at `h = 0`.
  have hlim_int : (∫ w : Fin (n - 1) → ℝ, Real.exp (-(∑ j : Fin (n - 1), w j ^ 2) - v ^ 2)) =
      Real.pi ^ (((n : ℝ) - 1) / 2) * Real.exp (-Real.exp (2 * m)) := by
    have hfac : ∀ w : Fin (n - 1) → ℝ,
        Real.exp (-(∑ j : Fin (n - 1), w j ^ 2) - v ^ 2) =
          Real.exp (-v ^ 2) * Real.exp (-1 * ∑ j : Fin (n - 1), w j ^ 2) := fun w => by
      rw [← Real.exp_add]; congr 1; ring
    simp_rw [hfac]
    rw [integral_const_mul, integral_pi_exp_neg_mul_sum_sq (n - 1) (by norm_num : (0 : ℝ) < 1)]
    have hv2 : v ^ 2 = Real.exp (2 * m) := by
      simp only [v, ← Real.exp_nat_mul, Nat.cast_ofNat]
    rw [div_one, Real.sqrt_eq_rpow, ← Real.rpow_natCast (Real.pi ^ (1 / 2 : ℝ)) (n - 1),
      ← Real.rpow_mul Real.pi_nonneg, hd_cast, hv2, mul_comm (Real.exp _) _]
    congr 2
    ring
  -- Show `angInt n (n - 1) v (h_seq L) → ∫ w, exp(-∑ w_j^2 - v^2)` via dominated convergence.
  have hang_tendsto : Tendsto (fun L => angInt n (n - 1) v (h_seq L)) atTop
      (nhds (Real.pi ^ (((n : ℝ) - 1) / 2) * Real.exp (-Real.exp (2 * m)))) := by
    rw [← hlim_int]
    have hrew : ∀ L : ℝ, angInt n (n - 1) v (h_seq L) =
        ∫ w : Fin (n - 1) → ℝ, (angBox (n - 1) v (h_seq L)).indicator
          (fun w => Real.exp (-angPot n (n - 1) v (h_seq L) w)) w := fun L => by
      unfold angInt
      rw [integral_indicator (measurableSet_angBox (n - 1) v (h_seq L))]
    simp_rw [hrew]
    refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
      (fun w : Fin (n - 1) → ℝ => Real.exp (-(2 / Real.pi ^ 2) * ∑ j : Fin (n - 1), w j ^ 2))
      ?_ ?_ (integrable_pi_exp_neg_mul_sum_sq (n - 1) (by positivity)) ?_
    · refine Filter.Eventually.of_forall fun L => ?_
      exact ((measurable_angPot n (n - 1) v (h_seq L)).neg.exp.indicator
        (measurableSet_angBox (n - 1) v (h_seq L))).aestronglyMeasurable
    · filter_upwards [hh_bound] with L hLb
      refine Filter.Eventually.of_forall fun w => ?_
      by_cases hw : w ∈ angBox (n - 1) v (h_seq L)
      · rw [Set.indicator_of_mem hw, Real.norm_of_nonneg (Real.exp_nonneg _)]
        refine Real.exp_le_exp.mpr ?_
        have hpot := angPot_odd_ge (n := n) hodd (by omega : 1 ≤ n - 1) hv hLb hw
        have hv2 : (0 : ℝ) ≤ 1 / (8 * ((n - 1 : ℕ) : ℝ)) * v ^ 2 := by positivity
        linarith
      · rw [Set.indicator_of_notMem hw, norm_zero]
        exact Real.exp_nonneg _
    · refine Filter.Eventually.of_forall fun w => ?_
      -- Eventually `w ∈ angBox (n - 1) v (h_seq L)` since `h_seq L j → 0`.
      have hmem_ev : ∀ᶠ L in atTop, w ∈ angBox (n - 1) v (h_seq L) := by
        have h_all : ∀ j : Fin (n - 1), ∀ᶠ L in atTop, |h_seq L j * w j| ≤ Real.pi * v / 2 := by
          intro j
          have ht0 : Tendsto (fun L => |h_seq L j * w j|) atTop (nhds 0) := by
            have := ((hh_zero j).mul_const (w j)).abs
            simpa using this
          exact (ht0.eventually (ge_mem_nhds (by positivity : (0 : ℝ) < Real.pi * v / 2)))
        exact Filter.eventually_all.mpr h_all
      -- Pointwise limit of `angPot n (n - 1) v (h_seq L) w`.
      have hpot_lim : Tendsto (fun L => angPot n (n - 1) v (h_seq L) w) atTop
          (nhds ((∑ j : Fin (n - 1), w j ^ 2) + v ^ 2)) := by
        unfold angPot
        refine Tendsto.add ?_ ?_
        · refine tendsto_finset_sum _ fun j _ => ?_
          have harg0 : Tendsto (fun L => h_seq L j * w j / v) atTop (nhds 0) := by
            simpa using ((hh_zero j).mul_const (w j)).div_const v
          have hsinc1 : Tendsto (fun L => sincFun (h_seq L j * w j / v) ^ 2) atTop (nhds 1) := by
            rw [Metric.tendsto_nhds]
            intro ε hε
            have hsq0 : Tendsto (fun L => (h_seq L j * w j / v) ^ 2) atTop (nhds 0) := by
              simpa using harg0.pow 2
            filter_upwards [hsq0.eventually (gt_mem_nhds hε)] with L hL
            rw [Real.dist_eq]
            exact lt_of_le_of_lt (abs_sincFun_sq_sub_one_le _) hL
          simpa using tendsto_const_nhds.mul hsinc1
        · have hsum0 : Tendsto (fun L => ∑ j : Fin (n - 1), h_seq L j * w j / v) atTop (nhds 0) := by
            simpa using tendsto_finset_sum (Finset.univ : Finset (Fin (n - 1))) fun j _ =>
              ((hh_zero j).mul_const (w j)).div_const v
          have hct_eq : ∀ x : ℝ, closingTrig n x = (Real.cos x) ^ 2 := fun x => by
            unfold closingTrig
            rw [if_neg (Nat.not_even_iff_odd.mpr hodd)]
          simp_rw [hct_eq]
          have hcos1 : Tendsto (fun L => (Real.cos (∑ j : Fin (n - 1), h_seq L j * w j / v)) ^ 2)
              atTop (nhds 1) := by
            have := (Real.continuous_cos.tendsto 0 |>.comp hsum0).pow 2
            simpa using this
          simpa using tendsto_const_nhds.mul hcos1
      have hexp_lim : Tendsto (fun L => Real.exp (-angPot n (n - 1) v (h_seq L) w)) atTop
          (nhds (Real.exp (-(∑ j : Fin (n - 1), w j ^ 2) - v ^ 2))) := by
        have h1 := (Real.continuous_exp.tendsto _).comp hpot_lim.neg
        have h2 : -((∑ j : Fin (n - 1), w j ^ 2) + v ^ 2) =
            -(∑ j : Fin (n - 1), w j ^ 2) - v ^ 2 := by ring
        rw [h2] at h1
        exact h1
      refine hexp_lim.congr' ?_
      filter_upwards [hmem_ev] with L hL
      exact (Set.indicator_of_mem hL
        (fun w => Real.exp (-angPot n (n - 1) v (h_seq L) w))).symm
  have hmul := (tendsto_const_nhds (x := Real.exp m)).mul hang_tendsto
  have hlim : Real.exp m * (Real.pi ^ (((n : ℝ) - 1) / 2) * Real.exp (-Real.exp (2 * m))) =
      Real.pi ^ (((n : ℝ) - 1) / 2) * Real.exp m * Real.exp (-Real.exp (2 * m)) := by ring
  rw [hlim] at hmul
  exact hmul

/-- `closingTrig n` is measurable on `ℝ`. -/
public lemma measurable_closingTrig (n : ℕ) : Measurable (closingTrig n) := by
  unfold closingTrig
  split_ifs <;> fun_prop

/-- Joint measurability of `(v, h) ↦ angInt n d v h`. -/
public lemma measurable_angInt (n d : ℕ) :
    Measurable (fun p : ℝ × (Fin d → ℝ) => angInt n d p.1 p.2) := by
  have hbox_meas : MeasurableSet
      {x : (ℝ × (Fin d → ℝ)) × (Fin d → ℝ) |
        ∀ j : Fin d, |x.1.2 j * x.2 j| ≤ Real.pi * x.1.1 / 2} := by
    have heq : {x : (ℝ × (Fin d → ℝ)) × (Fin d → ℝ) |
        ∀ j : Fin d, |x.1.2 j * x.2 j| ≤ Real.pi * x.1.1 / 2} =
        ⋂ j : Fin d, {x | |x.1.2 j * x.2 j| ≤ Real.pi * x.1.1 / 2} := by
      ext x; simp
    rw [heq]
    exact MeasurableSet.iInter fun j =>
      (isClosed_le (by fun_prop) (by fun_prop)).measurableSet
  have hpot_meas : Measurable (fun x : (ℝ × (Fin d → ℝ)) × (Fin d → ℝ) =>
      angPot n d x.1.1 x.1.2 x.2) := by
    unfold angPot
    refine Measurable.add ?_ ?_
    · refine Finset.measurable_sum Finset.univ fun j _ => ?_
      have harg : Measurable (fun x : (ℝ × (Fin d → ℝ)) × (Fin d → ℝ) =>
          x.1.2 j * x.2 j / x.1.1) := by fun_prop
      exact ((by fun_prop : Measurable fun x : (ℝ × (Fin d → ℝ)) × (Fin d → ℝ) => x.2 j ^ 2).mul
        ((measurable_sincFun.comp harg).pow_const 2))
    · have hsum : Measurable (fun x : (ℝ × (Fin d → ℝ)) × (Fin d → ℝ) =>
          ∑ j : Fin d, x.1.2 j * x.2 j / x.1.1) :=
        Finset.measurable_sum Finset.univ fun j _ => by fun_prop
      exact ((by fun_prop : Measurable fun x : (ℝ × (Fin d → ℝ)) × (Fin d → ℝ) => x.1.1 ^ 2).mul
        ((measurable_closingTrig n).comp hsum))
  have hind_meas : Measurable (fun x : (ℝ × (Fin d → ℝ)) × (Fin d → ℝ) =>
      ({x : (ℝ × (Fin d → ℝ)) × (Fin d → ℝ) |
        ∀ j : Fin d, |x.1.2 j * x.2 j| ≤ Real.pi * x.1.1 / 2}).indicator
        (fun x => Real.exp (-angPot n d x.1.1 x.1.2 x.2)) x) :=
    (hpot_meas.neg.exp).indicator hbox_meas
  have hsm : StronglyMeasurable (fun p : ℝ × (Fin d → ℝ) =>
      ∫ w : Fin d → ℝ, ({x : (ℝ × (Fin d → ℝ)) × (Fin d → ℝ) |
        ∀ j : Fin d, |x.1.2 j * x.2 j| ≤ Real.pi * x.1.1 / 2}).indicator
        (fun x => Real.exp (-angPot n d x.1.1 x.1.2 x.2)) (p, w)) :=
    hind_meas.stronglyMeasurable.integral_prod_right
  have heq : (fun p : ℝ × (Fin d → ℝ) => angInt n d p.1 p.2) =
      (fun p : ℝ × (Fin d → ℝ) =>
        ∫ w : Fin d → ℝ, ({x : (ℝ × (Fin d → ℝ)) × (Fin d → ℝ) |
          ∀ j : Fin d, |x.1.2 j * x.2 j| ≤ Real.pi * x.1.1 / 2}).indicator
          (fun x => Real.exp (-angPot n d x.1.1 x.1.2 x.2)) (p, w)) := by
    ext p
    unfold angInt
    rw [← integral_indicator (measurableSet_angBox d p.1 p.2)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
    beta_reduce
    by_cases hw : w ∈ angBox d p.1 p.2
    · have hw' : (p, w) ∈ {x : (ℝ × (Fin d → ℝ)) × (Fin d → ℝ) |
          ∀ j : Fin d, |x.1.2 j * x.2 j| ≤ Real.pi * x.1.1 / 2} := hw
      rw [Set.indicator_of_mem hw, Set.indicator_of_mem hw']
    · have hw' : (p, w) ∉ {x : (ℝ × (Fin d → ℝ)) × (Fin d → ℝ) |
          ∀ j : Fin d, |x.1.2 j * x.2 j| ≤ Real.pi * x.1.1 / 2} := hw
      rw [Set.indicator_of_notMem hw, Set.indicator_of_notMem hw']
  rw [heq]
  exact hsm.measurable

/-- `exp(-c * edgeSum q k)` is integrable on `radialSector n k` for every `c > 0` and `n ≥ 1`. -/
public lemma integrableOn_exp_neg_mul_edgeSum_sector_s4 {n : ℕ} (hn : 1 ≤ n) (k : Fin n)
    {c : ℝ} (hc : 0 < c) :
    IntegrableOn (fun q : Fin n → ℝ => Real.exp (-c * edgeSum q k)) (radialSector n k) := by
  have hcn : (0 : ℝ) < 2 * c / (n : ℝ) := by positivity
  have hdom_orth : IntegrableOn (fun q : Fin n → ℝ =>
      Real.exp (-(2 * c / (n : ℝ)) * ∑ i : Fin n, q i))
      {q : Fin n → ℝ | ∀ i : Fin n, 0 ≤ q i} := by
    have hset : {q : Fin n → ℝ | ∀ i : Fin n, 0 ≤ q i} =
        Set.univ.pi fun _ : Fin n => Set.Ici (0 : ℝ) := by
      ext q; simp only [Set.mem_ofPred_eq, Set.mem_univ_pi, Set.mem_Ici]
    rw [IntegrableOn, hset, ← boxMeas_eq_volume_restrict]
    have hrew : (fun q : Fin n → ℝ => Real.exp (-(2 * c / (n : ℝ)) * ∑ i : Fin n, q i)) =
        (fun q : Fin n → ℝ => ∏ i : Fin n, Real.exp (-(2 * c / (n : ℝ)) * q i)) := by
      ext q; rw [Finset.mul_sum, Real.exp_sum]
    rw [hrew]
    have hind : ∀ (m : ℕ), Integrable (fun q : Fin m → ℝ =>
        ∏ i : Fin m, Real.exp (-(2 * c / (n : ℝ)) * q i)) (boxMeas (Set.Ici (0 : ℝ)) m) := by
      intro m
      induction m with
      | zero =>
          simp only [Finset.univ_eq_empty, Finset.prod_empty]
          have : IsFiniteMeasure (boxMeas (Set.Ici (0 : ℝ)) 0) := ⟨by simp [boxMeas]⟩
          exact integrable_const 1
      | succ r ihr =>
          have hmp := MeasureTheory.measurePreserving_piFinSuccAbove
            (fun _ : Fin (r + 1) => volume.restrict (Set.Ici (0 : ℝ))) 0
          have h1d : Integrable (fun x : ℝ => Real.exp (-(2 * c / (n : ℝ)) * x))
              (volume.restrict (Set.Ici (0 : ℝ))) := by
            rw [← Measure.restrict_congr_set Ioi_ae_eq_Ici]
            exact integrableOn_exp_neg_mul_Ioi_pos hcn
          have hc' := hmp.integrable_comp_emb
            (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (r + 1) => ℝ) 0).measurableEmbedding
            |>.mpr (h1d.mul_prod ihr)
          refine hc'.congr (Filter.Eventually.of_forall fun q => ?_)
          simp [Fin.prod_univ_succ, Fin.tail]
    exact hind n
  refine (hdom_orth.mono_set (fun q hq => hq.1)).mono'
    (by unfold edgeSum; fun_prop) ?_
  refine (ae_restrict_mem (measurableSet_radialSector n k)).mono fun q hq => ?_
  rw [Real.norm_of_nonneg (Real.exp_nonneg _), Real.exp_le_exp]
  have hsum_le : ∑ i : Fin n, edgeSum q i ≤ (n : ℝ) * edgeSum q k := by
    calc ∑ i : Fin n, edgeSum q i
        ≤ ∑ _i : Fin n, edgeSum q k := Finset.sum_le_sum fun i _ => hq.2 i
      _ = (n : ℝ) * edgeSum q k := by simp
  rw [sum_edgeSum q] at hsum_le
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hedge_ge : (2 / (n : ℝ)) * ∑ i : Fin n, q i ≤ edgeSum q k := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hn_pos]; linarith
  have hmul := mul_le_mul_of_nonneg_left hedge_ge hc.le
  have heq : c * ((2 / (n : ℝ)) * ∑ i : Fin n, q i) = (2 * c / (n : ℝ)) * ∑ i : Fin n, q i := by
    ring
  linarith

/-- Sector-wise limit of the rescaled integral in Eq. (5) as `L → +∞`. -/
lemma tendsto_sector_rescaled {n : ℕ} (hn : 3 ≤ n) (hodd : Odd n) (k : Fin n) :
    Tendsto
      (fun L : ℝ =>
        (Real.exp L / L ^ (n - 1)) *
          ∫ q in radialSector n k,
            Real.exp (-edgeSum q k) *
              angInt n (n - 1) (Real.exp (L - edgeSum q k)) (pathH k q))
      atTop
      (nhds (sectionVol n k * (Real.pi ^ ((n : ℝ) / 2) / 2))) := by
  set d := n - 1
  have hd_pos : 1 ≤ d := by omega
  have hd_cast : ((d : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  obtain ⟨c_ang, C_ang, hc_ang, hC_ang, hAng_bd⟩ := theorem_angular_bounds_odd n hn hodd
  obtain ⟨C0, hC0, hGbd⟩ := oddG_abs_le_exp_neg_abs hn hodd
  haveI : IsFiniteMeasure (volume.restrict (sectionPolytope n k)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact volume_sectionPolytope_lt_top n k⟩
  let h_par : ℝ → (Fin d → ℝ) → ℝ → Fin d → ℝ := fun L y m j =>
    Real.exp (-(L - m) * (1 - edgeSum (liftSection k y) (omitIdx k j)))
  let F : ℝ → ℝ × (Fin d → ℝ) → ℝ := fun L s =>
    if s.1 < L then (1 - s.1 / L) ^ d * oddG n s.1 (h_par L s.2 s.1) else 0
  have hF_meas : ∀ L : ℝ, Measurable (F L) := fun L => by
    unfold F oddG h_par
    refine Measurable.ite (measurable_fst (measurableSet_Iio (a := L))) ?_ measurable_const
    have hv : Measurable (fun s : ℝ × (Fin d → ℝ) => Real.exp s.1) := by fun_prop
    have hh : Measurable (fun s : ℝ × (Fin d → ℝ) =>
        fun j : Fin d => Real.exp (-(L - s.1) * (1 - edgeSum (liftSection k s.2) (omitIdx k j)))) := by
      refine measurable_pi_iff.mpr fun j => ?_
      have hc1 := continuous_liftSection k (omitIdx k j)
      have hc2 := continuous_liftSection k (cycNext (omitIdx k j))
      unfold edgeSum
      fun_prop
    have hang : Measurable (fun s : ℝ × (Fin d → ℝ) =>
        angInt n d (Real.exp s.1)
          (fun j : Fin d => Real.exp (-(L - s.1) * (1 - edgeSum (liftSection k s.2) (omitIdx k j))))) :=
      (measurable_angInt n d).comp (hv.prodMk hh)
    exact ((by fun_prop : Measurable fun s : ℝ × (Fin d → ℝ) => (1 - s.1 / L) ^ d).mul (hv.mul hang))
  -- Dominating function on `ℝ × sectionPolytope n k`.
  let D : ℝ × (Fin d → ℝ) → ℝ := fun s =>
    C0 * (2 * (d : ℝ)) ^ d * Real.exp (-(1 / 2 : ℝ) * |s.1|)
  have hD_int : Integrable D (volume.prod (volume.restrict (sectionPolytope n k))) := by
    have h1 : Integrable (fun m : ℝ => C0 * (2 * (d : ℝ)) ^ d * Real.exp (-(1 / 2 : ℝ) * |m|)) volume :=
      (integrable_exp_neg_mul_abs (by norm_num : (0 : ℝ) < 1 / 2)).const_mul _
    have h2 : Integrable (fun _ : Fin d → ℝ => (1 : ℝ)) (volume.restrict (sectionPolytope n k)) :=
      integrable_const 1
    simpa [D] using h1.mul_prod h2
  have hF_dom : ∀ L : ℝ, 1 ≤ L →
      ∀ᵐ s ∂volume.prod (volume.restrict (sectionPolytope n k)), ‖F L s‖ ≤ D s := by
    intro L hL1
    have hae_y : ∀ᵐ s ∂(volume : Measure ℝ).prod (volume.restrict (sectionPolytope n k)),
        s.2 ∈ sectionPolytope n k :=
      ae_prod_of_ae_snd' (ae_restrict_mem (measurableSet_sectionPolytope n k))
    filter_upwards [hae_y] with s hy
    simp only [F, D]
    by_cases hm : s.1 < L
    · rw [if_pos hm, Real.norm_eq_abs, abs_mul, abs_pow]
      have hL_pos : 0 < L := by linarith
      have h1m_nn : 0 ≤ 1 - s.1 / L := by
        have : s.1 / L < 1 := (div_lt_one hL_pos).mpr hm
        linarith
      have h1m_le : |1 - s.1 / L| ≤ 1 + |s.1| := by
        rw [abs_of_nonneg h1m_nn]
        have hdiv : -s.1 / L ≤ |s.1| := by
          have h1 : -s.1 ≤ |s.1| := neg_le_abs s.1
          have h2 : |s.1| / L ≤ |s.1| := div_le_self (abs_nonneg _) hL1
          have h3 : -s.1 / L ≤ |s.1| / L := div_le_div_of_nonneg_right h1 hL_pos.le
          linarith
        linarith [show 1 - s.1 / L = 1 + -s.1 / L by ring]
      have hpow_le : |1 - s.1 / L| ^ d ≤ (2 * (d : ℝ)) ^ d * Real.exp (|s.1| / 2) :=
        (pow_le_pow_left₀ (abs_nonneg _) h1m_le d).trans
          (one_add_pow_le_exp_half hd_pos (abs_nonneg s.1))
      have hh_bd : ∀ j : Fin d, 0 ≤ h_par L s.2 s.1 j ∧ h_par L s.2 s.1 j ≤ 1 := fun j => by
        refine ⟨Real.exp_nonneg _, Real.exp_le_one_iff.mpr ?_⟩
        have h1 : 0 ≤ 1 - edgeSum (liftSection k s.2) (omitIdx k j) := by
          linarith [hy.2 (omitIdx k j)]
        nlinarith
      have hG_le := hGbd s.1 (h_par L s.2 s.1) hh_bd
      calc |1 - s.1 / L| ^ d * |oddG n s.1 (h_par L s.2 s.1)|
          ≤ ((2 * (d : ℝ)) ^ d * Real.exp (|s.1| / 2)) * (C0 * Real.exp (-|s.1|)) :=
            mul_le_mul hpow_le hG_le (abs_nonneg _) (by positivity)
        _ = C0 * (2 * (d : ℝ)) ^ d * (Real.exp (|s.1| / 2) * Real.exp (-|s.1|)) := by ring
        _ = C0 * (2 * (d : ℝ)) ^ d * Real.exp (-(1 / 2 : ℝ) * |s.1|) := by
            rw [← Real.exp_add]; congr 2; ring
    · rw [if_neg hm, norm_zero]
      positivity
  -- Identity for all `L ≥ 1`: the LHS equals `∫ s, F L s ∂volume.prod (volume.restrict P_k)`.
  have hLHS_eq : ∀ᶠ L : ℝ in atTop,
      (Real.exp L / L ^ d) *
        (∫ q in radialSector n k,
          Real.exp (-edgeSum q k) *
            angInt n d (Real.exp (L - edgeSum q k)) (pathH k q)) =
      ∫ s : ℝ × (Fin d → ℝ), F L s
        ∂(volume.prod (volume.restrict (sectionPolytope n k))) := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with L hL1
    have hL_pos : 0 < L := by linarith
    have hq_meas : Measurable (fun q : Fin n → ℝ =>
        Real.exp (-edgeSum q k) * angInt n d (Real.exp (L - edgeSum q k)) (pathH k q)) := by
      have hv : Measurable (fun q : Fin n → ℝ => Real.exp (L - edgeSum q k)) := by
        unfold edgeSum; fun_prop
      have hh : Measurable (fun q : Fin n → ℝ => pathH k q) := by
        refine measurable_pi_iff.mpr fun j => ?_
        unfold pathH edgeSum; fun_prop
      exact (by unfold edgeSum; fun_prop : Measurable fun q : Fin n → ℝ =>
        Real.exp (-edgeSum q k)).mul ((measurable_angInt n d).comp (hv.prodMk hh))
    have hq_int : IntegrableOn (fun q : Fin n → ℝ =>
        Real.exp (-edgeSum q k) * angInt n d (Real.exp (L - edgeSum q k)) (pathH k q))
        (radialSector n k) := by
      have hdom := (integrableOn_exp_neg_mul_edgeSum_sector_s4 (by omega : 1 ≤ n) k
        (by norm_num : (0 : ℝ) < 1)).const_mul C_ang
      refine hdom.mono' hq_meas.aestronglyMeasurable ?_
      refine (ae_restrict_mem (measurableSet_radialSector n k)).mono fun q hq => ?_
      rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_nonneg _) (angInt_nonneg _ _ _ _))]
      have hph : ∀ j : Fin d, 0 ≤ pathH k q j ∧ pathH k q j ≤ 1 := fun j =>
        ⟨Real.exp_nonneg _, Real.exp_le_one_iff.mpr (by linarith [hq.2 (omitIdx k j)])⟩
      have hbd := hAng_bd (Real.exp (L - edgeSum q k)) (Real.exp_pos _) (pathH k q) hph
      have hexp1 : Real.exp (-c_ang * Real.exp (L - edgeSum q k) ^ 2) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg (Real.exp (L - edgeSum q k))])
      have hbd' : angInt n d (Real.exp (L - edgeSum q k)) (pathH k q) ≤ C_ang :=
        hbd.trans (by nlinarith)
      have := mul_le_mul_of_nonneg_left hbd' (Real.exp_nonneg (-edgeSum q k))
      simpa [neg_mul, one_mul, mul_comm] using this
    rw [integral_radialSector_eq_cone (by omega : 2 ≤ n) k hq_int]
    rw [← integral_const_mul]
    have hstep1 : ∀ p ∈ Set.Ioi (0 : ℝ),
        (Real.exp L / L ^ d) *
          (p ^ d * ∫ y in sectionPolytope n k,
            Real.exp (-edgeSum (p • liftSection k y) k) *
              angInt n d (Real.exp (L - edgeSum (p • liftSection k y) k))
                (pathH k (p • liftSection k y))) =
        ∫ y in sectionPolytope n k,
          (p / L) ^ d * oddG n (L - p) (h_par L y (L - p)) := by
      intro p hp
      rw [← integral_const_mul, ← integral_const_mul]
      refine setIntegral_congr_fun (measurableSet_sectionPolytope n k) fun y _ => ?_
      have hedge_k : edgeSum (p • liftSection k y) k = p := by
        unfold edgeSum
        simp only [Pi.smul_apply, smul_eq_mul, ← mul_add]
        have h1 := liftSection_edgeSum_self (by omega : 2 ≤ n) k y
        unfold edgeSum at h1
        rw [h1, mul_one]
      have hpath : pathH k (p • liftSection k y) = h_par L y (L - p) := by
        ext j
        unfold pathH h_par
        rw [hedge_k]
        have hedge_j : edgeSum (p • liftSection k y) (omitIdx k j) =
            p * edgeSum (liftSection k y) (omitIdx k j) := by
          unfold edgeSum; simp [mul_add]
        rw [hedge_j]
        congr 1; ring
      rw [hedge_k, hpath]
      unfold oddG
      have hexp_sub : Real.exp L * Real.exp (-p) = Real.exp (L - p) := by
        rw [← Real.exp_add, sub_eq_add_neg]
      rw [div_pow]
      calc Real.exp L / L ^ d * (p ^ d * (Real.exp (-p) * angInt n d (Real.exp (L - p)) (h_par L y (L - p))))
          = (p ^ d / L ^ d) * ((Real.exp L * Real.exp (-p)) *
              angInt n d (Real.exp (L - p)) (h_par L y (L - p))) := by ring
        _ = p ^ d / L ^ d * (Real.exp (L - p) * angInt n d (Real.exp (L - p)) (h_par L y (L - p))) := by
            rw [hexp_sub]
    rw [setIntegral_congr_fun measurableSet_Ioi hstep1]
    -- Change of variable `m = L - p` (`p = L - m`), mapping `Ioi 0` to `Iio L`.
    have hmp_sub : MeasurePreserving (fun m : ℝ => L - m) volume volume :=
      Measure.measurePreserving_sub_left volume L
    have hpre_Ioi : (fun m : ℝ => L - m) ⁻¹' Set.Ioi (0 : ℝ) = Set.Iio L := by
      ext m; simp [sub_pos]
    have hcov_m := hmp_sub.setIntegral_preimage_emb
      (Homeomorph.subLeft L).measurableEmbedding
      (fun p : ℝ => ∫ y in sectionPolytope n k,
        (p / L) ^ d * oddG n (L - p) (h_par L y (L - p)))
      (Set.Ioi (0 : ℝ))
    rw [hpre_Ioi] at hcov_m
    rw [← hcov_m]
    have hF_int : Integrable (F L) (volume.prod (volume.restrict (sectionPolytope n k))) :=
      hD_int.mono' (hF_meas L).aestronglyMeasurable (hF_dom L hL1)
    rw [MeasureTheory.integral_prod (F L) hF_int]
    rw [← integral_indicator measurableSet_Iio]
    refine integral_congr_ae (Filter.Eventually.of_forall fun m => ?_)
    by_cases hm : m < L
    · rw [Set.indicator_of_mem (show m ∈ Set.Iio L from hm)]
      refine setIntegral_congr_fun (measurableSet_sectionPolytope n k) fun y _ => ?_
      simp only [F, hm, ↓reduceIte, sub_sub_cancel]
      have hdiv : (L - m) / L = 1 - m / L := by field_simp [hL_pos.ne']
      rw [hdiv]
    · rw [Set.indicator_of_notMem (show m ∉ Set.Iio L from hm)]
      symm
      refine setIntegral_eq_zero_of_forall_eq_zero fun y _ => ?_
      simp only [F, hm, ↓reduceIte]
  -- Pointwise limit of `F L` for a.e. `(m, y)`.
  let Flim : ℝ × (Fin d → ℝ) → ℝ := fun s =>
    Real.pi ^ (((n : ℝ) - 1) / 2) * Real.exp s.1 * Real.exp (-Real.exp (2 * s.1))
  have hF_lim : ∀ᵐ s ∂volume.prod (volume.restrict (sectionPolytope n k)),
      Tendsto (fun L => F L s) atTop (nhds (Flim s)) := by
    have hae_strict := ae_prod_of_ae_snd' (μ := (volume : Measure ℝ))
      (ν := (volume : Measure (Fin (n - 1) → ℝ)).restrict (sectionPolytope n k))
      (ae_strict_edgeSum_sectionPolytope hn k)
    have hae_mem := ae_prod_of_ae_snd' (μ := (volume : Measure ℝ))
      (ν := (volume : Measure (Fin (n - 1) → ℝ)).restrict (sectionPolytope n k))
      (ae_restrict_mem (measurableSet_sectionPolytope n k))
    filter_upwards [hae_strict, hae_mem] with s hstrict hy
    have h1m_lim : Tendsto (fun L : ℝ => (1 - s.1 / L) ^ d) atTop (nhds 1) := by
      have hdiv0 : Tendsto (fun L : ℝ => s.1 / L) atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop tendsto_id
      have hsub1 : Tendsto (fun L : ℝ => 1 - s.1 / L) atTop (nhds (1 - 0)) :=
        tendsto_const_nhds.sub hdiv0
      simpa using hsub1.pow d
    have hG_lim : Tendsto (fun L : ℝ => oddG n s.1 (h_par L s.2 s.1)) atTop (nhds (Flim s)) := by
      refine tendsto_oddG_of_tendsto_zero hn hodd s.1 ?_ ?_
      · filter_upwards [eventually_ge_atTop (s.1 + 1)] with L hL j
        refine ⟨Real.exp_nonneg _, Real.exp_le_one_iff.mpr ?_⟩
        have hδ : 0 ≤ 1 - edgeSum (liftSection k s.2) (omitIdx k j) := by
          linarith [hy.2 (omitIdx k j)]
        nlinarith
      · intro j
        have hδ : 0 < 1 - edgeSum (liftSection k s.2) (omitIdx k j) := by
          linarith [hstrict j]
        have harg : Tendsto (fun L : ℝ => -(L - s.1) * (1 - edgeSum (liftSection k s.2) (omitIdx k j)))
            atTop atBot := by
          have h1 : Tendsto (fun L : ℝ => L - s.1) atTop atTop :=
            tendsto_atTop_add_const_right _ (-s.1) tendsto_id
          have h2 : Tendsto (fun L : ℝ => (L - s.1) * (1 - edgeSum (liftSection k s.2) (omitIdx k j)))
              atTop atTop := h1.atTop_mul_const hδ
          have h3 := tendsto_neg_atTop_atBot.comp h2
          refine h3.congr fun L => ?_
          show -((L - s.1) * (1 - edgeSum (liftSection k s.2) (omitIdx k j))) =
            -(L - s.1) * (1 - edgeSum (liftSection k s.2) (omitIdx k j))
          ring
        exact Real.tendsto_exp_atBot.comp harg
    have hprod_lim : Tendsto (fun L : ℝ => (1 - s.1 / L) ^ d * oddG n s.1 (h_par L s.2 s.1))
        atTop (nhds (Flim s)) := by
      simpa using h1m_lim.mul hG_lim
    refine hprod_lim.congr' ?_
    filter_upwards [eventually_gt_atTop s.1] with L hL
    simp only [F, hL, ↓reduceIte]
  -- Evaluate the limiting integral over `ℝ × sectionPolytope n k`.
  have hlim_val : (∫ s : ℝ × (Fin d → ℝ), Flim s
        ∂(volume.prod (volume.restrict (sectionPolytope n k)))) =
      sectionVol n k * (Real.pi ^ ((n : ℝ) / 2) / 2) := by
    have hFlim_int : Integrable Flim (volume.prod (volume.restrict (sectionPolytope n k))) := by
      have h1 : Integrable (fun m : ℝ =>
          Real.pi ^ (((n : ℝ) - 1) / 2) * (Real.exp m * Real.exp (-Real.exp (2 * m)))) volume := by
        refine ((integrable_exp_neg_mul_abs (by norm_num : (0 : ℝ) < 1)).const_mul
          (Real.pi ^ (((n : ℝ) - 1) / 2) * max 1 (2 / (1 : ℝ) ^ 2))).mono' (by fun_prop)
          (Filter.Eventually.of_forall fun m => ?_)
        rw [Real.norm_of_nonneg (by positivity)]
        have hbd := exp_mul_exp_neg_exp_le (by norm_num : (0 : ℝ) < 1) m
        simp only [neg_mul, one_mul] at hbd ⊢
        have hpi_nn : 0 ≤ Real.pi ^ (((n : ℝ) - 1) / 2) := Real.rpow_nonneg Real.pi_nonneg _
        calc Real.pi ^ (((n : ℝ) - 1) / 2) * (Real.exp m * Real.exp (-Real.exp (2 * m)))
            ≤ Real.pi ^ (((n : ℝ) - 1) / 2) * (max 1 (2 / (1 : ℝ) ^ 2) * Real.exp (-|m|)) :=
              mul_le_mul_of_nonneg_left hbd hpi_nn
          _ = Real.pi ^ (((n : ℝ) - 1) / 2) * max 1 (2 / (1 : ℝ) ^ 2) * Real.exp (-|m|) := by ring
      simpa [Flim, mul_assoc] using h1.mul_prod
        (integrable_const (1 : ℝ) : Integrable _ (volume.restrict (sectionPolytope n k)))
    have hinner : ∀ m : ℝ, (∫ _y in sectionPolytope n k, Flim (m, _y)) =
        sectionVol n k * Flim (m, 0) := fun m => by
      show (∫ _y in sectionPolytope n k, Flim (m, 0)) = sectionVol n k * Flim (m, 0)
      rw [setIntegral_const, smul_eq_mul]
      unfold sectionVol
      rfl
    have hprod : (∫ s : ℝ × (Fin d → ℝ), Flim s
          ∂(volume.prod (volume.restrict (sectionPolytope n k)))) =
        ∫ m : ℝ, sectionVol n k * Flim (m, 0) := by
      rw [MeasureTheory.integral_prod Flim hFlim_int]
      exact integral_congr_ae (Filter.Eventually.of_forall hinner)
    rw [hprod, integral_const_mul]
    congr 1
    have hfac : ∀ m : ℝ, Flim (m, 0) =
        Real.pi ^ (((n : ℝ) - 1) / 2) * (Real.exp m * Real.exp (-Real.exp (2 * m))) :=
      fun m => by simp only [Flim]; ring
    simp_rw [hfac]
    rw [integral_const_mul, integral_exp_mul_exp_neg_exp_two, Real.sqrt_eq_rpow]
    have hpi_pow : Real.pi ^ (((n : ℝ) - 1) / 2) * Real.pi ^ ((1 : ℝ) / 2) =
        Real.pi ^ ((n : ℝ) / 2) := by
      rw [← Real.rpow_add Real.pi_pos]
      congr 1; ring
    calc Real.pi ^ (((n : ℝ) - 1) / 2) * (Real.pi ^ ((1 : ℝ) / 2) / 2)
        = (Real.pi ^ (((n : ℝ) - 1) / 2) * Real.pi ^ ((1 : ℝ) / 2)) / 2 := by ring
      _ = Real.pi ^ ((n : ℝ) / 2) / 2 := by rw [hpi_pow]
  -- Dominated convergence on `(volume.prod (volume.restrict P_k))`.
  have htd : Tendsto (fun L : ℝ => ∫ s, F L s ∂(volume.prod (volume.restrict (sectionPolytope n k))))
      atTop (nhds (sectionVol n k * (Real.pi ^ ((n : ℝ) / 2) / 2))) := by
    rw [← hlim_val]
    refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence D
      (Filter.Eventually.of_forall fun L => (hF_meas L).aestronglyMeasurable)
      ?_ hD_int hF_lim
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with L hL1
    exact hF_dom L hL1
  exact htd.congr' (hLHS_eq.mono fun _ h => h.symm)

/-- **Section 4, Eq. (6) (Odd-Cycle Leading Constant):** For odd `n ≥ 3`, each section volume
`V_k` is strictly positive, `oddConst n > 0`, and `Z_n(t) / (t^{-n/2} (log t)^{n-1}) → oddConst n`. -/
public theorem theorem_odd_cycle_leading_const (n : ℕ) (hn : 3 ≤ n) (hodd : Odd n) :
    (∀ k : Fin n, 0 < sectionVol n k) ∧
    0 < oddConst n ∧
    Filter.Tendsto
      (fun t : ℝ => laplaceZ n t / (t ^ (-((n : ℝ) / 2)) * (Real.log t) ^ (n - 1)))
      Filter.atTop (nhds (oddConst n)) := by
  refine ⟨sectionVol_pos hn, oddConst_pos hn, ?_⟩
  set d := n - 1
  have hn_pos : (0 : ℝ) < 2 * (n : ℝ) := by positivity
  let Lfun : ℝ → ℝ := fun t => (1 / 2) * Real.log (t / (2 * (n : ℝ)))
  have hL_atTop : Tendsto Lfun atTop atTop := by
    have h1 : Tendsto (fun t : ℝ => t / (2 * (n : ℝ))) atTop atTop :=
      tendsto_id.atTop_div_const hn_pos
    have h2 : Tendsto (fun t : ℝ => Real.log (t / (2 * (n : ℝ)))) atTop atTop :=
      Real.tendsto_log_atTop.comp h1
    exact Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 2) h2
  have hL_ratio : Tendsto (fun t : ℝ => Lfun t / Real.log t) atTop (nhds (1 / 2)) := by
    have hinv0 : Tendsto (fun t : ℝ => Real.log (2 * (n : ℝ)) / Real.log t) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
    have h1 : Tendsto (fun t : ℝ => (1 / 2 : ℝ) * (1 - Real.log (2 * (n : ℝ)) / Real.log t))
        atTop (nhds (1 / 2)) := by
      have := (tendsto_const_nhds (x := (1 : ℝ))).sub hinv0
      simpa using (tendsto_const_nhds (x := (1 / 2 : ℝ))).mul this
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop (max 2 (2 * (n : ℝ)))] with t ht
    have ht_pos : 0 < t := lt_of_lt_of_le (by norm_num) (le_trans (le_max_left _ _) ht.le)
    have hlog_pos : 0 < Real.log t :=
      Real.log_pos (lt_of_lt_of_le (by norm_num) (le_trans (le_max_left _ _) ht.le))
    simp only [Lfun]
    rw [Real.log_div ht_pos.ne' hn_pos.ne']
    field_simp [hlog_pos.ne']
  have hsum_lim : Tendsto (fun t : ℝ =>
      ∑ k : Fin n, (Real.exp (Lfun t) / (Lfun t) ^ d) *
        ∫ q in radialSector n k,
          Real.exp (-edgeSum q k) *
            angInt n d (Real.exp (Lfun t - edgeSum q k)) (pathH k q))
      atTop (nhds (∑ k : Fin n, sectionVol n k * (Real.pi ^ ((n : ℝ) / 2) / 2))) :=
    tendsto_finset_sum Finset.univ fun k _ => (tendsto_sector_rescaled hn hodd k).comp hL_atTop
  have hprod_lim : Tendsto (fun t : ℝ =>
      ((2 : ℝ) ^ n * Real.pi ^ (-((n : ℝ) - 1)) * (2 * (n : ℝ)) ^ ((n : ℝ) / 2)) *
        (Lfun t / Real.log t) ^ d *
        ∑ k : Fin n, (Real.exp (Lfun t) / (Lfun t) ^ d) *
          ∫ q in radialSector n k,
            Real.exp (-edgeSum q k) *
              angInt n d (Real.exp (Lfun t - edgeSum q k)) (pathH k q))
      atTop
      (nhds (((2 : ℝ) ^ n * Real.pi ^ (-((n : ℝ) - 1)) * (2 * (n : ℝ)) ^ ((n : ℝ) / 2)) *
        (1 / 2 : ℝ) ^ d *
        ∑ k : Fin n, sectionVol n k * (Real.pi ^ ((n : ℝ) / 2) / 2))) :=
    ((tendsto_const_nhds.mul (hL_ratio.pow d)).mul hsum_lim)
  have hval_eq :
      ((2 : ℝ) ^ n * Real.pi ^ (-((n : ℝ) - 1)) * (2 * (n : ℝ)) ^ ((n : ℝ) / 2)) *
        (1 / 2 : ℝ) ^ d *
        ∑ k : Fin n, sectionVol n k * (Real.pi ^ ((n : ℝ) / 2) / 2) = oddConst n := by
    rw [← Finset.sum_mul]
    unfold oddConst
    have h2pow : (2 : ℝ) ^ n * (1 / 2 : ℝ) ^ d / 2 = 1 := by
      have hnd : n = d + 1 := by omega
      rw [hnd, pow_succ, one_div, inv_pow]
      field_simp [(pow_pos (by norm_num : (0 : ℝ) < 2) d).ne']
    have hpi_pow : Real.pi ^ (-((n : ℝ) - 1)) * Real.pi ^ ((n : ℝ) / 2) =
        Real.pi ^ (1 - (n : ℝ) / 2) := by
      rw [← Real.rpow_add Real.pi_pos]
      congr 1; ring
    calc ((2 : ℝ) ^ n * Real.pi ^ (-((n : ℝ) - 1)) * (2 * (n : ℝ)) ^ ((n : ℝ) / 2)) *
            (1 / 2 : ℝ) ^ d * ((∑ k : Fin n, sectionVol n k) * (Real.pi ^ ((n : ℝ) / 2) / 2))
        = (2 * (n : ℝ)) ^ ((n : ℝ) / 2) *
            (Real.pi ^ (-((n : ℝ) - 1)) * Real.pi ^ ((n : ℝ) / 2)) *
            ((2 : ℝ) ^ n * (1 / 2 : ℝ) ^ d / 2) * ∑ k : Fin n, sectionVol n k := by ring
      _ = (2 * (n : ℝ)) ^ ((n : ℝ) / 2) * Real.pi ^ (1 - (n : ℝ) / 2) *
            ∑ k : Fin n, sectionVol n k := by rw [hpi_pow, h2pow, mul_one]
  rw [hval_eq] at hprod_lim
  refine hprod_lim.congr' ?_
  filter_upwards [eventually_gt_atTop (2 * (n : ℝ) * Real.exp 2),
    eventually_gt_atTop (2 : ℝ)] with t ht1 ht2
  have ht_pos : 0 < t := by linarith
  have hlog_pos : 0 < Real.log t := Real.log_pos (by linarith)
  have hL_pos : 0 < Lfun t := by
    simp only [Lfun]
    have hgt1 : 1 < t / (2 * (n : ℝ)) := by
      rw [one_lt_div hn_pos]
      have he2 : (1 : ℝ) < Real.exp 2 := Real.one_lt_exp_iff.mpr (by norm_num)
      nlinarith
    have := Real.log_pos hgt1
    linarith
  rw [theorem_exact_integral_reduction n hn t ht_pos]
  change _ = _ / (t ^ (-((n : ℝ) / 2)) * Real.log t ^ d)
  rw [← Finset.mul_sum]
  have hexp_t : Real.exp (-((n : ℝ) - 1) * Lfun t) =
      Real.exp (Lfun t) * (2 * (n : ℝ)) ^ ((n : ℝ) / 2) * t ^ (-((n : ℝ) / 2)) := by
    have h2L : 2 * Lfun t = Real.log (t / (2 * (n : ℝ))) := by simp only [Lfun]; ring
    have he2L : Real.exp (2 * Lfun t) = t / (2 * (n : ℝ)) := by
      rw [h2L, Real.exp_log (div_pos ht_pos hn_pos)]
    have henL : Real.exp (-(n : ℝ) * Lfun t) = (2 * (n : ℝ)) ^ ((n : ℝ) / 2) * t ^ (-((n : ℝ) / 2)) := by
      have h1 : -(n : ℝ) * Lfun t = (2 * Lfun t) * (-((n : ℝ) / 2)) := by ring
      rw [h1, Real.exp_mul, he2L, Real.div_rpow ht_pos.le hn_pos.le,
        Real.rpow_neg hn_pos.le, div_inv_eq_mul]
      ring
    calc Real.exp (-((n : ℝ) - 1) * Lfun t)
        = Real.exp (Lfun t) * Real.exp (-(n : ℝ) * Lfun t) := by
          rw [← Real.exp_add]; congr 1; ring
      _ = Real.exp (Lfun t) * ((2 * (n : ℝ)) ^ ((n : ℝ) / 2) * t ^ (-((n : ℝ) / 2))) := by
          rw [henL]
      _ = Real.exp (Lfun t) * (2 * (n : ℝ)) ^ ((n : ℝ) / 2) * t ^ (-((n : ℝ) / 2)) := by ring
  rw [hexp_t, div_pow]
  have htrpow_ne : t ^ (-((n : ℝ) / 2)) ≠ 0 := (Real.rpow_pos_of_pos ht_pos _).ne'
  have hlogd_ne : Real.log t ^ d ≠ 0 := (pow_pos hlog_pos d).ne'
  have hLd_ne : Lfun t ^ d ≠ 0 := (pow_pos hL_pos d).ne'
  field_simp [htrpow_ne, hlogd_ne, hLd_ne]
  have hLe : ∀ e : ℝ, (Real.log (t / ((n : ℝ) * 2)) - 2 * e) / 2 = Lfun t - e := by
    intro e
    simp only [Lfun]
    rw [mul_comm (n : ℝ) 2]
    ring
  simp only [hLe] <;> rfl

end PlanarCycleGramRLCT
