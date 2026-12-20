/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import PlanarCycleGramRLCT.Defs
public import PlanarCycleGramRLCT.Section2
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.MeasureTheory.Function.JacobianOneDim
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Section 1: Gaussian KL Identity and Exact Integral Reduction (Eq. (1))

Proves:
- `lemma_gaussian_kl_identity`: uniform edge averaging of `KL(N(0, 1) ‖ N(u_i · u_{i+1}, 1))`
  equals `K(u) = (1 / (2n)) ∑_i (u_i · u_{i+1})²`.
- `diskMeasure` and `priorMeasure n` are probability measures, with exact pushforward
  representation under log-polar coordinates `(q, θ) ↦ (e^{-q} cos θ, e^{-q} sin θ)`.
- `theorem_exact_integral_reduction` (Eq. (1)): exact reduction of `Z_n(t)` to the sum over
  radial sectors `Q_k` of `e^{-b_k(q)} H(e^{L - b_k(q)}, h(q))`.
-/

@[expose] public section

namespace PlanarCycleGramRLCT

open MeasureTheory

/-! ### Part 1: Gaussian KL Divergence Identity -/

/-- Integrability of `y * exp(-(1/2) * y²)`. -/
lemma integrable_mul_exp_neg_half_sq :
    Integrable (fun y : ℝ => y * Real.exp (-(1 / 2 : ℝ) * y ^ 2)) := by
  have hdom : Integrable (fun y : ℝ => (2 : ℝ) * Real.exp (-(1 / 4 : ℝ) * y ^ 2)) :=
    (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 4)).const_mul 2
  refine hdom.mono' (by fun_prop) (Filter.Eventually.of_forall fun y => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.exp_nonneg _)]
  have hy_le : |y| ≤ 2 * Real.exp (1 / 4 * y ^ 2) := by
    have h1 : |y| ≤ 1 + y ^ 2 / 4 := by
      have : (|y| - 2) ^ 2 ≥ 0 := sq_nonneg _
      nlinarith [sq_abs y]
    have h2 : 1 + 1 / 4 * y ^ 2 ≤ Real.exp (1 / 4 * y ^ 2) := by
      linarith [Real.add_one_le_exp (1 / 4 * y ^ 2)]
    linarith [Real.exp_pos (1 / 4 * y ^ 2)]
  calc |y| * Real.exp (-(1 / 2 : ℝ) * y ^ 2)
      ≤ (2 * Real.exp (1 / 4 * y ^ 2)) * Real.exp (-(1 / 2 : ℝ) * y ^ 2) :=
        mul_le_mul_of_nonneg_right hy_le (Real.exp_nonneg _)
    _ = 2 * Real.exp (-(1 / 4 : ℝ) * y ^ 2) := by
        rw [mul_assoc, ← Real.exp_add]; congr 2; ring

/-- Exact evaluation `KL(N(0, 1) ‖ N(m, 1)) = m² / 2`. -/
public lemma unitVarGaussianKL_eq (m : ℝ) : unitVarGaussianKL m = m ^ 2 / 2 := by
  unfold unitVarGaussianKL
  have hlog : ∀ y : ℝ,
      Real.log (unitVarNormalPDF 0 y / unitVarNormalPDF m y) * unitVarNormalPDF 0 y =
        (-m * (Real.sqrt (2 * Real.pi))⁻¹) * (y * Real.exp (-(1 / 2 : ℝ) * y ^ 2)) +
        (m ^ 2 / 2 * (Real.sqrt (2 * Real.pi))⁻¹) * Real.exp (-(1 / 2 : ℝ) * y ^ 2) := by
    intro y
    unfold unitVarNormalPDF
    have hsq_pos : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
    have hdiv : ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-((y - 0) ^ 2) / 2)) /
        ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-((y - m) ^ 2) / 2)) =
        Real.exp (-m * y + m ^ 2 / 2) := by
      rw [mul_div_mul_left _ _ (inv_ne_zero hsq_pos.ne'), ← Real.exp_sub]
      congr 1; ring
    rw [hdiv, Real.log_exp]
    have hexp : Real.exp (-((y - 0) ^ 2) / 2) = Real.exp (-(1 / 2 : ℝ) * y ^ 2) := by
      congr 1; ring
    rw [hexp]
    ring
  simp_rw [hlog]
  have hi1 : Integrable (fun y : ℝ =>
      (-m * (Real.sqrt (2 * Real.pi))⁻¹) * (y * Real.exp (-(1 / 2 : ℝ) * y ^ 2))) :=
    integrable_mul_exp_neg_half_sq.const_mul _
  have hi2 : Integrable (fun y : ℝ =>
      (m ^ 2 / 2 * (Real.sqrt (2 * Real.pi))⁻¹) * Real.exp (-(1 / 2 : ℝ) * y ^ 2)) :=
    (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).const_mul _
  rw [integral_add hi1 hi2, integral_const_mul, integral_const_mul]
  have hodd : (∫ y : ℝ, y * Real.exp (-(1 / 2 : ℝ) * y ^ 2)) = 0 := by
    have hneg := integral_neg_eq_self (fun y : ℝ => y * Real.exp (-(1 / 2 : ℝ) * y ^ 2)) volume
    have hsimp : (∫ y : ℝ, -y * Real.exp (-(1 / 2 : ℝ) * (-y) ^ 2)) =
        -(∫ y : ℝ, y * Real.exp (-(1 / 2 : ℝ) * y ^ 2)) := by
      simp_rw [neg_sq, neg_mul]
      exact integral_neg _
    linarith
  have hgauss : (∫ y : ℝ, Real.exp (-(1 / 2 : ℝ) * y ^ 2)) = Real.sqrt (2 * Real.pi) := by
    rw [integral_gaussian (1 / 2 : ℝ)]
    congr 1; ring
  have hsq_ne : Real.sqrt (2 * Real.pi) ≠ 0 :=
    ne_of_gt (Real.sqrt_pos.mpr (by positivity))
  rw [hodd, mul_zero, zero_add, hgauss]
  field_simp [hsq_ne]

/-- **Section 1 (Gaussian KL Identity):** Uniform edge averaging of `KL(N(0, 1) ‖ N(u_i · u_{i+1}, 1))`
equals `K(u) = (1 / (2n)) ∑_i (u_i · u_{i+1})²`. -/
public theorem lemma_gaussian_kl_identity {n : ℕ} (hn : 1 ≤ n) (u : Fin n → ℝ × ℝ) :
    (1 / (n : ℝ)) * ∑ i : Fin n, unitVarGaussianKL (dot2 (u i) (u (cycNext i))) = klDiv u := by
  unfold klDiv
  simp_rw [unitVarGaussianKL_eq]
  rw [← Finset.sum_div]
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp [hn0]

/-! ### Part 2: Elementary Bounds on `klDiv` -/

/-- `0 ≤ klDiv u` for every `n` and `u`. -/
public lemma klDiv_nonneg {n : ℕ} (u : Fin n → ℝ × ℝ) : 0 ≤ klDiv u := by
  unfold klDiv
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)

/-- On `unitDisk`, `|dot2 u v| ≤ 1`, hence `(dot2 u v)² ≤ 1`. -/
public lemma dot2_sq_le_one {u v : ℝ × ℝ} (hu : u ∈ unitDisk) (hv : v ∈ unitDisk) :
    (dot2 u v) ^ 2 ≤ 1 := by
  unfold dot2
  have hcs : (u.1 * v.1 + u.2 * v.2) ^ 2 ≤ (u.1 ^ 2 + u.2 ^ 2) * (v.1 ^ 2 + v.2 ^ 2) := by
    nlinarith [sq_nonneg (u.1 * v.2 - u.2 * v.1)]
  have hu0 : 0 ≤ u.1 ^ 2 + u.2 ^ 2 := by positivity
  have hv0 : 0 ≤ v.1 ^ 2 + v.2 ^ 2 := by positivity
  have hu1 : u.1 ^ 2 + u.2 ^ 2 ≤ 1 := hu
  have hv1 : v.1 ^ 2 + v.2 ^ 2 ≤ 1 := hv
  nlinarith

/-- On `D^n`, `klDiv u ≤ 1 / 2` for every `n ≥ 1`. -/
public lemma klDiv_le_half {n : ℕ} (hn : 1 ≤ n) {u : Fin n → ℝ × ℝ}
    (hu : ∀ i : Fin n, u i ∈ unitDisk) : klDiv u ≤ 1 / 2 := by
  unfold klDiv
  have hsum : ∑ i : Fin n, (dot2 (u i) (u (cycNext i))) ^ 2 ≤ (n : ℝ) := by
    calc ∑ i : Fin n, (dot2 (u i) (u (cycNext i))) ^ 2
        ≤ ∑ _i : Fin n, (1 : ℝ) := Finset.sum_le_sum fun i _ =>
          dot2_sq_le_one (hu i) (hu (cycNext i))
      _ = (n : ℝ) := by simp
  have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  calc (1 / (2 * (n : ℝ))) * ∑ i : Fin n, (dot2 (u i) (u (cycNext i))) ^ 2
      ≤ (1 / (2 * (n : ℝ))) * (n : ℝ) := mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = 1 / 2 := by field_simp [hnpos.ne']

/-! ### Part 3: Log-Polar Pushforward of `diskMeasure` and `priorMeasure` -/

/-- Log-polar map `(q, θ) ↦ (e^{-q} cos θ, e^{-q} sin θ)` from `ℝ × ℝ` to `ℝ²`. -/
public noncomputable def logPolar (p : ℝ × ℝ) : ℝ × ℝ :=
  (Real.exp (-p.1) * Real.cos p.2, Real.exp (-p.1) * Real.sin p.2)

/-- Log-radial measure `e^{-2 q} dq` on `(0, ∞)`. -/
public noncomputable def logRadialMeasure : Measure ℝ :=
  (volume.restrict (Set.Ioi (0 : ℝ))).withDensity (fun q => ENNReal.ofReal (Real.exp (-2 * q)))

/-- Angle measure `π⁻¹ dθ` on `(-π, π)`. -/
public noncomputable def angleMeasure : Measure ℝ :=
  (ENNReal.ofReal Real.pi)⁻¹ • volume.restrict (Set.Ioo (-Real.pi) Real.pi)

/-- Product log-polar measure on `(0, ∞) × (-π, π)`. -/
public noncomputable def rawLogPolarMeasure : Measure (ℝ × ℝ) :=
  logRadialMeasure.prod angleMeasure

/-- Elementary exponential integral `∫ q in Ioi 0, exp (-a * q) = a⁻¹` for `a > 0`. -/
public lemma integrableOn_exp_neg_mul_Ioi_pos {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun q : ℝ => Real.exp (-a * q)) (Set.Ioi (0 : ℝ)) := by
  have h := integrableOn_exp_mul_Ioi (show -a < 0 by linarith) (0 : ℝ)
  simpa using h

public lemma integral_exp_neg_mul_Ioi_pos {a : ℝ} (ha : 0 < a) :
    (∫ q in Set.Ioi (0 : ℝ), Real.exp (-a * q)) = a⁻¹ := by
  have h := integral_exp_mul_Ioi (show -a < 0 by linarith) (0 : ℝ)
  simp only [mul_zero, Real.exp_zero, neg_div, one_div, inv_neg, neg_neg] at h
  exact h

lemma logRadialMeasure_univ : logRadialMeasure Set.univ = ENNReal.ofReal (1 / 2) := by
  unfold logRadialMeasure
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hint : ∫ q in Set.Ioi (0 : ℝ), Real.exp (-2 * q) = 1 / 2 := by
    simpa [one_div] using integral_exp_neg_mul_Ioi_pos (by norm_num : (0 : ℝ) < 2)
  have hnn : ∀ q : ℝ, 0 ≤ Real.exp (-2 * q) := fun _ => Real.exp_nonneg _
  have hti : IntegrableOn (fun q : ℝ => Real.exp (-2 * q)) (Set.Ioi (0 : ℝ)) :=
    integrableOn_exp_neg_mul_Ioi_pos (by norm_num : (0 : ℝ) < 2)
  rw [← ofReal_integral_eq_lintegral_ofReal hti (Filter.Eventually.of_forall hnn), hint]

lemma angleMeasure_univ : angleMeasure Set.univ = 2 := by
  unfold angleMeasure
  rw [Measure.smul_apply, Measure.restrict_apply_univ, Real.volume_Ioo]
  have h1 : Real.pi - -Real.pi = 2 * Real.pi := by ring
  rw [h1, smul_eq_mul, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
    ← mul_assoc, mul_comm (ENNReal.ofReal Real.pi)⁻¹, mul_assoc,
    ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr Real.pi_pos).ne' ENNReal.ofReal_ne_top,
    mul_one]
  norm_num

instance instIsFiniteMeasureLogRadial : IsFiniteMeasure logRadialMeasure :=
  ⟨by rw [logRadialMeasure_univ]; exact ENNReal.ofReal_lt_top⟩

instance instIsFiniteMeasureAngle : IsFiniteMeasure angleMeasure :=
  ⟨by rw [angleMeasure_univ]; exact ENNReal.ofNat_lt_top⟩

instance instIsProbabilityRawLogPolar : IsProbabilityMeasure rawLogPolarMeasure :=
  ⟨by
    unfold rawLogPolarMeasure
    rw [← Set.univ_prod_univ, Measure.prod_prod, logRadialMeasure_univ, angleMeasure_univ]
    rw [show (2 : ENNReal) = ENNReal.ofReal 2 by norm_num,
      ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    norm_num⟩

/-- Exact pushforward identity `Measure.map logPolar rawLogPolarMeasure = diskMeasure`. -/
public lemma map_logPolar_eq_diskMeasure :
    Measure.map logPolar rawLogPolarMeasure = diskMeasure := by
  have hlp_meas : Measurable logPolar := by unfold logPolar; fun_prop
  ext s hs
  rw [Measure.map_apply hlp_meas hs]
  unfold rawLogPolarMeasure
  rw [Measure.prod_apply (hlp_meas hs)]
  unfold logRadialMeasure angleMeasure
  rw [lintegral_withDensity_eq_lintegral_mul₀ (by fun_prop)
    (measurable_measure_prodMk_left (hlp_meas hs)).aemeasurable]
  simp only [Pi.mul_apply]
  have hinner : ∀ q : ℝ,
      ((ENNReal.ofReal Real.pi)⁻¹ • volume.restrict (Set.Ioo (-Real.pi) Real.pi))
          (Prod.mk q ⁻¹' (logPolar ⁻¹' s)) =
        (ENNReal.ofReal Real.pi)⁻¹ *
          ∫⁻ θ in Set.Ioo (-Real.pi) Real.pi,
            s.indicator 1 (Real.exp (-q) * Real.cos θ, Real.exp (-q) * Real.sin θ) := by
    intro q
    rw [Measure.smul_apply, smul_eq_mul, Measure.restrict_apply (measurable_prodMk_left (hlp_meas hs))]
    congr 1
    rw [← lintegral_indicator_one ((measurable_prodMk_left (hlp_meas hs)).inter measurableSet_Ioo)]
    rw [← lintegral_indicator measurableSet_Ioo]
    refine lintegral_congr fun θ => ?_
    by_cases hθ : θ ∈ Set.Ioo (-Real.pi) Real.pi
    · by_cases hm : (Real.exp (-q) * Real.cos θ, Real.exp (-q) * Real.sin θ) ∈ s
      · have hm' : θ ∈ (Prod.mk q ⁻¹' (logPolar ⁻¹' s)) ∩ Set.Ioo (-Real.pi) Real.pi :=
          ⟨hm, hθ⟩
        rw [Set.indicator_of_mem hm', Set.indicator_of_mem hθ, Set.indicator_of_mem hm]
        rfl
      · have hnm' : θ ∉ (Prod.mk q ⁻¹' (logPolar ⁻¹' s)) ∩ Set.Ioo (-Real.pi) Real.pi :=
          fun h => hm h.1
        rw [Set.indicator_of_notMem hnm', Set.indicator_of_mem hθ, Set.indicator_of_notMem hm]
    · have hnm' : θ ∉ (Prod.mk q ⁻¹' (logPolar ⁻¹' s)) ∩ Set.Ioo (-Real.pi) Real.pi :=
        fun h => hθ h.2
      rw [Set.indicator_of_notMem hnm', Set.indicator_of_notMem hθ]
  simp_rw [hinner]
  have hpull : (∫⁻ q in Set.Ioi (0 : ℝ),
        ENNReal.ofReal (Real.exp (-2 * q)) *
          ((ENNReal.ofReal Real.pi)⁻¹ *
            ∫⁻ θ in Set.Ioo (-Real.pi) Real.pi,
              s.indicator 1 (Real.exp (-q) * Real.cos θ, Real.exp (-q) * Real.sin θ))) =
      (ENNReal.ofReal Real.pi)⁻¹ *
        ∫⁻ q in Set.Ioi (0 : ℝ),
          ENNReal.ofReal (Real.exp (-q)) *
            (ENNReal.ofReal (Real.exp (-q)) *
              ∫⁻ θ in Set.Ioo (-Real.pi) Real.pi,
                s.indicator 1 (Real.exp (-q) * Real.cos θ, Real.exp (-q) * Real.sin θ)) := by
    rw [← lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr Real.pi_pos).ne')]
    refine lintegral_congr fun q => ?_
    have hexp2 : ENNReal.ofReal (Real.exp (-2 * q)) =
        ENNReal.ofReal (Real.exp (-q)) * ENNReal.ofReal (Real.exp (-q)) := by
      rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
      congr 2; ring
    rw [hexp2]; ring
  rw [hpull]
  let φ : ℝ → ℝ := fun q => Real.exp (-q)
  let G : ℝ → ENNReal := fun r =>
    ENNReal.ofReal r * ∫⁻ θ in Set.Ioo (-Real.pi) Real.pi,
      s.indicator 1 (r * Real.cos θ, r * Real.sin θ)
  have hphi_img : φ '' Set.Ioi (0 : ℝ) = Set.Ioo (0 : ℝ) 1 := by
    ext r
    simp only [Set.mem_image, Set.mem_Ioi, Set.mem_Ioo, φ]
    constructor
    · rintro ⟨q, hq, rfl⟩
      exact ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (by linarith)⟩
    · rintro ⟨hr0, hr1⟩
      refine ⟨-Real.log r, ?_, by simp [Real.exp_log hr0]⟩
      linarith [Real.log_neg hr0 hr1]
  have hphi_inj : Set.InjOn φ (Set.Ioi (0 : ℝ)) := fun x _ y _ h => by
    have := Real.exp_injective h; linarith
  have hphi_deriv : ∀ q ∈ Set.Ioi (0 : ℝ), HasDerivWithinAt φ (-Real.exp (-q)) (Set.Ioi (0 : ℝ)) q := by
    intro q _
    have h1 := ((hasDerivAt_id q).neg).exp.hasDerivWithinAt (s := Set.Ioi (0 : ℝ))
    simpa [φ] using h1
  have hcov := MeasureTheory.lintegral_image_eq_lintegral_abs_deriv_mul
    measurableSet_Ioi hphi_deriv hphi_inj G
  rw [hphi_img] at hcov
  have hcov' : ∫⁻ q in Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-q)) * G (φ q) =
      ∫⁻ r in Set.Ioo (0 : ℝ) 1, G r := by
    rw [hcov]
    refine setLIntegral_congr_fun measurableSet_Ioi fun q _ => ?_
    simp [abs_of_pos (Real.exp_pos (-q))]
  rw [show (∫⁻ q in Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-q)) *
      (ENNReal.ofReal (Real.exp (-q)) * ∫⁻ θ in Set.Ioo (-Real.pi) Real.pi,
        s.indicator 1 (Real.exp (-q) * Real.cos θ, Real.exp (-q) * Real.sin θ))) =
      ∫⁻ q in Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-q)) * G (φ q) from rfl]
  rw [hcov']
  have hprod_eq : (∫⁻ r in Set.Ioo (0 : ℝ) 1, G r) =
      ∫⁻ p in polarCoord.target,
        ENNReal.ofReal p.1 * (s ∩ unitDisk).indicator 1 (polarCoord.symm p) := by
    have hG_eq : ∀ r : ℝ, G r =
        ∫⁻ θ in Set.Ioo (-Real.pi) Real.pi,
          ENNReal.ofReal r * s.indicator 1 (r * Real.cos θ, r * Real.sin θ) := fun r => by
      simp only [G]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    simp_rw [hG_eq]
    have hIoo_ae : volume.restrict (Set.Ioo (0 : ℝ) 1) = volume.restrict (Set.Ioc (0 : ℝ) 1) :=
      Measure.restrict_congr_set Ioo_ae_eq_Ioc
    rw [hIoo_ae]
    have hton := MeasureTheory.lintegral_prod
      (μ := volume.restrict (Set.Ioc (0 : ℝ) 1))
      (ν := volume.restrict (Set.Ioo (-Real.pi) Real.pi))
      (f := fun p : ℝ × ℝ => ENNReal.ofReal p.1 * s.indicator 1 (p.1 * Real.cos p.2, p.1 * Real.sin p.2))
      (by
        refine Measurable.aemeasurable ?_
        refine (ENNReal.measurable_ofReal.comp measurable_fst).mul ?_
        exact measurable_const.indicator (hs.preimage (by fun_prop)))
    rw [← hton, Measure.prod_restrict, ← Measure.volume_eq_prod]
    rw [← lintegral_indicator (measurableSet_Ioc.prod measurableSet_Ioo)]
    rw [← lintegral_indicator polarCoord.open_target.measurableSet]
    refine lintegral_congr fun p => ?_
    have hpt : polarCoord.target = Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi := rfl
    by_cases hp : p ∈ Set.Ioc (0 : ℝ) 1 ×ˢ Set.Ioo (-Real.pi) Real.pi
    · have hp_t : p ∈ polarCoord.target := by
        rw [hpt]; exact ⟨hp.1.1, hp.2⟩
      have hdisk : polarCoord.symm p ∈ unitDisk := by
        simp only [unitDisk, polarCoord_symm_apply, Set.mem_ofPred_eq]
        have hcs : (p.1 * Real.cos p.2) ^ 2 + (p.1 * Real.sin p.2) ^ 2 = p.1 ^ 2 := by
          calc (p.1 * Real.cos p.2) ^ 2 + (p.1 * Real.sin p.2) ^ 2
              = p.1 ^ 2 * (Real.cos p.2 ^ 2 + Real.sin p.2 ^ 2) := by ring
            _ = p.1 ^ 2 * 1 := by rw [Real.cos_sq_add_sin_sq]
            _ = p.1 ^ 2 := mul_one _
        rw [hcs]
        have h0 := hp.1.1.le
        have h1 := hp.1.2
        nlinarith
      simp only [polarCoord_symm_apply] at hdisk
      simp only [Set.indicator_of_mem hp, Set.indicator_of_mem hp_t, polarCoord_symm_apply]
      by_cases hms : (p.1 * Real.cos p.2, p.1 * Real.sin p.2) ∈ s
      · have hmsi : (p.1 * Real.cos p.2, p.1 * Real.sin p.2) ∈ s ∩ unitDisk := ⟨hms, hdisk⟩
        rw [Set.indicator_of_mem hms, Set.indicator_of_mem hmsi]
      · rw [Set.indicator_of_notMem hms, Set.indicator_of_notMem (fun h => hms h.1)]
    · rw [Set.indicator_of_notMem hp]
      by_cases hp_t : p ∈ polarCoord.target
      · rw [Set.indicator_of_mem hp_t]
        have hgt : 1 < p.1 := by
          rw [hpt] at hp_t
          by_contra hle; push Not at hle
          exact hp ⟨⟨hp_t.1, hle⟩, hp_t.2⟩
        have hndisk : polarCoord.symm p ∉ unitDisk := by
          simp only [unitDisk, polarCoord_symm_apply, Set.mem_ofPred_eq, not_le]
          have hcs : (p.1 * Real.cos p.2) ^ 2 + (p.1 * Real.sin p.2) ^ 2 = p.1 ^ 2 := by
            calc (p.1 * Real.cos p.2) ^ 2 + (p.1 * Real.sin p.2) ^ 2
                = p.1 ^ 2 * (Real.cos p.2 ^ 2 + Real.sin p.2 ^ 2) := by ring
              _ = p.1 ^ 2 * 1 := by rw [Real.cos_sq_add_sin_sq]
              _ = p.1 ^ 2 := mul_one _
          rw [hcs]; nlinarith
        rw [Set.indicator_of_notMem (fun h => hndisk h.2), mul_zero]
      · rw [Set.indicator_of_notMem hp_t]
  rw [hprod_eq]
  have hdisk_meas : MeasurableSet unitDisk :=
    (isClosed_le ((continuous_fst.pow 2).add (continuous_snd.pow 2)) continuous_const).measurableSet
  have hdisk_fin : volume unitDisk < ⊤ := by
    have hsub : unitDisk ⊆ Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1 := by
      intro p hp; simp only [unitDisk, Set.mem_ofPred_eq] at hp
      simp only [Set.mem_prod, Set.mem_Icc]
      constructor <;> constructor <;> nlinarith [sq_nonneg p.1, sq_nonneg p.2]
    refine lt_of_le_of_lt (measure_mono hsub) ?_
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  have hsd_fin : volume (s ∩ unitDisk) ≠ ⊤ :=
    (lt_of_le_of_lt (measure_mono Set.inter_subset_right) hdisk_fin).ne
  have hpol_int :
      (∫ p in polarCoord.target, p.1 * (s ∩ unitDisk).indicator (fun _ => (1 : ℝ)) (polarCoord.symm p)) =
      (volume (s ∩ unitDisk)).toReal := by
    have h1 := integral_comp_polarCoord_symm
      (f := (s ∩ unitDisk).indicator (1 : ℝ × ℝ → ℝ))
    simp only [smul_eq_mul] at h1
    change (∫ p in polarCoord.target, p.1 * (s ∩ unitDisk).indicator (1 : ℝ × ℝ → ℝ) (polarCoord.symm p)) = _
    rw [h1, integral_indicator_one (hs.inter hdisk_meas), Measure.real]
  have hpol_symm_meas : Measurable (fun p : ℝ × ℝ => polarCoord.symm p) := by
    show Measurable fun p : ℝ × ℝ => (p.1 * Real.cos p.2, p.1 * Real.sin p.2)
    fun_prop
  have hpol_integrable : IntegrableOn
      (fun p : ℝ × ℝ => p.1 * (s ∩ unitDisk).indicator (fun _ => (1 : ℝ)) (polarCoord.symm p))
      polarCoord.target := by
    have hbox_meas : MeasurableSet (Set.Ioc (0 : ℝ) 1 ×ˢ Set.Ioo (-Real.pi) Real.pi) :=
      measurableSet_Ioc.prod measurableSet_Ioo
    have hdom : IntegrableOn (fun p : ℝ × ℝ =>
        (Set.Ioc (0 : ℝ) 1 ×ˢ Set.Ioo (-Real.pi) Real.pi).indicator (fun _ => (1 : ℝ)) p)
        polarCoord.target := by
      have : IsFiniteMeasure (volume.restrict (Set.Ioc (0 : ℝ) 1 ×ˢ Set.Ioo (-Real.pi) Real.pi)) := by
        refine ⟨?_⟩
        rw [Measure.restrict_apply_univ, Measure.volume_eq_prod, Measure.prod_prod,
          Real.volume_Ioc, Real.volume_Ioo]
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
      exact (integrable_indicator_iff hbox_meas).mpr (integrable_const 1) |>.integrableOn
    refine hdom.mono' ?_ ?_
    · exact (measurable_fst.mul (measurable_const.indicator
        ((hs.inter hdisk_meas).preimage hpol_symm_meas))).aestronglyMeasurable
    · refine (ae_restrict_mem polarCoord.open_target.measurableSet).mono fun p hp => ?_
      have hp1 : 0 < p.1 := hp.1
      rw [Real.norm_of_nonneg (mul_nonneg hp1.le (Set.indicator_nonneg (fun _ _ => zero_le_one) _))]
      by_cases hmem : polarCoord.symm p ∈ s ∩ unitDisk
      · have hle1 : p.1 ≤ 1 := by
          have hd : (p.1 * Real.cos p.2) ^ 2 + (p.1 * Real.sin p.2) ^ 2 ≤ 1 := hmem.2
          have hcs : (p.1 * Real.cos p.2) ^ 2 + (p.1 * Real.sin p.2) ^ 2 = p.1 ^ 2 := by
            calc _ = p.1 ^ 2 * (Real.cos p.2 ^ 2 + Real.sin p.2 ^ 2) := by ring
              _ = p.1 ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
          rw [hcs] at hd; nlinarith
        have hbox : p ∈ Set.Ioc (0 : ℝ) 1 ×ˢ Set.Ioo (-Real.pi) Real.pi := ⟨⟨hp1, hle1⟩, hp.2⟩
        rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hbox, mul_one]
        exact hle1
      · rw [Set.indicator_of_notMem hmem, mul_zero]
        exact Set.indicator_nonneg (fun _ _ => zero_le_one) _
  have hpol_lin :
      (∫⁻ p in polarCoord.target, ENNReal.ofReal p.1 * (s ∩ unitDisk).indicator 1 (polarCoord.symm p)) =
      volume (s ∩ unitDisk) := by
    have hcongr : ∀ᵐ p ∂volume.restrict polarCoord.target,
        ENNReal.ofReal p.1 * (s ∩ unitDisk).indicator (1 : ℝ × ℝ → ENNReal) (polarCoord.symm p) =
          ENNReal.ofReal (p.1 * (s ∩ unitDisk).indicator (fun _ => (1 : ℝ)) (polarCoord.symm p)) := by
      filter_upwards [ae_restrict_mem polarCoord.open_target.measurableSet] with p _
      by_cases hmem : polarCoord.symm p ∈ s ∩ unitDisk
      · rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem, Pi.one_apply, mul_one, mul_one]
      · rw [Set.indicator_of_notMem hmem, Set.indicator_of_notMem hmem, mul_zero, mul_zero,
          ENNReal.ofReal_zero]
    rw [lintegral_congr_ae hcongr,
      ← ofReal_integral_eq_lintegral_ofReal hpol_integrable
        ((ae_restrict_mem polarCoord.open_target.measurableSet).mono fun p hp =>
          mul_nonneg hp.1.le (Set.indicator_nonneg (fun _ _ => zero_le_one) _)),
      hpol_int, ENNReal.ofReal_toReal hsd_fin]
  rw [hpol_lin]
  unfold diskMeasure
  rw [Measure.smul_apply, smul_eq_mul, Measure.restrict_apply hs]

/-- `diskMeasure` is a probability measure. -/
public instance instIsProbabilityDiskMeasure : IsProbabilityMeasure diskMeasure :=
  ⟨by
    rw [← map_logPolar_eq_diskMeasure, Measure.map_apply (by unfold logPolar; fun_prop) MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩

/-- `priorMeasure n` is a probability measure for every `n : ℕ`. -/
public instance instIsProbabilityPriorMeasure (n : ℕ) : IsProbabilityMeasure (priorMeasure n) := by
  unfold priorMeasure
  infer_instance

/-! ### Part 4: Periodic Angle Reduction, Path Shear, and Sector Decomposition (Eq. (1)) -/

/-- Product box measure `(volume.restrict I)^{⊗ m}` on `Fin m → ℝ`. -/
noncomputable abbrev boxMeas (I : Set ℝ) (m : ℕ) : Measure (Fin m → ℝ) :=
  Measure.pi fun _ : Fin m => volume.restrict I

instance instIsFiniteMeasureIoo (a b : ℝ) : IsFiniteMeasure (volume.restrict (Set.Ioo a b)) :=
  ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩

instance instIsFiniteMeasureIcc (a b : ℝ) : IsFiniteMeasure (volume.restrict (Set.Icc a b)) :=
  ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc]; exact ENNReal.ofReal_lt_top⟩

/-- Any two `Measure.pi` measures on `Fin 0 → ℝ` are equal. -/
lemma measure_pi_fin_zero_eq (μ ν : Measure ℝ) [SigmaFinite μ] [SigmaFinite ν] :
    (Measure.pi fun _ : Fin 0 => μ) = Measure.pi fun _ : Fin 0 => ν := by
  ext s _
  by_cases h : (fun i : Fin 0 => (Fin.elim0 i : ℝ)) ∈ s
  · have hs : s = Set.univ := by
      ext f; have hf : f = fun i : Fin 0 => Fin.elim0 i := funext fun i => Fin.elim0 i
      simp [hf, h]
    subst hs; rw [Measure.pi_univ, Measure.pi_univ]; simp
  · have hs : s = ∅ := by
      ext f; have hf : f = fun i : Fin 0 => Fin.elim0 i := funext fun i => Fin.elim0 i
      simp [hf, h]
    subst hs; simp

/-- `boxMeas I m` equals `volume.restrict (Set.univ.pi fun _ => I)`. -/
lemma boxMeas_eq_volume_restrict (I : Set ℝ) (m : ℕ) :
    boxMeas I m = volume.restrict (Set.univ.pi fun _ : Fin m => I) := by
  dsimp only [boxMeas]
  refine Measure.pi_eq (μ := fun _ : Fin m => volume.restrict I) fun s hs => ?_
  rw [Measure.restrict_apply (MeasurableSet.univ_pi hs)]
  have hinter : Set.univ.pi s ∩ Set.univ.pi (fun _ : Fin m => I) = Set.univ.pi fun i => s i ∩ I := by
    ext f; simp [forall_and]
  rw [hinter]
  show (Measure.pi fun _ : Fin m => (volume : Measure ℝ)) (Set.univ.pi fun i => s i ∩ I) =
    ∏ i : Fin m, (volume.restrict I) (s i)
  rw [Measure.pi_pi]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Measure.restrict_apply (hs i)]

/-- Monotonicity of `boxMeas` in the interval `I`. -/
lemma boxMeas_mono {I1 I2 : Set ℝ} (h : I1 ⊆ I2) (m : ℕ) :
    boxMeas I1 m ≤ boxMeas I2 m := by
  rw [boxMeas_eq_volume_restrict, boxMeas_eq_volume_restrict]
  exact Measure.restrict_mono (Set.pi_mono fun _ _ => h) le_rfl

/-- 1D `π`-periodic shift invariance on `(-π/2, π/2)`. -/
lemma integral_Ioo_neg_half_pi_add_of_periodic {g : ℝ → ℝ}
    (hper : Function.Periodic g Real.pi) (c : ℝ) :
    (∫ x in Set.Ioo (-Real.pi / 2) (Real.pi / 2), g (x + c)) =
      ∫ x in Set.Ioo (-Real.pi / 2) (Real.pi / 2), g x := by
  have hle : -Real.pi / 2 ≤ Real.pi / 2 := by linarith [Real.pi_pos]
  rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  rw [← intervalIntegral.integral_of_le hle, ← intervalIntegral.integral_of_le hle]
  rw [intervalIntegral.integral_comp_add_right]
  have hlen : Real.pi / 2 + c = (-Real.pi / 2 + c) + Real.pi := by ring
  have hlen0 : Real.pi / 2 = -Real.pi / 2 + Real.pi := by ring
  rw [hlen, hlen0]
  exact hper.intervalIntegral_add_eq (-Real.pi / 2 + c) (-Real.pi / 2)

/-- 1D `π`-periodic doubling `∫_{-π}^π g = 2 ∫_{-π/2}^{π/2} g`. -/
lemma integral_Ioo_neg_pi_pi_of_periodic {g : ℝ → ℝ}
    (hper : Function.Periodic g Real.pi)
    (hint : IntervalIntegrable g volume (-Real.pi) Real.pi) :
    (∫ x in Set.Ioo (-Real.pi) Real.pi, g x) =
      2 * ∫ x in Set.Ioo (-Real.pi / 2) (Real.pi / 2), g x := by
  have hle1 : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  have hle2 : -Real.pi / 2 ≤ Real.pi / 2 := by linarith [Real.pi_pos]
  rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc, Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  rw [← intervalIntegral.integral_of_le hle1, ← intervalIntegral.integral_of_le hle2]
  have h0_mem : (0 : ℝ) ∈ Set.uIcc (-Real.pi) Real.pi :=
    Set.mem_uIcc.mpr (Or.inl ⟨by linarith [Real.pi_pos], Real.pi_pos.le⟩)
  have h1 : IntervalIntegrable g volume (-Real.pi) 0 :=
    hint.mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc h0_mem)
  have h2 : IntervalIntegrable g volume 0 Real.pi :=
    hint.mono_set (Set.uIcc_subset_uIcc h0_mem Set.right_mem_uIcc)
  rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2]
  have ha : (∫ x in (-Real.pi)..(0 : ℝ), g x) = ∫ x in (-Real.pi / 2)..(Real.pi / 2), g x := by
    have h0 : (0 : ℝ) = -Real.pi + Real.pi := by ring
    have hp : Real.pi / 2 = -Real.pi / 2 + Real.pi := by ring
    rw [h0, hp]; exact hper.intervalIntegral_add_eq (-Real.pi) (-Real.pi / 2)
  have hb : (∫ x in (0 : ℝ)..Real.pi, g x) = ∫ x in (-Real.pi / 2)..(Real.pi / 2), g x := by
    have h0 : Real.pi = 0 + Real.pi := by ring
    have hp : Real.pi / 2 = -Real.pi / 2 + Real.pi := by ring
    conv_lhs => rw [h0]
    conv_rhs => rw [hp]
    exact hper.intervalIntegral_add_eq 0 (-Real.pi / 2)
  rw [ha, hb]; ring

/-- Multi-dimensional `π`-periodic doubling `(-π, π)^m → (-π/2, π/2)^m` with factor `2^m`. -/
lemma integral_boxMeas_neg_pi_pi_eq : ∀ (m : ℕ) (G : (Fin m → ℝ) → ℝ),
    Integrable G (boxMeas (Set.Ioo (-Real.pi) Real.pi) m) →
    (∀ (i : Fin m) (θ : Fin m → ℝ), G (Function.update θ i (θ i + Real.pi)) = G θ) →
    (∫ θ, G θ ∂boxMeas (Set.Ioo (-Real.pi) Real.pi) m) =
      (2 : ℝ) ^ m * ∫ θ, G θ ∂boxMeas (Set.Ioo (-Real.pi / 2) (Real.pi / 2)) m
  | 0, G, _, _ => by
      dsimp only [boxMeas]
      rw [pow_zero, one_mul,
        measure_pi_fin_zero_eq (volume.restrict (Set.Ioo (-Real.pi) Real.pi))
          (volume.restrict (Set.Ioo (-Real.pi / 2) (Real.pi / 2)))]
  | m + 1, G, hGint, hGper => by
      let I1 := Set.Ioo (-Real.pi) Real.pi
      let I2 := Set.Ioo (-Real.pi / 2) (Real.pi / 2)
      have hmp1 := MeasureTheory.measurePreserving_piFinSuccAbove
        (fun _ : Fin (m + 1) => volume.restrict I1) (0 : Fin (m + 1))
      have hmp2 := MeasureTheory.measurePreserving_piFinSuccAbove
        (fun _ : Fin (m + 1) => volume.restrict I2) (0 : Fin (m + 1))
      let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) (0 : Fin (m + 1))
      have hG_comp1 : Integrable (fun p : ℝ × (Fin m → ℝ) => G (e.symm p))
          ((volume.restrict I1).prod (boxMeas I1 m)) :=
        hmp1.symm.integrable_comp_emb e.symm.measurableEmbedding |>.mpr hGint
      have hLHS : (∫ θ, G θ ∂boxMeas I1 (m + 1)) =
          ∫ x in I1, ∫ y, G (e.symm (x, y)) ∂boxMeas I1 m := by
        rw [← hmp1.symm.integral_comp' (g := G)]
        exact MeasureTheory.integral_prod (fun p : ℝ × (Fin m → ℝ) => G (e.symm p)) hG_comp1
      have hG_slice_int : ∀ᵐ x ∂volume.restrict I1,
          Integrable (fun y => G (e.symm (x, y))) (boxMeas I1 m) :=
        hG_comp1.prod_right_ae
      have hinner_eq : ∀ᵐ x ∂volume.restrict I1,
          (∫ y, G (e.symm (x, y)) ∂boxMeas I1 m) =
            (2 : ℝ) ^ m * ∫ y, G (e.symm (x, y)) ∂boxMeas I2 m := by
        filter_upwards [hG_slice_int] with x hx
        refine integral_boxMeas_neg_pi_pi_eq m (fun y => G (e.symm (x, y))) hx fun i y => ?_
        have hupd : e.symm (x, Function.update y i (y i + Real.pi)) =
            Function.update (e.symm (x, y)) i.succ (e.symm (x, y) i.succ + Real.pi) := by
          ext j
          refine Fin.cases ?_ (fun k => ?_) j
          · simp [e, Function.update_of_ne (Fin.succ_ne_zero i).symm]
          · by_cases hk : k = i
            · subst hk; simp [e]
            · simp [e, hk, (Fin.succ_injective m).ne hk]
        rw [hupd, hGper i.succ]
      rw [hLHS, integral_congr_ae hinner_eq, integral_const_mul]
      let F : ℝ → ℝ := fun x => ∫ y, G (e.symm (x, y)) ∂boxMeas I2 m
      have hFper : Function.Periodic F Real.pi := fun x => by
        simp only [F]
        congr 1; ext y
        have hupd : e.symm (x + Real.pi, y) =
            Function.update (e.symm (x, y)) 0 (e.symm (x, y) 0 + Real.pi) := by
          ext j
          refine Fin.cases ?_ (fun k => ?_) j
          · simp [e]
          · simp [e]
        rw [hupd, hGper 0]
      have hsub : I2 ⊆ I1 := by
        intro x hx; simp only [I1, I2, Set.mem_Ioo] at hx ⊢
        constructor <;> linarith [Real.pi_pos]
      have hprod_le : (volume.restrict I1).prod (boxMeas I2 m) ≤
          (volume.restrict I1).prod (boxMeas I1 m) :=
        Measure.prod_mono le_rfl (boxMeas_mono hsub m)
      have hG_comp12 : Integrable (fun p : ℝ × (Fin m → ℝ) => G (e.symm p))
          ((volume.restrict I1).prod (boxMeas I2 m)) :=
        hG_comp1.mono_measure hprod_le
      have hF_int : IntegrableOn F I1 := hG_comp12.integral_prod_left
      have hF_ii : IntervalIntegrable F volume (-Real.pi) Real.pi := by
        rw [intervalIntegrable_iff_integrableOn_Ioo_of_le (by linarith [Real.pi_pos])]
        exact hF_int
      have h1d := integral_Ioo_neg_pi_pi_of_periodic hFper hF_ii
      rw [show (∫ x in I1, ∫ y, G (e.symm (x, y)) ∂boxMeas I2 m) = ∫ x in I1, F x from rfl, h1d]
      have hprod_le2 : (volume.restrict I2).prod (boxMeas I2 m) ≤
          (volume.restrict I1).prod (boxMeas I2 m) :=
        Measure.prod_mono (Measure.restrict_mono hsub le_rfl) le_rfl
      have hG_comp2 : Integrable (fun p : ℝ × (Fin m → ℝ) => G (e.symm p))
          ((volume.restrict I2).prod (boxMeas I2 m)) :=
        hG_comp12.mono_measure hprod_le2
      have hRHS : (∫ x in I2, F x) = ∫ θ, G θ ∂boxMeas I2 (m + 1) := by
        rw [← hmp2.symm.integral_comp' (g := G)]
        exact (MeasureTheory.integral_prod (fun p : ℝ × (Fin m → ℝ) => G (e.symm p)) hG_comp2).symm
      rw [hRHS, pow_succ']; ring

/-- Backward path-shear induction on `boxMeas (-π/2, π/2) (m + 1)`: shifts
`φ r ↦ φ (r - 1) + π/2 + δ_{r-1}` from `r = m` down to `r = 1`, eliminating `φ 0` and
producing a factor of `π`. -/
lemma integral_path_shear : ∀ (m : ℕ) (a : Fin m → ℝ) (a_close shift : ℝ),
    (∀ j : Fin m, 0 ≤ a j) → 0 ≤ a_close →
    (∫ φ, Real.exp (-((∑ j : Fin m, a j * (Real.cos (φ j.succ - φ j.castSucc)) ^ 2) +
        a_close * (Real.cos (φ 0 - φ (Fin.last m) + shift)) ^ 2))
      ∂boxMeas (Set.Ioo (-Real.pi / 2) (Real.pi / 2)) (m + 1)) =
    Real.pi * ∫ δ, Real.exp (-((∑ j : Fin m, a j * (Real.sin (δ j)) ^ 2) +
        a_close * (Real.cos (-(m : ℝ) * (Real.pi / 2) - (∑ j : Fin m, δ j) + shift)) ^ 2))
      ∂boxMeas (Set.Ioo (-Real.pi / 2) (Real.pi / 2)) m
  | 0, a, a_close, shift, _, _ => by
      let I := Set.Ioo (-Real.pi / 2) (Real.pi / 2)
      have hconst : ∀ φ : Fin 1 → ℝ,
          Real.exp (-((∑ j : Fin 0, a j * (Real.cos (φ j.succ - φ j.castSucc)) ^ 2) +
              a_close * (Real.cos (φ 0 - φ (Fin.last 0) + shift)) ^ 2)) =
            Real.exp (-(a_close * (Real.cos shift) ^ 2)) := fun φ => by
        simp [Fin.last]
      simp_rw [hconst]
      rw [integral_const]
      have hvol1 : (boxMeas I 1).real Set.univ = Real.pi := by
        rw [Measure.real, Measure.pi_univ, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
          pow_one, Measure.restrict_apply_univ, Real.volume_Ioo]
        have h : Real.pi / 2 - -Real.pi / 2 = Real.pi := by ring
        rw [h, ENNReal.toReal_ofReal Real.pi_nonneg]
      have hvol0 : (boxMeas (Set.Ioo (-Real.pi / 2) (Real.pi / 2)) 0).real Set.univ = 1 := by
        rw [Measure.real, Measure.pi_univ]; simp
      rw [hvol1, smul_eq_mul]
      simp [hvol0, smul_eq_mul]
  | m + 1, a, a_close, shift, ha, hac => by
      let I := Set.Ioo (-Real.pi / 2) (Real.pi / 2)
      have hmp := MeasureTheory.measurePreserving_piFinSuccAbove
        (fun _ : Fin (m + 2) => volume.restrict I) (Fin.last (m + 1))
      let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 2) => ℝ) (Fin.last (m + 1))
      let f : (Fin (m + 2) → ℝ) → ℝ := fun φ =>
        Real.exp (-((∑ j : Fin (m + 1), a j * (Real.cos (φ j.succ - φ j.castSucc)) ^ 2) +
          a_close * (Real.cos (φ 0 - φ (Fin.last (m + 1)) + shift)) ^ 2))
      have hf_cont : Continuous f := by unfold f; fun_prop
      have hf_le1 : ∀ φ, ‖f φ‖ ≤ 1 := fun φ => by
        rw [Real.norm_of_nonneg (Real.exp_nonneg _), Real.exp_le_one_iff]
        have h1 : 0 ≤ ∑ j : Fin (m + 1), a j * (Real.cos (φ j.succ - φ j.castSucc)) ^ 2 :=
          Finset.sum_nonneg fun j _ => mul_nonneg (ha j) (sq_nonneg _)
        have h2 : 0 ≤ a_close * (Real.cos (φ 0 - φ (Fin.last (m + 1)) + shift)) ^ 2 :=
          mul_nonneg hac (sq_nonneg _)
        linarith
      have hf_int : Integrable f (boxMeas I (m + 2)) :=
        (integrable_const (1 : ℝ)).mono' hf_cont.aestronglyMeasurable
          (Filter.Eventually.of_forall hf_le1)
      have hcomp_int : Integrable (fun p : ℝ × (Fin (m + 1) → ℝ) => f (e.symm p))
          ((volume.restrict I).prod (boxMeas I (m + 1))) :=
        hmp.symm.integrable_comp_emb e.symm.measurableEmbedding |>.mpr hf_int
      have hLHS : (∫ φ, f φ ∂boxMeas I (m + 2)) =
          ∫ ψ, (∫ x in I, f (e.symm (x, ψ))) ∂boxMeas I (m + 1) := by
        rw [← hmp.symm.integral_comp' (g := f)]
        exact MeasureTheory.integral_prod_symm (fun p : ℝ × (Fin (m + 1) → ℝ) => f (e.symm p)) hcomp_int
      have he_last : ∀ x ψ, e.symm (x, ψ) (Fin.last (m + 1)) = x := fun x ψ => by
        simp [e]
      have he_cast : ∀ (x : ℝ) (ψ : Fin (m + 1) → ℝ) (i : Fin (m + 1)),
          e.symm (x, ψ) i.castSucc = ψ i := fun x ψ i => by
        simp [e]
      have hslice_eq : ∀ ψ : Fin (m + 1) → ℝ,
          (∫ x in I, f (e.symm (x, ψ))) =
            ∫ x in I,
              Real.exp (-(a (Fin.last m) * (Real.sin x) ^ 2)) *
                Real.exp (-((∑ j : Fin m, a j.castSucc * (Real.cos (ψ j.succ - ψ j.castSucc)) ^ 2) +
                  a_close * (Real.cos (ψ 0 - ψ (Fin.last m) + (shift - Real.pi / 2 - x))) ^ 2)) := by
        intro ψ
        have hper : Function.Periodic (fun x => f (e.symm (x, ψ))) Real.pi := fun x => by
          simp only [f]
          congr 2
          rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
          have hhead : ∀ j : Fin m,
              a j.castSucc * (Real.cos (e.symm (x + Real.pi, ψ) j.castSucc.succ -
                e.symm (x + Real.pi, ψ) j.castSucc.castSucc)) ^ 2 =
              a j.castSucc * (Real.cos (e.symm (x, ψ) j.castSucc.succ -
                e.symm (x, ψ) j.castSucc.castSucc)) ^ 2 := fun j => by
            have h1 : j.castSucc.succ = j.succ.castSucc := rfl
            rw [h1, he_cast, he_cast, he_cast, he_cast]
          have htail_cos :
              (Real.cos (e.symm (x + Real.pi, ψ) (Fin.last m).succ -
                e.symm (x + Real.pi, ψ) (Fin.last m).castSucc)) ^ 2 =
              (Real.cos (e.symm (x, ψ) (Fin.last m).succ -
                e.symm (x, ψ) (Fin.last m).castSucc)) ^ 2 := by
            have hls : (Fin.last m).succ = Fin.last (m + 1) := by ext; simp
            rw [hls, he_last, he_last, he_cast, he_cast]
            have harg : x + Real.pi - ψ (Fin.last m) = (x - ψ (Fin.last m)) + Real.pi := by ring
            rw [harg, Real.cos_add_pi, neg_sq]
          have hclose_cos :
              (Real.cos (e.symm (x + Real.pi, ψ) 0 - e.symm (x + Real.pi, ψ) (Fin.last (m + 1)) +
                shift)) ^ 2 =
              (Real.cos (e.symm (x, ψ) 0 - e.symm (x, ψ) (Fin.last (m + 1)) + shift)) ^ 2 := by
            have h0 : (0 : Fin (m + 2)) = (0 : Fin (m + 1)).castSucc := rfl
            rw [h0, he_cast, he_cast, he_last, he_last]
            have harg : ψ 0 - (x + Real.pi) + shift = (ψ 0 - x + shift) - Real.pi := by ring
            rw [harg, Real.cos_sub_pi, neg_sq]
          simp_rw [hhead, htail_cos, hclose_cos]
        rw [← integral_Ioo_neg_half_pi_add_of_periodic hper (ψ (Fin.last m) + Real.pi / 2)]
        refine setIntegral_congr_fun measurableSet_Ioo fun x _ => ?_
        simp only [f]
        rw [← Real.exp_add]
        congr 1
        rw [Fin.sum_univ_castSucc]
        have hhead : ∀ j : Fin m,
            e.symm (x + (ψ (Fin.last m) + Real.pi / 2), ψ) j.castSucc.succ -
              e.symm (x + (ψ (Fin.last m) + Real.pi / 2), ψ) j.castSucc.castSucc =
            ψ j.succ - ψ j.castSucc := fun j => by
          have h1 : j.castSucc.succ = j.succ.castSucc := rfl
          rw [h1, he_cast, he_cast]
        have hlast_cos :
            (Real.cos (e.symm (x + (ψ (Fin.last m) + Real.pi / 2), ψ) (Fin.last m).succ -
              e.symm (x + (ψ (Fin.last m) + Real.pi / 2), ψ) (Fin.last m).castSucc)) ^ 2 =
            (Real.sin x) ^ 2 := by
          have hls : (Fin.last m).succ = Fin.last (m + 1) := by ext; simp
          rw [hls, he_last, he_cast]
          have harg : x + (ψ (Fin.last m) + Real.pi / 2) - ψ (Fin.last m) = x + Real.pi / 2 := by ring
          rw [harg, Real.cos_add_pi_div_two, neg_sq]
        have hclose_arg :
            e.symm (x + (ψ (Fin.last m) + Real.pi / 2), ψ) 0 -
              e.symm (x + (ψ (Fin.last m) + Real.pi / 2), ψ) (Fin.last (m + 1)) + shift =
            ψ 0 - ψ (Fin.last m) + (shift - Real.pi / 2 - x) := by
          have h0 : (0 : Fin (m + 2)) = (0 : Fin (m + 1)).castSucc := rfl
          rw [h0, he_cast, he_last]; ring
        simp_rw [hhead, hlast_cos, hclose_arg]
        ring
      rw [hLHS]
      simp_rw [hslice_eq]
      let G : ℝ × (Fin (m + 1) → ℝ) → ℝ := fun p =>
        Real.exp (-(a (Fin.last m) * (Real.sin p.1) ^ 2)) *
          Real.exp (-((∑ j : Fin m, a j.castSucc * (Real.cos (p.2 j.succ - p.2 j.castSucc)) ^ 2) +
            a_close * (Real.cos (p.2 0 - p.2 (Fin.last m) + (shift - Real.pi / 2 - p.1))) ^ 2))
      have hG_int : Integrable G ((volume.restrict I).prod (boxMeas I (m + 1))) := by
        refine (integrable_const (1 : ℝ)).mono' (by unfold G; fun_prop)
          (Filter.Eventually.of_forall fun p => ?_)
        rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _)),
          ← Real.exp_add, Real.exp_le_one_iff]
        have h1 : 0 ≤ a (Fin.last m) * (Real.sin p.1) ^ 2 := mul_nonneg (ha _) (sq_nonneg _)
        have h2 : 0 ≤ ∑ j : Fin m, a j.castSucc * (Real.cos (p.2 j.succ - p.2 j.castSucc)) ^ 2 :=
          Finset.sum_nonneg fun j _ => mul_nonneg (ha _) (sq_nonneg _)
        have h3 : 0 ≤ a_close * (Real.cos (p.2 0 - p.2 (Fin.last m) +
            (shift - Real.pi / 2 - p.1))) ^ 2 := mul_nonneg hac (sq_nonneg _)
        linarith
      rw [← MeasureTheory.integral_prod_symm G hG_int, MeasureTheory.integral_prod G hG_int]
      have hstep : ∀ x : ℝ,
          (∫ ψ, G (x, ψ) ∂boxMeas I (m + 1)) =
            Real.pi * ∫ δ,
              Real.exp (-(a (Fin.last m) * (Real.sin x) ^ 2)) *
                Real.exp (-((∑ j : Fin m, a j.castSucc * (Real.sin (δ j)) ^ 2) +
                  a_close * (Real.cos (-(m : ℝ) * (Real.pi / 2) - (∑ j : Fin m, δ j) +
                    (shift - Real.pi / 2 - x))) ^ 2))
              ∂boxMeas I m := by
        intro x
        simp only [G, integral_const_mul]
        rw [integral_path_shear m (fun j => a j.castSucc) a_close (shift - Real.pi / 2 - x)
          (fun j => ha j.castSucc) hac]
        ring
      simp_rw [hstep, integral_const_mul]
      congr 1
      have hmp' := MeasureTheory.measurePreserving_piFinSuccAbove
        (fun _ : Fin (m + 1) => volume.restrict I) (Fin.last m)
      let e' := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) (Fin.last m)
      let H : (Fin (m + 1) → ℝ) → ℝ := fun δ' =>
        Real.exp (-((∑ j : Fin (m + 1), a j * (Real.sin (δ' j)) ^ 2) +
          a_close * (Real.cos (-((m + 1 : ℕ) : ℝ) * (Real.pi / 2) - (∑ j : Fin (m + 1), δ' j) +
            shift)) ^ 2))
      have hH_int : Integrable H (boxMeas I (m + 1)) := by
        refine (integrable_const (1 : ℝ)).mono' (by unfold H; fun_prop)
          (Filter.Eventually.of_forall fun δ' => ?_)
        rw [Real.norm_of_nonneg (Real.exp_nonneg _), Real.exp_le_one_iff]
        have h1 : 0 ≤ ∑ j : Fin (m + 1), a j * (Real.sin (δ' j)) ^ 2 :=
          Finset.sum_nonneg fun j _ => mul_nonneg (ha j) (sq_nonneg _)
        have h2 : 0 ≤ a_close * (Real.cos (-((m + 1 : ℕ) : ℝ) * (Real.pi / 2) -
            (∑ j : Fin (m + 1), δ' j) + shift)) ^ 2 := mul_nonneg hac (sq_nonneg _)
        linarith
      have hH_comp : Integrable (fun p : ℝ × (Fin m → ℝ) => H (e'.symm p))
          ((volume.restrict I).prod (boxMeas I m)) :=
        hmp'.symm.integrable_comp_emb e'.symm.measurableEmbedding |>.mpr hH_int
      have hRHS : (∫ δ', H δ' ∂boxMeas I (m + 1)) =
          ∫ x in I, ∫ δ, H (e'.symm (x, δ)) ∂boxMeas I m := by
        rw [← hmp'.symm.integral_comp' (g := H)]
        exact MeasureTheory.integral_prod (fun p : ℝ × (Fin m → ℝ) => H (e'.symm p)) hH_comp
      rw [hRHS]
      refine setIntegral_congr_fun measurableSet_Ioo fun x _ => ?_
      rw [← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun δ => ?_)
      simp only [H, ← Real.exp_add]
      congr 1
      rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
      have he'_last : e'.symm (x, δ) (Fin.last m) = x := by simp [e']
      have he'_cast : ∀ j : Fin m, e'.symm (x, δ) j.castSucc = δ j := fun j => by
        simp [e']
      simp_rw [he'_last, he'_cast]
      have hcast : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
      rw [hcast]
      have harg : -((m : ℝ) + 1) * (Real.pi / 2) - ((∑ j : Fin m, δ j) + x) + shift =
          -(m : ℝ) * (Real.pi / 2) - (∑ j : Fin m, δ j) + (shift - Real.pi / 2 - x) := by ring
      rw [harg]
      ring

/-- Trig parity identity: `cos²(-(n - 1) * (π / 2) - S) = closingTrig n S` for all `n ≥ 1`. -/
lemma cos_sq_closing_eq_closingTrig {n : ℕ} (hn : 1 ≤ n) (S : ℝ) :
    (Real.cos (-(((n - 1 : ℕ) : ℝ)) * (Real.pi / 2) - S)) ^ 2 = closingTrig n S := by
  unfold closingTrig
  split_ifs with heven
  · rcases heven with ⟨m, hm⟩
    have hsub : ((n - 1 : ℕ) : ℝ) = 2 * (m : ℝ) - 1 := by
      have h1 : n - 1 + 1 = 2 * m := by omega
      have h2 : ((n - 1 : ℕ) : ℝ) + 1 = 2 * (m : ℝ) := by exact_mod_cast h1
      linarith
    rw [hsub]
    have harg : -(2 * (m : ℝ) - 1) * (Real.pi / 2) - S =
        (Real.pi / 2 - S) + (-(m : ℤ) : ℤ) * Real.pi := by
      push_cast; ring
    rw [harg]
    have hper : Real.cos ((Real.pi / 2 - S) + (-(m : ℤ) : ℤ) * Real.pi) ^ 2 =
        Real.cos (Real.pi / 2 - S) ^ 2 := by
      have hp : Function.Periodic (fun x : ℝ => (Real.cos x) ^ 2) Real.pi := fun x => by
        dsimp only; rw [Real.cos_add_pi, neg_sq]
      exact hp.int_mul (-(m : ℤ)) (Real.pi / 2 - S)
    rw [hper, Real.cos_pi_div_two_sub]
  · have hodd : Odd n := Nat.not_even_iff_odd.mp heven
    rcases hodd with ⟨m, hm⟩
    have hsub : ((n - 1 : ℕ) : ℝ) = 2 * (m : ℝ) := by
      have h1 : n - 1 = 2 * m := by omega
      exact_mod_cast h1
    rw [hsub]
    have harg : -(2 * (m : ℝ)) * (Real.pi / 2) - S = (-S) + (-(m : ℤ) : ℤ) * Real.pi := by
      push_cast; ring
    rw [harg]
    have hper : Real.cos ((-S) + (-(m : ℤ) : ℤ) * Real.pi) ^ 2 = Real.cos (-S) ^ 2 := by
      have hp : Function.Periodic (fun x : ℝ => (Real.cos x) ^ 2) Real.pi := fun x => by
        dsimp only; rw [Real.cos_add_pi, neg_sq]
      exact hp.int_mul (-(m : ℤ)) (-S)
    rw [hper, Real.cos_neg]

/-- Multi-dimensional coordinate scaling on `boxMeas (Ioo (-a) a) d`:
for `a > 0` and positive scales `s : Fin d → ℝ`,
`∫ δ ∂boxMeas (Ioo (-a) a) d, G δ = (∏ j, s j) * ∫ w in {w | ∀ j, |s j * w j| ≤ a}, G (fun j => s j * w j)`. -/
lemma integral_boxMeas_scale : ∀ (d : ℕ) (a : ℝ) (_ha : 0 < a) (s : Fin d → ℝ)
    (_hs : ∀ j : Fin d, 0 < s j) (G : (Fin d → ℝ) → ℝ),
    Integrable G (boxMeas (Set.Ioo (-a) a) d) →
    (∫ δ, G δ ∂boxMeas (Set.Ioo (-a) a) d) =
      (∏ j : Fin d, s j) *
        ∫ w in {w : Fin d → ℝ | ∀ j : Fin d, |s j * w j| ≤ a}, G (fun j => s j * w j)
  | 0, a, _, s, _, G, _ => by
      have hset : {w : Fin 0 → ℝ | ∀ j : Fin 0, |s j * w j| ≤ a} = Set.univ := by
        ext w; simp
      rw [hset, Measure.restrict_univ, Finset.univ_eq_empty, Finset.prod_empty, one_mul]
      have hfun : (fun w : Fin 0 → ℝ => G (fun j => s j * w j)) = G := by
        ext w; congr 1; ext j; exact Fin.elim0 j
      rw [hfun]
      exact congrArg (fun μ => ∫ w, G w ∂μ) (measure_pi_fin_zero_eq _ _)
  | d + 1, a, ha, s, hs, G, hGint => by
      let I := Set.Ioo (-a) a
      let J0 := Set.Icc (-(a / s 0)) (a / s 0)
      let Jtail : Set (Fin d → ℝ) := {w : Fin d → ℝ | ∀ j : Fin d, |s j.succ * w j| ≤ a}
      have hJtail_meas : MeasurableSet Jtail := by
        have : Jtail = ⋂ j : Fin d, {w : Fin d → ℝ | |s j.succ * w j| ≤ a} := by ext w; simp [Jtail]
        rw [this]
        exact MeasurableSet.iInter fun j =>
          (isClosed_le ((continuous_const.mul (continuous_apply j)).abs) continuous_const).measurableSet
      have hmp := MeasureTheory.measurePreserving_piFinSuccAbove
        (fun _ : Fin (d + 1) => volume.restrict I) (0 : Fin (d + 1))
      have hmpV := MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (d + 1) => ℝ) 0
      let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) => ℝ) (0 : Fin (d + 1))
      have hG_comp : Integrable (fun p : ℝ × (Fin d → ℝ) => G (e.symm p))
          ((volume.restrict I).prod (boxMeas I d)) :=
        hmp.symm.integrable_comp_emb e.symm.measurableEmbedding |>.mpr hGint
      have hLHS : (∫ δ, G δ ∂boxMeas I (d + 1)) =
          ∫ x in I, ∫ y, G (e.symm (x, y)) ∂boxMeas I d := by
        rw [← hmp.symm.integral_comp' (g := G)]
        exact MeasureTheory.integral_prod (fun p : ℝ × (Fin d → ℝ) => G (e.symm p)) hG_comp
      have hinner_ae : ∀ᵐ x ∂volume.restrict I,
          (∫ y, G (e.symm (x, y)) ∂boxMeas I d) =
            (∏ j : Fin d, s j.succ) *
              ∫ z in Jtail, G (e.symm (x, fun j => s j.succ * z j)) := by
        filter_upwards [hG_comp.prod_right_ae] with x hx
        exact integral_boxMeas_scale d a ha (fun j => s j.succ) (fun j => hs j.succ)
          (fun y => G (e.symm (x, y))) hx
      rw [hLHS, integral_congr_ae hinner_ae, integral_const_mul]
      have h1d : ∀ f1 : ℝ → ℝ,
          (∫ x in I, f1 x) = s 0 * ∫ u in J0, f1 (s 0 * u) := fun f1 => by
        have hI_ae : volume.restrict I = volume.restrict (Set.Ioc (-a) a) :=
          Measure.restrict_congr_set Ioo_ae_eq_Ioc
        have hJ_ae : volume.restrict J0 = volume.restrict (Set.Ioc (-(a / s 0)) (a / s 0)) :=
          Measure.restrict_congr_set Ioc_ae_eq_Icc.symm
        rw [hI_ae, hJ_ae]
        have hle1 : -a ≤ a := by linarith
        have hle2 : -(a / s 0) ≤ a / s 0 := by
          have : 0 ≤ a / s 0 := div_nonneg ha.le (hs 0).le
          linarith
        rw [← intervalIntegral.integral_of_le hle1, ← intervalIntegral.integral_of_le hle2]
        have hcomp := intervalIntegral.integral_comp_mul_left f1 (hs 0).ne'
          (a := -(a / s 0)) (b := a / s 0)
        have hm1 : s 0 * -(a / s 0) = -a := by field_simp [(hs 0).ne']
        have hm2 : s 0 * (a / s 0) = a := by field_simp [(hs 0).ne']
        rw [hm1, hm2] at hcomp
        rw [hcomp, smul_eq_mul]
        field_simp [(hs 0).ne']
      rw [h1d (fun x => ∫ z in Jtail, G (e.symm (x, fun j => s j.succ * z j)))]
      rw [← mul_assoc, mul_comm (∏ j : Fin d, s j.succ) (s 0), ← Fin.prod_univ_succ]
      congr 1
      have hset_pre : e ⁻¹' (J0 ×ˢ Jtail) =
          {w : Fin (d + 1) → ℝ | ∀ j : Fin (d + 1), |s j * w j| ≤ a} := by
        ext w
        have he1 : (e w).1 = w 0 := rfl
        have he2 : (e w).2 = fun j : Fin d => w j.succ := rfl
        simp only [Set.mem_preimage, Set.mem_prod, J0, Jtail, Set.mem_Icc, Set.mem_ofPred_eq,
          he1, he2, Fin.forall_fin_succ]
        constructor
        · rintro ⟨⟨h1, h2⟩, htail⟩
          refine ⟨?_, htail⟩
          rw [abs_le]
          have hs0 := hs 0
          constructor
          · have hmul := mul_le_mul_of_nonneg_left h1 hs0.le
            have heq : s 0 * -(a / s 0) = -a := by field_simp [hs0.ne']
            linarith
          · have hmul := mul_le_mul_of_nonneg_left h2 hs0.le
            have heq : s 0 * (a / s 0) = a := by field_simp [hs0.ne']
            linarith
        · rintro ⟨h0, htail⟩
          refine ⟨?_, htail⟩
          have hs0 := hs 0
          have habs := abs_le.mp h0
          constructor
          · rw [← neg_div, div_le_iff₀ hs0]; linarith [mul_comm (s 0) (w 0)]
          · rw [le_div_iff₀ hs0]; linarith [mul_comm (s 0) (w 0)]
      -- Integrability of `G (fun j => s j * w j)` on the scaled box via diagonal scaling `T`.
      let T : (Fin (d + 1) → ℝ) ≃ₗ[ℝ] (Fin (d + 1) → ℝ) :=
        LinearEquiv.piCongrRight fun j => LinearEquiv.smulOfNeZero ℝ ℝ (s j) (hs j).ne'
      have hT_det : |LinearMap.det T.toLinearMap| = ∏ j : Fin (d + 1), s j := by
        have hdiag : LinearMap.det T.toLinearMap = ∏ j : Fin (d + 1), s j := by
          have hm : LinearMap.toMatrix' T.toLinearMap = Matrix.diagonal s := by
            ext i j
            simp [T, Matrix.diagonal, LinearMap.toMatrix'_apply, Pi.single_apply]
          rw [← LinearMap.det_toMatrix', hm, Matrix.det_diagonal]
        rw [hdiag, abs_of_pos (Finset.prod_pos fun j _ => hs j)]
      have hT_det_ne : LinearMap.det T.toLinearMap ≠ 0 := by
        intro h0; rw [h0, abs_zero] at hT_det
        exact (Finset.prod_pos fun j _ => hs j).ne hT_det
      have hG_scaled_int : IntegrableOn (fun w : Fin (d + 1) → ℝ => G (fun j => s j * w j))
          {w : Fin (d + 1) → ℝ | ∀ j : Fin (d + 1), |s j * w j| ≤ a} := by
        have hI_ae : boxMeas I (d + 1) =
            volume.restrict (Set.univ.pi fun _ : Fin (d + 1) => Set.Icc (-a) a) := by
          rw [boxMeas_eq_volume_restrict]
          refine Measure.restrict_congr_set ?_
          have hsub : Set.univ.pi (fun _ : Fin (d + 1) => I) ⊆
              Set.univ.pi (fun _ : Fin (d + 1) => Set.Icc (-a) a) :=
            Set.pi_mono fun _ _ => Set.Ioo_subset_Icc_self
          have hdiff : volume (Set.univ.pi (fun _ : Fin (d + 1) => Set.Icc (-a) a) \
              Set.univ.pi (fun _ : Fin (d + 1) => I)) = 0 := by
            refine measure_mono_null (t := ⋃ j : Fin (d + 1),
                {y : Fin (d + 1) → ℝ | y j ∈ Set.Icc (-a) a \ I}) ?_ ?_
            · intro y hy
              simp only [Set.mem_sdiff, Set.mem_univ_pi] at hy
              have ⟨j, hj⟩ := not_forall.mp hy.2
              exact Set.mem_iUnion.mpr ⟨j, hy.1 j, hj⟩
            · refine measure_iUnion_null fun j => ?_
              have hmpj := MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (d + 1) => ℝ) j
              have hpre : {y : Fin (d + 1) → ℝ | y j ∈ Set.Icc (-a) a \ I} =
                  (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) => ℝ) j) ⁻¹'
                    ((Set.Icc (-a) a \ I) ×ˢ Set.univ) := by
                ext y; simp
              rw [hpre, hmpj.measure_preimage (by
                exact (measurableSet_Icc.diff measurableSet_Ioo).prod MeasurableSet.univ |>.nullMeasurableSet)]
              rw [Measure.volume_eq_prod, Measure.prod_prod]
              have hnull : volume (Set.Icc (-a) a \ I) = 0 := by
                have h2 : Set.Icc (-a) a \ I = {-a, a} := by
                  ext x; simp only [I, Set.mem_sdiff, Set.mem_Icc, Set.mem_Ioo,
                    Set.mem_insert_iff, Set.mem_singleton_iff]
                  constructor
                  · intro ⟨⟨h1, h2⟩, hn⟩
                    by_cases hx1 : x = -a
                    · exact Or.inl hx1
                    · have hlt1 : -a < x := lt_of_le_of_ne h1 (Ne.symm hx1)
                      have hge2 : a ≤ x := not_lt.mp fun hlt2 => hn ⟨hlt1, hlt2⟩
                      exact Or.inr (le_antisymm h2 hge2)
                  · rintro (rfl | rfl) <;> refine ⟨⟨by linarith, by linarith⟩, fun h => by linarith [h.1, h.2]⟩
                rw [h2, Set.insert_eq, measure_union_null (by simp) (by simp)]
              rw [hnull, zero_mul]
          exact MeasureTheory.ae_eq_set.mpr ⟨by rw [Set.sdiff_eq_empty.mpr hsub]; simp, hdiff⟩
        rw [hI_ae] at hGint
        have hT_pre : T ⁻¹' (Set.univ.pi fun _ : Fin (d + 1) => Set.Icc (-a) a) =
            {w : Fin (d + 1) → ℝ | ∀ j : Fin (d + 1), |s j * w j| ≤ a} := by
          ext w
          simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_Icc, Set.mem_ofPred_eq, T,
            LinearEquiv.piCongrRight_apply, LinearEquiv.smulOfNeZero_apply, smul_eq_mul, abs_le]
        have hT_meas : Measurable (T : (Fin (d + 1) → ℝ) → (Fin (d + 1) → ℝ)) :=
          T.toContinuousLinearEquiv.continuous.measurable
        have hT_map : Measure.map T volume = ENNReal.ofReal |LinearMap.det T.toLinearMap|⁻¹ • volume := by
          ext u hu
          rw [Measure.map_apply hT_meas hu]
          change volume (T.toLinearMap ⁻¹' u) = _
          rw [Measure.addHaar_preimage_linearMap volume hT_det_ne u, abs_inv]
          rfl
        have hT_me : MeasurableEmbedding T := T.toContinuousLinearEquiv.toHomeomorph.measurableEmbedding
        have hGint_smul : Integrable G
            ((Measure.map T volume).restrict (Set.univ.pi fun _ : Fin (d + 1) => Set.Icc (-a) a)) := by
          rw [hT_map, Measure.restrict_smul]
          exact hGint.smul_measure ENNReal.ofReal_ne_top
        rw [Measure.restrict_map hT_me.measurable (MeasurableSet.univ_pi fun _ => measurableSet_Icc),
          hT_pre] at hGint_smul
        exact hT_me.integrable_map_iff.mp hGint_smul
      have hmp_res : MeasurePreserving e
          (volume.restrict {w : Fin (d + 1) → ℝ | ∀ j : Fin (d + 1), |s j * w j| ≤ a})
          ((volume.restrict J0).prod (volume.restrict Jtail)) := by
        rw [← hset_pre, Measure.prod_restrict, ← Measure.volume_eq_prod]
        exact hmpV.restrict_preimage (measurableSet_Icc.prod hJtail_meas)
      have hG_scaled_prod : Integrable (fun p : ℝ × (Fin d → ℝ) =>
          G (e.symm (s 0 * p.1, fun j => s j.succ * p.2 j)))
          ((volume.restrict J0).prod (volume.restrict Jtail)) := by
        have h1 := hmp_res.symm.integrable_comp_emb e.symm.measurableEmbedding |>.mpr hG_scaled_int
        refine h1.congr (Filter.Eventually.of_forall fun p => ?_)
        dsimp only [Function.comp_apply]
        congr 1; funext j
        refine Fin.cases ?_ (fun k => ?_) j <;> simp [e]
      rw [← MeasureTheory.integral_prod
        (fun p : ℝ × (Fin d → ℝ) => G (e.symm (s 0 * p.1, fun j => s j.succ * p.2 j))) hG_scaled_prod]
      rw [← hmp_res.integral_comp' (g := fun p : ℝ × (Fin d → ℝ) =>
        G (e.symm (s 0 * p.1, fun j => s j.succ * p.2 j)))]
      refine integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
      dsimp only
      congr 1; funext j
      refine Fin.cases ?_ (fun k => ?_) j <;> simp [e, Fin.tail]

/-! ### Sector Decomposition on `[0, ∞)^n` -/

/-- `radialSector n k` is closed, hence measurable. -/
public lemma measurableSet_radialSector (n : ℕ) (k : Fin n) :
    MeasurableSet (radialSector n k) := by
  have heq : radialSector n k =
      (⋂ i : Fin n, {q : Fin n → ℝ | 0 ≤ q i}) ∩
      (⋂ i : Fin n, {q : Fin n → ℝ | edgeSum q i ≤ edgeSum q k}) := by
    ext q; simp [radialSector]
  rw [heq]
  refine (MeasurableSet.iInter fun i =>
    (isClosed_le continuous_const (continuous_apply i)).measurableSet).inter ?_
  refine MeasurableSet.iInter fun i => ?_
  have h1 : Continuous (fun q : Fin n → ℝ => edgeSum q i) := by unfold edgeSum; fun_prop
  have h2 : Continuous (fun q : Fin n → ℝ => edgeSum q k) := by unfold edgeSum; fun_prop
  exact (isClosed_le h1 h2).measurableSet

/-- The `n` radial sectors `Q_k` cover `[0, ∞)^n` for every `n ≥ 1`. -/
public lemma iUnion_radialSector {n : ℕ} (hn : 1 ≤ n) :
    (⋃ k : Fin n, radialSector n k) = {q : Fin n → ℝ | ∀ i : Fin n, 0 ≤ q i} := by
  ext q
  simp only [Set.mem_iUnion, radialSector, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨_, h0, _⟩; exact h0
  · intro h0
    have hne : (Finset.univ : Finset (Fin n)).Nonempty :=
      ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    obtain ⟨k, _, hk⟩ := Finset.exists_max_image Finset.univ (edgeSum q) hne
    exact ⟨k, h0, fun i => hk i (Finset.mem_univ i)⟩

/-- `cycNext` is injective on `Fin n`. -/
lemma cycNext_injective {n : ℕ} : Function.Injective (cycNext (n := n)) := by
  intro i j hij
  have hval := congrArg Fin.val hij
  unfold cycNext at hval
  split_ifs at hval <;> (ext; dsimp at hval; omega)

/-- For `n ≥ 3` and distinct `k ≠ j`, the sector overlap `Q_k ∩ Q_j` has Lebesgue measure zero. -/
public lemma volume_radialSector_inter_eq_zero {n : ℕ} (hn : 3 ≤ n) {k j : Fin n} (hkj : k ≠ j) :
    volume (radialSector n k ∩ radialSector n j) = 0 := by
  let L : (Fin n → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun q => edgeSum q k - edgeSum q j
      map_add' := fun x y => by simp [edgeSum]; ring
      map_smul' := fun c x => by simp [edgeSum]; ring }
  have hsub : radialSector n k ∩ radialSector n j ⊆ (LinearMap.ker L : Set (Fin n → ℝ)) := by
    intro q ⟨hqk, hqj⟩
    simp only [SetLike.mem_coe, LinearMap.mem_ker, L, LinearMap.coe_mk, AddHom.coe_mk]
    linarith [hqk.2 j, hqj.2 k]
  have hker_ne : LinearMap.ker L ≠ ⊤ := by
    intro htop
    have hne_pair : k ≠ cycNext j ∨ cycNext k ≠ j := by
      by_contra h
      push Not at h
      rcases h with ⟨h1, h2⟩
      have h1v := congrArg Fin.val h1
      have h2v := congrArg Fin.val h2
      unfold cycNext at h1v h2v
      split_ifs at h1v h2v <;> (dsimp at h1v h2v; omega)
    have hneq_self : ∀ i : Fin n, i ≠ cycNext i := fun i heq => by
      have hv := congrArg Fin.val heq
      unfold cycNext at hv
      split_ifs at hv <;> (dsimp at hv; omega)
    rcases hne_pair with hkj2 | hjk2
    · have hv : Pi.single k (1 : ℝ) ∈ LinearMap.ker L := by rw [htop]; trivial
      simp only [LinearMap.mem_ker, L, LinearMap.coe_mk, AddHom.coe_mk, edgeSum,
        Pi.single_eq_same, Pi.single_eq_of_ne (hneq_self k).symm,
        Pi.single_eq_of_ne hkj.symm, Pi.single_eq_of_ne hkj2.symm] at hv
      norm_num at hv
    · have hv : Pi.single (cycNext k) (1 : ℝ) ∈ LinearMap.ker L := by rw [htop]; trivial
      have hck_ne_cj : cycNext k ≠ cycNext j := fun heq => hkj (cycNext_injective heq)
      simp only [LinearMap.mem_ker, L, LinearMap.coe_mk, AddHom.coe_mk, edgeSum,
        Pi.single_eq_same, Pi.single_eq_of_ne (hneq_self k),
        Pi.single_eq_of_ne hjk2.symm, Pi.single_eq_of_ne hck_ne_cj.symm] at hv
      norm_num at hv
  exact measure_mono_null hsub (MeasureTheory.Measure.addHaar_submodule volume (LinearMap.ker L) hker_ne)

/-- Sum of `edgeSum q i` over all `i : Fin n` equals `2 * ∑ i, q i`. -/
public lemma sum_edgeSum {n : ℕ} (q : Fin n → ℝ) :
    ∑ i : Fin n, edgeSum q i = 2 * ∑ i : Fin n, q i := by
  unfold edgeSum
  rw [Finset.sum_add_distrib, two_mul]
  congr 1
  exact Equiv.sum_comp (Equiv.ofBijective (cycNext (n := n))
    (Finite.injective_iff_bijective.mp cycNext_injective)) q

/-! ### Main Theorem of Section 1: Exact Integral Reduction (Eq. (1)) -/

/-- Cyclic vertex permutation starting at `k + 1` and ending at `k` (expressed without `% n`). -/
def cyclePathEquiv {n : ℕ} (k : Fin n) : Fin n ≃ Fin n where
  toFun r :=
    if h : k.val + 1 + r.val < n then ⟨k.val + 1 + r.val, h⟩
    else ⟨k.val + 1 + r.val - n, by omega⟩
  invFun i :=
    if h : k.val < i.val then ⟨i.val - (k.val + 1), by omega⟩
    else ⟨i.val + n - (k.val + 1), by omega⟩
  left_inv r := by
    have hk := k.isLt; have hr := r.isLt
    apply Fin.ext
    change (if h1 : k.val < (if h : k.val + 1 + r.val < n then ⟨k.val + 1 + r.val, h⟩
        else ⟨k.val + 1 + r.val - n, by omega⟩ : Fin n).val then _ else _ : Fin n).val = r.val
    by_cases h : k.val + 1 + r.val < n
    · simp only [h, ↓reduceDIte]; split_ifs <;> dsimp only at * <;> omega
    · simp only [h, ↓reduceDIte]; split_ifs <;> dsimp only at * <;> omega
  right_inv i := by
    have hk := k.isLt; have hi := i.isLt
    apply Fin.ext
    change (if h1 : k.val + 1 + (if h : k.val < i.val then ⟨i.val - (k.val + 1), by omega⟩
        else ⟨i.val + n - (k.val + 1), by omega⟩ : Fin n).val < n then _ else _ : Fin n).val = i.val
    by_cases h : k.val < i.val
    · simp only [h, ↓reduceDIte]; split_ifs <;> dsimp only at * <;> omega
    · simp only [h, ↓reduceDIte]; split_ifs <;> dsimp only at * <;> omega

lemma cycNext_cyclePathEquiv_castSucc {n : ℕ} (hn : 2 ≤ n) (k : Fin n) (j : Fin (n - 1)) :
    cycNext (cyclePathEquiv k ⟨j.val, by omega⟩) = cyclePathEquiv k ⟨j.val + 1, by omega⟩ := by
  have hk := k.isLt; have hj := j.isLt
  apply Fin.ext
  unfold cycNext cyclePathEquiv
  simp only [Equiv.coe_fn_mk]
  by_cases h1 : k.val + 1 + j.val < n <;> by_cases h2 : k.val + 1 + (j.val + 1) < n <;>
    simp only [h1, h2, ↓reduceDIte] <;> split_ifs <;> (try dsimp only at *) <;> omega

lemma cycNext_cyclePathEquiv_last {n : ℕ} (hn : 2 ≤ n) (k : Fin n) :
    cycNext (cyclePathEquiv k ⟨n - 1, by omega⟩) = cyclePathEquiv k ⟨0, by omega⟩ := by
  have hk := k.isLt
  apply Fin.ext
  unfold cycNext cyclePathEquiv
  simp only [Equiv.coe_fn_mk]
  by_cases h1 : k.val + 1 + (n - 1) < n <;> by_cases h2 : k.val + 1 + 0 < n <;>
    simp only [h1, h2, ↓reduceDIte] <;> split_ifs <;> (try dsimp only at *) <;> omega

lemma cyclePathEquiv_last {n : ℕ} (hn : 2 ≤ n) (k : Fin n) :
    cyclePathEquiv k ⟨n - 1, by omega⟩ = k := by
  have hk := k.isLt
  apply Fin.ext
  unfold cyclePathEquiv
  simp only [Equiv.coe_fn_mk]
  split_ifs <;> dsimp only at * <;> omega

/-- Reindexing equivalence `Fin (n - 1) ≃ Fin (n - 1)` linking path order `cyclePathEquiv k`
to `omitIdx k`. -/
def pathToOmitEquiv {n : ℕ} (hn : 2 ≤ n) (k : Fin n) : Fin (n - 1) ≃ Fin (n - 1) where
  toFun j := unomitIdx k (cyclePathEquiv k ⟨j.val, by omega⟩) (by
    have hk := k.isLt; have hj := j.isLt
    intro heq
    have hv := congrArg Fin.val heq
    unfold cyclePathEquiv at hv
    simp only [Equiv.coe_fn_mk] at hv
    split_ifs at hv <;> dsimp only at hv <;> omega)
  invFun j :=
    let p := (cyclePathEquiv k).symm (omitIdx k j)
    ⟨p.val, by
      have hp_ne : p ≠ ⟨n - 1, by omega⟩ := by
        intro heq
        have h1 : omitIdx k j = cyclePathEquiv k ⟨n - 1, by omega⟩ := by
          rw [← heq]; simp [p]
        rw [cyclePathEquiv_last hn k] at h1
        have hne : omitIdx k j ≠ k := by
          have hk := k.isLt; have hj := j.isLt
          unfold omitIdx; split_ifs <;> (intro h; have := congrArg Fin.val h; dsimp only at this; omega)
        exact hne h1
      have hval : p.val ≠ n - 1 := fun h => hp_ne (Fin.ext h)
      have hp_lt : p.val < n := p.isLt
      omega⟩
  left_inv j := by
    have hk := k.isLt; have hj := j.isLt
    apply Fin.ext
    have h1 : omitIdx k (unomitIdx k (cyclePathEquiv k ⟨j.val, by omega⟩) (by
        intro heq; have hv := congrArg Fin.val heq; unfold cyclePathEquiv at hv
        simp only [Equiv.coe_fn_mk] at hv; split_ifs at hv <;> dsimp only at hv <;> omega)) =
        cyclePathEquiv k ⟨j.val, by omega⟩ := by
      have hgen : ∀ (x : Fin n) (hx : x ≠ k), omitIdx k (unomitIdx k x hx) = x := by
        intro x hx
        have hxv := x.isLt
        have hne : x.val ≠ k.val := fun h => hx (Fin.ext h)
        apply Fin.ext
        unfold omitIdx unomitIdx
        by_cases hlt : x.val < k.val
        · simp only [hlt, ↓reduceDIte]
        · have hnot : ¬ (x.val - 1 < k.val) := by omega
          simp only [hlt, hnot, ↓reduceDIte]; omega
      exact hgen _ _
    dsimp only
    rw [h1, Equiv.symm_apply_apply]
  right_inv j := by
    have hk := k.isLt; have hj := j.isLt
    apply Fin.ext
    dsimp only
    have h2 : cyclePathEquiv k ⟨((cyclePathEquiv k).symm (omitIdx k j)).val, by
        have hp_ne : (cyclePathEquiv k).symm (omitIdx k j) ≠ ⟨n - 1, by omega⟩ := by
          intro heq
          have h1 : omitIdx k j = cyclePathEquiv k ⟨n - 1, by omega⟩ := by
            rw [← heq]; simp
          rw [cyclePathEquiv_last hn k] at h1
          have hne : omitIdx k j ≠ k := by
            unfold omitIdx; split_ifs <;> (intro h; have := congrArg Fin.val h; dsimp only at this; omega)
          exact hne h1
        have hval : ((cyclePathEquiv k).symm (omitIdx k j)).val ≠ n - 1 := fun h => hp_ne (Fin.ext h)
        have hlt := ((cyclePathEquiv k).symm (omitIdx k j)).isLt
        omega⟩ = omitIdx k j := by
      exact Equiv.apply_symm_apply (cyclePathEquiv k) (omitIdx k j)
    have h3 : ∀ (x : Fin n) (hx : x ≠ k), x = omitIdx k j → (unomitIdx k x hx).val = j.val := by
      rintro _ _ rfl
      unfold omitIdx unomitIdx
      by_cases hlt : j.val < k.val
      · simp only [hlt, ↓reduceDIte]
      · have hnot : ¬ (j.val + 1 < k.val) := by omega
        simp only [hlt, hnot, ↓reduceDIte]; omega
    exact h3 _ _ h2

lemma omitIdx_pathToOmitEquiv {n : ℕ} (hn : 2 ≤ n) (k : Fin n) (j : Fin (n - 1)) :
    omitIdx k (pathToOmitEquiv hn k j) = cyclePathEquiv k ⟨j.val, by omega⟩ := by
  have hk := k.isLt
  have hgen : ∀ (x : Fin n) (hx : x ≠ k), omitIdx k (unomitIdx k x hx) = x := by
    intro x hx
    have hxv := x.isLt
    have hne : x.val ≠ k.val := fun h => hx (Fin.ext h)
    apply Fin.ext
    unfold omitIdx unomitIdx
    by_cases hlt : x.val < k.val
    · simp only [hlt, ↓reduceDIte]
    · have hnot : ¬ (x.val - 1 < k.val) := by omega
      simp only [hlt, hnot, ↓reduceDIte]; omega
  unfold pathToOmitEquiv
  simp only [Equiv.coe_fn_mk]
  exact hgen _ _

/-- Step A+B of `fixed_q_angle_integral`: `(-π, π)^n` to `(-π/2, π/2)^{n-1}` in `omitIdx k` order. -/
lemma fixed_q_angle_to_delta {n : ℕ} (hn : 3 ≤ n) (k : Fin n) {t : ℝ} (ht : 0 < t)
    (q : Fin n → ℝ) :
    let L : ℝ := (1 / 2) * Real.log (t / (2 * (n : ℝ)))
    (∫ θ, Real.exp (-t * klDiv (fun i => logPolar (q i, θ i)))
        ∂boxMeas (Set.Ioo (-Real.pi) Real.pi) n) =
      (2 : ℝ) ^ n * Real.pi *
        ∫ δ, Real.exp (-((∑ j : Fin (n - 1),
            Real.exp (2 * (L - edgeSum q (omitIdx k j))) * (Real.sin (δ j)) ^ 2) +
          Real.exp (2 * (L - edgeSum q k)) * closingTrig n (∑ j : Fin (n - 1), δ j)))
        ∂boxMeas (Set.Ioo (-Real.pi / 2) (Real.pi / 2)) (n - 1) := by
  intro L
  let I1 := Set.Ioo (-Real.pi) Real.pi
  let I2 := Set.Ioo (-Real.pi / 2) (Real.pi / 2)
  have hn_pos : (0 : ℝ) < 2 * (n : ℝ) := by positivity
  have ht2n : Real.exp (2 * L) = t / (2 * (n : ℝ)) := by
    have h : 2 * L = Real.log (t / (2 * (n : ℝ))) := by simp only [L]; ring
    rw [h, Real.exp_log (div_pos ht hn_pos)]
  have hkl_trig : ∀ θ : Fin n → ℝ,
      t * klDiv (fun i => logPolar (q i, θ i)) =
        ∑ i : Fin n, Real.exp (2 * (L - edgeSum q i)) * (Real.cos (θ (cycNext i) - θ i)) ^ 2 := by
    intro θ
    unfold klDiv
    rw [← mul_assoc, mul_one_div, ← ht2n, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold dot2 logPolar edgeSum
    have hdot : Real.exp (-q i) * Real.cos (θ i) * (Real.exp (-q (cycNext i)) * Real.cos (θ (cycNext i))) +
        Real.exp (-q i) * Real.sin (θ i) * (Real.exp (-q (cycNext i)) * Real.sin (θ (cycNext i))) =
        Real.exp (-(q i + q (cycNext i))) * Real.cos (θ (cycNext i) - θ i) := by
      have he : Real.exp (-q i) * Real.exp (-q (cycNext i)) = Real.exp (-(q i + q (cycNext i))) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [Real.cos_sub, ← he]; ring
    rw [hdot, mul_pow, ← Real.exp_nat_mul, ← mul_assoc, ← Real.exp_add]
    congr 2; push_cast; ring
  simp_rw [neg_mul, hkl_trig]
  let G : (Fin n → ℝ) → ℝ := fun θ =>
    Real.exp (-(∑ i : Fin n, Real.exp (2 * (L - edgeSum q i)) *
      (Real.cos (θ (cycNext i) - θ i)) ^ 2))
  have hG_int : Integrable G (boxMeas I1 n) := by
    refine (integrable_const (1 : ℝ)).mono' (by unfold G; fun_prop)
      (Filter.Eventually.of_forall fun θ => ?_)
    rw [Real.norm_of_nonneg (Real.exp_nonneg _), Real.exp_le_one_iff]
    have : 0 ≤ ∑ i : Fin n, Real.exp (2 * (L - edgeSum q i)) *
        (Real.cos (θ (cycNext i) - θ i)) ^ 2 :=
      Finset.sum_nonneg fun _ _ => mul_nonneg (Real.exp_nonneg _) (sq_nonneg _)
    linarith
  have hG_per : ∀ (i0 : Fin n) (θ : Fin n → ℝ), G (Function.update θ i0 (θ i0 + Real.pi)) = G θ := by
    intro i0 θ
    simp only [G]
    congr 2
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    by_cases h1 : cycNext i = i0 <;> by_cases h2 : i = i0
    · rw [h1, h2]; simp
    · rw [h1, Function.update_self, Function.update_of_ne h2]
      have harg : θ i0 + Real.pi - θ i = (θ i0 - θ i) + Real.pi := by ring
      rw [harg, Real.cos_add_pi, neg_sq]
    · rw [Function.update_of_ne h1, h2, Function.update_self]
      have harg : θ (cycNext i0) - (θ i0 + Real.pi) = (θ (cycNext i0) - θ i0) - Real.pi := by ring
      rw [harg, Real.cos_sub_pi, neg_sq]
    · rw [Function.update_of_ne h1, Function.update_of_ne h2]
  rw [show (∫ θ, Real.exp (-(∑ i : Fin n, Real.exp (2 * (L - edgeSum q i)) *
      (Real.cos (θ (cycNext i) - θ i)) ^ 2)) ∂boxMeas I1 n) = ∫ θ, G θ ∂boxMeas I1 n from rfl]
  rw [integral_boxMeas_neg_pi_pi_eq n G hG_int hG_per, mul_assoc]
  congr 1
  set d := n - 1
  have hnd : n = d + 1 := by omega
  let e_fin : Fin (d + 1) ≃ Fin n := finCongr hnd.symm
  let σ : Fin (d + 1) ≃ Fin n := e_fin.trans (cyclePathEquiv k)
  have hmp_σ : MeasurePreserving (MeasurableEquiv.piCongrLeft (fun _ => ℝ) σ)
      (boxMeas I2 (d + 1)) (boxMeas I2 n) :=
    MeasureTheory.measurePreserving_piCongrLeft (fun _ => volume.restrict I2) σ
  have hcomp_σ : (∫ θ, G θ ∂boxMeas I2 n) =
      ∫ φ, G (MeasurableEquiv.piCongrLeft (fun _ => ℝ) σ φ) ∂boxMeas I2 (d + 1) :=
    (hmp_σ.integral_comp' (g := G)).symm
  rw [hcomp_σ]
  let a : Fin d → ℝ := fun j => Real.exp (2 * (L - edgeSum q (σ j.castSucc)))
  let a_close : ℝ := Real.exp (2 * (L - edgeSum q k))
  have hσ_last : σ (Fin.last d) = k := by
    have h1 : e_fin (Fin.last d) = ⟨n - 1, by omega⟩ := Fin.ext rfl
    change cyclePathEquiv k (e_fin (Fin.last d)) = k
    rw [h1]
    exact cyclePathEquiv_last (by omega : 2 ≤ n) k
  have hG_σ : ∀ φ : Fin (d + 1) → ℝ,
      G (MeasurableEquiv.piCongrLeft (fun _ => ℝ) σ φ) =
        Real.exp (-((∑ j : Fin d, a j * (Real.cos (φ j.succ - φ j.castSucc)) ^ 2) +
          a_close * (Real.cos (φ 0 - φ (Fin.last d) + 0)) ^ 2)) := by
    intro φ
    simp only [G, add_zero]
    congr 2
    rw [← Equiv.sum_comp σ, Fin.sum_univ_castSucc]
    congr 1
    · refine Finset.sum_congr rfl fun j _ => ?_
      have hnext : cycNext (σ j.castSucc) = σ j.succ := by
        have h1 : e_fin j.castSucc = ⟨j.val, by omega⟩ := Fin.ext rfl
        have h2 : e_fin j.succ = ⟨j.val + 1, by omega⟩ := Fin.ext rfl
        change cycNext (cyclePathEquiv k (e_fin j.castSucc)) = cyclePathEquiv k (e_fin j.succ)
        rw [h1, h2]
        exact cycNext_cyclePathEquiv_castSucc (by omega : 2 ≤ n) k j
      rw [hnext]
      simp only [a, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_apply]
    · have hnext : cycNext (σ (Fin.last d)) = σ 0 := by
        have h1 : e_fin (Fin.last d) = ⟨n - 1, by omega⟩ := Fin.ext rfl
        have h2 : e_fin 0 = ⟨0, by omega⟩ := Fin.ext rfl
        change cycNext (cyclePathEquiv k (e_fin (Fin.last d))) = cyclePathEquiv k (e_fin 0)
        rw [h1, h2]
        exact cycNext_cyclePathEquiv_last (by omega : 2 ≤ n) k
      rw [hnext, hσ_last]
      simp only [a_close, ← hσ_last, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_apply]
  simp_rw [hG_σ]
  rw [integral_path_shear d a a_close 0 (fun _ => Real.exp_nonneg _) (Real.exp_nonneg _)]
  congr 1
  let τ : Fin d ≃ Fin d := pathToOmitEquiv (by omega : 2 ≤ n) k
  have hmp_τ : MeasurePreserving (MeasurableEquiv.piCongrLeft (fun _ => ℝ) τ)
      (boxMeas I2 d) (boxMeas I2 d) :=
    MeasureTheory.measurePreserving_piCongrLeft (fun _ => volume.restrict I2) τ
  have hcos_eq : ∀ δ : Fin d → ℝ,
      (Real.cos (-(d : ℝ) * (Real.pi / 2) - (∑ j : Fin d, δ j) + 0)) ^ 2 =
        closingTrig n (∑ j : Fin d, δ j) := fun δ => by
    rw [add_zero]
    exact cos_sq_closing_eq_closingTrig (by omega : 1 ≤ n) (∑ j : Fin d, δ j)
  simp_rw [hcos_eq]
  let Fδ : (Fin d → ℝ) → ℝ := fun δ =>
    Real.exp (-((∑ j : Fin d, Real.exp (2 * (L - edgeSum q (omitIdx k j))) * (Real.sin (δ j)) ^ 2) +
      a_close * closingTrig n (∑ j : Fin d, δ j)))
  rw [← hmp_τ.integral_comp' (g := Fδ)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun δ => ?_)
  simp only [Fδ, MeasurableEquiv.coe_piCongrLeft]
  congr 2
  have hsum1 : ∑ j : Fin d, Real.exp (2 * (L - edgeSum q (omitIdx k j))) *
        (Real.sin ((Equiv.piCongrLeft (fun _ => ℝ) τ δ) j)) ^ 2 =
      ∑ j : Fin d, a j * (Real.sin (δ j)) ^ 2 := by
    rw [← Equiv.sum_comp τ]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hom : omitIdx k (τ j) = σ j.castSucc := by
      have h1 : e_fin j.castSucc = ⟨j.val, by omega⟩ := Fin.ext rfl
      change omitIdx k (pathToOmitEquiv (by omega : 2 ≤ n) k j) = cyclePathEquiv k (e_fin j.castSucc)
      rw [h1]
      exact omitIdx_pathToOmitEquiv (by omega : 2 ≤ n) k j
    rw [hom, Equiv.piCongrLeft_apply_apply]
  have hsum2 : ∑ j : Fin d, (Equiv.piCongrLeft (fun _ => ℝ) τ δ) j = ∑ j : Fin d, δ j := by
    rw [← Equiv.sum_comp τ]
    exact Finset.sum_congr rfl fun j _ => Equiv.piCongrLeft_apply_apply (fun _ => ℝ) τ δ j
  rw [hsum1, hsum2]

/-- Exact fixed-`q` angle integral identity for sector `k`. -/
lemma fixed_q_angle_integral {n : ℕ} (hn : 3 ≤ n) (k : Fin n) {t : ℝ} (ht : 0 < t)
    (q : Fin n → ℝ) :
    let L : ℝ := (1 / 2) * Real.log (t / (2 * (n : ℝ)))
    (∫ θ, Real.exp (-t * klDiv (fun i => logPolar (q i, θ i)))
        ∂boxMeas (Set.Ioo (-Real.pi) Real.pi) n) =
      (2 : ℝ) ^ n * Real.pi *
        Real.exp (2 * (∑ i : Fin n, q i) - edgeSum q k - ((n : ℝ) - 1) * L) *
        angInt n (n - 1) (Real.exp (L - edgeSum q k)) (pathH k q) := by
  intro L
  rw [fixed_q_angle_to_delta hn k ht q]
  set d := n - 1
  set v : ℝ := Real.exp (L - edgeSum q k)
  let s : Fin d → ℝ := fun j => pathH k q j / v
  have hs_pos : ∀ j : Fin d, 0 < s j := fun j => by
    simp only [s, pathH, v]; positivity
  let Fδ : (Fin d → ℝ) → ℝ := fun δ =>
    Real.exp (-((∑ j : Fin d, Real.exp (2 * (L - edgeSum q (omitIdx k j))) * (Real.sin (δ j)) ^ 2) +
      Real.exp (2 * (L - edgeSum q k)) * closingTrig n (∑ j : Fin d, δ j)))
  have hFδ_int : Integrable Fδ (boxMeas (Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) d) := by
    refine (integrable_const (1 : ℝ)).mono' (by
      unfold Fδ closingTrig; split_ifs <;> fun_prop)
      (Filter.Eventually.of_forall fun δ => ?_)
    rw [Real.norm_of_nonneg (Real.exp_nonneg _), Real.exp_le_one_iff]
    have h1 : 0 ≤ ∑ j : Fin d, Real.exp (2 * (L - edgeSum q (omitIdx k j))) * (Real.sin (δ j)) ^ 2 :=
      Finset.sum_nonneg fun _ _ => mul_nonneg (Real.exp_nonneg _) (sq_nonneg _)
    have h2 : 0 ≤ Real.exp (2 * (L - edgeSum q k)) * closingTrig n (∑ j : Fin d, δ j) := by
      apply mul_nonneg (Real.exp_nonneg _); unfold closingTrig; split_ifs <;> exact sq_nonneg _
    linarith
  have hI2_eq : Set.Ioo (-Real.pi / 2) (Real.pi / 2) = Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
    rw [neg_div]
  rw [hI2_eq, integral_boxMeas_scale d (Real.pi / 2) (by positivity) s hs_pos Fδ hFδ_int]
  have hprod_s : (∏ j : Fin d, s j) =
      Real.exp (2 * (∑ i : Fin n, q i) - edgeSum q k - ((n : ℝ) - 1) * L) := by
    have hs_exp : ∀ j : Fin d, s j = Real.exp (edgeSum q (omitIdx k j) - L) := fun j => by
      simp only [s, pathH, v, ← Real.exp_sub]; congr 1; ring
    simp_rw [hs_exp, ← Real.exp_sum]
    congr 1
    have hnd : n = d + 1 := by omega
    let e_fin : Fin (d + 1) ≃ Fin n := finCongr hnd.symm
    let σ : Fin (d + 1) ≃ Fin n := e_fin.trans (cyclePathEquiv k)
    let τ : Fin d ≃ Fin d := pathToOmitEquiv (by omega : 2 ≤ n) k
    have hσ_last : σ (Fin.last d) = k := by
      have h1 : e_fin (Fin.last d) = ⟨n - 1, by omega⟩ := Fin.ext rfl
      change cyclePathEquiv k (e_fin (Fin.last d)) = k
      rw [h1]
      exact cyclePathEquiv_last (by omega : 2 ≤ n) k
    have hsum_omit : (∑ j : Fin d, edgeSum q (omitIdx k j)) + edgeSum q k =
        ∑ i : Fin n, edgeSum q i := by
      rw [← Equiv.sum_comp σ, Fin.sum_univ_castSucc, hσ_last]
      congr 1
      rw [← Equiv.sum_comp τ]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hom : omitIdx k (τ j) = σ j.castSucc := by
        have h1 : e_fin j.castSucc = ⟨j.val, by omega⟩ := Fin.ext rfl
        change omitIdx k (pathToOmitEquiv (by omega : 2 ≤ n) k j) = cyclePathEquiv k (e_fin j.castSucc)
        rw [h1]
        exact omitIdx_pathToOmitEquiv (by omega : 2 ≤ n) k j
      rw [hom]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hd_cast : (d : ℝ) = (n : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    rw [hd_cast]
    linarith [sum_edgeSum q]
  have hdom_eq : {w : Fin d → ℝ | ∀ j : Fin d, |s j * w j| ≤ Real.pi / 2} =
      angBox d v (pathH k q) := by
    ext w
    simp only [Set.mem_ofPred_eq, angBox, s]
    refine forall_congr' fun j => ?_
    have hv_pos : 0 < v := Real.exp_pos _
    have hrew : pathH k q j / v * w j = pathH k q j * w j / v := by ring
    rw [hrew, abs_div, abs_of_pos hv_pos, div_le_iff₀ hv_pos]
    constructor <;> intro h <;> linarith
  have hint_eq : ∀ w : Fin d → ℝ,
      Fδ (fun j => s j * w j) = Real.exp (-angPot n d v (pathH k q) w) := by
    intro w
    simp only [Fδ, angPot]
    congr 2
    have hsum_term : ∑ j : Fin d, Real.exp (2 * (L - edgeSum q (omitIdx k j))) *
          (Real.sin (s j * w j)) ^ 2 =
        ∑ j : Fin d, w j ^ 2 * (sincFun (pathH k q j * w j / v)) ^ 2 := by
      refine Finset.sum_congr rfl fun j _ => ?_
      have hsj_eq : s j = Real.exp (edgeSum q (omitIdx k j) - L) := by
        simp only [s, pathH, v, ← Real.exp_sub]; congr 1; ring
      have hexp_inv : Real.exp (2 * (L - edgeSum q (omitIdx k j))) = (s j ^ 2)⁻¹ := by
        rw [hsj_eq, ← Real.exp_nat_mul, ← Real.exp_neg]; congr 1; push_cast; ring
      have harg : s j * w j = pathH k q j * w j / v := by simp only [s]; ring
      rw [harg]
      by_cases hw : w j = 0
      · simp [hw]
      · have hne : pathH k q j * w j / v ≠ 0 := by
          rw [← harg]; exact mul_ne_zero (hs_pos j).ne' hw
        unfold sincFun
        simp only [hne, ↓reduceIte]
        rw [hexp_inv, ← harg]
        field_simp [(hs_pos j).ne', hw]
    have hclose_term : Real.exp (2 * (L - edgeSum q k)) * closingTrig n (∑ j : Fin d, s j * w j) =
        v ^ 2 * closingTrig n (∑ j : Fin d, pathH k q j * w j / v) := by
      have hv2 : Real.exp (2 * (L - edgeSum q k)) = v ^ 2 := by
        simp only [v, ← Real.exp_nat_mul, Nat.cast_ofNat]
      have harg : (∑ j : Fin d, s j * w j) = ∑ j : Fin d, pathH k q j * w j / v :=
        Finset.sum_congr rfl fun j _ => by simp only [s]; ring
      rw [hv2, harg]
    rw [hsum_term, hclose_term]
  rw [hprod_s, hdom_eq]
  simp_rw [hint_eq]
  unfold angInt
  ring

/-- `arrowProdEquivProdArrow` preserves product measures `(μ.prod ν)^{⊗ m} ↦ μ^{⊗ m} × ν^{⊗ m}`. -/
lemma measurePreserving_arrowProdEquivProdArrow_pi {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    ∀ m : ℕ,
      MeasurePreserving (MeasurableEquiv.arrowProdEquivProdArrow α β (Fin m))
        (Measure.pi fun _ : Fin m => μ.prod ν)
        ((Measure.pi fun _ : Fin m => μ).prod (Measure.pi fun _ : Fin m => ν))
  | 0 => by
      refine ⟨(MeasurableEquiv.arrowProdEquivProdArrow α β (Fin 0)).measurable, ?_⟩
      ext s _
      by_cases h : (fun i : Fin 0 => (Fin.elim0 i : α), fun i : Fin 0 => (Fin.elim0 i : β)) ∈ s
      · have hs : s = Set.univ := by
          ext ⟨f, g⟩
          have hf : f = fun i : Fin 0 => Fin.elim0 i := funext fun i => Fin.elim0 i
          have hg : g = fun i : Fin 0 => Fin.elim0 i := funext fun i => Fin.elim0 i
          simp [hf, hg, h]
        subst hs
        rw [Measure.map_apply (MeasurableEquiv.arrowProdEquivProdArrow α β (Fin 0)).measurable
          MeasurableSet.univ, Set.preimage_univ, ← Set.univ_prod_univ, Measure.prod_prod]
        simp
      · have hs : s = ∅ := by
          ext ⟨f, g⟩
          have hf : f = fun i : Fin 0 => Fin.elim0 i := funext fun i => Fin.elim0 i
          have hg : g = fun i : Fin 0 => Fin.elim0 i := funext fun i => Fin.elim0 i
          simp [hf, hg, h]
        subst hs; simp
  | m + 1 => by
      have ih := measurePreserving_arrowProdEquivProdArrow_pi μ ν m
      have h1 := MeasureTheory.measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => μ.prod ν) 0
      have h2 := (MeasurePreserving.id (μ.prod ν)).prod ih
      -- Shuffle `((a, b), (q, θ)) ↦ ((a, q), (b, θ))` via `prodAssoc` and `prodComm`.
      have hs1 := MeasureTheory.measurePreserving_prodAssoc (μa := μ) (μb := ν)
        (μc := (Measure.pi fun _ : Fin m => μ).prod (Measure.pi fun _ : Fin m => ν))
      have hs2 := (MeasurePreserving.id μ).prod
        (MeasureTheory.measurePreserving_prodAssoc (μa := ν)
          (μb := Measure.pi fun _ : Fin m => μ) (μc := Measure.pi fun _ : Fin m => ν)).symm
      have hs3 := (MeasurePreserving.id μ).prod
        ((Measure.measurePreserving_swap (μ := ν) (ν := Measure.pi fun _ : Fin m => μ)).prod
          (MeasurePreserving.id (Measure.pi fun _ : Fin m => ν)))
      have hs4 := (MeasurePreserving.id μ).prod
        (MeasureTheory.measurePreserving_prodAssoc (μa := Measure.pi fun _ : Fin m => μ)
          (μb := ν) (μc := Measure.pi fun _ : Fin m => ν))
      have hs5 := (MeasureTheory.measurePreserving_prodAssoc (μa := μ)
        (μb := Measure.pi fun _ : Fin m => μ) (μc := ν.prod (Measure.pi fun _ : Fin m => ν))).symm
      have hshuf := hs5.comp (hs4.comp (hs3.comp (hs2.comp hs1)))
      have h3 := (MeasureTheory.measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => μ) 0).symm.prod
        (MeasureTheory.measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => ν) 0).symm
      have hcomp := h3.comp (hshuf.comp (h2.comp h1))
      refine ⟨(MeasurableEquiv.arrowProdEquivProdArrow α β (Fin (m + 1))).measurable, ?_⟩
      have hfn :
          (Prod.map (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => α) 0).symm
            (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => β) 0).symm ∘
          (⇑(MeasurableEquiv.prodAssoc : (α × (Fin m → α)) × (β × (Fin m → β)) ≃ᵐ _).symm ∘
            Prod.map id (⇑(MeasurableEquiv.prodAssoc : ((Fin m → α) × β) × (Fin m → β) ≃ᵐ _) ∘
              Prod.map Prod.swap id ∘
              ⇑(MeasurableEquiv.prodAssoc : (β × (Fin m → α)) × (Fin m → β) ≃ᵐ _).symm) ∘
            ⇑(MeasurableEquiv.prodAssoc : (α × β) × ((Fin m → α) × (Fin m → β)) ≃ᵐ _)) ∘
          Prod.map id ⇑(MeasurableEquiv.arrowProdEquivProdArrow α β (Fin m)) ∘
          ⇑(MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => α × β) 0)) =
          ⇑(MeasurableEquiv.arrowProdEquivProdArrow α β (Fin (m + 1))) := by
        ext p i <;> (refine Fin.cases ?_ (fun k => ?_) i <;>
          simp [MeasurableEquiv.arrowProdEquivProdArrow, MeasurableEquiv.prodAssoc, Prod.map, Fin.tail])
      rw [← hfn]
      exact hcomp.map_eq

/-- Scaling product of `angleMeasure` equals `(π⁻¹)^n • boxMeas (-π, π) n`. -/
lemma pi_angleMeasure_eq (n : ℕ) :
    (Measure.pi fun _ : Fin n => angleMeasure) =
      (ENNReal.ofReal Real.pi)⁻¹ ^ n • boxMeas (Set.Ioo (-Real.pi) Real.pi) n := by
  induction n with
  | zero =>
      dsimp only [boxMeas]
      rw [pow_zero, one_smul]
      exact measure_pi_fin_zero_eq _ _
  | succ m ih =>
      have h1 := MeasureTheory.measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => angleMeasure) 0
      have h2 := MeasureTheory.measurePreserving_piFinSuccAbove
        (fun _ : Fin (m + 1) => volume.restrict (Set.Ioo (-Real.pi) Real.pi)) 0
      dsimp only [boxMeas] at ih ⊢
      rw [← h1.symm.map_eq, ih, ← h2.symm.map_eq]
      unfold angleMeasure
      have hboth :
          (((ENNReal.ofReal Real.pi)⁻¹ • volume.restrict (Set.Ioo (-Real.pi) Real.pi)).prod
            ((ENNReal.ofReal Real.pi)⁻¹ ^ m • Measure.pi fun _ : Fin m =>
              volume.restrict (Set.Ioo (-Real.pi) Real.pi))) =
          (ENNReal.ofReal Real.pi)⁻¹ ^ (m + 1) •
            ((volume.restrict (Set.Ioo (-Real.pi) Real.pi)).prod
              (Measure.pi fun _ : Fin m => volume.restrict (Set.Ioo (-Real.pi) Real.pi))) := by
        have hpi_inv : (ENNReal.ofReal Real.pi)⁻¹ < ⊤ :=
          ENNReal.inv_lt_top.mpr (ENNReal.ofReal_pos.mpr Real.pi_pos)
        have : IsFiniteMeasure ((ENNReal.ofReal Real.pi)⁻¹ • volume.restrict (Set.Ioo (-Real.pi) Real.pi)) :=
          ⟨by rw [Measure.smul_apply, smul_eq_mul, Measure.restrict_apply_univ, Real.volume_Ioo]
              exact ENNReal.mul_lt_top hpi_inv ENNReal.ofReal_lt_top⟩
        have : IsFiniteMeasure ((ENNReal.ofReal Real.pi)⁻¹ ^ m • Measure.pi fun _ : Fin m =>
            volume.restrict (Set.Ioo (-Real.pi) Real.pi)) :=
          ⟨by rw [Measure.smul_apply, smul_eq_mul]
              exact ENNReal.mul_lt_top (ENNReal.pow_lt_top hpi_inv) (measure_lt_top _ _)⟩
        ext s hs
        rw [Measure.prod_apply hs, Measure.smul_apply, Measure.prod_apply hs, lintegral_smul_measure,
          smul_eq_mul]
        simp only [Measure.smul_apply, smul_eq_mul]
        rw [lintegral_const_mul _ (measurable_measure_prodMk_left hs), ← mul_assoc, ← pow_succ']
      rw [hboth, Measure.map_smul]
      exact h2.symm.measurable.aemeasurable

/-- Product of two `withDensity` measures equals `withDensity` of the product. -/
lemma prod_withDensity_eq {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [SFinite μ] [SFinite ν]
    {f : α → ENNReal} {g : β → ENNReal} (hf : Measurable f) (hg : Measurable g) :
    (μ.withDensity f).prod (ν.withDensity g) =
      (μ.prod ν).withDensity (fun p => f p.1 * g p.2) := by
  ext s hs
  rw [Measure.prod_apply hs, withDensity_apply _ hs, ← lintegral_indicator hs,
    MeasureTheory.lintegral_prod (f := s.indicator (fun p : α × β => f p.1 * g p.2))
      ((hf.comp measurable_fst |>.mul (hg.comp measurable_snd)).indicator hs).aemeasurable]
  rw [lintegral_withDensity_eq_lintegral_mul₀ hf.aemeasurable
    (measurable_measure_prodMk_left hs).aemeasurable]
  refine lintegral_congr fun x => ?_
  simp only [Pi.mul_apply]
  rw [withDensity_apply _ (measurable_prodMk_left hs),
    ← lintegral_indicator (measurable_prodMk_left hs),
    ← lintegral_const_mul _ (hg.indicator (measurable_prodMk_left hs))]
  refine lintegral_congr fun y => ?_
  by_cases hxy : (x, y) ∈ s
  · simp [Set.mem_preimage, hxy]
  · simp [Set.mem_preimage, hxy]

/-- `Measure.pi fun _ : Fin n => logRadialMeasure` equals `volume.restrict {q > 0}` with density `exp(-2 ∑ q_i)`. -/
lemma pi_logRadialMeasure_eq (n : ℕ) :
    (Measure.pi fun _ : Fin n => logRadialMeasure) =
      (volume.restrict {q : Fin n → ℝ | ∀ i : Fin n, 0 < q i}).withDensity
        (fun q => ENNReal.ofReal (Real.exp (-2 * ∑ i : Fin n, q i))) := by
  induction n with
  | zero =>
      have hset : {q : Fin 0 → ℝ | ∀ i : Fin 0, 0 < q i} = Set.univ := by ext q; simp
      rw [hset, Measure.restrict_univ]
      ext s _
      rw [withDensity_apply _ (by trivial)]
      simp only [Finset.univ_eq_empty, Finset.sum_empty, mul_zero, Real.exp_zero,
        ENNReal.ofReal_one, setLIntegral_one]
      exact congrFun (congrArg DFunLike.coe (measure_pi_fin_zero_eq logRadialMeasure volume)) s
  | succ m ih =>
      let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0
      have h1 := MeasureTheory.measurePreserving_piFinSuccAbove
        (fun _ : Fin (m + 1) => logRadialMeasure) 0
      have hV := MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0
      have hpre : e ⁻¹' (Set.Ioi (0 : ℝ) ×ˢ {q : Fin m → ℝ | ∀ i : Fin m, 0 < q i}) =
          {q : Fin (m + 1) → ℝ | ∀ i : Fin (m + 1), 0 < q i} := by
        ext q
        simp [e, Fin.forall_fin_succ, Fin.tail]
      have hmeas_pos : MeasurableSet {q : Fin m → ℝ | ∀ i : Fin m, 0 < q i} := by
        have : {q : Fin m → ℝ | ∀ i : Fin m, 0 < q i} = ⋂ i : Fin m, {q | 0 < q i} := by
          ext q; simp
        rw [this]
        exact MeasurableSet.iInter fun i =>
          (isOpen_lt continuous_const (continuous_apply i)).measurableSet
      have hV_res : MeasurePreserving e
          (volume.restrict {q : Fin (m + 1) → ℝ | ∀ i : Fin (m + 1), 0 < q i})
          ((volume.restrict (Set.Ioi (0 : ℝ))).prod
            (volume.restrict {q : Fin m → ℝ | ∀ i : Fin m, 0 < q i})) := by
        rw [← hpre, Measure.prod_restrict, ← Measure.volume_eq_prod]
        exact hV.restrict_preimage (measurableSet_Ioi.prod hmeas_pos)
      ext s hs
      rw [← h1.symm.map_eq, Measure.map_apply e.symm.measurable hs, ih]
      unfold logRadialMeasure
      rw [prod_withDensity_eq _ _ (by fun_prop) (by fun_prop)]
      rw [withDensity_apply _ (e.symm.measurable hs), withDensity_apply _ hs]
      have hmap_lin := hV_res.symm.setLIntegral_comp_preimage_emb e.symm.measurableEmbedding
        (fun q => ENNReal.ofReal (Real.exp (-2 * ∑ i : Fin (m + 1), q i))) s
      rw [← hmap_lin]
      refine setLIntegral_congr_fun (e.symm.measurable hs) fun p _ => ?_
      rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
      congr 2
      rw [Fin.sum_univ_succ]
      simp [e]
      ring

/-- `{q | ∀ i, 0 < q i}` and `{q | ∀ i, 0 ≤ q i}` agree a.e. under `volume` on `Fin n → ℝ`. -/
public lemma posOrthant_ae_eq_nonnegOrthant (n : ℕ) :
    ({q : Fin n → ℝ | ∀ i : Fin n, 0 < q i} : Set (Fin n → ℝ)) =ᵐ[volume]
      {q : Fin n → ℝ | ∀ i : Fin n, 0 ≤ q i} := by
  have hsub : {q : Fin n → ℝ | ∀ i : Fin n, 0 < q i} ⊆
      {q : Fin n → ℝ | ∀ i : Fin n, 0 ≤ q i} := fun q h i => (h i).le
  refine MeasureTheory.ae_eq_set.mpr ⟨by rw [Set.sdiff_eq_empty.mpr hsub]; simp, ?_⟩
  refine measure_mono_null (t := ⋃ i : Fin n, {q : Fin n → ℝ | q i = 0}) ?_ ?_
  · intro q ⟨hle, hnot⟩
    simp only [Set.mem_ofPred_eq, not_forall, not_lt] at hle hnot
    rcases hnot with ⟨i, hi⟩
    exact Set.mem_iUnion.mpr ⟨i, le_antisymm hi (hle i)⟩
  · refine measure_iUnion_null fun i => ?_
    let L : (Fin n → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj i
    have hker : {q : Fin n → ℝ | q i = 0} = (LinearMap.ker L : Set (Fin n → ℝ)) := by
      ext q; simp [L]
    have hne : LinearMap.ker L ≠ ⊤ := by
      intro htop
      have hmem : Pi.single i (1 : ℝ) ∈ LinearMap.ker L := by rw [htop]; trivial
      simp [L] at hmem
    rw [hker]
    exact MeasureTheory.Measure.addHaar_submodule volume (LinearMap.ker L) hne

/-- **Section 1, Eq. (1) (Exact Integral Reduction):** Polar log-radius coordinates and path-angle
change of variables reduce `Z_n(t)` exactly to the sum over sectors `Q_k`. -/
public theorem theorem_exact_integral_reduction (n : ℕ) (hn : 3 ≤ n) (t : ℝ) (ht : 0 < t) :
    let L : ℝ := (1 / 2) * Real.log (t / (2 * (n : ℝ)))
    laplaceZ n t =
      (2 : ℝ) ^ n * Real.pi ^ (-((n : ℝ) - 1)) * Real.exp (-((n : ℝ) - 1) * L) *
        ∑ k : Fin n, ∫ q in radialSector n k,
          Real.exp (-edgeSum q k) * angInt n (n - 1) (Real.exp (L - edgeSum q k)) (pathH k q) := by
  intro L
  have hlp_meas : Measurable logPolar := by unfold logPolar; fun_prop
  have hpi_map : Measure.map (fun p : Fin n → ℝ × ℝ => fun i => logPolar (p i))
      (Measure.pi fun _ : Fin n => rawLogPolarMeasure) = priorMeasure n := by
    unfold priorMeasure
    rw [Measure.pi_map_pi fun _ : Fin n => hlp_meas.aemeasurable]
    simp_rw [map_logPolar_eq_diskMeasure]
  have hmap_meas : Measurable (fun p : Fin n → ℝ × ℝ => fun i => logPolar (p i)) :=
    measurable_pi_iff.mpr fun i => hlp_meas.comp (measurable_pi_apply i)
  have hZ_pull : laplaceZ n t =
      ∫ p, Real.exp (-t * klDiv (fun i => logPolar (p i)))
        ∂Measure.pi fun _ : Fin n => rawLogPolarMeasure := by
    unfold laplaceZ
    rw [← hpi_map]
    exact MeasureTheory.integral_map hmap_meas.aemeasurable (by unfold klDiv dot2; fun_prop)
  rw [hZ_pull]
  let sep := MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Fin n)
  have hsep_mp := measurePreserving_arrowProdEquivProdArrow_pi logRadialMeasure angleMeasure n
  let Φ : (Fin n → ℝ) × (Fin n → ℝ) → ℝ := fun p =>
    Real.exp (-t * klDiv (fun i => logPolar (p.1 i, p.2 i)))
  have hΦ_int : Integrable Φ
      ((Measure.pi fun _ : Fin n => logRadialMeasure).prod
        (Measure.pi fun _ : Fin n => angleMeasure)) := by
    refine (integrable_const (1 : ℝ)).mono' (by unfold Φ klDiv dot2 logPolar; fun_prop)
      (Filter.Eventually.of_forall fun p => ?_)
    rw [Real.norm_of_nonneg (Real.exp_nonneg _), Real.exp_le_one_iff]
    have hkl : 0 ≤ klDiv (fun i => logPolar (p.1 i, p.2 i)) := klDiv_nonneg _
    nlinarith
  have hFub : (∫ p, Real.exp (-t * klDiv (fun i => logPolar (p i)))
        ∂Measure.pi fun _ : Fin n => rawLogPolarMeasure) =
      ∫ q, (∫ θ, Real.exp (-t * klDiv (fun i => logPolar (q i, θ i)))
        ∂Measure.pi fun _ : Fin n => angleMeasure)
        ∂Measure.pi fun _ : Fin n => logRadialMeasure := by
    have hcomp : ∀ p : Fin n → ℝ × ℝ,
        Real.exp (-t * klDiv (fun i => logPolar (p i))) = Φ (sep p) := fun _ => rfl
    simp_rw [hcomp]
    unfold rawLogPolarMeasure
    rw [hsep_mp.integral_comp' (g := Φ)]
    exact MeasureTheory.integral_prod Φ hΦ_int
  rw [hFub]
  rw [pi_angleMeasure_eq n, pi_logRadialMeasure_eq n]
  have hsmul : ∀ q : Fin n → ℝ,
      (∫ θ, Real.exp (-t * klDiv (fun i => logPolar (q i, θ i)))
        ∂((ENNReal.ofReal Real.pi)⁻¹ ^ n • boxMeas (Set.Ioo (-Real.pi) Real.pi) n)) =
      (Real.pi ^ n)⁻¹ * ∫ θ, Real.exp (-t * klDiv (fun i => logPolar (q i, θ i)))
        ∂boxMeas (Set.Ioo (-Real.pi) Real.pi) n := fun q => by
    rw [integral_smul_measure, smul_eq_mul]
    congr 1
    rw [ENNReal.toReal_pow, ENNReal.toReal_inv, ENNReal.toReal_ofReal Real.pi_nonneg, inv_pow]
  simp_rw [hsmul]
  rw [integral_const_mul]
  rw [integral_withDensity_eq_integral_toReal_smul (by fun_prop)
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp_rw [ENNReal.toReal_ofReal (Real.exp_nonneg _), smul_eq_mul]
  rw [Measure.restrict_congr_set (posOrthant_ae_eq_nonnegOrthant n)]
  let Ψ : (Fin n → ℝ) → ℝ := fun q =>
    Real.exp (-2 * ∑ i : Fin n, q i) *
      ∫ θ, Real.exp (-t * klDiv (fun i => logPolar (q i, θ i)))
        ∂boxMeas (Set.Ioo (-Real.pi) Real.pi) n
  have hΨ_int : IntegrableOn Ψ {q : Fin n → ℝ | ∀ i : Fin n, 0 ≤ q i} := by
    have hdom : IntegrableOn (fun q : Fin n → ℝ =>
        (2 * Real.pi) ^ n * Real.exp (-2 * ∑ i : Fin n, q i))
        {q : Fin n → ℝ | ∀ i : Fin n, 0 ≤ q i} := by
      have hset : {q : Fin n → ℝ | ∀ i : Fin n, 0 ≤ q i} =
          Set.univ.pi fun _ : Fin n => Set.Ici (0 : ℝ) := by
        ext q; simp only [Set.mem_ofPred_eq, Set.mem_univ_pi, Set.mem_Ici]
      have hprod_eq : (volume.restrict {q : Fin n → ℝ | ∀ i : Fin n, 0 ≤ q i}) =
          boxMeas (Set.Ici (0 : ℝ)) n := by
        rw [boxMeas_eq_volume_restrict, hset]
      rw [IntegrableOn, hprod_eq]
      have h1 : Integrable (fun q : Fin n → ℝ => Real.exp (-2 * ∑ i : Fin n, q i))
          (boxMeas (Set.Ici (0 : ℝ)) n) := by
        have hrew : (fun q : Fin n → ℝ => Real.exp (-2 * ∑ i : Fin n, q i)) =
            (fun q : Fin n → ℝ => ∏ i : Fin n, Real.exp (-2 * q i)) := by
          ext q; rw [Finset.mul_sum, Real.exp_sum]
        rw [hrew]
        have hind : ∀ (m : ℕ), Integrable (fun q : Fin m → ℝ => ∏ i : Fin m, Real.exp (-2 * q i))
            (boxMeas (Set.Ici (0 : ℝ)) m) := by
          intro m; induction m with
          | zero =>
              simp only [Finset.univ_eq_empty, Finset.prod_empty]
              have : IsFiniteMeasure (boxMeas (Set.Ici (0 : ℝ)) 0) := ⟨by simp [boxMeas]⟩
              exact integrable_const 1
          | succ r ihr =>
              have hmp := MeasureTheory.measurePreserving_piFinSuccAbove
                (fun _ : Fin (r + 1) => volume.restrict (Set.Ici (0 : ℝ))) 0
              have h1d : Integrable (fun x : ℝ => Real.exp (-2 * x))
                  (volume.restrict (Set.Ici (0 : ℝ))) := by
                rw [← Measure.restrict_congr_set Ioi_ae_eq_Ici]
                exact integrableOn_exp_neg_mul_Ioi_pos (by norm_num : (0 : ℝ) < 2)
              have hp := h1d.mul_prod ihr
              have hc := hmp.integrable_comp_emb
                (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (r + 1) => ℝ) 0).measurableEmbedding
                |>.mpr hp
              refine hc.congr (Filter.Eventually.of_forall fun q => ?_)
              simp [Fin.prod_univ_succ, Fin.tail]
        exact hind n
      exact h1.const_mul _
    refine hdom.mono' ?_ ?_
    · have hmeas_int : Measurable (fun q : Fin n → ℝ =>
          ∫ θ, Real.exp (-t * klDiv (fun i => logPolar (q i, θ i)))
            ∂boxMeas (Set.Ioo (-Real.pi) Real.pi) n) :=
        MeasureTheory.StronglyMeasurable.measurable
          (MeasureTheory.StronglyMeasurable.integral_prod_right
            (by unfold klDiv dot2 logPolar; fun_prop : Continuous (fun p : (Fin n → ℝ) × (Fin n → ℝ) =>
              Real.exp (-t * klDiv (fun i => logPolar (p.1 i, p.2 i))))).stronglyMeasurable)
      exact ((by fun_prop : Measurable fun q : Fin n → ℝ => Real.exp (-2 * ∑ i : Fin n, q i)).mul
        hmeas_int).aestronglyMeasurable
    · refine Filter.Eventually.of_forall fun q => ?_
      have hbox_vol : (boxMeas (Set.Ioo (-Real.pi) Real.pi) n).real Set.univ = (2 * Real.pi) ^ n := by
        unfold boxMeas
        rw [Measure.real, Measure.pi_univ, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
          Measure.restrict_apply_univ, Real.volume_Ioo, ENNReal.toReal_pow,
          show Real.pi - -Real.pi = 2 * Real.pi by ring, ENNReal.toReal_ofReal (by positivity)]
      have hinn_nn : 0 ≤ ∫ θ, Real.exp (-t * klDiv (fun i => logPolar (q i, θ i)))
          ∂boxMeas (Set.Ioo (-Real.pi) Real.pi) n :=
        integral_nonneg fun _ => Real.exp_nonneg _
      have hinn_le : (∫ θ, Real.exp (-t * klDiv (fun i => logPolar (q i, θ i)))
          ∂boxMeas (Set.Ioo (-Real.pi) Real.pi) n) ≤ (2 * Real.pi) ^ n := by
        calc (∫ θ, Real.exp (-t * klDiv (fun i => logPolar (q i, θ i)))
              ∂boxMeas (Set.Ioo (-Real.pi) Real.pi) n)
            ≤ ∫ _θ, (1 : ℝ) ∂boxMeas (Set.Ioo (-Real.pi) Real.pi) n := by
              apply integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => Real.exp_nonneg _)
                (integrable_const 1) (Filter.Eventually.of_forall fun θ => ?_)
              rw [Real.exp_le_one_iff]
              nlinarith [klDiv_nonneg (fun i => logPolar (q i, θ i))]
          _ = (2 * Real.pi) ^ n := by rw [integral_const, smul_eq_mul, mul_one, hbox_vol]
      rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_nonneg _) hinn_nn)]
      have := mul_le_mul_of_nonneg_left hinn_le (Real.exp_nonneg (-2 * ∑ i : Fin n, q i))
      linarith
  have hsplit_sectors : (∫ q in {q : Fin n → ℝ | ∀ i : Fin n, 0 ≤ q i}, Ψ q) =
      ∑ k : Fin n, ∫ q in radialSector n k, Ψ q := by
    rw [← iUnion_radialSector (by omega : 1 ≤ n)]
    have hbi : (⋃ k : Fin n, radialSector n k) = ⋃ k ∈ (Finset.univ : Finset (Fin n)), radialSector n k := by
      simp
    rw [hbi]
    have hind : ∀ S : Finset (Fin n),
        (∫ q in ⋃ k ∈ S, radialSector n k, Ψ q) = ∑ k ∈ S, ∫ q in radialSector n k, Ψ q := by
      intro S
      induction S using Finset.induction_on with
      | empty => simp
      | @insert k0 S hk0 ih =>
          rw [Finset.set_biUnion_insert, Finset.sum_insert hk0, ← ih]
          set A := radialSector n k0
          set B := ⋃ j ∈ S, radialSector n j
          have hA : MeasurableSet A := measurableSet_radialSector n k0
          have hB : MeasurableSet B :=
            MeasurableSet.biUnion S.countable_toSet fun j _ => measurableSet_radialSector n j
          have hnull : volume (A ∩ B) = 0 := by
            simp only [A, B, Set.inter_iUnion₂]
            exact (measure_biUnion_null_iff S.countable_toSet).mpr fun j hj =>
              volume_radialSector_inter_eq_zero hn (fun heq => hk0 (heq ▸ hj))
          have hΨA : Integrable (A.indicator Ψ) volume :=
            (integrable_indicator_iff hA).mpr (hΨ_int.mono_set fun q hq => hq.1)
          have hΨB : Integrable (B.indicator Ψ) volume :=
            (integrable_indicator_iff hB).mpr (hΨ_int.mono_set fun q hq => by
              simp only [B, Set.mem_iUnion] at hq
              rcases hq with ⟨j, _, hj⟩
              exact hj.1)
          rw [← integral_indicator (hA.union hB), ← integral_indicator hA, ← integral_indicator hB,
            ← integral_add hΨA hΨB]
          refine integral_congr_ae ?_
          have hae : ∀ᵐ q ∂volume, q ∉ A ∩ B := by
            rw [ae_iff]
            have hset : {q : Fin n → ℝ | ¬ (q ∉ A ∩ B)} = A ∩ B := by ext q; simp
            rw [hset]
            exact hnull
          filter_upwards [hae] with q hq
          by_cases h1 : q ∈ A <;> by_cases h2 : q ∈ B
          · exact False.elim (hq ⟨h1, h2⟩)
          · rw [Set.indicator_of_mem (Set.mem_union_left B h1), Set.indicator_of_mem h1,
              Set.indicator_of_notMem h2, add_zero]
          · rw [Set.indicator_of_mem (Set.mem_union_right A h2), Set.indicator_of_notMem h1,
              Set.indicator_of_mem h2, zero_add]
          · rw [Set.indicator_of_notMem (by rintro (h | h) <;> contradiction),
              Set.indicator_of_notMem h1, Set.indicator_of_notMem h2, add_zero]
    exact hind Finset.univ
  rw [show (∫ q in {q : Fin n → ℝ | ∀ i : Fin n, 0 ≤ q i},
      Real.exp (-2 * ∑ i : Fin n, q i) *
        ∫ θ, Real.exp (-t * klDiv (fun i => logPolar (q i, θ i)))
          ∂boxMeas (Set.Ioo (-Real.pi) Real.pi) n) =
      ∫ q in {q : Fin n → ℝ | ∀ i : Fin n, 0 ≤ q i}, Ψ q from rfl]
  rw [hsplit_sectors]
  have hsector_eval : ∀ k : Fin n,
      (∫ q in radialSector n k, Ψ q) =
        ((2 : ℝ) ^ n * Real.pi * Real.exp (-((n : ℝ) - 1) * L)) *
          ∫ q in radialSector n k,
            Real.exp (-edgeSum q k) * angInt n (n - 1) (Real.exp (L - edgeSum q k)) (pathH k q) := by
    intro k
    rw [← integral_const_mul]
    refine setIntegral_congr_fun (measurableSet_radialSector n k) fun q _ => ?_
    simp only [Ψ]
    rw [fixed_q_angle_integral hn k ht q]
    have hexp_cancel : Real.exp (-2 * ∑ i : Fin n, q i) *
        Real.exp (2 * (∑ i : Fin n, q i) - edgeSum q k - ((n : ℝ) - 1) * L) =
        Real.exp (-((n : ℝ) - 1) * L) * Real.exp (-edgeSum q k) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    calc Real.exp (-2 * ∑ i : Fin n, q i) *
          ((2 : ℝ) ^ n * Real.pi *
            Real.exp (2 * (∑ i : Fin n, q i) - edgeSum q k - ((n : ℝ) - 1) * L) *
            angInt n (n - 1) (Real.exp (L - edgeSum q k)) (pathH k q))
        = (2 : ℝ) ^ n * Real.pi *
            (Real.exp (-2 * ∑ i : Fin n, q i) *
              Real.exp (2 * (∑ i : Fin n, q i) - edgeSum q k - ((n : ℝ) - 1) * L)) *
            angInt n (n - 1) (Real.exp (L - edgeSum q k)) (pathH k q) := by ring
      _ = (2 : ℝ) ^ n * Real.pi *
            (Real.exp (-((n : ℝ) - 1) * L) * Real.exp (-edgeSum q k)) *
            angInt n (n - 1) (Real.exp (L - edgeSum q k)) (pathH k q) := by rw [hexp_cancel]
      _ = (2 : ℝ) ^ n * Real.pi * Real.exp (-((n : ℝ) - 1) * L) *
            (Real.exp (-edgeSum q k) * angInt n (n - 1) (Real.exp (L - edgeSum q k)) (pathH k q)) := by
          ring
  simp_rw [hsector_eval, ← Finset.mul_sum]
  have hpi_comb : (Real.pi ^ n)⁻¹ * ((2 : ℝ) ^ n * Real.pi * Real.exp (-((n : ℝ) - 1) * L)) =
      (2 : ℝ) ^ n * Real.pi ^ (-((n : ℝ) - 1)) * Real.exp (-((n : ℝ) - 1) * L) := by
    have hpow : Real.pi ^ (-((n : ℝ) - 1)) = (Real.pi ^ n)⁻¹ * Real.pi := by
      have h1 : -((n : ℝ) - 1) = -((n : ℕ) : ℝ) + 1 := by ring
      rw [h1, Real.rpow_add Real.pi_pos, Real.rpow_neg Real.pi_nonneg, Real.rpow_natCast,
        Real.rpow_one]
    rw [hpow]; ring
  rw [← mul_assoc, hpi_comb]

end PlanarCycleGramRLCT
