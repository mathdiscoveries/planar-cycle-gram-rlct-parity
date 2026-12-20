/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import PlanarCycleGramRLCT.Defs
public import PlanarCycleGramRLCT.Section1
public import PlanarCycleGramRLCT.Section3
public import PlanarCycleGramRLCT.Section4
public import PlanarCycleGramRLCT.Section5
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Topology.Algebra.Polynomial

/-!
# Section 6: Global RLCT, Mellin–Gamma Identity, and Meromorphic Pole of `ζ_n(s)`

Proves all four remaining compared theorems:
- `theorem_laplace_asymptotic` (Main Theorem 1)
- `theorem_rlct_supremum` (Main Theorem 2)
- `theorem_mellin_gamma_identity` (Section 6 Mellin–Gamma identity)
- `theorem_zeta_meromorphic_pole` (Main Theorem 3)
-/

open MeasureTheory Filter Topology

namespace PlanarCycleGramRLCT

/-! ### Part 1: Unified Asymptotic Expansion and Main Theorem 1 -/

/-- `0 < rlctVal n` for every `n ≥ 3` (the companion lemma `multVal_pos` below gives `1 ≤ multVal n`). -/
lemma rlctVal_pos {n : ℕ} (hn : 3 ≤ n) : 0 < rlctVal n := by
  unfold rlctVal
  have hn_r : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  split_ifs <;> linarith

lemma multVal_pos {n : ℕ} (hn : 3 ≤ n) : 1 ≤ multVal n := by
  unfold multVal
  split_ifs <;> omega

/-- Unified quantitative expansion for all `n ≥ 3` (combining Sections 3 and 5). -/
lemma unified_laplace_expansion (n : ℕ) (hn : 3 ≤ n) :
    ∃ (ρ M : ℝ) (P : Polynomial ℝ),
      0 < ρ ∧ 0 < M ∧ P.natDegree = multVal n - 1 ∧ 0 < P.leadingCoeff ∧
      ∀ t : ℝ, 2 * (n : ℝ) ≤ t →
        |laplaceZ n t - t ^ (-(rlctVal n)) * P.eval (Real.log t)| ≤
          M * t ^ (-(rlctVal n) - ρ) := by
  rcases Nat.even_or_odd n with heven | hodd
  · have hn4 : 4 ≤ n := by
      rcases heven with ⟨k, rfl⟩; omega
    obtain ⟨hC_pos, M, hM, hbd⟩ := theorem_even_cycle_expansion n hn4 heven
    refine ⟨1 / 4, M, Polynomial.C (evenConst n), by norm_num, hM, ?_, ?_, ?_⟩
    · unfold multVal; rw [if_pos heven]; simp
    · simpa using hC_pos
    · intro t ht
      unfold rlctVal; rw [if_pos heven]
      simpa [mul_comm] using hbd t ht
  · obtain ⟨ρ, M, P, hρ, hM, hdeg, hlead, hbd⟩ := theorem_odd_cycle_poly_expansion n hn hodd
    have hnot : ¬ Even n := Nat.not_even_iff_odd.mpr hodd
    refine ⟨ρ, M, P, hρ, hM, ?_, ?_, ?_⟩
    · unfold multVal; rw [if_neg hnot]; exact hdeg
    · rw [hlead]; exact oddConst_pos hn
    · intro t ht
      unfold rlctVal; rw [if_neg hnot]
      exact hbd t ht

/-- **Main Theorem 1 (Laplace Integral Asymptotics):** For every fixed integer `n ≥ 3`, there
exists `0 < C_n < ∞` such that `Z_n(t) / (t^{-λ_n} (log t)^{m_n - 1}) → C_n` as `t → +∞`. -/
public theorem theorem_laplace_asymptotic (n : ℕ) (hn : 3 ≤ n) :
    ∃ C : ℝ, 0 < C ∧
      Filter.Tendsto
        (fun t : ℝ => laplaceZ n t / (t ^ (-(rlctVal n)) * (Real.log t) ^ (multVal n - 1)))
        Filter.atTop (nhds C) := by
  rcases Nat.even_or_odd n with heven | hodd
  · have hn4 : 4 ≤ n := by rcases heven with ⟨k, rfl⟩; omega
    obtain ⟨hC_pos, M, hM, hbd⟩ := theorem_even_cycle_expansion n hn4 heven
    refine ⟨evenConst n, hC_pos, ?_⟩
    have hrlct : rlctVal n = ((n : ℝ) - 1) / 2 := by unfold rlctVal; rw [if_pos heven]
    have hmult : multVal n - 1 = 0 := by unfold multVal; rw [if_pos heven]
    simp_rw [hrlct, hmult, pow_zero, mul_one]
    have hdiff0 : Tendsto (fun t : ℝ => laplaceZ n t / t ^ (-(((n : ℝ) - 1) / 2)) - evenConst n)
        atTop (nhds 0) := by
      have h1 : Tendsto (fun t : ℝ => t ^ (-(1 / 4 : ℝ))) atTop (nhds 0) :=
        tendsto_rpow_neg_atTop (by norm_num)
      have h2 : Tendsto (fun t : ℝ => M * t ^ (-(1 / 4 : ℝ))) atTop (nhds 0) := by
        have := (tendsto_const_nhds (x := M)).mul h1
        rwa [mul_zero] at this
      refine squeeze_zero_norm' ?_ h2
      filter_upwards [eventually_ge_atTop (2 * (n : ℝ))] with t ht
      have ht_pos : 0 < t := lt_of_lt_of_le (by positivity) ht
      have htr : 0 < t ^ (-(((n : ℝ) - 1) / 2)) := Real.rpow_pos_of_pos ht_pos _
      rw [Real.norm_eq_abs]
      have hsub : laplaceZ n t / t ^ (-(((n : ℝ) - 1) / 2)) - evenConst n =
          (laplaceZ n t - evenConst n * t ^ (-(((n : ℝ) - 1) / 2))) /
            t ^ (-(((n : ℝ) - 1) / 2)) := by
        field_simp [htr.ne']
      rw [hsub, abs_div, abs_of_pos htr]
      have he := hbd t ht
      have hsp : t ^ (-(((n : ℝ) - 1) / 2) - (1 : ℝ) / 4) =
          t ^ (-(((n : ℝ) - 1) / 2)) * t ^ (-(1 / 4 : ℝ)) := by
        rw [← Real.rpow_add ht_pos]; congr 1
      rw [hsp] at he
      calc |laplaceZ n t - evenConst n * t ^ (-(((n : ℝ) - 1) / 2))| / t ^ (-(((n : ℝ) - 1) / 2))
          ≤ (M * (t ^ (-(((n : ℝ) - 1) / 2)) * t ^ (-(1 / 4 : ℝ)))) / t ^ (-(((n : ℝ) - 1) / 2)) :=
            div_le_div_of_nonneg_right he htr.le
        _ = M * t ^ (-(1 / 4 : ℝ)) := by field_simp [htr.ne']
    simpa using hdiff0.add_const (evenConst n)
  · obtain ⟨_, hC_pos, hlim⟩ := theorem_odd_cycle_leading_const n hn hodd
    have hnot : ¬ Even n := Nat.not_even_iff_odd.mpr hodd
    refine ⟨oddConst n, hC_pos, ?_⟩
    have hrlct : rlctVal n = (n : ℝ) / 2 := by unfold rlctVal; rw [if_neg hnot]
    have hmult : multVal n = n := by unfold multVal; rw [if_neg hnot]
    simpa [hrlct, hmult] using hlim

/-! ### Part 2: Elementary Properties of `laplaceZ` and `log` Growth -/

lemma laplaceZ_nonneg (n : ℕ) (t : ℝ) : 0 ≤ laplaceZ n t :=
  integral_nonneg fun _ => Real.exp_nonneg _

lemma laplaceZ_le_one (n : ℕ) {t : ℝ} (ht : 0 ≤ t) : laplaceZ n t ≤ 1 := by
  unfold laplaceZ
  calc (∫ u, Real.exp (-t * klDiv u) ∂priorMeasure n)
      ≤ ∫ _u, (1 : ℝ) ∂priorMeasure n := by
        refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => Real.exp_nonneg _)
          (integrable_const 1) (Filter.Eventually.of_forall fun u => ?_)
        rw [Real.exp_le_one_iff]
        nlinarith [klDiv_nonneg u]
    _ = 1 := by simp [Measure.real]

lemma continuous_laplaceZ (n : ℕ) : ContinuousOn (laplaceZ n) (Set.Ici (0 : ℝ)) := by
  intro t0 ht0
  refine continuousWithinAt_of_dominated (F := fun t u => Real.exp (-t * klDiv u))
    (bound := fun _ => (1 : ℝ)) ?_ ?_ (integrable_const 1) ?_
  · refine Filter.Eventually.of_forall fun t => ?_
    exact (by unfold klDiv dot2; fun_prop : Continuous fun u => Real.exp (-t * klDiv u)).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with t ht
    refine Filter.Eventually.of_forall fun u => ?_
    rw [Real.norm_of_nonneg (Real.exp_nonneg _), Real.exp_le_one_iff]
    nlinarith [klDiv_nonneg u, show (0 : ℝ) ≤ t from ht]
  · refine Filter.Eventually.of_forall fun u => ?_
    exact (by fun_prop : Continuous fun t : ℝ => Real.exp (-t * klDiv u)).continuousWithinAt

/-- Elementary bound `log x ≤ (1 / ε) * x ^ ε` for `x > 0` and `ε > 0`. -/
lemma log_le_rpow_div {x ε : ℝ} (hx : 0 < x) (hε : 0 < ε) :
    Real.log x ≤ (1 / ε) * x ^ ε := by
  have h1 : ε * Real.log x = Real.log (x ^ ε) := (Real.log_rpow hx ε).symm
  have h2 : Real.log (x ^ ε) ≤ x ^ ε := by
    linarith [Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx ε)]
  have h3 : ε * Real.log x ≤ x ^ ε := by linarith
  calc Real.log x = (1 / ε) * (ε * Real.log x) := by field_simp [hε.ne']
    _ ≤ (1 / ε) * x ^ ε := mul_le_mul_of_nonneg_left h3 (by positivity)

/-- For any `α > 0` and `k : ℕ`, `t ^ (-α) * (log t) ^ k → 0` as `t → +∞`. -/
lemma tendsto_rpow_neg_mul_log_pow {α : ℝ} (hα : 0 < α) (k : ℕ) :
    Tendsto (fun t : ℝ => t ^ (-α) * (Real.log t) ^ k) atTop (nhds 0) := by
  rcases eq_or_ne k 0 with rfl | hk
  · simpa using tendsto_rpow_neg_atTop hα
  · have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
    let ε : ℝ := α / (2 * (k : ℝ))
    have hε : 0 < ε := by positivity
    have h1 : Tendsto (fun t : ℝ => t ^ (-(α / 2))) atTop (nhds 0) :=
      tendsto_rpow_neg_atTop (half_pos hα)
    have h2 : Tendsto (fun t : ℝ => (1 / ε) ^ k * t ^ (-(α / 2))) atTop (nhds 0) := by
      have := (tendsto_const_nhds (x := (1 / ε) ^ k)).mul h1
      rwa [mul_zero] at this
    refine squeeze_zero_norm' ?_ h2
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
    have ht_pos : 0 < t := by linarith
    have hlog_nn : 0 ≤ Real.log t := Real.log_nonneg ht
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg ht_pos.le _) (pow_nonneg hlog_nn k))]
    have hlog_bd := log_le_rpow_div ht_pos hε
    have hpow_bd : (Real.log t) ^ k ≤ (1 / ε) ^ k * t ^ (α / 2) := by
      calc (Real.log t) ^ k
          ≤ ((1 / ε) * t ^ ε) ^ k := pow_le_pow_left₀ hlog_nn hlog_bd k
        _ = (1 / ε) ^ k * (t ^ ε) ^ k := mul_pow _ _ _
        _ = (1 / ε) ^ k * t ^ (ε * (k : ℝ)) := by rw [Real.rpow_mul_natCast ht_pos.le]
        _ = (1 / ε) ^ k * t ^ (α / 2) := by
            congr 2; simp only [ε]; field_simp; try ring
    calc t ^ (-α) * (Real.log t) ^ k
        ≤ t ^ (-α) * ((1 / ε) ^ k * t ^ (α / 2)) :=
          mul_le_mul_of_nonneg_left hpow_bd (Real.rpow_nonneg ht_pos.le _)
      _ = (1 / ε) ^ k * (t ^ (-α) * t ^ (α / 2)) := by ring
      _ = (1 / ε) ^ k * t ^ (-(α / 2)) := by
          rw [← Real.rpow_add ht_pos]; congr 2; ring

/-- `laplaceZ n t → 0` as `t → +∞` for every `n ≥ 3`. -/
lemma tendsto_laplaceZ_zero {n : ℕ} (hn : 3 ≤ n) :
    Tendsto (laplaceZ n) atTop (nhds 0) := by
  obtain ⟨C, _, hlim⟩ := theorem_laplace_asymptotic n hn
  have hfac := tendsto_rpow_neg_mul_log_pow (rlctVal_pos hn) (multVal n - 1)
  have hprod := hlim.mul hfac
  simp only [mul_zero] at hprod
  refine hprod.congr' ?_
  filter_upwards [eventually_gt_atTop (2 : ℝ)] with t ht
  have ht_pos : 0 < t := by linarith
  have hlog_pos : 0 < Real.log t := Real.log_pos (by linarith)
  have hne : t ^ (-(rlctVal n)) * (Real.log t) ^ (multVal n - 1) ≠ 0 :=
    mul_ne_zero (Real.rpow_pos_of_pos ht_pos _).ne' (pow_pos hlog_pos _).ne'
  exact div_mul_cancel₀ _ hne

/-! ### Part 3: Global RLCT Supremum (Main Theorem 2) and Mellin–Gamma Identity -/

/-- `priorMeasure n {u | klDiv u = 0} = 0` for every `n ≥ 3`. -/
lemma priorMeasure_klDiv_zero {n : ℕ} (hn : 3 ≤ n) :
    priorMeasure n {u | klDiv u = 0} = 0 := by
  have hmeas : MeasurableSet {u : Fin n → ℝ × ℝ | klDiv u = 0} :=
    (isClosed_eq (by unfold klDiv dot2; fun_prop) continuous_const).measurableSet
  have hle : ∀ t : ℝ, 0 < t → (priorMeasure n {u | klDiv u = 0}).toReal ≤ laplaceZ n t := by
    intro t _
    unfold laplaceZ
    have h1 : (priorMeasure n {u | klDiv u = 0}).toReal =
        ∫ u in {u | klDiv u = 0}, Real.exp (-t * klDiv u) ∂priorMeasure n := by
      have hcongr : ∀ u ∈ {u : Fin n → ℝ × ℝ | klDiv u = 0}, Real.exp (-t * klDiv u) = 1 :=
        fun u hu => by simp only [Set.mem_ofPred_eq] at hu; rw [hu, mul_zero, Real.exp_zero]
      rw [setIntegral_congr_fun hmeas hcongr, setIntegral_const, smul_eq_mul, mul_one, Measure.real]
    rw [h1]
    exact setIntegral_le_integral
      ((integrable_const (1 : ℝ)).mono' (by unfold klDiv dot2; fun_prop)
        (Filter.Eventually.of_forall fun u => by
          rw [Real.norm_of_nonneg (Real.exp_nonneg _), Real.exp_le_one_iff]
          nlinarith [klDiv_nonneg u]))
      (Filter.Eventually.of_forall fun _ => Real.exp_nonneg _)
  have htoReal0 : (priorMeasure n {u | klDiv u = 0}).toReal ≤ 0 :=
    ge_of_tendsto (tendsto_laplaceZ_zero hn)
      ((eventually_gt_atTop (0 : ℝ)).mono fun t ht => hle t ht)
  have htoReal_eq : (priorMeasure n {u | klDiv u = 0}).toReal = 0 :=
    le_antisymm htoReal0 ENNReal.toReal_nonneg
  exact (ENNReal.toReal_eq_zero_iff _).mp htoReal_eq |>.resolve_right (measure_ne_top _ _)

/-- Real Gamma substitution: for `a > 0` and `k > 0`,
`∫ t in Ioi 0, t^{a - 1} exp(-t * k) = Gamma a * k^{-a}`. -/
lemma integral_rpow_mul_exp_neg_mul {a k : ℝ} (ha : 0 < a) (hk : 0 < k) :
    (∫ t in Set.Ioi (0 : ℝ), t ^ (a - 1) * Real.exp (-t * k)) = Real.Gamma a * k ^ (-a) := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi ha hk
  have h2 : (fun t : ℝ => t ^ (a - 1) * Real.exp (-t * k)) =
      fun t : ℝ => t ^ (a - 1) * Real.exp (-(k * t)) := by
    funext t; rw [neg_mul, mul_comm t k]
  rw [h2, h, one_div, Real.inv_rpow hk.le, ← Real.rpow_neg hk.le, mul_comm]

/-- Real Gamma–Tonelli identity in `ℝ≥0∞` (allowing `⊤`): for `n ≥ 3` and `a > 0`,
`Γ(a) * ∫⁻ K^{-a} dμ_n = ∫⁻_{t > 0} t^{a - 1} Z_n(t) dt`. -/
lemma lintegral_gamma_tonelli {n : ℕ} (hn : 3 ≤ n) {a : ℝ} (ha : 0 < a) :
    ENNReal.ofReal (Real.Gamma a) *
      ∫⁻ u, (ENNReal.ofReal (klDiv u)) ^ (-a) ∂priorMeasure n =
    ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (t ^ (a - 1) * laplaceZ n t) := by
  have hae_pos : ∀ᵐ u ∂priorMeasure n, 0 < klDiv u := by
    have h0 := priorMeasure_klDiv_zero hn
    rw [ae_iff]
    have hsub : {u : Fin n → ℝ × ℝ | ¬ (0 < klDiv u)} ⊆ {u | klDiv u = 0} := fun u hu => by
      simp only [Set.mem_ofPred_eq, not_lt] at hu
      exact le_antisymm hu (klDiv_nonneg u)
    exact measure_mono_null hsub h0
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have h1 : ∀ᵐ u ∂priorMeasure n,
      ENNReal.ofReal (Real.Gamma a) * (ENNReal.ofReal (klDiv u)) ^ (-a) =
        ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (t ^ (a - 1) * Real.exp (-t * klDiv u)) := by
    filter_upwards [hae_pos] with u hu
    have hint : IntegrableOn (fun t : ℝ => t ^ (a - 1) * Real.exp (-t * klDiv u))
        (Set.Ioi (0 : ℝ)) := by
      refine (integrableOn_rpow_mul_exp_neg_mul_rpow (by linarith : -1 < a - 1) one_pos
        hu).congr_fun (fun t _ => ?_) measurableSet_Ioi
      simp only [Real.rpow_one]
      rw [show -klDiv u * t = -t * klDiv u by ring]
    rw [ENNReal.ofReal_rpow_of_pos hu, ← ENNReal.ofReal_mul (Real.Gamma_pos_of_pos ha).le,
      ← integral_rpow_mul_exp_neg_mul ha hu]
    exact ofReal_integral_eq_lintegral_ofReal hint
      ((ae_restrict_mem measurableSet_Ioi).mono fun t ht =>
        mul_nonneg (Real.rpow_nonneg (le_of_lt ht) _) (Real.exp_nonneg _))
  rw [lintegral_congr_ae h1]
  have hmeas_2 : Measurable (fun p : (Fin n → ℝ × ℝ) × ℝ =>
      ENNReal.ofReal (p.2 ^ (a - 1) * Real.exp (-p.2 * klDiv p.1))) := by
    refine ENNReal.measurable_ofReal.comp ?_
    have hkl : Measurable (fun p : (Fin n → ℝ × ℝ) × ℝ => klDiv p.1) := by
      unfold klDiv dot2; fun_prop
    exact ((measurable_snd.pow_const (a - 1)).mul
      (Real.continuous_exp.measurable.comp (measurable_snd.neg.mul hkl)))
  rw [lintegral_lintegral_swap hmeas_2.aemeasurable]
  refine setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  have hint_u : Integrable (fun u : Fin n → ℝ × ℝ => t ^ (a - 1) * Real.exp (-t * klDiv u)) (priorMeasure n) := by
    refine (integrable_const (t ^ (a - 1))).mono' (by unfold klDiv dot2; fun_prop)
      (Filter.Eventually.of_forall fun u => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg ht.le _) (Real.exp_nonneg _))]
    have hexp1 : Real.exp (-t * klDiv u) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by
        nlinarith [klDiv_nonneg u, mul_nonneg (le_of_lt (show (0 : ℝ) < t from ht))
          (klDiv_nonneg u)])
    nlinarith [Real.rpow_nonneg ht.le (a - 1)]
  rw [← ofReal_integral_eq_lintegral_ofReal hint_u
    (Filter.Eventually.of_forall fun _ => mul_nonneg (Real.rpow_nonneg ht.le _) (Real.exp_nonneg _)),
    integral_const_mul]
  rfl

/-- **Main Theorem 2 (Global Real Log Canonical Threshold):** For every fixed integer `n ≥ 3`,
`μ_n({K = 0}) = 0`, `∫ K^{-a} dμ_n < ∞ ↔ a < λ_n` for all `a ≥ 0`, and
`sup {a ≥ 0 : ∫ K^{-a} dμ_n < ∞} = λ_n`. -/
public theorem theorem_rlct_supremum (n : ℕ) (hn : 3 ≤ n) :
    priorMeasure n {u | klDiv u = 0} = 0 ∧
    (∀ a : ℝ, 0 ≤ a →
      (∫⁻ u, (ENNReal.ofReal (klDiv u)) ^ (-a) ∂(priorMeasure n) < ⊤ ↔ a < rlctVal n)) ∧
    rlctSup n = rlctVal n := by
  have hiff : ∀ a : ℝ, 0 ≤ a →
      (∫⁻ u, (ENNReal.ofReal (klDiv u)) ^ (-a) ∂(priorMeasure n) < ⊤ ↔ a < rlctVal n) := by
    intro a ha0
    by_cases ha : a = 0
    · subst ha
      simp only [neg_zero, ENNReal.rpow_zero, lintegral_const, measure_univ, mul_one,
        ENNReal.one_lt_top, true_iff]
      exact rlctVal_pos hn
    · have ha_pos : 0 < a := lt_of_le_of_ne ha0 (Ne.symm ha)
      have hgam_pos : (0 : ENNReal) < ENNReal.ofReal (Real.Gamma a) :=
        ENNReal.ofReal_pos.mpr (Real.Gamma_pos_of_pos ha_pos)
      have hton := lintegral_gamma_tonelli hn ha_pos
      have hfin_iff :
          (∫⁻ u, (ENNReal.ofReal (klDiv u)) ^ (-a) ∂priorMeasure n < ⊤) ↔
          (∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (t ^ (a - 1) * laplaceZ n t) < ⊤) := by
        rw [← hton]
        constructor
        · intro h; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top h
        · intro h
          by_contra htop; push Not at htop
          have heq : (∫⁻ u, (ENNReal.ofReal (klDiv u)) ^ (-a) ∂priorMeasure n) = ⊤ :=
            top_le_iff.mp htop
          rw [heq, ENNReal.mul_top hgam_pos.ne'] at h
          exact lt_irrefl ⊤ h
      rw [hfin_iff]
      -- From `theorem_laplace_asymptotic`, get `C > 0` and `T0 ≥ e` where `Z_n(t)` is comparable to `C t^{-λ} (log t)^{m-1}`.
      obtain ⟨C, hC, hlim⟩ := theorem_laplace_asymptotic n hn
      have hcomp_ev : ∀ᶠ t : ℝ in atTop,
          (C / 2) * (t ^ (-(rlctVal n)) * (Real.log t) ^ (multVal n - 1)) ≤ laplaceZ n t ∧
          laplaceZ n t ≤ (2 * C) * (t ^ (-(rlctVal n)) * (Real.log t) ^ (multVal n - 1)) := by
        have hIcc : Set.Icc (C / 2) (2 * C) ∈ nhds C :=
          Icc_mem_nhds (by linarith) (by linarith)
        filter_upwards [hlim.eventually hIcc, eventually_gt_atTop (Real.exp 1)] with t ht hte
        have ht_pos : 0 < t := lt_trans (Real.exp_pos 1) hte
        have hlog1 : 1 < Real.log t := by
          have := Real.log_lt_log (Real.exp_pos 1) hte; rwa [Real.log_exp] at this
        have hden : 0 < t ^ (-(rlctVal n)) * (Real.log t) ^ (multVal n - 1) :=
          mul_pos (Real.rpow_pos_of_pos ht_pos _) (pow_pos (by linarith) _)
        exact ⟨(le_div_iff₀ hden).mp ht.1, (div_le_iff₀ hden).mp ht.2⟩
      obtain ⟨T1, hT1⟩ := Filter.eventually_atTop.mp hcomp_ev
      set T0 : ℝ := max (max T1 (Real.exp 1)) 2
      have hT0_ge1 : Real.exp 1 ≤ T0 := le_trans (le_max_right _ _) (le_max_left _ _)
      have hT0_ge2 : 2 ≤ T0 := le_max_right _ _
      have hT0_pos : 0 < T0 := by linarith
      have hT0_geT1 : T1 ≤ T0 := le_trans (le_max_left _ _) (le_max_left _ _)
      -- Split `Ioi 0 = Ioo 0 T0 ∪ Ici T0`.
      have hsplit : (∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (t ^ (a - 1) * laplaceZ n t)) =
          (∫⁻ t in Set.Ioo (0 : ℝ) T0, ENNReal.ofReal (t ^ (a - 1) * laplaceZ n t)) +
          (∫⁻ t in Set.Ici T0, ENNReal.ofReal (t ^ (a - 1) * laplaceZ n t)) := by
        have hu : Set.Ioi (0 : ℝ) = Set.Ioo (0 : ℝ) T0 ∪ Set.Ici T0 :=
          (Set.Ioo_union_Ici_eq_Ioi hT0_pos).symm
        have hd : Disjoint (Set.Ioo (0 : ℝ) T0) (Set.Ici T0) :=
          Set.disjoint_left.mpr fun _ h1 h2 => not_lt_of_ge h2 h1.2
        rw [hu, lintegral_union measurableSet_Ici hd]
      -- The low part `(0, T0)` is ALWAYS finite for `a > 0`.
      have hlow_fin : (∫⁻ t in Set.Ioo (0 : ℝ) T0, ENNReal.ofReal (t ^ (a - 1) * laplaceZ n t)) < ⊤ := by
        have hle : (∫⁻ t in Set.Ioo (0 : ℝ) T0, ENNReal.ofReal (t ^ (a - 1) * laplaceZ n t)) ≤
            ∫⁻ t in Set.Ioo (0 : ℝ) T0, ENNReal.ofReal (t ^ (a - 1)) := by
          refine setLIntegral_mono' measurableSet_Ioo fun t ht => ?_
          apply ENNReal.ofReal_le_ofReal
          have h1 := laplaceZ_le_one n ht.1.le
          nlinarith [Real.rpow_nonneg ht.1.le (a - 1)]
        refine lt_of_le_of_lt hle ?_
        have hint_pow : IntegrableOn (fun t : ℝ => t ^ (a - 1)) (Set.Ioo (0 : ℝ) T0) := by
          have hi : IntervalIntegrable (fun t : ℝ => t ^ (a - 1)) volume 0 T0 :=
            intervalIntegral.intervalIntegrable_rpow' (by linarith)
          exact (intervalIntegrable_iff_integrableOn_Ioo_of_le hT0_pos.le).mp hi
        rw [← ofReal_integral_eq_lintegral_ofReal hint_pow
          ((ae_restrict_mem measurableSet_Ioo).mono fun t ht => Real.rpow_nonneg ht.1.le _)]
        exact ENNReal.ofReal_lt_top
      rw [hsplit, ENNReal.add_lt_top]
      simp only [hlow_fin, true_and]
      constructor
      · -- Converse: if `a ≥ rlctVal n`, the tail integral is `⊤`!
        intro hfin
        by_contra hge; push Not at hge
        have htail_ge : (∫⁻ t in Set.Ici T0, ENNReal.ofReal ((C / 2) * t⁻¹)) ≤
            ∫⁻ t in Set.Ici T0, ENNReal.ofReal (t ^ (a - 1) * laplaceZ n t) := by
          refine setLIntegral_mono' measurableSet_Ici fun t ht => ?_
          apply ENNReal.ofReal_le_ofReal
          have ht : T0 ≤ t := ht
          have ht_pos : 0 < t := lt_of_lt_of_le hT0_pos ht
          have ht_ge1 : 1 ≤ t := by linarith
          have hlog_ge1 : 1 ≤ Real.log t := by
            have := Real.log_le_log (Real.exp_pos 1) (le_trans hT0_ge1 ht)
            rwa [Real.log_exp] at this
          have hpow1 : 1 ≤ (Real.log t) ^ (multVal n - 1) := one_le_pow₀ hlog_ge1
          have hZ_low := (hT1 t (le_trans hT0_geT1 ht)).1
          have hpow_ge : t ^ (-1 : ℝ) ≤ t ^ (a - 1 - rlctVal n) :=
            Real.rpow_le_rpow_of_exponent_le ht_ge1 (by linarith)
          calc (C / 2) * t⁻¹
              = (C / 2) * t ^ (-1 : ℝ) := by rw [Real.rpow_neg_one]
            _ ≤ (C / 2) * t ^ (a - 1 - rlctVal n) := mul_le_mul_of_nonneg_left hpow_ge (by positivity)
            _ = t ^ (a - 1) * ((C / 2) * t ^ (-(rlctVal n))) := by
                rw [show a - 1 - rlctVal n = (a - 1) + (-(rlctVal n)) by ring, Real.rpow_add ht_pos]; ring
            _ ≤ t ^ (a - 1) * ((C / 2) * (t ^ (-(rlctVal n)) * (Real.log t) ^ (multVal n - 1))) := by
                refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg ht_pos.le _)
                have : t ^ (-(rlctVal n)) ≤ t ^ (-(rlctVal n)) * (Real.log t) ^ (multVal n - 1) :=
                  le_mul_of_one_le_right (Real.rpow_nonneg ht_pos.le _) hpow1
                exact mul_le_mul_of_nonneg_left this (by positivity)
            _ ≤ t ^ (a - 1) * laplaceZ n t :=
                mul_le_mul_of_nonneg_left hZ_low (Real.rpow_nonneg ht_pos.le _)
        have htail_top : (∫⁻ t in Set.Ici T0, ENNReal.ofReal ((C / 2) * t⁻¹)) = ⊤ := by
          have hle_R : ∀ R : ℝ, T0 ≤ R →
              ENNReal.ofReal ((C / 2) * (Real.log R - Real.log T0)) ≤
                ∫⁻ t in Set.Ici T0, ENNReal.ofReal ((C / 2) * t⁻¹) := by
            intro R hR
            have h1 : (∫ t in T0..R, (C / 2) * t⁻¹) = (C / 2) * (Real.log R - Real.log T0) := by
              rw [intervalIntegral.integral_const_mul,
                integral_inv_of_pos hT0_pos (lt_of_lt_of_le hT0_pos hR),
                Real.log_div (lt_of_lt_of_le hT0_pos hR).ne' hT0_pos.ne']
            have hintR : IntegrableOn (fun t : ℝ => (C / 2) * t⁻¹) (Set.Ioc T0 R) := by
              have hcont : ContinuousOn (fun t : ℝ => (C / 2) * t⁻¹) (Set.Icc T0 R) :=
                continuousOn_const.mul (continuousOn_inv₀.mono fun t ht => (lt_of_lt_of_le hT0_pos ht.1).ne')
              exact hcont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
            rw [← h1, intervalIntegral.integral_of_le hR,
              ofReal_integral_eq_lintegral_ofReal hintR
                ((ae_restrict_mem measurableSet_Ioc).mono fun t ht =>
                  mul_nonneg (by positivity) (inv_nonneg.mpr (lt_trans hT0_pos ht.1).le))]
            exact lintegral_mono_set fun t ht => ht.1.le
          -- Since `log R → ∞`, LHS is arbitrarily large!
          by_contra hne_top
          have hlt : (∫⁻ t in Set.Ici T0, ENNReal.ofReal ((C / 2) * t⁻¹)) < ⊤ := lt_top_iff_ne_top.mpr hne_top
          set B := (∫⁻ t in Set.Ici T0, ENNReal.ofReal ((C / 2) * t⁻¹)).toReal
          let R := max T0 (Real.exp (Real.log T0 + (B + 1) / (C / 2)))
          have hR_ge : T0 ≤ R := le_max_left _ _
          have hR_exp : Real.exp (Real.log T0 + (B + 1) / (C / 2)) ≤ R := le_max_right _ _
          have hlog_ge : Real.log T0 + (B + 1) / (C / 2) ≤ Real.log R := by
            have := Real.log_le_log (Real.exp_pos _) hR_exp
            rwa [Real.log_exp] at this
          have hval_gt : B + 1 ≤ (C / 2) * (Real.log R - Real.log T0) := by
            have hsub : (B + 1) / (C / 2) ≤ Real.log R - Real.log T0 := by linarith
            have := mul_le_mul_of_nonneg_left hsub (by positivity : (0 : ℝ) ≤ C / 2)
            rwa [mul_div_cancel₀ _ (by positivity : C / 2 ≠ 0)] at this
          have hle_B : (C / 2) * (Real.log R - Real.log T0) ≤ B := by
            have h1 := hle_R R hR_ge
            have h2 := ENNReal.toReal_mono hlt.ne h1
            rwa [ENNReal.toReal_ofReal (by linarith [ENNReal.toReal_nonneg (a := ∫⁻ t in Set.Ici T0, ENNReal.ofReal ((C / 2) * t⁻¹))])] at h2
          linarith
        rw [htail_top] at htail_ge
        exact not_lt_of_ge htail_ge hfin
      · -- Forward: if `a < rlctVal n`, the tail integral is `< ⊤`!
        intro halt
        set δ : ℝ := (rlctVal n - a) / 2 with hδ_def
        have hδ : 0 < δ := by rw [hδ_def]; linarith
        -- Bound `(log t)^{m - 1} ≤ C_log * t ^ δ` for all `t ≥ T0`.
        set k := multVal n - 1
        let C_log : ℝ := if k = 0 then 1 else (1 / (δ / (k : ℝ))) ^ k
        have hC_log_pos : 0 < C_log := by
          simp only [C_log]; split_ifs with hk
          · exact zero_lt_one
          · have : (0 : ℝ) < (k : ℝ) := by positivity
            positivity
        have hlog_bd : ∀ t : ℝ, T0 ≤ t → (Real.log t) ^ k ≤ C_log * t ^ δ := by
          intro t ht
          have ht_pos : 0 < t := lt_of_lt_of_le hT0_pos ht
          have ht_ge1 : 1 ≤ t := by linarith
          by_cases hk : k = 0
          · simp only [hk, pow_zero, C_log, ↓reduceIte, one_mul]
            exact Real.one_le_rpow ht_ge1 hδ.le
          · simp only [C_log, if_neg hk]
            have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
            have h1 := log_le_rpow_div ht_pos (div_pos hδ hk_pos)
            calc (Real.log t) ^ k
                ≤ ((1 / (δ / (k : ℝ))) * t ^ (δ / (k : ℝ))) ^ k :=
                  pow_le_pow_left₀ (Real.log_nonneg ht_ge1) h1 k
              _ = (1 / (δ / (k : ℝ))) ^ k * (t ^ (δ / (k : ℝ))) ^ k := mul_pow _ _ _
              _ = (1 / (δ / (k : ℝ))) ^ k * t ^ (δ / (k : ℝ) * (k : ℝ)) := by
                  rw [Real.rpow_mul_natCast ht_pos.le]
              _ = (1 / (δ / (k : ℝ))) ^ k * t ^ δ := by
                  congr 2; exact div_mul_cancel₀ δ hk_pos.ne'
        have hdom_int : IntegrableOn (fun t : ℝ => (2 * C * C_log) * t ^ (-1 - δ)) (Set.Ici T0) := by
          rw [IntegrableOn, ← Measure.restrict_congr_set Ioi_ae_eq_Ici]
          exact (integrableOn_Ioi_rpow_of_lt (by linarith : -1 - δ < -1) hT0_pos).const_mul _
        have hle : (∫⁻ t in Set.Ici T0, ENNReal.ofReal (t ^ (a - 1) * laplaceZ n t)) ≤
            ∫⁻ t in Set.Ici T0, ENNReal.ofReal ((2 * C * C_log) * t ^ (-1 - δ)) := by
          refine setLIntegral_mono' measurableSet_Ici fun t ht => ?_
          apply ENNReal.ofReal_le_ofReal
          have ht : T0 ≤ t := ht
          have ht_pos : 0 < t := lt_of_lt_of_le hT0_pos ht
          have hZ_up := (hT1 t (le_trans hT0_geT1 ht)).2
          calc t ^ (a - 1) * laplaceZ n t
              ≤ t ^ (a - 1) * ((2 * C) * (t ^ (-(rlctVal n)) * (Real.log t) ^ k)) :=
                mul_le_mul_of_nonneg_left hZ_up (Real.rpow_nonneg ht_pos.le _)
            _ ≤ t ^ (a - 1) * ((2 * C) * (t ^ (-(rlctVal n)) * (C_log * t ^ δ))) := by
                refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_left (hlog_bd t ht) (Real.rpow_nonneg ht_pos.le _))
                  (by positivity)) (Real.rpow_nonneg ht_pos.le _)
            _ = (2 * C * C_log) * (t ^ (a - 1) * t ^ (-(rlctVal n)) * t ^ δ) := by ring
            _ = (2 * C * C_log) * t ^ (-1 - δ) := by
                rw [← Real.rpow_add ht_pos, ← Real.rpow_add ht_pos]
                congr 2; simp only [δ]; ring
        refine lt_of_le_of_lt hle ?_
        rw [← ofReal_integral_eq_lintegral_ofReal hdom_int
          ((ae_restrict_mem measurableSet_Ici).mono fun t ht =>
            mul_nonneg (by positivity) (Real.rpow_nonneg (lt_of_lt_of_le hT0_pos ht).le _))]
        exact ENNReal.ofReal_lt_top
  refine ⟨priorMeasure_klDiv_zero hn, hiff, ?_⟩
  unfold rlctSup
  have hset : {a : ℝ | 0 ≤ a ∧ ∫⁻ u, (ENNReal.ofReal (klDiv u)) ^ (-a) ∂priorMeasure n < ⊤} =
      Set.Ico (0 : ℝ) (rlctVal n) := by
    ext a
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    constructor
    · rintro ⟨ha0, hfin⟩; exact ⟨ha0, (hiff a ha0).mp hfin⟩
    · rintro ⟨ha0, hlt⟩; exact ⟨ha0, (hiff a ha0).mpr hlt⟩
  rw [hset]
  exact csSup_Ico (rlctVal_pos hn)

/-- Complex Gamma substitution: for `s : ℂ` with `0 < s.re` and `k : ℝ` with `0 < k`,
`∫ t in Ioi 0, (t : ℂ)^{s - 1} exp(-t * k) = Complex.Gamma s * (k : ℂ)^{-s}`. -/
lemma complex_integral_cpow_mul_exp_neg_mul {s : ℂ} (hs0 : 0 < s.re) {k : ℝ} (hk : 0 < k) :
    (∫ t in Set.Ioi (0 : ℝ), ((t : ℂ) ^ (s - 1)) * Complex.exp (-(t : ℂ) * (k : ℂ))) =
      Complex.Gamma s * ((k : ℂ) ^ (-s)) := by
  have h := Complex.integral_cpow_mul_exp_neg_mul_Ioi hs0 hk
  have h2 : (fun t : ℝ => ((t : ℂ) ^ (s - 1)) * Complex.exp (-(t : ℂ) * (k : ℂ))) =
      fun t : ℝ => ((t : ℂ) ^ (s - 1)) * Complex.exp (-((k : ℂ) * (t : ℂ))) := by
    funext t; rw [neg_mul, mul_comm (t : ℂ)]
  have harg : (k : ℂ).arg ≠ Real.pi := by
    rw [Complex.arg_ofReal_of_nonneg hk.le]; exact Real.pi_ne_zero.symm
  rw [h2, h, one_div, Complex.inv_cpow _ _ harg, ← Complex.cpow_neg, mul_comm]

/-- Almost every configuration has strictly positive `klDiv` (for `n ≥ 3`). -/
lemma ae_klDiv_pos {n : ℕ} (hn : 3 ≤ n) : ∀ᵐ u ∂priorMeasure n, 0 < klDiv u := by
  rw [ae_iff]
  have hsub : {u : Fin n → ℝ × ℝ | ¬ (0 < klDiv u)} ⊆ {u | klDiv u = 0} := fun u hu =>
    le_antisymm (not_lt.mp hu) (klDiv_nonneg u)
  exact measure_mono_null hsub (priorMeasure_klDiv_zero hn)

/-- Bridge: on the co-null set `{K > 0}`, `exp(-s log K) = K^{-s}`, so `ζ_n(s)` is the full
integral of `K^{-s}`. -/
lemma zetaFun_eq_integral_cpow {n : ℕ} (hn : 3 ≤ n) (s : ℂ) :
    zetaFun n s = ∫ u, (klDiv u : ℂ) ^ (-s) ∂priorMeasure n := by
  unfold zetaFun
  rw [Measure.restrict_eq_self_of_ae_mem (s := {u : Fin n → ℝ × ℝ | 0 < klDiv u})
    (ae_klDiv_pos hn)]
  refine integral_congr_ae ((ae_klDiv_pos hn).mono fun u hu => ?_)
  have hne : (klDiv u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu.ne'
  show Complex.exp (-s * Complex.log (klDiv u : ℂ)) = (klDiv u : ℂ) ^ (-s)
  rw [Complex.cpow_def_of_ne_zero hne, mul_comm]

/-- **Section 6 (Mellin–Gamma Identity):** For every `n ≥ 3` and every `s ∈ ℂ` with
`0 < Re s < λ_n`, `Γ(s) ζ_n(s) = ∫_0^∞ t^{s - 1} Z_n(t) dt`. -/
public theorem theorem_mellin_gamma_identity (n : ℕ) (hn : 3 ≤ n) (s : ℂ)
    (hs0 : 0 < s.re) (hs1 : s.re < rlctVal n) :
    Complex.Gamma s * zetaFun n s =
      ∫ t in Set.Ioi (0 : ℝ), ((t : ℂ) ^ (s - 1)) * (laplaceZ n t : ℂ) := by
  -- Joint integrability on `(Ioi 0) × Ω` follows from `theorem_rlct_supremum` + `lintegral_gamma_tonelli`!
  let F : ℝ × (Fin n → ℝ × ℝ) → ℂ := fun p =>
    ((p.1 : ℂ) ^ (s - 1)) * Complex.exp (-(p.1 : ℂ) * (klDiv p.2 : ℂ))
  have hF_meas : Measurable F := by
    unfold F
    have hkl : Measurable (fun p : ℝ × (Fin n → ℝ × ℝ) => klDiv p.2) := by
      unfold klDiv dot2; fun_prop
    have hc1 : Measurable (fun p : ℝ × (Fin n → ℝ × ℝ) => (p.1 : ℂ) ^ (s - 1)) :=
      (Complex.measurable_ofReal.comp measurable_fst).pow_const (s - 1)
    have hc2 : Measurable (fun p : ℝ × (Fin n → ℝ × ℝ) =>
        Complex.exp (-(p.1 : ℂ) * (klDiv p.2 : ℂ))) :=
      Complex.continuous_exp.measurable.comp
        ((Complex.measurable_ofReal.comp measurable_fst).neg.mul (Complex.measurable_ofReal.comp hkl))
    exact hc1.mul hc2
  have hF_int : Integrable F ((volume.restrict (Set.Ioi (0 : ℝ))).prod (priorMeasure n)) := by
    refine ⟨hF_meas.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral, MeasureTheory.lintegral_prod _ hF_meas.enorm.aemeasurable]
    have hnorm : ∀ t ∈ Set.Ioi (0 : ℝ), ∀ u : Fin n → ℝ × ℝ,
        ‖F (t, u)‖ₑ = ENNReal.ofReal (t ^ (s.re - 1) * Real.exp (-t * klDiv u)) := fun t ht u => by
      rw [← ofReal_norm_eq_enorm]
      congr 1
      simp only [F, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht, Complex.sub_re, Complex.one_re,
        Complex.norm_exp]
      congr 2
      simp only [neg_mul, Complex.neg_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        mul_zero, sub_zero]
    have hinner : ∀ t ∈ Set.Ioi (0 : ℝ),
        (∫⁻ u, ‖F (t, u)‖ₑ ∂priorMeasure n) = ENNReal.ofReal (t ^ (s.re - 1) * laplaceZ n t) := by
      intro t ht
      simp_rw [hnorm t ht]
      have hint_u : Integrable (fun u : Fin n → ℝ × ℝ => t ^ (s.re - 1) * Real.exp (-t * klDiv u))
          (priorMeasure n) := by
        refine (integrable_const (t ^ (s.re - 1))).mono' (by unfold klDiv dot2; fun_prop)
          (Filter.Eventually.of_forall fun u => ?_)
        rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg ht.le _) (Real.exp_nonneg _))]
        have : Real.exp (-t * klDiv u) ≤ 1 := Real.exp_le_one_iff.mpr
          (by nlinarith [mul_nonneg (le_of_lt (show (0 : ℝ) < t from ht)) (klDiv_nonneg u)])
        nlinarith [Real.rpow_nonneg ht.le (s.re - 1)]
      rw [← ofReal_integral_eq_lintegral_ofReal hint_u
        (Filter.Eventually.of_forall fun _ => mul_nonneg (Real.rpow_nonneg ht.le _) (Real.exp_nonneg _)),
        integral_const_mul]
      rfl
    rw [setLIntegral_congr_fun measurableSet_Ioi hinner, ← lintegral_gamma_tonelli hn hs0]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (((theorem_rlct_supremum n hn).2.1 s.re hs0.le).mpr hs1)
  have hswap := MeasureTheory.integral_integral_swap (f := fun t u => F (t, u)) hF_int
  -- Evaluate the two sides of `hswap`.
  have hLHS : (∫ t in Set.Ioi (0 : ℝ), ∫ u, F (t, u) ∂priorMeasure n) =
      ∫ t in Set.Ioi (0 : ℝ), ((t : ℂ) ^ (s - 1)) * (laplaceZ n t : ℂ) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
    simp only [F]
    rw [integral_const_mul]
    congr 1
    have hrew : ∀ u : Fin n → ℝ × ℝ,
        Complex.exp (-(t : ℂ) * (klDiv u : ℂ)) = ((Real.exp (-t * klDiv u) : ℝ) : ℂ) := fun u => by
      rw [Complex.ofReal_exp, Complex.ofReal_mul, Complex.ofReal_neg]
    simp_rw [hrew, integral_complex_ofReal]
    rfl
  have hRHS : (∫ u, (∫ t in Set.Ioi (0 : ℝ), F (t, u)) ∂priorMeasure n) =
      Complex.Gamma s * zetaFun n s := by
    have hcongr : ∀ᵐ u ∂priorMeasure n,
        (∫ t in Set.Ioi (0 : ℝ), F (t, u)) = Complex.Gamma s * ((klDiv u : ℂ) ^ (-s)) := by
      filter_upwards [ae_klDiv_pos hn] with u hu
      exact complex_integral_cpow_mul_exp_neg_mul hs0 hu
    rw [integral_congr_ae hcongr, integral_const_mul, zetaFun_eq_integral_cpow hn]
  rw [← hRHS, ← hLHS, hswap]

/-! ### Part 4: Exact Monomial Mellin Integral and Meromorphic Pole (Main Theorem 3) -/

/-- Exact improper integral `∫_{u > 0} u^j exp(-w * u) du = j! / w^{j + 1}` for `0 < w.re`. -/
lemma integral_Ioi_pow_mul_exp_neg (w : ℂ) (hw : 0 < w.re) :
    ∀ j : ℕ,
      (∫ u in Set.Ioi (0 : ℝ), (u : ℂ) ^ j * Complex.exp (-w * (u : ℂ))) =
        (Nat.factorial j : ℂ) / w ^ (j + 1) := by
  have hw_ne : w ≠ 0 := fun h => by rw [h] at hw; simp at hw
  have hint_j : ∀ j : ℕ,
      IntegrableOn (fun u : ℝ => (u : ℂ) ^ j * Complex.exp (-w * (u : ℂ))) (Set.Ioi (0 : ℝ)) := by
    intro j
    have hdom : IntegrableOn (fun u : ℝ =>
        ((Nat.factorial j : ℝ) * (w.re / 2)⁻¹ ^ j) * Real.exp (-(w.re / 2) * u)) (Set.Ioi (0 : ℝ)) :=
      (integrableOn_exp_neg_mul_Ioi_pos (half_pos hw)).const_mul _
    refine hdom.mono' (by fun_prop) ?_
    refine (ae_restrict_mem measurableSet_Ioi).mono fun u hu => ?_
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hu.le, Complex.norm_exp]
    have hre : (-w * (u : ℂ)).re = -w.re * u := by
      simp [Complex.mul_re]
    rw [hre]
    have hpow : u ^ j ≤ (Nat.factorial j : ℝ) * (w.re / 2)⁻¹ ^ j * Real.exp ((w.re / 2) * u) := by
      have hau : 0 ≤ (w.re / 2) * u := mul_nonneg (half_pos hw).le hu.le
      have h1 : ((w.re / 2) * u) ^ j / (Nat.factorial j : ℝ) ≤ Real.exp ((w.re / 2) * u) :=
        (Finset.single_le_sum (fun k _ => by positivity)
          (Finset.mem_range.mpr (Nat.lt_succ_self j))).trans
          (Real.sum_le_exp_of_nonneg hau (j + 1))
      have hfac : (0 : ℝ) < (Nat.factorial j : ℝ) := by positivity
      have hap : (0 : ℝ) < (w.re / 2) ^ j := pow_pos (half_pos hw) j
      have hmul := (div_le_iff₀ hfac).mp h1
      rw [mul_pow] at hmul
      calc u ^ j = (w.re / 2)⁻¹ ^ j * ((w.re / 2) ^ j * u ^ j) := by
            rw [inv_pow]; field_simp [hap.ne']
        _ ≤ (w.re / 2)⁻¹ ^ j * ((Nat.factorial j : ℝ) * Real.exp ((w.re / 2) * u)) :=
            mul_le_mul_of_nonneg_left (by rw [mul_comm (Nat.factorial j : ℝ)]; exact hmul) (pow_nonneg (inv_nonneg.mpr (half_pos hw).le) j)
        _ = (Nat.factorial j : ℝ) * (w.re / 2)⁻¹ ^ j * Real.exp ((w.re / 2) * u) := by ring
    calc u ^ j * Real.exp (-w.re * u)
        ≤ ((Nat.factorial j : ℝ) * (w.re / 2)⁻¹ ^ j * Real.exp ((w.re / 2) * u)) *
            Real.exp (-w.re * u) := mul_le_mul_of_nonneg_right hpow (Real.exp_nonneg _)
      _ = ((Nat.factorial j : ℝ) * (w.re / 2)⁻¹ ^ j) * Real.exp (-(w.re / 2) * u) := by
          rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  have htend0 : ∀ j : ℕ,
      Tendsto (fun u : ℝ => -(w⁻¹) * (u : ℂ) ^ j * Complex.exp (-w * (u : ℂ))) atTop (nhds 0) := by
    intro j
    refine squeeze_zero_norm' (a := fun u : ℝ =>
        ‖w⁻¹‖ * ((Nat.factorial j : ℝ) * (w.re / 2)⁻¹ ^ j) * Real.exp (-(w.re / 2) * u)) ?_ ?_
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
      rw [norm_mul, norm_mul, norm_neg, norm_pow, Complex.norm_real, Real.norm_of_nonneg hu.le,
        Complex.norm_exp]
      have hre : (-w * (u : ℂ)).re = -w.re * u := by simp [Complex.mul_re]
      rw [hre]
      have hpow : u ^ j ≤ (Nat.factorial j : ℝ) * (w.re / 2)⁻¹ ^ j * Real.exp ((w.re / 2) * u) := by
        have hau : 0 ≤ (w.re / 2) * u := mul_nonneg (half_pos hw).le hu.le
        have h1 : ((w.re / 2) * u) ^ j / (Nat.factorial j : ℝ) ≤ Real.exp ((w.re / 2) * u) :=
          (Finset.single_le_sum (fun k _ => by positivity)
            (Finset.mem_range.mpr (Nat.lt_succ_self j))).trans
            (Real.sum_le_exp_of_nonneg hau (j + 1))
        have hfac : (0 : ℝ) < (Nat.factorial j : ℝ) := by positivity
        have hap : (0 : ℝ) < (w.re / 2) ^ j := pow_pos (half_pos hw) j
        have hmul := (div_le_iff₀ hfac).mp h1
        rw [mul_pow] at hmul
        calc u ^ j = (w.re / 2)⁻¹ ^ j * ((w.re / 2) ^ j * u ^ j) := by
              rw [inv_pow]; field_simp [hap.ne']
          _ ≤ (w.re / 2)⁻¹ ^ j * ((Nat.factorial j : ℝ) * Real.exp ((w.re / 2) * u)) :=
              mul_le_mul_of_nonneg_left (by rw [mul_comm (Nat.factorial j : ℝ)]; exact hmul) (pow_nonneg (inv_nonneg.mpr (half_pos hw).le) j)
          _ = (Nat.factorial j : ℝ) * (w.re / 2)⁻¹ ^ j * Real.exp ((w.re / 2) * u) := by ring
      calc ‖w⁻¹‖ * u ^ j * Real.exp (-w.re * u)
          ≤ ‖w⁻¹‖ * ((Nat.factorial j : ℝ) * (w.re / 2)⁻¹ ^ j * Real.exp ((w.re / 2) * u)) *
              Real.exp (-w.re * u) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow (norm_nonneg _)) (Real.exp_nonneg _)
        _ = ‖w⁻¹‖ * ((Nat.factorial j : ℝ) * (w.re / 2)⁻¹ ^ j) * Real.exp (-(w.re / 2) * u) := by
            rw [show -(w.re / 2) * u = (w.re / 2) * u + -w.re * u by ring, Real.exp_add]; ring
    · have harg : Tendsto (fun u : ℝ => -(w.re / 2) * u) atTop atBot := by
        exact (tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop (half_pos hw))).congr
          fun u => by simp only [Function.comp, id, neg_mul]
      simpa using (tendsto_const_nhds (x := ‖w⁻¹‖ * ((Nat.factorial j : ℝ) * (w.re / 2)⁻¹ ^ j))).mul
        (Real.tendsto_exp_atBot.comp harg)
  intro j
  induction j with
  | zero =>
      simp only [pow_zero, one_mul, Nat.factorial_zero, Nat.cast_one, pow_one]
      have hderiv : ∀ u ∈ Set.Ici (0 : ℝ),
          HasDerivAt (fun u : ℝ => -(w⁻¹) * Complex.exp (-w * (u : ℂ)))
            (Complex.exp (-w * (u : ℂ))) u := by
        intro u _
        have h1 : HasDerivAt (fun u : ℝ => -w * (u : ℂ)) (-w) u := by
          simpa using (Complex.ofRealCLM.hasDerivAt (x := u)).const_mul (-w)
        have h2 := (h1.cexp).const_mul (-(w⁻¹))
        convert h2 using 1
        field_simp [hw_ne]
      have hval := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto'
        hderiv (by simpa using hint_j 0) (by simpa using htend0 0)
      simpa [div_eq_mul_inv] using hval
  | succ k ih =>
      have hderiv : ∀ u ∈ Set.Ici (0 : ℝ),
          HasDerivAt (fun u : ℝ => -(w⁻¹) * (u : ℂ) ^ (k + 1) * Complex.exp (-w * (u : ℂ)))
            ((u : ℂ) ^ (k + 1) * Complex.exp (-w * (u : ℂ)) -
              (((k + 1 : ℕ) : ℂ) / w) * ((u : ℂ) ^ k * Complex.exp (-w * (u : ℂ)))) u := by
        intro u _
        have hp : HasDerivAt (fun u : ℝ => (u : ℂ) ^ (k + 1))
            (((k + 1 : ℕ) : ℂ) * (u : ℂ) ^ k) u := by
          convert (hasDerivAt_pow (k + 1) (u : ℂ)).comp_ofReal using 1
          simp
        have he : HasDerivAt (fun u : ℝ => Complex.exp (-w * (u : ℂ)))
            (-w * Complex.exp (-w * (u : ℂ))) u := by
          have h1 : HasDerivAt (fun u : ℝ => -w * (u : ℂ)) (-w) u := by
            simpa using (Complex.ofRealCLM.hasDerivAt (x := u)).const_mul (-w)
          simpa [mul_comm] using h1.cexp
        have hprod := (hp.const_mul (-(w⁻¹))).mul he
        convert hprod using 1
        field_simp [hw_ne]
        ring
      have hsub_int : IntegrableOn (fun u : ℝ =>
          (u : ℂ) ^ (k + 1) * Complex.exp (-w * (u : ℂ)) -
            (((k + 1 : ℕ) : ℂ) / w) * ((u : ℂ) ^ k * Complex.exp (-w * (u : ℂ)))) (Set.Ioi (0 : ℝ)) :=
        (hint_j (k + 1)).sub ((hint_j k).const_mul _)
      have hval := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hsub_int (htend0 (k + 1))
      simp only [Complex.ofReal_zero, zero_pow (Nat.succ_ne_zero k), mul_zero, zero_mul, sub_zero] at hval
      rw [integral_sub (hint_j (k + 1)) ((hint_j k).const_mul _), integral_const_mul, ih] at hval
      have heq : (∫ u in Set.Ioi (0 : ℝ), (u : ℂ) ^ (k + 1) * Complex.exp (-w * (u : ℂ))) =
          (((k + 1 : ℕ) : ℂ) / w) * ((Nat.factorial k : ℂ) / w ^ (k + 1)) := sub_eq_zero.mp hval
      rw [heq, Nat.factorial_succ, Nat.cast_mul, pow_succ]
      field_simp [hw_ne]
      ring

/-- Exact monomial Mellin integral above `1`: for `s.re < λ` and `j : ℕ`,
`∫ t in Ioi 1, (t : ℂ)^{s - 1 - λ} * (log t)^j = j! / (λ - s)^{j + 1}`. -/
lemma integral_Ioi_one_cpow_mul_log_pow {lam : ℝ} {s : ℂ} (hs : s.re < lam) (j : ℕ) :
    (∫ t in Set.Ioi (1 : ℝ), ((t : ℂ) ^ (s - 1 - (lam : ℂ))) * ((Real.log t : ℂ) ^ j)) =
      (Nat.factorial j : ℂ) / ((lam : ℂ) - s) ^ (j + 1) := by
  have hw : 0 < ((lam : ℂ) - s).re := by simp; linarith
  rw [← integral_Ioi_pow_mul_exp_neg ((lam : ℂ) - s) hw j]
  have hcov := MeasureTheory.integral_image_eq_integral_abs_deriv_smul
    measurableSet_Ioi
    (fun u _ => (Real.hasDerivAt_exp u).hasDerivWithinAt (s := Set.Ioi (0 : ℝ)))
    Real.exp_injective.injOn
    (fun t : ℝ => ((t : ℂ) ^ (s - 1 - (lam : ℂ))) * ((Real.log t : ℂ) ^ j))
  have himg : Real.exp '' Set.Ioi (0 : ℝ) = Set.Ioi (1 : ℝ) := by
    ext t; simp only [Set.mem_image, Set.mem_Ioi]
    exact ⟨fun ⟨u, hu, h⟩ => h ▸ Real.one_lt_exp_iff.mpr hu,
      fun ht => ⟨Real.log t, Real.log_pos ht, Real.exp_log (by linarith)⟩⟩
  rw [himg] at hcov
  rw [hcov]
  refine setIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
  rw [abs_of_pos (Real.exp_pos u), Complex.real_smul, Real.log_exp, Complex.ofReal_exp]
  have hcpow : (Complex.exp (u : ℂ)) ^ (s - 1 - (lam : ℂ)) =
      Complex.exp ((u : ℂ) * (s - 1 - (lam : ℂ))) := by
    rw [Complex.cpow_def_of_ne_zero (Complex.exp_ne_zero _), ← Complex.ofReal_exp,
      ← Complex.ofReal_log (Real.exp_pos u).le, Real.log_exp]
  rw [hcpow]
  calc Complex.exp (u : ℂ) * (Complex.exp ((u : ℂ) * (s - 1 - (lam : ℂ))) * (u : ℂ) ^ j)
      = (u : ℂ) ^ j * (Complex.exp (u : ℂ) * Complex.exp ((u : ℂ) * (s - 1 - (lam : ℂ)))) := by ring
    _ = (u : ℂ) ^ j * Complex.exp (-((lam : ℂ) - s) * (u : ℂ)) := by
        rw [← Complex.exp_add]; congr 2; ring

/-- **Main Theorem 3 (Meromorphic Continuation and Exact Pole Order of `ζ_n`):** For every fixed
integer `n ≥ 3`, `ζ_n(s)` admits a meromorphic continuation `F` from `{Re s < λ_n}` to
`{Re s < λ_n + ρ}` (`ρ > 0`) that is holomorphic away from `s = λ_n` and has a pole of exact
order `m_n` at `s = λ_n` (`F(s) = g(s) / (s - λ_n)^{m_n}` near `λ_n` with `g` analytic and
nonzero at `λ_n`). -/
public theorem theorem_zeta_meromorphic_pole (n : ℕ) (hn : 3 ≤ n) :
    ∃ (ρ : ℝ) (F g : ℂ → ℂ),
      0 < ρ ∧
      (∀ s : ℂ, s.re < rlctVal n → F s = zetaFun n s) ∧
      DifferentiableOn ℂ F ({s : ℂ | s.re < rlctVal n + ρ} \ {(rlctVal n : ℂ)}) ∧
      AnalyticAt ℂ g (rlctVal n : ℂ) ∧
      g (rlctVal n : ℂ) ≠ 0 ∧
      ∀ᶠ s in nhdsWithin (rlctVal n : ℂ) {(rlctVal n : ℂ)}ᶜ,
        F s = g s / (s - (rlctVal n : ℂ)) ^ (multVal n) := by
  set lam : ℝ := rlctVal n
  set m : ℕ := multVal n
  have hlam_pos : 0 < lam := rlctVal_pos hn
  have hm_pos : 1 ≤ m := multVal_pos hn
  obtain ⟨ρ, M0, P, hρ, hM0, hP_deg, hP_lead, hP_bd⟩ := unified_laplace_expansion n hn
  -- Remainder `R(t) = laplaceZ n t - t^{-lam} * P(log t)` satisfies `|R t| ≤ M1 * t^{-lam - ρ}` for all `t ≥ 1`.
  let R : ℝ → ℝ := fun t => laplaceZ n t - t ^ (-lam) * P.eval (Real.log t)
  have hR_bd : ∃ M1 : ℝ, 0 < M1 ∧ ∀ t : ℝ, 1 ≤ t → |R t| ≤ M1 * t ^ (-lam - ρ) := by
    -- Compact interval `[1, 2n]`: `R` is continuous on `[1, 2n]`, hence bounded!
    have hcont_R : ContinuousOn R (Set.Icc (1 : ℝ) (2 * (n : ℝ))) := by
      refine (continuous_laplaceZ n |>.mono fun t ht => by
        have h1 : (1 : ℝ) ≤ t := ht.1
        exact Set.mem_Ici.mpr (by linarith)).sub ?_
      refine (ContinuousOn.rpow_const continuousOn_id fun t ht => Or.inl (by
        have h1 : (1 : ℝ) ≤ t := ht.1
        exact (show (0 : ℝ) < t by linarith).ne')).mul ?_
      exact P.continuous.comp_continuousOn (Real.continuousOn_log.mono fun t ht => by
        have h1 : (1 : ℝ) ≤ t := ht.1
        exact (show (0 : ℝ) < t by linarith).ne')
    obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont_R
    let M1 : ℝ := max M0 (max B 0 * (2 * (n : ℝ)) ^ (lam + ρ) + 1)
    have hM1_pos : 0 < M1 := lt_of_lt_of_le hM0 (le_max_left _ _)
    refine ⟨M1, hM1_pos, fun t ht1 => ?_⟩
    by_cases ht2n : 2 * (n : ℝ) ≤ t
    · calc |R t| ≤ M0 * t ^ (-lam - ρ) := hP_bd t ht2n
        _ ≤ M1 * t ^ (-lam - ρ) :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (by linarith) _)
    · push Not at ht2n
      have ht_mem : t ∈ Set.Icc (1 : ℝ) (2 * (n : ℝ)) := ⟨ht1, ht2n.le⟩
      have hRt : |R t| ≤ max B 0 := le_trans (by simpa [Real.norm_eq_abs] using hB t ht_mem) (le_max_left _ _)
      have hpow_ge : ((2 * (n : ℝ)) ^ (lam + ρ))⁻¹ ≤ t ^ (-lam - ρ) := by
        rw [show -lam - ρ = -(lam + ρ) by ring, Real.rpow_neg (by linarith)]
        exact inv_anti₀ (Real.rpow_pos_of_pos (by linarith) _)
          (Real.rpow_le_rpow (by linarith) ht2n.le (by positivity))
      have h1 : max B 0 = (max B 0 * (2 * (n : ℝ)) ^ (lam + ρ)) * ((2 * (n : ℝ)) ^ (lam + ρ))⁻¹ := by
        field_simp [(Real.rpow_pos_of_pos (by positivity : (0 : ℝ) < 2 * (n : ℝ)) (lam + ρ)).ne']
      calc |R t| ≤ max B 0 := hRt
        _ ≤ (max B 0 * (2 * (n : ℝ)) ^ (lam + ρ)) * t ^ (-lam - ρ) := by
            calc max B 0
                = (max B 0 * (2 * (n : ℝ)) ^ (lam + ρ)) * ((2 * (n : ℝ)) ^ (lam + ρ))⁻¹ := h1
              _ ≤ (max B 0 * (2 * (n : ℝ)) ^ (lam + ρ)) * t ^ (-lam - ρ) :=
                  mul_le_mul_of_nonneg_left hpow_ge
                    (mul_nonneg (le_max_right _ _) (Real.rpow_nonneg (by positivity) _))
        _ ≤ M1 * t ^ (-lam - ρ) := by
            refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (by linarith) _)
            exact le_trans (by linarith) (le_max_right _ _)
  obtain ⟨M1, hM1, hR_est⟩ := hR_bd
  -- Define the three pieces of the Mellin continuation `F_mellin`, the glued `F`, and the analytic `g`.
  let I_low : ℂ → ℂ := fun s => ∫ t in Set.Ioo (0 : ℝ) 1, ((t : ℂ) ^ (s - 1)) * (laplaceZ n t : ℂ)
  let I_rem : ℂ → ℂ := fun s => ∫ t in Set.Ioi (1 : ℝ), ((t : ℂ) ^ (s - 1)) * (R t : ℂ)
  let S_pol : ℂ → ℂ := fun s =>
    ∑ j ∈ Finset.range m, ((P.coeff j * (Nat.factorial j : ℝ) : ℝ) : ℂ) / ((lam : ℂ) - s) ^ (j + 1)
  let F_mellin : ℂ → ℂ := fun s => (Complex.Gamma s)⁻¹ * (I_low s + I_rem s + S_pol s)
  let F : ℂ → ℂ := fun s => if s.re < lam then zetaFun n s else F_mellin s
  let g : ℂ → ℂ := fun s =>
    (Complex.Gamma s)⁻¹ *
      ((s - (lam : ℂ)) ^ m * (I_low s + I_rem s) +
        ∑ j ∈ Finset.range m,
          (-1 : ℂ) ^ (j + 1) * ((P.coeff j * (Nat.factorial j : ℝ) : ℝ) : ℂ) *
            (s - (lam : ℂ)) ^ (m - 1 - j))
  -- Step 1: Agreement `F_mellin s = zetaFun n s` on the overlap strip `{0 < s.re < lam}`.
  have hagree : ∀ s : ℂ, 0 < s.re → s.re < lam → F_mellin s = zetaFun n s := by
    intro s hs0 hs1
    have hgam_ne : Complex.Gamma s ≠ 0 := Complex.Gamma_ne_zero_of_re_pos hs0
    have hmel := theorem_mellin_gamma_identity n hn s hs0 hs1
    -- Show `I_low s + I_rem s + S_pol s = ∫ t in Ioi 0, t^{s - 1} * Z_n(t)`.
    have hZ_meas : Measurable (laplaceZ n) :=
      (by unfold klDiv dot2; fun_prop : Continuous fun p : ℝ × (Fin n → ℝ × ℝ) =>
        Real.exp (-p.1 * klDiv p.2)).stronglyMeasurable.integral_prod_right.measurable
    have hlow_int : IntegrableOn (fun t : ℝ => ((t : ℂ) ^ (s - 1)) * (laplaceZ n t : ℂ))
        (Set.Ioo (0 : ℝ) 1) := by
      have hdom : IntegrableOn (fun t : ℝ => t ^ (s.re - 1)) (Set.Ioo (0 : ℝ) 1) :=
        (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp
          (intervalIntegral.intervalIntegrable_rpow' (by linarith))
      refine hdom.mono'
        (((Complex.measurable_ofReal.pow_const (s - 1)).mul (Complex.measurable_ofReal.comp hZ_meas)).aestronglyMeasurable) ?_
      refine (ae_restrict_mem measurableSet_Ioo).mono fun t ht => ?_
      rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht.1, Complex.sub_re, Complex.one_re,
        Complex.norm_real, Real.norm_of_nonneg (laplaceZ_nonneg n t)]
      have h1 := laplaceZ_le_one n ht.1.le
      nlinarith [Real.rpow_nonneg ht.1.le (s.re - 1)]
    have hrem_int : IntegrableOn (fun t : ℝ => ((t : ℂ) ^ (s - 1)) * (R t : ℂ)) (Set.Ioi (1 : ℝ)) := by
      have hR_meas : Measurable R := by
        unfold R
        refine hZ_meas.sub ((measurable_id.pow_const (-lam)).mul ?_)
        exact P.continuous.measurable.comp Real.measurable_log
      have hdom : IntegrableOn (fun t : ℝ => M1 * t ^ (s.re - 1 - lam - ρ)) (Set.Ioi (1 : ℝ)) :=
        (integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one).const_mul M1
      refine hdom.mono'
        (((Complex.measurable_ofReal.pow_const (s - 1)).mul (Complex.measurable_ofReal.comp hR_meas)).aestronglyMeasurable) ?_
      refine (ae_restrict_mem measurableSet_Ioi).mono fun t ht => ?_
      have ht_pos : 0 < t := lt_trans zero_lt_one ht
      rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht_pos, Complex.sub_re, Complex.one_re,
        Complex.norm_real, Real.norm_eq_abs]
      calc t ^ (s.re - 1) * |R t|
          ≤ t ^ (s.re - 1) * (M1 * t ^ (-lam - ρ)) :=
            mul_le_mul_of_nonneg_left (hR_est t ht.le) (Real.rpow_nonneg ht_pos.le _)
        _ = M1 * (t ^ (s.re - 1) * t ^ (-lam - ρ)) := by ring
        _ = M1 * t ^ (s.re - 1 - lam - ρ) := by
            rw [← Real.rpow_add ht_pos]; congr 2; ring
    have hpoly_term_int : ∀ j ∈ Finset.range m,
        IntegrableOn (fun t : ℝ =>
          (P.coeff j : ℂ) * (((t : ℂ) ^ (s - 1 - (lam : ℂ))) * ((Real.log t : ℂ) ^ j)))
          (Set.Ioi (1 : ℝ)) := by
      intro j _
      set δ : ℝ := (lam - s.re) / 2 with hδ_def
      have hδ : 0 < δ := by rw [hδ_def]; linarith
      let C_l : ℝ := if j = 0 then 1 else (1 / (δ / (j : ℝ))) ^ j
      have hdom : IntegrableOn (fun t : ℝ => (|P.coeff j| * C_l) * t ^ (-1 - δ)) (Set.Ioi (1 : ℝ)) :=
        (integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one).const_mul _
      refine hdom.mono' (by
        exact (measurable_const.mul ((Complex.measurable_ofReal.pow_const (s - 1 - (lam : ℂ))).mul
          ((Complex.measurable_ofReal.comp Real.measurable_log).pow_const j))).aestronglyMeasurable) ?_
      refine (ae_restrict_mem measurableSet_Ioi).mono fun t ht => ?_
      have ht_pos : 0 < t := lt_trans zero_lt_one ht
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        Complex.norm_cpow_eq_rpow_re_of_pos ht_pos, Complex.sub_re, Complex.sub_re,
        Complex.one_re, Complex.ofReal_re, norm_pow, Complex.norm_real,
        Real.norm_of_nonneg (Real.log_nonneg ht.le)]
      have hlogj : (Real.log t) ^ j ≤ C_l * t ^ δ := by
        by_cases hj : j = 0
        · simp only [hj, pow_zero, C_l, ↓reduceIte, one_mul]
          exact Real.one_le_rpow ht.le hδ.le
        · simp only [C_l, if_neg hj]
          have hj_pos : (0 : ℝ) < (j : ℝ) := by positivity
          have h1 := log_le_rpow_div ht_pos (div_pos hδ hj_pos)
          calc (Real.log t) ^ j
              ≤ ((1 / (δ / (j : ℝ))) * t ^ (δ / (j : ℝ))) ^ j :=
                pow_le_pow_left₀ (Real.log_nonneg ht.le) h1 j
            _ = (1 / (δ / (j : ℝ))) ^ j * (t ^ (δ / (j : ℝ))) ^ j := mul_pow _ _ _
            _ = (1 / (δ / (j : ℝ))) ^ j * t ^ (δ / (j : ℝ) * (j : ℝ)) := by
                rw [Real.rpow_mul_natCast ht_pos.le]
            _ = (1 / (δ / (j : ℝ))) ^ j * t ^ δ := by congr 2; exact div_mul_cancel₀ δ hj_pos.ne'
      calc |P.coeff j| * (t ^ (s.re - 1 - lam) * (Real.log t) ^ j)
          ≤ |P.coeff j| * (t ^ (s.re - 1 - lam) * (C_l * t ^ δ)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlogj (Real.rpow_nonneg ht_pos.le _))
              (abs_nonneg _)
        _ = (|P.coeff j| * C_l) * (t ^ (s.re - 1 - lam) * t ^ δ) := by ring
        _ = (|P.coeff j| * C_l) * t ^ (-1 - δ) := by
            rw [← Real.rpow_add ht_pos]; congr 2; simp only [δ]; ring
    have hpoly_int : IntegrableOn (fun t : ℝ =>
        ((t : ℂ) ^ (s - 1)) * ((t ^ (-lam) * P.eval (Real.log t) : ℝ) : ℂ)) (Set.Ioi (1 : ℝ)) := by
      have hsum_int : IntegrableOn (fun t : ℝ => ∑ j ∈ Finset.range m,
          (P.coeff j : ℂ) * (((t : ℂ) ^ (s - 1 - (lam : ℂ))) * ((Real.log t : ℂ) ^ j)))
          (Set.Ioi (1 : ℝ)) := integrable_finsetSum (Finset.range m) hpoly_term_int
      refine IntegrableOn.congr_fun hsum_int (fun t ht => ?_) measurableSet_Ioi
      have ht_pos : 0 < t := lt_trans zero_lt_one ht
      rw [Polynomial.eval_eq_sum_range' (by omega : P.natDegree < m)]
      simp only [Complex.ofReal_mul, Complex.ofReal_sum, Complex.ofReal_pow,
        Complex.ofReal_cpow ht_pos.le, Complex.ofReal_neg, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hcpow : (t : ℂ) ^ (s - 1) * (t : ℂ) ^ (-(lam : ℂ)) = (t : ℂ) ^ (s - 1 - (lam : ℂ)) := by
        rw [← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr ht_pos.ne')]; congr 1
      calc (P.coeff j : ℂ) * ((t : ℂ) ^ (s - 1 - (lam : ℂ)) * (Real.log t : ℂ) ^ j)
          = ((t : ℂ) ^ (s - 1) * (t : ℂ) ^ (-(lam : ℂ))) * ((P.coeff j : ℂ) * (Real.log t : ℂ) ^ j) := by
            rw [hcpow]; ring
        _ = (t : ℂ) ^ (s - 1) * ((t : ℂ) ^ (-(lam : ℂ)) * ((P.coeff j : ℂ) * (Real.log t : ℂ) ^ j)) := by
            ring
    have hhigh_int : IntegrableOn (fun t : ℝ => ((t : ℂ) ^ (s - 1)) * (laplaceZ n t : ℂ)) (Set.Ioi (1 : ℝ)) := by
      refine (hrem_int.add hpoly_int).congr_fun (fun t _ => ?_) measurableSet_Ioi
      simp only [Pi.add_apply, R, Complex.ofReal_sub]; ring
    have hhigh_eval : (∫ t in Set.Ioi (1 : ℝ), ((t : ℂ) ^ (s - 1)) * (laplaceZ n t : ℂ)) =
        I_rem s + S_pol s := by
      have hrew : ∀ t ∈ Set.Ioi (1 : ℝ),
          ((t : ℂ) ^ (s - 1)) * (laplaceZ n t : ℂ) =
            ((t : ℂ) ^ (s - 1)) * (R t : ℂ) +
            ∑ j ∈ Finset.range m,
              (P.coeff j : ℂ) * (((t : ℂ) ^ (s - 1 - (lam : ℂ))) * ((Real.log t : ℂ) ^ j)) := by
        intro t ht
        have ht_pos : 0 < t := lt_trans zero_lt_one ht
        have hP_eq : ((t : ℂ) ^ (s - 1)) * ((t ^ (-lam) * P.eval (Real.log t) : ℝ) : ℂ) =
            ∑ j ∈ Finset.range m,
              (P.coeff j : ℂ) * (((t : ℂ) ^ (s - 1 - (lam : ℂ))) * ((Real.log t : ℂ) ^ j)) := by
          rw [Polynomial.eval_eq_sum_range' (by omega : P.natDegree < m)]
          simp only [Complex.ofReal_mul, Complex.ofReal_sum, Complex.ofReal_pow,
            Complex.ofReal_cpow ht_pos.le, Complex.ofReal_neg, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          have hcpow : (t : ℂ) ^ (s - 1) * (t : ℂ) ^ (-(lam : ℂ)) = (t : ℂ) ^ (s - 1 - (lam : ℂ)) := by
            rw [← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr ht_pos.ne')]; congr 1
          rw [← hcpow]; ring
        rw [← hP_eq]; simp only [R, Complex.ofReal_sub]; ring
      rw [setIntegral_congr_fun measurableSet_Ioi hrew,
        integral_add hrem_int (integrable_finsetSum (Finset.range m) hpoly_term_int),
        integral_finsetSum (Finset.range m) hpoly_term_int]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [integral_const_mul, integral_Ioi_one_cpow_mul_log_pow hs1 j]
      simp only [Complex.ofReal_mul, Complex.ofReal_natCast, mul_div_assoc]
    -- Split `Ioi 0 = Ioc 0 1 ∪ Ioi 1`.
    have hfull_eq : (∫ t in Set.Ioi (0 : ℝ), ((t : ℂ) ^ (s - 1)) * (laplaceZ n t : ℂ)) =
        I_low s + (I_rem s + S_pol s) := by
      have hu : Set.Ioi (0 : ℝ) = Set.Ioc (0 : ℝ) 1 ∪ Set.Ioi (1 : ℝ) :=
        (Set.Ioc_union_Ioi_eq_Ioi zero_le_one).symm
      have hd : Disjoint (Set.Ioc (0 : ℝ) 1) (Set.Ioi (1 : ℝ)) :=
        Set.disjoint_left.mpr fun _ h1 h2 => not_lt_of_ge h1.2 h2
      have hlow_Ioc : IntegrableOn (fun t : ℝ => ((t : ℂ) ^ (s - 1)) * (laplaceZ n t : ℂ))
          (Set.Ioc (0 : ℝ) 1) := by
        rwa [IntegrableOn, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
      rw [hu, setIntegral_union hd measurableSet_Ioi hlow_Ioc hhigh_int,
        Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm, hhigh_eval]
    simp only [F_mellin]
    rw [add_assoc, ← hfull_eq, ← hmel, inv_mul_cancel_left₀ hgam_ne]
  -- Step 2: Differentiability of `zetaFun n` on `{s | s.re < lam}`.
  have hdiff_zeta : DifferentiableOn ℂ (zetaFun n) {s : ℂ | s.re < lam} := by
    intro s0 hs0
    have hs0' : s0.re < lam := hs0
    set r : ℝ := min ((lam - s0.re) / 3) (lam / 3) with hr_def
    have hr1 : r ≤ (lam - s0.re) / 3 := by rw [hr_def]; exact min_le_left _ _
    have hr2 : r ≤ lam / 3 := by rw [hr_def]; exact min_le_right _ _
    have hr : 0 < r := by rw [hr_def]; exact lt_min (by linarith) (by linarith)
    set a_top : ℝ := max 0 (s0.re + r) with ha_top_def
    have ha_lt : a_top + r < lam := by
      rw [ha_top_def, max_def]; split_ifs <;> linarith
    have ha_nn : 0 ≤ a_top + r := add_nonneg (by rw [ha_top_def]; exact le_max_left _ _) hr.le
    -- Bound on derivative `‖-log(K(u)) * K(u)^{-s}‖ ≤ (1 / r) * K(u)^{-(a_top + r)}` for `s ∈ B(s0, r)`.
    have hK_dom : Integrable (fun u : Fin n → ℝ × ℝ => (1 / r) * (klDiv u) ^ (-(a_top + r)))
        (priorMeasure n) := by
      have hfin := ((theorem_rlct_supremum n hn).2.1 (a_top + r) ha_nn).mpr ha_lt
      have hae_pos : ∀ᵐ u ∂priorMeasure n, 0 < klDiv u := by
        rw [ae_iff]
        have hsub : {u : Fin n → ℝ × ℝ | ¬ (0 < klDiv u)} ⊆ {u | klDiv u = 0} := fun u hu => by
          simp only [Set.mem_ofPred_eq, not_lt] at hu
          exact le_antisymm hu (klDiv_nonneg u)
        exact measure_mono_null hsub (priorMeasure_klDiv_zero hn)
      have h1 : Integrable (fun u : Fin n → ℝ × ℝ => (klDiv u) ^ (-(a_top + r))) (priorMeasure n) := by
        refine ⟨(by unfold klDiv dot2; fun_prop : Measurable fun u => (klDiv u) ^ (-(a_top + r))).aestronglyMeasurable, ?_⟩
        rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun u =>
          Real.rpow_nonneg (klDiv_nonneg u) _)]
        have hcongr : ∀ᵐ u ∂priorMeasure n,
            ENNReal.ofReal ((klDiv u) ^ (-(a_top + r))) = (ENNReal.ofReal (klDiv u)) ^ (-(a_top + r)) :=
          hae_pos.mono fun u hu => (ENNReal.ofReal_rpow_of_pos hu).symm
        rwa [lintegral_congr_ae hcongr]
      exact h1.const_mul (1 / r)
    have hae_pos : ∀ᵐ u ∂priorMeasure n, 0 < klDiv u ∧ klDiv u ≤ 1 / 2 := by
      have hae_disk : ∀ᵐ u ∂priorMeasure n, ∀ i : Fin n, u i ∈ unitDisk := by
        have h1 : ∀ i : Fin n, ∀ᵐ u ∂priorMeasure n, u i ∈ unitDisk := fun i => by
          have hmeas_d : MeasurableSet unitDisk :=
            (isClosed_le ((continuous_fst.pow 2).add (continuous_snd.pow 2)) continuous_const).measurableSet
          have hprob : diskMeasure unitDiskᶜ = 0 := by
            have h1 : diskMeasure unitDisk = 1 := by
              have hfull : diskMeasure Set.univ = 1 := measure_univ
              have hcompl : diskMeasure unitDiskᶜ = 0 := by
                unfold diskMeasure
                rw [Measure.smul_apply, smul_eq_mul, Measure.restrict_apply hmeas_d.compl,
                  Set.compl_inter_self, measure_empty, mul_zero]
              rw [← hfull]; exact measure_congr (by simp [hcompl])
            unfold diskMeasure
            rw [Measure.smul_apply, smul_eq_mul, Measure.restrict_apply hmeas_d.compl,
              Set.compl_inter_self, measure_empty, mul_zero]
          have hmap_i : Measure.map (fun u : Fin n → ℝ × ℝ => u i) (priorMeasure n) = diskMeasure := by
            unfold priorMeasure
            exact MeasureTheory.measurePreserving_eval (fun _ : Fin n => diskMeasure) i |>.map_eq
          rw [ae_iff]
          have hpre : {u : Fin n → ℝ × ℝ | ¬ (u i ∈ unitDisk)} =
              (fun u : Fin n → ℝ × ℝ => u i) ⁻¹' unitDiskᶜ := rfl
          rw [hpre, ← Measure.map_apply (measurable_pi_apply i) hmeas_d.compl, hmap_i, hprob]
        exact ae_all_iff.mpr h1
      have hae_gt0 : ∀ᵐ u ∂priorMeasure n, 0 < klDiv u := by
        rw [ae_iff]
        have hsub : {u : Fin n → ℝ × ℝ | ¬ (0 < klDiv u)} ⊆ {u | klDiv u = 0} := fun u hu => by
          simp only [Set.mem_ofPred_eq, not_lt] at hu
          exact le_antisymm hu (klDiv_nonneg u)
        exact measure_mono_null hsub (priorMeasure_klDiv_zero hn)
      filter_upwards [hae_gt0, hae_disk] with u hu hd
      exact ⟨hu, klDiv_le_half (by omega) hd⟩
    have hderiv := hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun s u => ((klDiv u : ℂ) ^ (-s)))
      (F' := fun s u => -Complex.log (klDiv u : ℂ) * ((klDiv u : ℂ) ^ (-s)))
      (x₀ := s0) (s := Metric.ball s0 r) (bound := fun u => (1 / r) * (klDiv u) ^ (-(a_top + r)))
      (Metric.ball_mem_nhds s0 hr)
      (Filter.Eventually.of_forall fun s =>
        ((Complex.measurable_ofReal.comp (by unfold klDiv dot2; fun_prop)).pow_const (-s)).aestronglyMeasurable)
      (by
        -- Integrability of `u ↦ (klDiv u)^{-s0}`: dominated by `(klDiv u)^{-a_top}`!
        have hfin0 := ((theorem_rlct_supremum n hn).2.1 a_top (le_max_left _ _)).mpr (by linarith)
        have hdom0 : Integrable (fun u : Fin n → ℝ × ℝ => (klDiv u) ^ (-a_top)) (priorMeasure n) := by
          refine ⟨(by unfold klDiv dot2; fun_prop : Measurable fun u => (klDiv u) ^ (-a_top)).aestronglyMeasurable, ?_⟩
          rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun u =>
            Real.rpow_nonneg (klDiv_nonneg u) _)]
          have hcongr : ∀ᵐ u ∂priorMeasure n,
              ENNReal.ofReal ((klDiv u) ^ (-a_top)) = (ENNReal.ofReal (klDiv u)) ^ (-a_top) :=
            hae_pos.mono fun u hu => (ENNReal.ofReal_rpow_of_pos hu.1).symm
          rwa [lintegral_congr_ae hcongr]
        refine hdom0.mono'
          (((Complex.measurable_ofReal.comp (by unfold klDiv dot2; fun_prop)).pow_const (-s0)).aestronglyMeasurable) ?_
        filter_upwards [hae_pos] with u ⟨hu0, hu1⟩
        rw [Complex.norm_cpow_eq_rpow_re_of_pos hu0, Complex.neg_re]
        exact Real.rpow_le_rpow_of_exponent_ge hu0 (by linarith) (by
          have : s0.re ≤ a_top := le_trans (by linarith) (le_max_right _ _)
          linarith))
      (((Complex.measurable_log.comp (Complex.measurable_ofReal.comp
          (by unfold klDiv dot2; fun_prop))).neg.mul
        ((Complex.measurable_ofReal.comp (by unfold klDiv dot2; fun_prop)).pow_const (-s0))).aestronglyMeasurable)
      (by
        filter_upwards [hae_pos] with u ⟨hu0, hu1⟩ s hs_ball
        have hs_re : s.re ≤ a_top := by
          have hd : ‖s - s0‖ < r := by
            have := Metric.mem_ball.mp hs_ball; rwa [dist_eq_norm_sub] at this
          have hre_diff : |s.re - s0.re| ≤ ‖s - s0‖ := by
            simpa [Complex.sub_re] using Complex.abs_re_le_norm (s - s0)
          have h1 : s.re ≤ s0.re + r := by linarith [(abs_le.mp hre_diff).2]
          exact le_trans h1 (le_max_right _ _)
        rw [norm_mul, norm_neg, ← Complex.ofReal_log hu0.le, Complex.norm_real, Real.norm_eq_abs,
          Complex.norm_cpow_eq_rpow_re_of_pos hu0, Complex.neg_re]
        have hlog_neg : Real.log (klDiv u) ≤ 0 := Real.log_nonpos hu0.le (by linarith)
        have hlog_bd : |Real.log (klDiv u)| ≤ (1 / r) * (klDiv u) ^ (-r) := by
          rw [abs_of_nonpos hlog_neg, ← Real.log_inv]
          have h1 := log_le_rpow_div (inv_pos.mpr hu0) hr
          rwa [Real.inv_rpow hu0.le, ← Real.rpow_neg hu0.le] at h1
        have hrpow_le : (klDiv u) ^ (-s.re) ≤ (klDiv u) ^ (-a_top) :=
          Real.rpow_le_rpow_of_exponent_ge hu0 (by linarith) (by linarith)
        calc |Real.log (klDiv u)| * (klDiv u) ^ (-s.re)
            ≤ ((1 / r) * (klDiv u) ^ (-r)) * (klDiv u) ^ (-a_top) :=
              mul_le_mul hlog_bd hrpow_le (Real.rpow_nonneg hu0.le _)
                (mul_nonneg (one_div_pos.mpr hr).le (Real.rpow_nonneg hu0.le _))
          _ = (1 / r) * ((klDiv u) ^ (-r) * (klDiv u) ^ (-a_top)) := by ring
          _ = (1 / r) * (klDiv u) ^ (-(a_top + r)) := by
              rw [← Real.rpow_add hu0]; congr 2; ring)
      hK_dom
      (by
        filter_upwards [hae_pos] with u ⟨hu0, _⟩ s _
        have h1 : HasDerivAt (fun z : ℂ => ((klDiv u : ℂ) ^ (-z)))
            (((klDiv u : ℂ) ^ (-s)) * Complex.log (klDiv u : ℂ) * (-1)) s :=
          (hasDerivAt_id s).neg.const_cpow (Or.inl (Complex.ofReal_ne_zero.mpr hu0.ne'))
        convert h1 using 1; ring)
    have hfun : zetaFun n = fun s => ∫ u, (klDiv u : ℂ) ^ (-s) ∂priorMeasure n :=
      funext (zetaFun_eq_integral_cpow hn)
    rw [hfun]
    exact hderiv.2.differentiableAt.differentiableWithinAt
  -- Step 3: Differentiability of `I_low` on `{s | 0 < s.re}`.
  have hdiff_low : DifferentiableOn ℂ I_low {s : ℂ | 0 < s.re} := by
    intro s0 hs0
    simp only [Set.mem_ofPred_eq] at hs0
    set r : ℝ := s0.re / 3 with hr_def
    have hr : 0 < r := by linarith
    have hZ_meas : Measurable (laplaceZ n) :=
      (by unfold klDiv dot2; fun_prop : Continuous fun p : ℝ × (Fin n → ℝ × ℝ) =>
        Real.exp (-p.1 * klDiv p.2)).stronglyMeasurable.integral_prod_right.measurable
    have hdom_low : IntegrableOn (fun t : ℝ => (1 / r) * t ^ (r - 1)) (Set.Ioo (0 : ℝ) 1) :=
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp
        (intervalIntegral.intervalIntegrable_rpow' (by linarith))).const_mul (1 / r)
    have hderiv := hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (μ := volume.restrict (Set.Ioo (0 : ℝ) 1))
      (F := fun s t => ((t : ℂ) ^ (s - 1)) * (laplaceZ n t : ℂ))
      (F' := fun s t => (Complex.log (t : ℂ) * ((t : ℂ) ^ (s - 1))) * (laplaceZ n t : ℂ))
      (x₀ := s0) (s := Metric.ball s0 r) (bound := fun t => (1 / r) * t ^ (r - 1))
      (Metric.ball_mem_nhds s0 hr)
      (Filter.Eventually.of_forall fun s =>
        ((Complex.measurable_ofReal.pow_const (s - 1)).mul (Complex.measurable_ofReal.comp hZ_meas)).aestronglyMeasurable)
      (by
        have hdom0 : IntegrableOn (fun t : ℝ => t ^ (s0.re - 1)) (Set.Ioo (0 : ℝ) 1) :=
          (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp
            (intervalIntegral.intervalIntegrable_rpow' (by linarith))
        refine hdom0.mono'
          (((Complex.measurable_ofReal.pow_const (s0 - 1)).mul
            (Complex.measurable_ofReal.comp hZ_meas)).aestronglyMeasurable) ?_
        refine (ae_restrict_mem measurableSet_Ioo).mono fun t ht => ?_
        rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht.1, Complex.sub_re, Complex.one_re,
          Complex.norm_real, Real.norm_of_nonneg (laplaceZ_nonneg n t)]
        nlinarith [laplaceZ_le_one n ht.1.le, Real.rpow_nonneg ht.1.le (s0.re - 1)])
      ((((Complex.measurable_log.comp Complex.measurable_ofReal).mul
          (Complex.measurable_ofReal.pow_const (s0 - 1))).mul
        (Complex.measurable_ofReal.comp hZ_meas)).aestronglyMeasurable)
      (by
        refine (ae_restrict_mem measurableSet_Ioo).mono fun t ht s hs_ball => ?_
        have hs_re : 2 * r ≤ s.re := by
          have hd : ‖s - s0‖ < r := by
            have := Metric.mem_ball.mp hs_ball; rwa [dist_eq_norm_sub] at this
          have hre_diff : |s.re - s0.re| ≤ ‖s - s0‖ := by
            simpa [Complex.sub_re] using Complex.abs_re_le_norm (s - s0)
          linarith [(abs_le.mp hre_diff).1]
        rw [norm_mul, norm_mul, ← Complex.ofReal_log ht.1.le, Complex.norm_real, Real.norm_eq_abs,
          Complex.norm_cpow_eq_rpow_re_of_pos ht.1, Complex.sub_re, Complex.one_re,
          Complex.norm_real, Real.norm_of_nonneg (laplaceZ_nonneg n t)]
        have hlog_bd : |Real.log t| ≤ (1 / r) * t ^ (-r) := by
          rw [abs_of_nonpos (Real.log_nonpos ht.1.le ht.2.le), ← Real.log_inv]
          have h1 := log_le_rpow_div (inv_pos.mpr ht.1) hr
          rwa [Real.inv_rpow ht.1.le, ← Real.rpow_neg ht.1.le] at h1
        have hrpow_le : t ^ (s.re - 1) ≤ t ^ (2 * r - 1) :=
          Real.rpow_le_rpow_of_exponent_ge ht.1 ht.2.le (by linarith)
        calc |Real.log t| * t ^ (s.re - 1) * laplaceZ n t
            ≤ |Real.log t| * t ^ (s.re - 1) * 1 :=
              mul_le_mul_of_nonneg_left (laplaceZ_le_one n ht.1.le)
                (mul_nonneg (abs_nonneg _) (Real.rpow_nonneg ht.1.le _))
          _ ≤ ((1 / r) * t ^ (-r)) * t ^ (2 * r - 1) := by
              rw [mul_one]
              exact mul_le_mul hlog_bd hrpow_le (Real.rpow_nonneg ht.1.le _)
                (mul_nonneg (one_div_pos.mpr hr).le (Real.rpow_nonneg ht.1.le _))
          _ = (1 / r) * (t ^ (-r) * t ^ (2 * r - 1)) := by ring
          _ = (1 / r) * t ^ (r - 1) := by rw [← Real.rpow_add ht.1]; congr 2; ring)
      hdom_low
      (by
        refine (ae_restrict_mem measurableSet_Ioo).mono fun t ht s _ => ?_
        have h1 : HasDerivAt (fun z : ℂ => (t : ℂ) ^ (z - 1))
            ((t : ℂ) ^ (s - 1) * Complex.log (t : ℂ) * 1) s :=
          ((hasDerivAt_id s).sub_const 1).const_cpow (Or.inl (Complex.ofReal_ne_zero.mpr ht.1.ne'))
        convert h1.mul_const (laplaceZ n t : ℂ) using 1; ring)
    exact hderiv.2.differentiableAt.differentiableWithinAt
  -- Step 4: Differentiability of `I_rem` on `{s | s.re < lam + ρ}`.
  have hdiff_rem : DifferentiableOn ℂ I_rem {s : ℂ | s.re < lam + ρ} := by
    intro s0 hs0
    simp only [Set.mem_ofPred_eq] at hs0
    set r : ℝ := (lam + ρ - s0.re) / 3 with hr_def
    have hr : 0 < r := by linarith
    have hZ_meas : Measurable (laplaceZ n) :=
      (by unfold klDiv dot2; fun_prop : Continuous fun p : ℝ × (Fin n → ℝ × ℝ) =>
        Real.exp (-p.1 * klDiv p.2)).stronglyMeasurable.integral_prod_right.measurable
    have hR_meas : Measurable R := by
      unfold R
      exact hZ_meas.sub ((measurable_id.pow_const (-lam)).mul (P.continuous.measurable.comp Real.measurable_log))
    have hdom_rem : IntegrableOn (fun t : ℝ => (M1 / r) * t ^ (-1 - r)) (Set.Ioi (1 : ℝ)) :=
      (integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one).const_mul (M1 / r)
    have hderiv := hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (μ := volume.restrict (Set.Ioi (1 : ℝ)))
      (F := fun s t => ((t : ℂ) ^ (s - 1)) * (R t : ℂ))
      (F' := fun s t => (Complex.log (t : ℂ) * ((t : ℂ) ^ (s - 1))) * (R t : ℂ))
      (x₀ := s0) (s := Metric.ball s0 r) (bound := fun t => (M1 / r) * t ^ (-1 - r))
      (Metric.ball_mem_nhds s0 hr)
      (Filter.Eventually.of_forall fun s =>
        ((Complex.measurable_ofReal.pow_const (s - 1)).mul (Complex.measurable_ofReal.comp hR_meas)).aestronglyMeasurable)
      (by
        have hdom0 : IntegrableOn (fun t : ℝ => M1 * t ^ (s0.re - 1 - lam - ρ)) (Set.Ioi (1 : ℝ)) :=
          (integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one).const_mul M1
        refine hdom0.mono'
          (((Complex.measurable_ofReal.pow_const (s0 - 1)).mul
            (Complex.measurable_ofReal.comp hR_meas)).aestronglyMeasurable) ?_
        refine (ae_restrict_mem measurableSet_Ioi).mono fun t ht => ?_
        have ht_pos : 0 < t := lt_trans zero_lt_one ht
        rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht_pos, Complex.sub_re, Complex.one_re,
          Complex.norm_real, Real.norm_eq_abs]
        calc t ^ (s0.re - 1) * |R t|
            ≤ t ^ (s0.re - 1) * (M1 * t ^ (-lam - ρ)) :=
              mul_le_mul_of_nonneg_left (hR_est t ht.le) (Real.rpow_nonneg ht_pos.le _)
          _ = M1 * t ^ (s0.re - 1 - lam - ρ) := by rw [← mul_assoc, mul_comm (t ^ _), mul_assoc, ← Real.rpow_add ht_pos]; congr 2; ring)
      ((((Complex.measurable_log.comp Complex.measurable_ofReal).mul
          (Complex.measurable_ofReal.pow_const (s0 - 1))).mul
        (Complex.measurable_ofReal.comp hR_meas)).aestronglyMeasurable)
      (by
        refine (ae_restrict_mem measurableSet_Ioi).mono fun t ht s hs_ball => ?_
        have ht_pos : 0 < t := lt_trans zero_lt_one ht
        have hs_re : s.re ≤ lam + ρ - 2 * r := by
          have hd : ‖s - s0‖ < r := by
            have := Metric.mem_ball.mp hs_ball; rwa [dist_eq_norm_sub] at this
          have hre_diff : |s.re - s0.re| ≤ ‖s - s0‖ := by
            simpa [Complex.sub_re] using Complex.abs_re_le_norm (s - s0)
          linarith [(abs_le.mp hre_diff).2]
        rw [norm_mul, norm_mul, ← Complex.ofReal_log ht_pos.le, Complex.norm_real,
          Real.norm_of_nonneg (Real.log_nonneg ht.le),
          Complex.norm_cpow_eq_rpow_re_of_pos ht_pos, Complex.sub_re, Complex.one_re,
          Complex.norm_real, Real.norm_eq_abs]
        have hlog_bd := log_le_rpow_div ht_pos hr
        have hrpow_le : t ^ (s.re - 1) ≤ t ^ (lam + ρ - 2 * r - 1) :=
          Real.rpow_le_rpow_of_exponent_le ht.le (by linarith)
        calc Real.log t * t ^ (s.re - 1) * |R t|
            ≤ ((1 / r) * t ^ r) * t ^ (lam + ρ - 2 * r - 1) * (M1 * t ^ (-lam - ρ)) :=
              mul_le_mul (mul_le_mul hlog_bd hrpow_le (Real.rpow_nonneg ht_pos.le _)
                  (mul_nonneg (one_div_pos.mpr hr).le (Real.rpow_nonneg ht_pos.le _)))
                (hR_est t ht.le) (abs_nonneg _)
                (mul_nonneg (mul_nonneg (one_div_pos.mpr hr).le (Real.rpow_nonneg ht_pos.le _))
                  (Real.rpow_nonneg ht_pos.le _))
          _ = (M1 / r) * (t ^ r * t ^ (lam + ρ - 2 * r - 1) * t ^ (-lam - ρ)) := by ring
          _ = (M1 / r) * t ^ (-1 - r) := by
              rw [← Real.rpow_add ht_pos, ← Real.rpow_add ht_pos]; congr 2; ring)
      hdom_rem
      (by
        refine (ae_restrict_mem measurableSet_Ioi).mono fun t ht s _ => ?_
        have ht_pos : 0 < t := lt_trans zero_lt_one ht
        have h1 : HasDerivAt (fun z : ℂ => (t : ℂ) ^ (z - 1))
            ((t : ℂ) ^ (s - 1) * Complex.log (t : ℂ) * 1) s :=
          ((hasDerivAt_id s).sub_const 1).const_cpow (Or.inl (Complex.ofReal_ne_zero.mpr ht_pos.ne'))
        convert h1.mul_const (R t : ℂ) using 1; ring)
    exact hderiv.2.differentiableAt.differentiableWithinAt
  -- Step 5: Differentiability of `(Complex.Gamma)⁻¹` on `{s | 0 < s.re}` and of `F_mellin` on `{0 < Re s < lam + ρ} \ {lam}`.
  have hdiff_gam_inv : DifferentiableOn ℂ (fun s : ℂ => (Complex.Gamma s)⁻¹) {s : ℂ | 0 < s.re} := by
    intro s hs
    simp only [Set.mem_ofPred_eq] at hs
    have hnot_neg : ∀ k : ℕ, s ≠ -(k : ℂ) := fun k heq => by
      have hre := congrArg Complex.re heq
      simp at hre
      linarith [Nat.cast_nonneg (α := ℝ) k]
    exact ((Complex.differentiableAt_Gamma s hnot_neg).inv
      (Complex.Gamma_ne_zero_of_re_pos hs)).differentiableWithinAt
  have hdiff_mellin : DifferentiableOn ℂ F_mellin
      ({s : ℂ | 0 < s.re ∧ s.re < lam + ρ} \ {(lam : ℂ)}) := by
    intro s ⟨⟨hs0, hs1⟩, hs_ne⟩
    have h1 : DifferentiableAt ℂ (fun z => (Complex.Gamma z)⁻¹) s :=
      hdiff_gam_inv.differentiableAt ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds hs0)
    have h2 : DifferentiableAt ℂ I_low s :=
      hdiff_low.differentiableAt ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds hs0)
    have h3 : DifferentiableAt ℂ I_rem s :=
      hdiff_rem.differentiableAt ((isOpen_lt Complex.continuous_re continuous_const).mem_nhds hs1)
    have h4 : DifferentiableAt ℂ S_pol s := by
      unfold S_pol
      refine DifferentiableAt.fun_sum fun j _ => ?_
      have hsub_ne : (lam : ℂ) - s ≠ 0 := by
        intro h0
        have : s = (lam : ℂ) := (sub_eq_zero.mp h0).symm
        exact hs_ne (Set.mem_singleton_iff.mpr this)
      exact (differentiableAt_const _).div (((differentiableAt_const _).sub differentiableAt_id).pow _)
        (pow_ne_zero _ hsub_ne)
    exact (h1.mul ((h2.add h3).add h4)).differentiableWithinAt
  -- Step 6: Assemble all 6 clauses of `theorem_zeta_meromorphic_pole`!
  refine ⟨ρ, F, g, hρ, ?_, ?_, ?_, ?_, ?_⟩
  · -- (1) `F` agrees with `zetaFun n` on `{Re s < lam}`.
    intro s hs; simp [F, hs]
  · -- (2) `F` is `DifferentiableOn ℂ` on `{Re s < lam + ρ} \ {lam}`.
    intro s ⟨hs_lt, hs_ne⟩
    by_cases hsl : s.re < lam
    · have hopen : IsOpen {z : ℂ | z.re < lam} := isOpen_lt Complex.continuous_re continuous_const
      have hda : DifferentiableAt ℂ (zetaFun n) s := hdiff_zeta.differentiableAt (hopen.mem_nhds hsl)
      have hev : F =ᶠ[nhds s] zetaFun n :=
        Filter.eventually_of_mem (hopen.mem_nhds hsl) fun z (hz : z.re < lam) => by simp [F, hz]
      exact (hda.congr_of_eventuallyEq hev).differentiableWithinAt
    · push Not at hsl
      have hs0 : 0 < s.re := lt_of_lt_of_le hlam_pos hsl
      have hopen : IsOpen ({z : ℂ | 0 < z.re ∧ z.re < lam + ρ} \ {(lam : ℂ)}) :=
        ((isOpen_lt continuous_const Complex.continuous_re).inter
          (isOpen_lt Complex.continuous_re continuous_const)).sdiff isClosed_singleton
      have hs_in : s ∈ {z : ℂ | 0 < z.re ∧ z.re < lam + ρ} \ {(lam : ℂ)} := ⟨⟨hs0, hs_lt⟩, hs_ne⟩
      have hda : DifferentiableAt ℂ F_mellin s := hdiff_mellin.differentiableAt (hopen.mem_nhds hs_in)
      have hev : F =ᶠ[nhds s] F_mellin :=
        Filter.eventually_of_mem (hopen.mem_nhds hs_in) fun z
            (hz : z ∈ {z : ℂ | 0 < z.re ∧ z.re < lam + ρ} \ {(lam : ℂ)}) => by
          simp only [F]
          split_ifs with hzl
          · exact (hagree z hz.1.1 hzl).symm
          · rfl
      exact (hda.congr_of_eventuallyEq hev).differentiableWithinAt
  · -- (3) `AnalyticAt ℂ g lam`: `g` is `DifferentiableOn ℂ` on the open strip `{0 < Re s < lam + ρ}` containing `lam`.
    have hopen : IsOpen {z : ℂ | 0 < z.re ∧ z.re < lam + ρ} :=
      (isOpen_lt continuous_const Complex.continuous_re).inter
        (isOpen_lt Complex.continuous_re continuous_const)
    have hlam_in : (lam : ℂ) ∈ {z : ℂ | 0 < z.re ∧ z.re < lam + ρ} := by simp [hlam_pos, hρ]
    have hdiff_g : DifferentiableOn ℂ g {z : ℂ | 0 < z.re ∧ z.re < lam + ρ} := by
      intro z ⟨hz0, hz1⟩
      have h1 : DifferentiableAt ℂ (fun w => (Complex.Gamma w)⁻¹) z :=
        hdiff_gam_inv.differentiableAt ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds hz0)
      have h2 : DifferentiableAt ℂ I_low z :=
        hdiff_low.differentiableAt ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds hz0)
      have h3 : DifferentiableAt ℂ I_rem z :=
        hdiff_rem.differentiableAt ((isOpen_lt Complex.continuous_re continuous_const).mem_nhds hz1)
      have h4 : DifferentiableAt ℂ (fun w : ℂ => (w - (lam : ℂ)) ^ m * (I_low w + I_rem w)) z :=
        ((differentiableAt_id.sub (differentiableAt_const _)).pow m).mul (h2.add h3)
      have h5 : DifferentiableAt ℂ (fun w : ℂ =>
          ∑ j ∈ Finset.range m,
            (-1 : ℂ) ^ (j + 1) * ((P.coeff j * (Nat.factorial j : ℝ) : ℝ) : ℂ) *
              (w - (lam : ℂ)) ^ (m - 1 - j)) z :=
        DifferentiableAt.fun_sum fun j _ =>
          (differentiableAt_const _).mul ((differentiableAt_id.sub (differentiableAt_const _)).pow _)
      exact (h1.mul (h4.add h5)).differentiableWithinAt
    exact hdiff_g.analyticAt (hopen.mem_nhds hlam_in)
  · -- (4) `g lam ≠ 0`: only `j = m - 1` survives!
    have hsum_lam :
        (∑ j ∈ Finset.range m,
          (-1 : ℂ) ^ (j + 1) * ((P.coeff j * (Nat.factorial j : ℝ) : ℝ) : ℂ) *
            ((lam : ℂ) - (lam : ℂ)) ^ (m - 1 - j)) =
        (-1 : ℂ) ^ m * ((P.coeff (m - 1) * (Nat.factorial (m - 1) : ℝ) : ℝ) : ℂ) := by
      rw [Finset.sum_eq_single (m - 1)]
      · have hsub : m - 1 - (m - 1) = 0 := Nat.sub_self _
        have hadd : m - 1 + 1 = m := by omega
        rw [hsub, hadd, pow_zero, mul_one]
      · intro j hj hne
        have hj_lt : j < m := Finset.mem_range.mp hj
        have hpos : m - 1 - j ≠ 0 := by omega
        rw [sub_self, zero_pow hpos, mul_zero]
      · intro hnot; exact False.elim (hnot (Finset.mem_range.mpr (by omega)))
    have hg_val : g (lam : ℂ) =
        (Complex.Gamma (lam : ℂ))⁻¹ *
          ((-1 : ℂ) ^ m * ((P.coeff (m - 1) * (Nat.factorial (m - 1) : ℝ) : ℝ) : ℂ)) := by
      simp only [g]
      rw [hsum_lam, sub_self, zero_pow (by omega : m ≠ 0), zero_mul, zero_add]
    rw [hg_val]
    have hgam_ne : (Complex.Gamma (lam : ℂ))⁻¹ ≠ 0 :=
      inv_ne_zero (Complex.Gamma_ne_zero_of_re_pos (by simpa using hlam_pos))
    have hlead_pos : 0 < P.coeff (m - 1) := by
      rw [← hP_deg]; exact hP_lead
    have hreal_ne : ((P.coeff (m - 1) * (Nat.factorial (m - 1) : ℝ) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (mul_pos hlead_pos (by positivity)).ne'
    exact mul_ne_zero hgam_ne (mul_ne_zero (pow_ne_zero m (by norm_num)) hreal_ne)
  · -- (5) `F s = g s / (s - lam)^m` on the punctured open neighborhood `{0 < Re s < lam + ρ} \ {lam}`.
    have hopen : IsOpen {z : ℂ | 0 < z.re ∧ z.re < lam + ρ} :=
      (isOpen_lt continuous_const Complex.continuous_re).inter
        (isOpen_lt Complex.continuous_re continuous_const)
    have hmem : {z : ℂ | 0 < z.re ∧ z.re < lam + ρ} ∈ nhds (lam : ℂ) :=
      hopen.mem_nhds (by simp [hlam_pos, hρ])
    filter_upwards [nhdsWithin_le_nhds hmem, self_mem_nhdsWithin] with s ⟨hs0, hs1⟩ hs_ne
    have hne : s - (lam : ℂ) ≠ 0 := sub_ne_zero.mpr hs_ne
    have hpow_ne : (s - (lam : ℂ)) ^ m ≠ 0 := pow_ne_zero m hne
    have hF_eq : F s = F_mellin s := by
      simp only [F]
      split_ifs with hzl
      · exact (hagree s hs0 hzl).symm
      · rfl
    rw [hF_eq]
    simp only [F_mellin, g, S_pol]
    -- Show `g s / (s - lam)^m = (Gamma s)⁻¹ * (I_low s + I_rem s + S_pol s)`.
    rw [mul_div_assoc, add_div, mul_div_cancel_left₀ _ hpow_ne, Finset.sum_div]
    congr 2
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj_lt : j < m := Finset.mem_range.mp hj
    have hpow_split : (s - (lam : ℂ)) ^ m = (s - (lam : ℂ)) ^ (m - 1 - j) * (s - (lam : ℂ)) ^ (j + 1) := by
      rw [← pow_add]; congr 1; omega
    have hneg_pow : ((lam : ℂ) - s) ^ (j + 1) = (-1 : ℂ) ^ (j + 1) * (s - (lam : ℂ)) ^ (j + 1) := by
      rw [← mul_pow]; congr 1; ring
    have hneg_sq : (-1 : ℂ) ^ (j + 1) * (-1 : ℂ) ^ (j + 1) = 1 := by
      rw [← mul_pow]; norm_num
    rw [hpow_split, hneg_pow]
    have h1 : (s - (lam : ℂ)) ^ (m - 1 - j) ≠ 0 := pow_ne_zero _ hne
    have h2 : (s - (lam : ℂ)) ^ (j + 1) ≠ 0 := pow_ne_zero _ hne
    have h3 : (-1 : ℂ) ^ (j + 1) ≠ 0 := pow_ne_zero _ (by norm_num)
    rw [div_eq_div_iff (mul_ne_zero h3 h2) (mul_ne_zero h1 h2)]
    linear_combination (-1 : ℂ) * (((P.coeff j * (Nat.factorial j : ℝ) : ℝ) : ℂ) *
      (s - (lam : ℂ)) ^ (m - 1 - j) * (s - (lam : ℂ)) ^ (j + 1)) * hneg_sq

end PlanarCycleGramRLCT
