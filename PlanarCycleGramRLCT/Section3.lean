/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import PlanarCycleGramRLCT.Defs
public import PlanarCycleGramRLCT.Section1
public import PlanarCycleGramRLCT.Section2

/-!
# Section 3: Even-Cycle Asymptotic Expansion (Eq. (4))

Proves:
- Integrability of `exp(-β * b_k(q))` on `radialSector n k` for all `β > 0`.
- `0 < evenIntegral n` and `0 < evenConst n`.
- `theorem_even_cycle_expansion` (Eq. (4)): for even `n ≥ 4`,
  `|Z_n(t) - evenConst n * t^{-(n-1)/2}| ≤ M * t^{-(n-1)/2 - 1/4}` for all `t ≥ 2n`.
-/

@[expose] public section

namespace PlanarCycleGramRLCT

open MeasureTheory

/-! ### Radial Integrability on `[0, ∞)^n` and `radialSector n k` -/

/-- Product exponential integrability `exp(-α ∑ q_i)` on `[0, ∞)^n` for every `α > 0`. -/
public lemma integrableOn_exp_neg_mul_sum_nonneg : ∀ (m : ℕ) {α : ℝ} (_hα : 0 < α),
    IntegrableOn (fun q : Fin m → ℝ => Real.exp (-α * ∑ i : Fin m, q i))
      {q : Fin m → ℝ | ∀ i : Fin m, 0 ≤ q i}
  | 0, _, _ => by
      have hset : {q : Fin 0 → ℝ | ∀ i : Fin 0, 0 ≤ q i} = Set.univ := by ext q; simp
      rw [IntegrableOn, hset, Measure.restrict_univ]
      simp only [Finset.univ_eq_empty, Finset.sum_empty, mul_zero, Real.exp_zero]
      have : IsFiniteMeasure (volume : Measure (Fin 0 → ℝ)) := ⟨by simp [volume]⟩
      exact integrable_const (1 : ℝ)
  | m + 1, α, hα => by
      have ih := integrableOn_exp_neg_mul_sum_nonneg m hα
      let S : Set (Fin (m + 1) → ℝ) := {q | ∀ i, 0 ≤ q i}
      let Sm : Set (Fin m → ℝ) := {q | ∀ i, 0 ≤ q i}
      let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0
      have hV := MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0
      have hpre : e ⁻¹' (Set.Ici (0 : ℝ) ×ˢ Sm) = S := by
        ext q; simp [e, S, Sm, Fin.forall_fin_succ, Fin.tail]
      have hSm_meas : MeasurableSet Sm := by
        have : Sm = ⋂ i : Fin m, {q : Fin m → ℝ | 0 ≤ q i} := by ext q; simp [Sm]
        rw [this]
        exact MeasurableSet.iInter fun i =>
          (isClosed_le continuous_const (continuous_apply i)).measurableSet
      have hmp : MeasurePreserving e (volume.restrict S)
          ((volume.restrict (Set.Ici (0 : ℝ))).prod (volume.restrict Sm)) := by
        rw [← hpre, Measure.prod_restrict, ← Measure.volume_eq_prod]
        exact hV.restrict_preimage (measurableSet_Ici.prod hSm_meas)
      have h1d : IntegrableOn (fun x : ℝ => Real.exp (-α * x)) (Set.Ici (0 : ℝ)) := by
        rw [IntegrableOn, ← Measure.restrict_congr_set Ioi_ae_eq_Ici]
        exact integrableOn_exp_neg_mul_Ioi_pos hα
      have hprod : Integrable (fun p : ℝ × (Fin m → ℝ) =>
          Real.exp (-α * p.1) * Real.exp (-α * ∑ i : Fin m, p.2 i))
          ((volume.restrict (Set.Ici (0 : ℝ))).prod (volume.restrict Sm)) :=
        h1d.mul_prod ih
      have hcomp := hmp.integrable_comp_emb e.measurableEmbedding |>.mpr hprod
      refine hcomp.congr (Filter.Eventually.of_forall fun q => ?_)
      dsimp only [Function.comp_apply]
      rw [← Real.exp_add]
      congr 1
      have hfst : (e q).1 = q 0 := rfl
      have hsnd : ∀ x : Fin m, (e q).2 x = q x.succ := fun x => by
        show q (Fin.succAbove 0 x) = q x.succ
        rw [Fin.succAbove_zero]
      rw [hfst, Fin.sum_univ_succ]
      simp only [hsnd]
      ring

/-- On `radialSector n k`, `edgeSum q k ≥ (2 / n) * ∑ i, q i`. -/
public lemma edgeSum_sector_ge_avg {n : ℕ} (hn : 1 ≤ n) (k : Fin n) {q : Fin n → ℝ}
    (hq : q ∈ radialSector n k) :
    2 / (n : ℝ) * (∑ i : Fin n, q i) ≤ edgeSum q k := by
  have hsum : ∑ i : Fin n, edgeSum q i ≤ ∑ _i : Fin n, edgeSum q k :=
    Finset.sum_le_sum fun i _ => hq.2 i
  rw [sum_edgeSum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [div_mul_eq_mul_div, div_le_iff₀ hnpos]
  linarith

/-- For every `n ≥ 1`, `k : Fin n`, and `β > 0`, `exp(-β * edgeSum q k)` is integrable on
`radialSector n k`. -/
public lemma integrableOn_exp_neg_mul_edgeSum_sector {n : ℕ} (hn : 1 ≤ n) (k : Fin n)
    {β : ℝ} (hβ : 0 < β) :
    IntegrableOn (fun q : Fin n → ℝ => Real.exp (-β * edgeSum q k)) (radialSector n k) := by
  have hα : 0 < 2 * β / (n : ℝ) := by positivity
  have hdom := (integrableOn_exp_neg_mul_sum_nonneg n hα).mono_set
    (fun q (hq : q ∈ radialSector n k) => hq.1)
  refine hdom.mono' (by unfold edgeSum; fun_prop) ?_
  refine (ae_restrict_mem (measurableSet_radialSector n k)).mono fun q hq => ?_
  rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
  have havg := edgeSum_sector_ge_avg hn k hq
  apply Real.exp_le_exp.mpr
  have hmul := mul_le_mul_of_nonneg_left havg hβ.le
  have hrew : β * (2 / (n : ℝ) * ∑ i : Fin n, q i) = 2 * β / (n : ℝ) * ∑ i : Fin n, q i := by ring
  linarith

/-- Integrability of `(√(∑_i exp(2 b_i(q))))⁻¹` on `[0, ∞)^n` for `n ≥ 3`. -/
public lemma integrableOn_evenIntegrand {n : ℕ} (hn : 3 ≤ n) :
    IntegrableOn (fun q : Fin n → ℝ => (Real.sqrt (∑ i : Fin n, Real.exp (2 * edgeSum q i)))⁻¹)
      {q : Fin n → ℝ | ∀ i : Fin n, 0 ≤ q i} := by
  rw [← iUnion_radialSector (by omega : 1 ≤ n)]
  have hbi : (⋃ k : Fin n, radialSector n k) =
      ⋃ k ∈ (Finset.univ : Finset (Fin n)), radialSector n k := by simp
  rw [hbi]
  refine MeasureTheory.integrableOn_finset_iUnion.mpr fun k _ => ?_
  refine (integrableOn_exp_neg_mul_edgeSum_sector (by omega : 1 ≤ n) k one_pos).mono'
    (by unfold edgeSum; fun_prop) ?_
  refine (ae_restrict_mem (measurableSet_radialSector n k)).mono fun q _ => ?_
  rw [Real.norm_of_nonneg (by positivity)]
  have hterm : Real.exp (2 * edgeSum q k) ≤ ∑ i : Fin n, Real.exp (2 * edgeSum q i) :=
    Finset.single_le_sum (f := fun i : Fin n => Real.exp (2 * edgeSum q i))
      (fun i _ => Real.exp_nonneg _) (Finset.mem_univ k)
  have hsq : Real.exp (edgeSum q k) ≤ Real.sqrt (∑ i : Fin n, Real.exp (2 * edgeSum q i)) := by
    have h2 : Real.exp (2 * edgeSum q k) = (Real.exp (edgeSum q k)) ^ 2 := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    rw [h2] at hterm
    have hs := Real.sqrt_le_sqrt hterm
    rwa [Real.sqrt_sq (Real.exp_nonneg _)] at hs
  rw [neg_mul, one_mul, Real.exp_neg]
  exact inv_anti₀ (Real.exp_pos _) hsq

/-- Strict positivity of `evenIntegral n` for `n ≥ 3`. -/
public lemma evenIntegral_pos {n : ℕ} (hn : 3 ≤ n) : 0 < evenIntegral n := by
  unfold evenIntegral
  let cube : Set (Fin n → ℝ) := Set.univ.pi fun _ : Fin n => Set.Icc (0 : ℝ) 1
  have hsub : cube ⊆ {q : Fin n → ℝ | ∀ i : Fin n, 0 ≤ q i} := fun q hq i => (hq i trivial).1
  have hcube_meas : MeasurableSet cube :=
    MeasurableSet.univ_pi fun _ => measurableSet_Icc
  have hcube_vol : volume.real cube = 1 := by
    rw [Measure.real, volume_pi_pi]
    simp [Real.volume_Icc]
  set c : ℝ := (Real.sqrt ((n : ℝ) * Real.exp 4))⁻¹
  have hc_pos : 0 < c := by positivity
  have hlb : ∀ q ∈ cube,
      c ≤ (Real.sqrt (∑ i : Fin n, Real.exp (2 * edgeSum q i)))⁻¹ := by
    intro q hq
    have hsum_le : ∑ i : Fin n, Real.exp (2 * edgeSum q i) ≤ (n : ℝ) * Real.exp 4 := by
      calc ∑ i : Fin n, Real.exp (2 * edgeSum q i)
          ≤ ∑ _i : Fin n, Real.exp 4 := Finset.sum_le_sum fun i _ => by
            apply Real.exp_le_exp.mpr
            unfold edgeSum
            have h1 := (hq i trivial).2
            have h2 := (hq (cycNext i) trivial).2
            linarith
        _ = (n : ℝ) * Real.exp 4 := by simp
    have hpos : 0 < ∑ i : Fin n, Real.exp (2 * edgeSum q i) :=
      Finset.sum_pos (fun i _ => Real.exp_pos _) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    exact inv_anti₀ (Real.sqrt_pos.mpr hpos) (Real.sqrt_le_sqrt hsum_le)
  have hint_cube : IntegrableOn (fun _ : Fin n → ℝ => c) cube := by
    rw [IntegrableOn]
    have : IsFiniteMeasure (volume.restrict cube) :=
      ⟨by rw [Measure.restrict_apply_univ, volume_pi_pi]; simp [Real.volume_Icc]⟩
    exact integrable_const c
  have hge : c ≤ ∫ q in cube, (Real.sqrt (∑ i : Fin n, Real.exp (2 * edgeSum q i)))⁻¹ := by
    calc c = ∫ _q in cube, c := by rw [setIntegral_const, smul_eq_mul, hcube_vol, one_mul]
      _ ≤ ∫ q in cube, (Real.sqrt (∑ i : Fin n, Real.exp (2 * edgeSum q i)))⁻¹ :=
        setIntegral_mono_on hint_cube ((integrableOn_evenIntegrand hn).mono_set hsub)
          hcube_meas hlb
  have hmono : (∫ q in cube, (Real.sqrt (∑ i : Fin n, Real.exp (2 * edgeSum q i)))⁻¹) ≤
      ∫ q in {q : Fin n → ℝ | ∀ i : Fin n, 0 ≤ q i},
        (Real.sqrt (∑ i : Fin n, Real.exp (2 * edgeSum q i)))⁻¹ :=
    setIntegral_mono_set (integrableOn_evenIntegrand hn)
      (Filter.Eventually.of_forall fun _ => by positivity)
      (Filter.Eventually.of_forall hsub)
  linarith

/-- On `radialSector n k`, `e^{-b_k(q)} / √(1 + ∑ |pathH k q|²) = (√(∑_i exp(2 b_i(q))))⁻¹`. -/
lemma exp_neg_edgeSum_div_sqrt_pathH {n : ℕ} (hn : 3 ≤ n) (k : Fin n) (q : Fin n → ℝ) :
    Real.exp (-edgeSum q k) / Real.sqrt (1 + ∑ j : Fin (n - 1), (pathH k q j) ^ 2) =
      (Real.sqrt (∑ i : Fin n, Real.exp (2 * edgeSum q i)))⁻¹ := by
  have hsum_eq : 1 + ∑ j : Fin (n - 1), (pathH k q j) ^ 2 =
      Real.exp (-2 * edgeSum q k) * ∑ i : Fin n, Real.exp (2 * edgeSum q i) := by
    have hsq : ∀ j : Fin (n - 1), (pathH k q j) ^ 2 =
        Real.exp (-2 * edgeSum q k) * Real.exp (2 * edgeSum q (omitIdx k j)) := fun j => by
      unfold pathH
      rw [sq, ← Real.exp_add, ← Real.exp_add]
      congr 1; ring
    simp_rw [hsq, ← Finset.mul_sum]
    have h1 : (1 : ℝ) = Real.exp (-2 * edgeSum q k) * Real.exp (2 * edgeSum q k) := by
      rw [← Real.exp_add]; simp
    rw [h1, ← mul_add]
    congr 1
    -- `exp(2 b_k) + ∑_j exp(2 b_{omitIdx k j}) = ∑_i exp(2 b_i)`
    set d := n - 1
    have hnd : n = d + 1 := by omega
    let e_fin : Fin (d + 1) ≃ Fin n := finCongr hnd.symm
    let σ : Fin (d + 1) ≃ Fin n := e_fin.trans (cyclePathEquiv k)
    let τ : Fin d ≃ Fin d := pathToOmitEquiv (by omega : 2 ≤ n) k
    have hσ_last : σ (Fin.last d) = k := by
      have h1 : e_fin (Fin.last d) = ⟨n - 1, by omega⟩ := Fin.ext rfl
      change cyclePathEquiv k (e_fin (Fin.last d)) = k
      rw [h1]
      exact cyclePathEquiv_last (by omega : 2 ≤ n) k
    rw [← Equiv.sum_comp σ, Fin.sum_univ_castSucc, hσ_last, add_comm]
    congr 1
    rw [← Equiv.sum_comp τ]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hom : omitIdx k (τ j) = σ j.castSucc := by
      have h1 : e_fin j.castSucc = ⟨j.val, by omega⟩ := Fin.ext rfl
      change omitIdx k (pathToOmitEquiv (by omega : 2 ≤ n) k j) = cyclePathEquiv k (e_fin j.castSucc)
      rw [h1]
      exact omitIdx_pathToOmitEquiv (by omega : 2 ≤ n) k j
    rw [hom]
  rw [hsum_eq, Real.sqrt_mul (Real.exp_nonneg _)]
  have hsqrt_exp : Real.sqrt (Real.exp (-2 * edgeSum q k)) = Real.exp (-edgeSum q k) := by
    have h2 : Real.exp (-2 * edgeSum q k) = (Real.exp (-edgeSum q k)) ^ 2 := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    rw [h2, Real.sqrt_sq (Real.exp_nonneg _)]
  rw [hsqrt_exp, div_mul_eq_div_div, div_self (Real.exp_pos _).ne', one_div]

/-- Elementary inequality `min 1 (v⁻²) ≤ v^{-1/2}` for all `v > 0`. -/
lemma min_one_rpow_neg_two_le_neg_half {v : ℝ} (hv : 0 < v) :
    min (1 : ℝ) (v ^ (-2 : ℝ)) ≤ v ^ (-(1 / 2 : ℝ)) := by
  by_cases hv1 : v ≤ 1
  · calc min (1 : ℝ) (v ^ (-2 : ℝ)) ≤ 1 := min_le_left _ _
      _ = (1 : ℝ) ^ (-(1 / 2 : ℝ)) := by simp
      _ ≤ v ^ (-(1 / 2 : ℝ)) := by
          rw [Real.rpow_neg hv.le, Real.rpow_neg zero_le_one, Real.one_rpow, inv_one]
          rw [one_le_inv₀ (Real.rpow_pos_of_pos hv _)]
          exact Real.rpow_le_one hv.le hv1 (by norm_num)
  · push Not at hv1
    calc min (1 : ℝ) (v ^ (-2 : ℝ)) ≤ v ^ (-2 : ℝ) := min_le_right _ _
      _ ≤ v ^ (-(1 / 2 : ℝ)) := Real.rpow_le_rpow_of_exponent_le hv1.le (by norm_num)

/-- **Section 3, Eq. (4) (Even-Cycle Asymptotic with `O(t^{-1/4})` Relative Remainder):**
For even `n ≥ 4`, `0 < evenConst n` and `Z_n(t) = evenConst n * t^{-(n-1)/2} + O(t^{-(n-1)/2 - 1/4})`. -/
public theorem theorem_even_cycle_expansion (n : ℕ) (hn : 4 ≤ n) (heven : Even n) :
    0 < evenConst n ∧
    ∃ M : ℝ, 0 < M ∧
      ∀ t : ℝ, 2 * (n : ℝ) ≤ t →
        |laplaceZ n t - evenConst n * t ^ (-(((n : ℝ) - 1) / 2))| ≤
          M * t ^ (-(((n : ℝ) - 1) / 2) - (1 : ℝ) / 4) := by
  have hn3 : 3 ≤ n := by omega
  have hI_pos : 0 < evenIntegral n := evenIntegral_pos hn3
  have hC_pos : 0 < evenConst n := by
    unfold evenConst
    have h2n : (0 : ℝ) < 2 * (n : ℝ) := by positivity
    exact mul_pos (mul_pos (mul_pos (by positivity) (Real.rpow_pos_of_pos Real.pi_pos _))
      (Real.rpow_pos_of_pos h2n _)) hI_pos
  refine ⟨hC_pos, ?_⟩
  rcases theorem_angular_bounds_even n hn heven with ⟨hLim, C, hC, hAng⟩
  set d : ℝ := (n : ℝ) - 1
  set A : ℝ := (2 : ℝ) ^ n * Real.pi ^ (-d)
  have hA_pos : 0 < A := by
    simp only [A]
    exact mul_pos (by positivity) (Real.rpow_pos_of_pos Real.pi_pos _)
  set J : ℝ := ∑ k : Fin n, ∫ q in radialSector n k, Real.exp (-(1 / 2 : ℝ) * edgeSum q k)
  have hJ_nn : 0 ≤ J := Finset.sum_nonneg fun k _ =>
    setIntegral_nonneg_of_ae (Filter.Eventually.of_forall fun _ => Real.exp_nonneg _)
  set M : ℝ := A * (2 * (n : ℝ)) ^ (d / 2) * (C * J * (2 * (n : ℝ)) ^ ((1 : ℝ) / 4)) + 1
  have hM_pos : 0 < M := by
    have h2n : (0 : ℝ) < 2 * (n : ℝ) := by positivity
    have hterm : 0 ≤ A * (2 * (n : ℝ)) ^ (d / 2) * (C * J * (2 * (n : ℝ)) ^ ((1 : ℝ) / 4)) := by
      exact mul_nonneg (mul_nonneg hA_pos.le (Real.rpow_nonneg h2n.le _))
        (mul_nonneg (mul_nonneg hC.le hJ_nn) (Real.rpow_nonneg h2n.le _))
    linarith
  refine ⟨M, hM_pos, fun t ht_ge => ?_⟩
  have h2n_pos : (0 : ℝ) < 2 * (n : ℝ) := by positivity
  have ht_pos : 0 < t := lt_of_lt_of_le h2n_pos ht_ge
  set L : ℝ := (1 / 2) * Real.log (t / (2 * (n : ℝ)))
  have hexp_dL : Real.exp (-d * L) = (2 * (n : ℝ)) ^ (d / 2) * t ^ (-(d / 2)) := by
    have h1 : -d * L = -(d / 2) * Real.log (t / (2 * (n : ℝ))) := by simp only [L]; ring
    rw [h1, mul_comm (-(d / 2)), ← Real.rpow_def_of_pos (div_pos ht_pos h2n_pos),
      Real.div_rpow ht_pos.le h2n_pos.le, div_eq_mul_inv, ← Real.rpow_neg h2n_pos.le, neg_neg,
      mul_comm]
  have hexp_halfL : Real.exp (-(L / 2)) = (2 * (n : ℝ)) ^ ((1 : ℝ) / 4) * t ^ (-((1 : ℝ) / 4)) := by
    have h1 : -(L / 2) = -((1 : ℝ) / 4) * Real.log (t / (2 * (n : ℝ))) := by simp only [L]; ring
    rw [h1, mul_comm (-((1 : ℝ) / 4)), ← Real.rpow_def_of_pos (div_pos ht_pos h2n_pos),
      Real.div_rpow ht_pos.le h2n_pos.le, div_eq_mul_inv, ← Real.rpow_neg h2n_pos.le, neg_neg,
      mul_comm]
  -- Rewrite `evenConst n * t ^ (-(d / 2))` as `A * exp(-d * L) * ∑_k ∫_{Q_k} e^{-b_k(q)} H_∞(h(q)) dq`.
  have hmain_eq : evenConst n * t ^ (-(d / 2)) =
      A * Real.exp (-d * L) *
        ∑ k : Fin n, ∫ q in radialSector n k,
          Real.exp (-edgeSum q k) * angIntLimit (n - 1) (pathH k q) := by
    have hsum_sectors :
        (∑ k : Fin n, ∫ q in radialSector n k,
          Real.exp (-edgeSum q k) * angIntLimit (n - 1) (pathH k q)) =
        Real.pi ^ (d / 2) * evenIntegral n := by
      have hterm : ∀ k : Fin n,
          (∫ q in radialSector n k, Real.exp (-edgeSum q k) * angIntLimit (n - 1) (pathH k q)) =
            Real.pi ^ (d / 2) * ∫ q in radialSector n k,
              (Real.sqrt (∑ i : Fin n, Real.exp (2 * edgeSum q i)))⁻¹ := by
        intro k
        rw [← integral_const_mul]
        refine setIntegral_congr_fun (measurableSet_radialSector n k) fun q _ => ?_
        rw [hLim (pathH k q)]
        have hrew : Real.exp (-edgeSum q k) *
              (Real.pi ^ (d / 2) / Real.sqrt (1 + ∑ i : Fin (n - 1), (pathH k q i) ^ 2)) =
            Real.pi ^ (d / 2) *
              (Real.exp (-edgeSum q k) / Real.sqrt (1 + ∑ i : Fin (n - 1), (pathH k q i) ^ 2)) := by
          ring
        rw [hrew, exp_neg_edgeSum_div_sqrt_pathH hn3 k q]
      simp_rw [hterm, ← Finset.mul_sum]
      congr 1
      unfold evenIntegral
      rw [← iUnion_radialSector (by omega : 1 ≤ n)]
      have hbi : (⋃ k : Fin n, radialSector n k) =
          ⋃ k ∈ (Finset.univ : Finset (Fin n)), radialSector n k := by simp
      rw [hbi]
      let g : (Fin n → ℝ) → ℝ := fun q => (Real.sqrt (∑ i : Fin n, Real.exp (2 * edgeSum q i)))⁻¹
      have hind : ∀ S : Finset (Fin n),
          (∫ q in ⋃ k ∈ S, radialSector n k, g q) = ∑ k ∈ S, ∫ q in radialSector n k, g q := by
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
                volume_radialSector_inter_eq_zero hn3 (fun heq => hk0 (heq ▸ hj))
            have hgA : Integrable (A.indicator g) volume :=
              (integrable_indicator_iff hA).mpr ((integrableOn_evenIntegrand hn3).mono_set fun q hq => hq.1)
            have hgB : Integrable (B.indicator g) volume :=
              (integrable_indicator_iff hB).mpr ((integrableOn_evenIntegrand hn3).mono_set fun q hq => by
                rcases Set.mem_iUnion₂.mp hq with ⟨j, _, hj⟩
                exact hj.1)
            rw [← integral_indicator (hA.union hB), ← integral_indicator hA, ← integral_indicator hB,
              ← integral_add hgA hgB]
            refine integral_congr_ae ?_
            have hae : ∀ᵐ q ∂volume, q ∉ A ∩ B := by
              rw [ae_iff]
              rw [show {q : Fin n → ℝ | ¬ (q ∉ A ∩ B)} = A ∩ B by ext q; simp]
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
      exact (hind Finset.univ).symm
    rw [hsum_sectors, hexp_dL]
    unfold evenConst
    simp only [A, d]
    have hpi_comb : Real.pi ^ (-((n : ℝ) - 1)) * Real.pi ^ (((n : ℝ) - 1) / 2) =
        Real.pi ^ (-(((n : ℝ) - 1) / 2)) := by
      rw [← Real.rpow_add Real.pi_pos]
      congr 1; ring
    calc (2 : ℝ) ^ n * Real.pi ^ (-(((n : ℝ) - 1) / 2)) *
          (2 * (n : ℝ)) ^ (((n : ℝ) - 1) / 2) * evenIntegral n * t ^ (-(((n : ℝ) - 1) / 2))
        = (2 : ℝ) ^ n * (Real.pi ^ (-((n : ℝ) - 1)) * Real.pi ^ (((n : ℝ) - 1) / 2)) *
          (2 * (n : ℝ)) ^ (((n : ℝ) - 1) / 2) * evenIntegral n * t ^ (-(((n : ℝ) - 1) / 2)) := by
          rw [hpi_comb]
      _ = (2 : ℝ) ^ n * Real.pi ^ (-((n : ℝ) - 1)) *
          ((2 * (n : ℝ)) ^ (((n : ℝ) - 1) / 2) * t ^ (-(((n : ℝ) - 1) / 2))) *
          (Real.pi ^ (((n : ℝ) - 1) / 2) * evenIntegral n) := by ring
  -- Subtract Eq. (1) and `hmain_eq`, then bound sector-by-sector.
  have hEq1 := theorem_exact_integral_reduction n hn3 t ht_pos
  dsimp only at hEq1
  rw [hEq1, hmain_eq]
  have hsub_eq :
      A * Real.exp (-d * L) *
          (∑ k : Fin n, ∫ q in radialSector n k,
            Real.exp (-edgeSum q k) * angInt n (n - 1) (Real.exp (L - edgeSum q k)) (pathH k q)) -
        A * Real.exp (-d * L) *
          (∑ k : Fin n, ∫ q in radialSector n k,
            Real.exp (-edgeSum q k) * angIntLimit (n - 1) (pathH k q)) =
      A * Real.exp (-d * L) *
        ∑ k : Fin n, ((∫ q in radialSector n k,
            Real.exp (-edgeSum q k) * angInt n (n - 1) (Real.exp (L - edgeSum q k)) (pathH k q)) -
          ∫ q in radialSector n k,
            Real.exp (-edgeSum q k) * angIntLimit (n - 1) (pathH k q)) := by
    rw [← mul_sub, ← Finset.sum_sub_distrib]
  rw [show (2 : ℝ) ^ n * Real.pi ^ (-((n : ℝ) - 1)) * Real.exp (-((n : ℝ) - 1) * L) =
      A * Real.exp (-d * L) from rfl]
  rw [hsub_eq, abs_mul, abs_of_nonneg (mul_nonneg hA_pos.le (Real.exp_nonneg _))]
  -- Bound each sector difference by `C * exp(-L / 2) * ∫_{Q_k} exp(-b_k(q) / 2) dq`.
  have hsec_bound : ∀ k : Fin n,
      |(∫ q in radialSector n k,
          Real.exp (-edgeSum q k) * angInt n (n - 1) (Real.exp (L - edgeSum q k)) (pathH k q)) -
        ∫ q in radialSector n k,
          Real.exp (-edgeSum q k) * angIntLimit (n - 1) (pathH k q)| ≤
      C * Real.exp (-(L / 2)) * ∫ q in radialSector n k, Real.exp (-(1 / 2 : ℝ) * edgeSum q k) := by
    intro k
    have hIntLim : IntegrableOn (fun q : Fin n → ℝ =>
        Real.exp (-edgeSum q k) * angIntLimit (n - 1) (pathH k q)) (radialSector n k) := by
      have hrew : ∀ q : Fin n → ℝ,
          Real.exp (-edgeSum q k) * angIntLimit (n - 1) (pathH k q) =
            Real.pi ^ (d / 2) * (Real.sqrt (∑ i : Fin n, Real.exp (2 * edgeSum q i)))⁻¹ := fun q => by
        rw [hLim (pathH k q), ← exp_neg_edgeSum_div_sqrt_pathH hn3 k q]; ring
      simp_rw [hrew]
      exact ((integrableOn_evenIntegrand hn3).mono_set fun q hq => hq.1).const_mul _
    have hIntAng : IntegrableOn (fun q : Fin n → ℝ =>
        Real.exp (-edgeSum q k) * angInt n (n - 1) (Real.exp (L - edgeSum q k)) (pathH k q))
        (radialSector n k) := by
      have hdom := (integrableOn_exp_neg_mul_edgeSum_sector (by omega : 1 ≤ n) k one_pos).const_mul
        ((Real.sqrt (Real.pi / (4 / Real.pi ^ 2))) ^ (n - 1))
      refine hdom.mono' ?_ ?_
      · -- Measurability via `fixed_q_angle_integral`: `e^{-b_k} H = const * e^{-2 ∑ q_i} * ∫ θ, ...`
        have hI1_fin : IsFiniteMeasure (boxMeas (Set.Ioo (-Real.pi) Real.pi) n) := by
          have : IsFiniteMeasure (volume.restrict (Set.Ioo (-Real.pi) Real.pi)) :=
            ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
          unfold boxMeas; infer_instance
        have hmeas_θ : Measurable (fun q : Fin n → ℝ =>
            ∫ θ, Real.exp (-t * klDiv (fun i => logPolar (q i, θ i)))
              ∂boxMeas (Set.Ioo (-Real.pi) Real.pi) n) :=
          MeasureTheory.StronglyMeasurable.measurable
            (MeasureTheory.StronglyMeasurable.integral_prod_right
              (by unfold klDiv dot2 logPolar; fun_prop :
                Continuous (fun p : (Fin n → ℝ) × (Fin n → ℝ) =>
                  Real.exp (-t * klDiv (fun i => logPolar (p.1 i, p.2 i))))).stronglyMeasurable)
        have hrew : (fun q : Fin n → ℝ =>
            Real.exp (-edgeSum q k) * angInt n (n - 1) (Real.exp (L - edgeSum q k)) (pathH k q)) =
          (fun q : Fin n → ℝ =>
            (((2 : ℝ) ^ n * Real.pi * Real.exp (-d * L))⁻¹) *
              (Real.exp (-2 * ∑ i : Fin n, q i) *
                ∫ θ, Real.exp (-t * klDiv (fun i => logPolar (q i, θ i)))
                  ∂boxMeas (Set.Ioo (-Real.pi) Real.pi) n)) := by
          ext q
          rw [fixed_q_angle_integral hn3 k ht_pos q]
          have hne : (2 : ℝ) ^ n * Real.pi * Real.exp (-d * L) ≠ 0 := by positivity
          have hexp : Real.exp (-2 * ∑ i : Fin n, q i) *
              Real.exp (2 * ∑ i : Fin n, q i - edgeSum q k - d * L) =
              Real.exp (-d * L) * Real.exp (-edgeSum q k) := by
            rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
          calc Real.exp (-edgeSum q k) * angInt n (n - 1) (Real.exp (L - edgeSum q k)) (pathH k q)
              = ((2 : ℝ) ^ n * Real.pi * Real.exp (-d * L))⁻¹ *
                ((2 : ℝ) ^ n * Real.pi * (Real.exp (-d * L) * Real.exp (-edgeSum q k)) *
                  angInt n (n - 1) (Real.exp (L - edgeSum q k)) (pathH k q)) := by
                field_simp [hne]
            _ = _ := by rw [← hexp]; ring
        rw [hrew]
        exact (measurable_const.mul ((by fun_prop : Measurable fun q : Fin n → ℝ =>
          Real.exp (-2 * ∑ i : Fin n, q i)).mul hmeas_θ)).aestronglyMeasurable
      · refine Filter.Eventually.of_forall fun q => ?_
        rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_nonneg _) (angInt_nonneg _ _ _ _))]
        have hle := angInt_le_const n (n - 1) (Real.exp_pos (L - edgeSum q k)) (pathH k q)
        have h1 : Real.exp (-1 * edgeSum q k) = Real.exp (-edgeSum q k) := by simp
        rw [h1]
        have := mul_le_mul_of_nonneg_left hle (Real.exp_nonneg (-edgeSum q k))
        linarith
    rw [← MeasureTheory.integral_sub hIntAng hIntLim]
    calc |∫ q in radialSector n k,
            (Real.exp (-edgeSum q k) * angInt n (n - 1) (Real.exp (L - edgeSum q k)) (pathH k q) -
              Real.exp (-edgeSum q k) * angIntLimit (n - 1) (pathH k q))|
        ≤ ∫ q in radialSector n k,
            |Real.exp (-edgeSum q k) * angInt n (n - 1) (Real.exp (L - edgeSum q k)) (pathH k q) -
              Real.exp (-edgeSum q k) * angIntLimit (n - 1) (pathH k q)| := by
          simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm
            (f := fun q => Real.exp (-edgeSum q k) *
              angInt n (n - 1) (Real.exp (L - edgeSum q k)) (pathH k q) -
              Real.exp (-edgeSum q k) * angIntLimit (n - 1) (pathH k q))
            (μ := volume.restrict (radialSector n k))
      _ ≤ ∫ q in radialSector n k,
            (C * Real.exp (-(L / 2))) * Real.exp (-(1 / 2 : ℝ) * edgeSum q k) := by
          apply setIntegral_mono_on (hIntAng.sub hIntLim).abs
            ((integrableOn_exp_neg_mul_edgeSum_sector (by omega : 1 ≤ n) k
              (by norm_num : (0 : ℝ) < 1 / 2)).const_mul _)
            (measurableSet_radialSector n k)
          intro q hq
          change |Real.exp (-edgeSum q k) * angInt n (n - 1) (Real.exp (L - edgeSum q k)) (pathH k q) -
              Real.exp (-edgeSum q k) * angIntLimit (n - 1) (pathH k q)| ≤ _
          rw [← mul_sub, abs_mul, abs_of_nonneg (Real.exp_nonneg _)]
          have hh : ∀ j : Fin (n - 1), 0 ≤ pathH k q j ∧ pathH k q j ≤ 1 := fun j =>
            ⟨Real.exp_nonneg _, Real.exp_le_one_iff.mpr (by linarith [hq.2 (omitIdx k j)])⟩
          have hang := hAng (Real.exp (L - edgeSum q k)) (Real.exp_pos _) (pathH k q) hh
          have hmin := min_one_rpow_neg_two_le_neg_half (Real.exp_pos (L - edgeSum q k))
          have hrpow : (Real.exp (L - edgeSum q k)) ^ (-(1 / 2 : ℝ)) =
              Real.exp (-(L / 2)) * Real.exp ((1 / 2 : ℝ) * edgeSum q k) := by
            rw [← Real.exp_mul, ← Real.exp_add]; congr 1; ring
          have hprod_exp : Real.exp (-edgeSum q k) *
              (C * (Real.exp (-(L / 2)) * Real.exp ((1 / 2 : ℝ) * edgeSum q k))) =
              C * Real.exp (-(L / 2)) * Real.exp (-(1 / 2 : ℝ) * edgeSum q k) := by
            have h1 : Real.exp (-edgeSum q k) * Real.exp ((1 / 2 : ℝ) * edgeSum q k) =
                Real.exp (-(1 / 2 : ℝ) * edgeSum q k) := by
              rw [← Real.exp_add]; congr 1; ring
            calc Real.exp (-edgeSum q k) *
                  (C * (Real.exp (-(L / 2)) * Real.exp ((1 / 2 : ℝ) * edgeSum q k)))
                = C * Real.exp (-(L / 2)) *
                    (Real.exp (-edgeSum q k) * Real.exp ((1 / 2 : ℝ) * edgeSum q k)) := by ring
              _ = C * Real.exp (-(L / 2)) * Real.exp (-(1 / 2 : ℝ) * edgeSum q k) := by rw [h1]
          calc Real.exp (-edgeSum q k) *
                |angInt n (n - 1) (Real.exp (L - edgeSum q k)) (pathH k q) -
                  angIntLimit (n - 1) (pathH k q)|
              ≤ Real.exp (-edgeSum q k) *
                  (C * min 1 ((Real.exp (L - edgeSum q k)) ^ (-2 : ℝ))) :=
                mul_le_mul_of_nonneg_left hang (Real.exp_nonneg _)
            _ ≤ Real.exp (-edgeSum q k) *
                  (C * (Real.exp (L - edgeSum q k)) ^ (-(1 / 2 : ℝ))) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hmin hC.le) (Real.exp_nonneg _)
            _ = C * Real.exp (-(L / 2)) * Real.exp (-(1 / 2 : ℝ) * edgeSum q k) := by
                rw [hrpow, hprod_exp]
      _ = C * Real.exp (-(L / 2)) * ∫ q in radialSector n k,
            Real.exp (-(1 / 2 : ℝ) * edgeSum q k) := integral_const_mul _ _
  have hsum_bound :
      |∑ k : Fin n, ((∫ q in radialSector n k,
          Real.exp (-edgeSum q k) * angInt n (n - 1) (Real.exp (L - edgeSum q k)) (pathH k q)) -
        ∫ q in radialSector n k,
          Real.exp (-edgeSum q k) * angIntLimit (n - 1) (pathH k q))| ≤
      C * Real.exp (-(L / 2)) * J := by
    calc |∑ k : Fin n, ((∫ q in radialSector n k,
            Real.exp (-edgeSum q k) * angInt n (n - 1) (Real.exp (L - edgeSum q k)) (pathH k q)) -
          ∫ q in radialSector n k,
            Real.exp (-edgeSum q k) * angIntLimit (n - 1) (pathH k q))|
        ≤ ∑ k : Fin n, |(∫ q in radialSector n k,
            Real.exp (-edgeSum q k) * angInt n (n - 1) (Real.exp (L - edgeSum q k)) (pathH k q)) -
          ∫ q in radialSector n k,
            Real.exp (-edgeSum q k) * angIntLimit (n - 1) (pathH k q)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k : Fin n, C * Real.exp (-(L / 2)) *
            ∫ q in radialSector n k, Real.exp (-(1 / 2 : ℝ) * edgeSum q k) :=
          Finset.sum_le_sum fun k _ => hsec_bound k
      _ = C * Real.exp (-(L / 2)) * J := (Finset.mul_sum _ _ _).symm
  have ht_exp : t ^ (-(d / 2)) * t ^ (-((1 : ℝ) / 4)) = t ^ (-(d / 2) - (1 : ℝ) / 4) := by
    rw [← Real.rpow_add ht_pos]; congr 1
  calc A * Real.exp (-d * L) * |∑ k : Fin n, _|
      ≤ A * Real.exp (-d * L) * (C * Real.exp (-(L / 2)) * J) :=
        mul_le_mul_of_nonneg_left hsum_bound (mul_nonneg hA_pos.le (Real.exp_nonneg _))
    _ = A * ((2 * (n : ℝ)) ^ (d / 2) * t ^ (-(d / 2))) *
          (C * ((2 * (n : ℝ)) ^ ((1 : ℝ) / 4) * t ^ (-((1 : ℝ) / 4))) * J) := by
        rw [hexp_dL, hexp_halfL]
    _ = (A * (2 * (n : ℝ)) ^ (d / 2) * (C * J * (2 * (n : ℝ)) ^ ((1 : ℝ) / 4))) *
          (t ^ (-(d / 2)) * t ^ (-((1 : ℝ) / 4))) := by ring
    _ = (A * (2 * (n : ℝ)) ^ (d / 2) * (C * J * (2 * (n : ℝ)) ^ ((1 : ℝ) / 4))) *
          t ^ (-(d / 2) - (1 : ℝ) / 4) := by rw [ht_exp]
    _ ≤ M * t ^ (-(d / 2) - (1 : ℝ) / 4) :=
        mul_le_mul_of_nonneg_right (by simp only [M]; linarith) (Real.rpow_nonneg ht_pos.le _)

end PlanarCycleGramRLCT
