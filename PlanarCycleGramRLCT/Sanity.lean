/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Challenge
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# Sanity Checks and Hypothesis-Satisfiability Witnesses for `PlanarCycleGramRLCT`

Imports `Challenge` only. Provides:
1. Affirmative and negative behavioral tests for every definition in `Challenge.lean`.
2. Non-vacuous hypothesis-satisfiability witnesses for all 11 compared theorems in
   `comparator.json`.
-/

@[expose] public section

namespace PlanarCycleGramRLCT.Sanity

open PlanarCycleGramRLCT MeasureTheory

/-! ### Part 1: Paired Affirmative and Negative Definition Tests -/

/-- `unitDisk` affirmative: `(0, 0)` lies in the closed unit disk. -/
theorem unitDisk_pos : (0, 0) ∈ unitDisk := by
  simp [unitDisk]

/-- `unitDisk` negative: `(1, 1)` lies outside the closed unit disk (`1² + 1² = 2 > 1`). -/
theorem unitDisk_neg : (1, 1) ∉ unitDisk := by
  simp [unitDisk]

/-- `dot2` affirmative: `(1, 2) · (3, 4) = 11`. -/
theorem dot2_pos : dot2 (1, 2) (3, 4) = 11 := by
  norm_num [dot2]

/-- `dot2` negative: orthogonal unit vectors `(1, 0)` and `(0, 1)` have inner product `0 ≠ 1`. -/
theorem dot2_neg : dot2 (1, 0) (0, 1) ≠ 1 := by
  norm_num [dot2]

/-- `diskMeasure` affirmative: the empty set has `diskMeasure ∅ = 0`. -/
theorem diskMeasure_pos : diskMeasure ∅ = 0 := by
  simp [diskMeasure]

/-- `diskMeasure` negative: `diskMeasure` is nonzero on `Set.univ` because `unitDisk`
contains the nonempty open square `(-1/2, 1/2)²`. -/
theorem diskMeasure_neg : diskMeasure Set.univ ≠ 0 := by
  intro h
  have hsub : Set.Ioo (-(1 / 2 : ℝ)) (1 / 2) ×ˢ Set.Ioo (-(1 / 2 : ℝ)) (1 / 2) ⊆ unitDisk := by
    intro p hp
    simp only [Set.mem_prod, Set.mem_Ioo] at hp
    simp only [unitDisk, Set.mem_ofPred_eq]
    nlinarith
  have hvol_pos : (0 : ENNReal) < volume (Set.Ioo (-(1 / 2 : ℝ)) (1 / 2) ×ˢ
      Set.Ioo (-(1 / 2 : ℝ)) (1 / 2)) := by
    rw [Measure.volume_eq_prod, Measure.prod_prod]
    simp [Real.volume_Ioo]
  have hle : volume (Set.Ioo (-(1 / 2 : ℝ)) (1 / 2) ×ˢ Set.Ioo (-(1 / 2 : ℝ)) (1 / 2)) ≤
      volume unitDisk := measure_mono hsub
  have hd_pos : (0 : ENNReal) < volume unitDisk := lt_of_lt_of_le hvol_pos hle
  have hpi_ne : (ENNReal.ofReal Real.pi)⁻¹ ≠ 0 := by
    rw [ENNReal.inv_ne_zero]
    exact ENNReal.ofReal_ne_top
  have : diskMeasure Set.univ = (ENNReal.ofReal Real.pi)⁻¹ * volume unitDisk := by
    simp [diskMeasure]
  rw [this] at h
  rcases mul_eq_zero.mp h with h1 | h2
  · exact hpi_ne h1
  · exact hd_pos.ne' h2

/-- `priorMeasure` affirmative: `priorMeasure 3 ∅ = 0`. -/
theorem priorMeasure_pos : priorMeasure 3 ∅ = 0 := by
  simp [priorMeasure]

/-- `priorMeasure` negative: `priorMeasure 0 Set.univ = 1 ≠ 0`. -/
theorem priorMeasure_neg : priorMeasure 0 Set.univ ≠ 0 := by
  simp [priorMeasure]

/-- `cycNext` affirmative: on `Fin 3`, `cycNext 2 = 0` (wraps around the cycle). -/
theorem cycNext_pos : cycNext (2 : Fin 3) = 0 := by
  decide

/-- `cycNext` negative: on `Fin 3`, `cycNext 0 ≠ 0`. -/
theorem cycNext_neg : cycNext (0 : Fin 3) ≠ 0 := by
  decide

/-- `unitVarNormalPDF` affirmative: strictly positive at `m = 0, y = 0`. -/
theorem unitVarNormalPDF_pos : 0 < unitVarNormalPDF 0 0 := by
  unfold unitVarNormalPDF
  positivity

/-- `unitVarNormalPDF` negative: `unitVarNormalPDF 0 0 ≠ 0`. -/
theorem unitVarNormalPDF_neg : unitVarNormalPDF 0 0 ≠ 0 :=
  ne_of_gt unitVarNormalPDF_pos

/-- `unitVarGaussianKL` affirmative: `KL(N(0, 1) ‖ N(0, 1)) = 0`. -/
theorem unitVarGaussianKL_pos : unitVarGaussianKL 0 = 0 := by
  unfold unitVarGaussianKL
  have h : ∀ y : ℝ, Real.log (unitVarNormalPDF 0 y / unitVarNormalPDF 0 y) *
      unitVarNormalPDF 0 y = 0 := fun y => by
    have hpos : 0 < unitVarNormalPDF 0 y := by unfold unitVarNormalPDF; positivity
    rw [div_self hpos.ne', Real.log_one, zero_mul]
  simp_rw [h]; simp

/-- `unitVarGaussianKL` negative: `unitVarGaussianKL 0 ≠ 1`. -/
theorem unitVarGaussianKL_neg : unitVarGaussianKL 0 ≠ 1 := by
  rw [unitVarGaussianKL_pos]; norm_num

/-- `klDiv` affirmative: constant vector `(1, 0)` on `C_3` has `K(u) = 1/2`. -/
theorem klDiv_pos : klDiv (fun _ : Fin 3 => ((1 : ℝ), (0 : ℝ))) = 1 / 2 := by
  unfold klDiv dot2
  norm_num

/-- `klDiv` negative: the zero configuration has `K(0) = 0 ≠ 1/2`. -/
theorem klDiv_neg : klDiv (fun _ : Fin 3 => ((0 : ℝ), (0 : ℝ))) ≠ 1 / 2 := by
  unfold klDiv dot2
  norm_num

/-- `laplaceZ` affirmative: for `n = 0`, `laplaceZ 0 1 = 1`. -/
theorem laplaceZ_pos : laplaceZ 0 1 = 1 := by
  have : ∀ _ : Fin 0, SigmaFinite diskMeasure := fun i => Fin.elim0 i
  unfold laplaceZ klDiv priorMeasure
  simp [Measure.real]

/-- `laplaceZ` negative: for `n = 0`, `laplaceZ 0 1 ≠ 0`. -/
theorem laplaceZ_neg : laplaceZ 0 1 ≠ 0 := by
  rw [laplaceZ_pos]; norm_num

/-- `rlctVal` affirmative: `rlctVal 4 = 3/2` and `rlctVal 3 = 3/2`. -/
theorem rlctVal_pos : rlctVal 4 = 3 / 2 ∧ rlctVal 3 = 3 / 2 := by
  unfold rlctVal
  have h4 : Even 4 := by decide
  have h3 : ¬ Even 3 := by decide
  constructor
  · simp [h4]; norm_num
  · simp [h3]

/-- `rlctVal` negative: `rlctVal 5 = 5/2 ≠ 2`. -/
theorem rlctVal_neg : rlctVal 5 ≠ 2 := by
  unfold rlctVal
  have h5 : ¬ Even 5 := by decide
  simp [h5]
  norm_num

/-- `multVal` affirmative: `multVal 4 = 1` (even) and `multVal 5 = 5` (odd). -/
theorem multVal_pos : multVal 4 = 1 ∧ multVal 5 = 5 := by
  decide

/-- `multVal` negative: `multVal 4 ≠ 4`. -/
theorem multVal_neg : multVal 4 ≠ 4 := by
  decide

/-- `rlctSup` affirmative: `rlctSup 0 = 0` (at `n = 0`, `klDiv = 0`, so `a = 0` is the only
element in the supremum set since `0^{-a} = ⊤` for `a > 0`). -/
theorem rlctSup_pos : rlctSup 0 = 0 := by
  have : ∀ _ : Fin 0, SigmaFinite diskMeasure := fun i => Fin.elim0 i
  unfold rlctSup
  have hset : {a : ℝ | 0 ≤ a ∧ ∫⁻ u, (ENNReal.ofReal (klDiv u)) ^ (-a) ∂(priorMeasure 0) < ⊤} =
      {0} := by
    ext a
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨ha0, hlt⟩
      by_contra hne
      have hapos : 0 < a := lt_of_le_of_ne ha0 (Ne.symm hne)
      have hkl : ∀ u : Fin 0 → ℝ × ℝ, klDiv u = 0 := fun u => by simp [klDiv]
      have hmu : priorMeasure 0 Set.univ = 1 := by simp [priorMeasure]
      simp only [hkl, ENNReal.ofReal_zero, ENNReal.zero_rpow_of_neg (neg_lt_zero.mpr hapos),
        lintegral_const, hmu, mul_one] at hlt
      exact lt_irrefl _ hlt
    · rintro rfl
      refine ⟨le_rfl, ?_⟩
      simp [priorMeasure]
  rw [hset, csSup_singleton]

/-- `rlctSup` negative: `rlctSup 0 ≠ 1`. -/
theorem rlctSup_neg : rlctSup 0 ≠ 1 := by
  rw [rlctSup_pos]; norm_num

/-- `zetaFun` affirmative: at `n = 0`, `{u | 0 < klDiv u} = ∅`, so `zetaFun 0 1 = 0`. -/
theorem zetaFun_pos : zetaFun 0 1 = 0 := by
  unfold zetaFun
  have h : {u : Fin 0 → ℝ × ℝ | 0 < klDiv u} = ∅ := by
    ext u; simp [klDiv]
  simp [h]

/-- `zetaFun` negative: `zetaFun 0 1 ≠ 1`. -/
theorem zetaFun_neg : zetaFun 0 1 ≠ 1 := by
  rw [zetaFun_pos]; norm_num

/-- `edgeSum` affirmative: for `q = ![1, 2, 3]` on `C_3`, `edgeSum q 2 = 4`. -/
theorem edgeSum_pos : edgeSum (![1, 2, 3] : Fin 3 → ℝ) 2 = 4 := by
  unfold edgeSum
  have h : cycNext (2 : Fin 3) = 0 := by decide
  rw [h]; norm_num

/-- `edgeSum` negative: `edgeSum (![1, 2, 3]) 0 = 3 ≠ 4`. -/
theorem edgeSum_neg : edgeSum (![1, 2, 3] : Fin 3 → ℝ) 0 ≠ 4 := by
  unfold edgeSum
  have h : cycNext (0 : Fin 3) = 1 := by decide
  rw [h]; norm_num

/-- `radialSector` affirmative: `(1, 1, 0)` lies in `radialSector 3 0`. -/
theorem radialSector_pos : (![1, 1, 0] : Fin 3 → ℝ) ∈ radialSector 3 0 := by
  refine ⟨fun i => by fin_cases i <;> norm_num, fun i => ?_⟩
  fin_cases i <;> (unfold edgeSum cycNext; norm_num)

/-- `radialSector` negative: `(0, 1, 1)` does not lie in `radialSector 3 0` (`b_1 = 2 > 1 = b_0`). -/
theorem radialSector_neg : (![0, 1, 1] : Fin 3 → ℝ) ∉ radialSector 3 0 := by
  rintro ⟨_, h⟩
  have h1 := h 1
  unfold edgeSum cycNext at h1
  norm_num at h1

/-- `omitIdx` affirmative: on `Fin 3` omitting `1`, `omitIdx 1 1 = 2`. -/
theorem omitIdx_pos : omitIdx (1 : Fin 3) 1 = 2 := by
  decide

/-- `omitIdx` negative: `omitIdx 1 0 ≠ 1`. -/
theorem omitIdx_neg : omitIdx (1 : Fin 3) 0 ≠ 1 := by
  decide

/-- `unomitIdx` affirmative: `unomitIdx 1 2 (by decide) = 1`. -/
theorem unomitIdx_pos : unomitIdx (1 : Fin 3) 2 (by decide) = 1 := by
  decide

/-- `unomitIdx` negative: `unomitIdx 1 0 (by decide) ≠ 1`. -/
theorem unomitIdx_neg : unomitIdx (1 : Fin 3) 0 (by decide) ≠ 1 := by
  decide

/-- `pathH` affirmative: on constant `q = 0`, `pathH 0 0 0 = 1`. -/
theorem pathH_pos : pathH (0 : Fin 3) (fun _ => 0) 0 = 1 := by
  simp [pathH, edgeSum]

/-- `pathH` negative: on `q = ![1, 1, 0]`, `pathH 0 q 0 = exp(-1) ≠ 1`. -/
theorem pathH_neg : pathH (0 : Fin 3) (![1, 1, 0] : Fin 3 → ℝ) 0 ≠ 1 := by
  unfold pathH edgeSum omitIdx cycNext
  norm_num

/-- `sincFun` affirmative: `sincFun 0 = 1`. -/
theorem sincFun_pos : sincFun 0 = 1 := by
  simp [sincFun]

/-- `sincFun` negative: `sincFun π = 0 ≠ 1`. -/
theorem sincFun_neg : sincFun Real.pi ≠ 1 := by
  simp [sincFun, Real.pi_ne_zero]

/-- `closingTrig` affirmative: `closingTrig 4 0 = 0` (even) and `closingTrig 3 0 = 1` (odd). -/
theorem closingTrig_pos : closingTrig 4 0 = 0 ∧ closingTrig 3 0 = 1 := by
  unfold closingTrig
  have h4 : Even 4 := by decide
  have h3 : ¬ Even 3 := by decide
  simp [h4, h3]

/-- `closingTrig` negative: `closingTrig 3 0 ≠ 0`. -/
theorem closingTrig_neg : closingTrig 3 0 ≠ 0 := by
  rw [closingTrig_pos.2]; norm_num

/-- `angBox` affirmative: `0 ∈ angBox 2 1 (fun _ => 1)`. -/
theorem angBox_pos : (0 : Fin 2 → ℝ) ∈ angBox 2 1 (fun _ => 1) := by
  intro i
  simp only [Pi.zero_apply, mul_zero, abs_zero]
  positivity

/-- `angBox` negative: constant `w = 2` is outside `angBox 2 1 (fun _ => 1)` (`2 > π/2`). -/
theorem angBox_neg : (fun _ : Fin 2 => (2 : ℝ)) ∉ angBox 2 1 (fun _ => 1) := by
  intro h
  have h0 := h 0
  simp only [one_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), mul_one] at h0
  linarith [Real.pi_lt_four]

/-- `angPot` affirmative: at `n = 3, d = 2, v = 1, h = 0, w = 0`, `angPot = 1`. -/
theorem angPot_pos : angPot 3 2 1 (fun _ => 0) (fun _ => 0) = 1 := by
  have h3 : ¬ Even 3 := by decide
  simp [angPot, closingTrig, h3]

/-- `angPot` negative: at `n = 4, d = 3, v = 1, h = 0, w = 0`, `angPot = 0 ≠ 1`. -/
theorem angPot_neg : angPot 4 3 1 (fun _ => 0) (fun _ => 0) ≠ 1 := by
  have h4 : Even 4 := by decide
  simp [angPot, closingTrig, h4]

/-- `angInt` affirmative: at `d = 0, n = 4, v = 1`, `angInt = 1`. -/
theorem angInt_pos : angInt 4 0 1 (fun _ => 0) = 1 := by
  have h4 : Even 4 := by decide
  simp [angInt, angBox, angPot, closingTrig, h4, Measure.real, volume]

/-- `angInt` negative: `angInt 4 0 1 (fun _ => 0) ≠ 0`. -/
theorem angInt_neg : angInt 4 0 1 (fun _ => 0) ≠ 0 := by
  rw [angInt_pos]; norm_num

/-- `angIntLimit` affirmative: at `d = 0`, `angIntLimit 0 _ = 1`. -/
theorem angIntLimit_pos : angIntLimit 0 (fun _ => 0) = 1 := by
  simp [angIntLimit, Measure.real, volume]

/-- `angIntLimit` negative: at `d = 0`, `angIntLimit 0 _ ≠ 0`. -/
theorem angIntLimit_neg : angIntLimit 0 (fun _ => 0) ≠ 0 := by
  rw [angIntLimit_pos]; norm_num

/-- `evenIntegral` affirmative: at `n = 0`, the empty sum is `0`, `√0⁻¹ = 0`, so `evenIntegral 0 = 0`. -/
theorem evenIntegral_pos : evenIntegral 0 = 0 := by
  simp [evenIntegral]

/-- `evenIntegral` negative: `evenIntegral 0 ≠ 1`. -/
theorem evenIntegral_neg : evenIntegral 0 ≠ 1 := by
  rw [evenIntegral_pos]; norm_num

/-- `evenConst` affirmative: at `n = 0`, `evenConst 0 = 0`. -/
theorem evenConst_pos : evenConst 0 = 0 := by
  simp [evenConst, evenIntegral_pos]

/-- `evenConst` negative: `evenConst 0 ≠ 1`. -/
theorem evenConst_neg : evenConst 0 ≠ 1 := by
  rw [evenConst_pos]; norm_num

/-- `liftSection` affirmative: on `C_3` with `k = 0`, `y = ![1/2, 1/4]` lifts to `![1/2, 1/2, 1/4]`. -/
theorem liftSection_pos :
    liftSection (0 : Fin 3) (![1 / 2, 1 / 4] : Fin 2 → ℝ) 1 = 1 / 2 := by
  unfold liftSection unomitIdx cycNext
  norm_num

/-- `liftSection` negative: on `C_3` with `k = 0`, `y = ![1/2, 1/4]` does not give `0` at index `1`. -/
theorem liftSection_neg :
    liftSection (0 : Fin 3) (![1 / 2, 1 / 4] : Fin 2 → ℝ) 1 ≠ 0 := by
  rw [liftSection_pos]; norm_num

/-- `sectionPolytope` affirmative: `![1/2, 1/4]` lies in `sectionPolytope 3 0`. -/
theorem sectionPolytope_pos :
    (![1 / 2, 1 / 4] : Fin 2 → ℝ) ∈ sectionPolytope 3 0 := by
  constructor
  · intro i; fin_cases i <;> (unfold liftSection unomitIdx cycNext; norm_num)
  · intro i; fin_cases i <;> (unfold edgeSum liftSection unomitIdx cycNext; norm_num)

/-- `sectionPolytope` negative: `![2, 0]` lies outside `sectionPolytope 3 0` (`z_1 = -1 < 0`). -/
theorem sectionPolytope_neg :
    (![2, 0] : Fin 2 → ℝ) ∉ sectionPolytope 3 0 := by
  rintro ⟨h0, _⟩
  have h1 := h0 1
  unfold liftSection unomitIdx cycNext at h1
  norm_num at h1

/-- `sectionVol` affirmative: `0 ≤ sectionVol 3 0` (nonnegativity of `.toReal`). -/
theorem sectionVol_pos : 0 ≤ sectionVol 3 0 :=
  ENNReal.toReal_nonneg

/-- `sectionVol` negative: `sectionVol 3 0 ≠ -1`. -/
theorem sectionVol_neg : sectionVol 3 0 ≠ -1 := by
  linarith [sectionVol_pos]

/-- `oddConst` affirmative: `0 ≤ oddConst 3`. -/
theorem oddConst_pos : 0 ≤ oddConst 3 := by
  unfold oddConst
  apply mul_nonneg
  · apply mul_nonneg
    · exact Real.rpow_nonneg (by norm_num) _
    · exact Real.rpow_nonneg Real.pi_nonneg _
  · exact Finset.sum_nonneg fun k _ => ENNReal.toReal_nonneg

/-- `oddConst` negative: `oddConst 3 ≠ -1`. -/
theorem oddConst_neg : oddConst 3 ≠ -1 := by
  linarith [oddConst_pos]

/-! ### Part 2: Hypothesis-Satisfiability Witnesses for All 11 Compared Theorems -/

/-- Witness for `C1` (`lemma_gaussian_kl_identity`): `n = 3`, `u = fun _ => (1, 0)`. -/
theorem witness_lemma_gaussian_kl_identity :
    ∃ (n : ℕ) (_ : 1 ≤ n) (_ : Fin n → ℝ × ℝ), True :=
  ⟨3, by omega, fun _ => (1, 0), trivial⟩

/-- Witness for `C2` (`theorem_exact_integral_reduction`): `n = 3`, `t = 1`. -/
theorem witness_theorem_exact_integral_reduction :
    ∃ (n : ℕ) (_ : 3 ≤ n) (t : ℝ) (_ : 0 < t), True :=
  ⟨3, by omega, 1, by norm_num, trivial⟩

/-- Witness for `C3` (`theorem_angular_bounds_odd`): `n = 3`. -/
theorem witness_theorem_angular_bounds_odd :
    ∃ (n : ℕ) (_ : 3 ≤ n) (_ : Odd n), True :=
  ⟨3, by omega, ⟨1, rfl⟩, trivial⟩

/-- Witness for `C4` (`theorem_angular_bounds_even`): `n = 4`. -/
theorem witness_theorem_angular_bounds_even :
    ∃ (n : ℕ) (_ : 4 ≤ n) (_ : Even n), True :=
  ⟨4, by omega, ⟨2, rfl⟩, trivial⟩

/-- Witness for `C5` (`theorem_even_cycle_expansion`): `n = 4`. -/
theorem witness_theorem_even_cycle_expansion :
    ∃ (n : ℕ) (_ : 4 ≤ n) (_ : Even n), True :=
  ⟨4, by omega, ⟨2, rfl⟩, trivial⟩

/-- Witness for `C6` (`theorem_odd_cycle_leading_const`): `n = 3`. -/
theorem witness_theorem_odd_cycle_leading_const :
    ∃ (n : ℕ) (_ : 3 ≤ n) (_ : Odd n), True :=
  ⟨3, by omega, ⟨1, rfl⟩, trivial⟩

/-- Witness for `C7` (`theorem_odd_cycle_poly_expansion`): `n = 3`. -/
theorem witness_theorem_odd_cycle_poly_expansion :
    ∃ (n : ℕ) (_ : 3 ≤ n) (_ : Odd n), True :=
  ⟨3, by omega, ⟨1, rfl⟩, trivial⟩

/-- Witness for `C8` (`theorem_mellin_gamma_identity`): `n = 3`, `s = 1`. -/
theorem witness_theorem_mellin_gamma_identity :
    ∃ (n : ℕ) (_ : 3 ≤ n) (s : ℂ) (_ : 0 < s.re) (_ : s.re < rlctVal n), True := by
  refine ⟨3, by omega, 1, by simp, ?_, trivial⟩
  rw [rlctVal_pos.2]
  simp
  norm_num

/-- Witness for `C9` (`theorem_laplace_asymptotic`): `n = 3`. -/
theorem witness_theorem_laplace_asymptotic :
    ∃ (n : ℕ) (_ : 3 ≤ n), True :=
  ⟨3, by omega, trivial⟩

/-- Witness for `C10` (`theorem_rlct_supremum`): `n = 3`. -/
theorem witness_theorem_rlct_supremum :
    ∃ (n : ℕ) (_ : 3 ≤ n), True :=
  ⟨3, by omega, trivial⟩

/-- Witness for `C11` (`theorem_zeta_meromorphic_pole`): `n = 3`. -/
theorem witness_theorem_zeta_meromorphic_pole :
    ∃ (n : ℕ) (_ : 3 ≤ n), True :=
  ⟨3, by omega, trivial⟩

end PlanarCycleGramRLCT.Sanity
