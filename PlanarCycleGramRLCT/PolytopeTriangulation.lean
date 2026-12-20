/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import PlanarCycleGramRLCT.Defs
public import PlanarCycleGramRLCT.Section1
public import PlanarCycleGramRLCT.Section4
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Recursive Simplicial Triangulation of Bounded Convex Polyhedra

Elementary inductive coning triangulation in `Fin m → ℝ` (for Section 5):
any bounded H-polyhedron `P = {x : ∀ i, ⟨A i, x⟩ ≤ b i}` with a strict interior point
admits a finite list of full-dimensional simplices in `P` with pairwise disjoint open interiors
that cover `P` up to a finite union of proper affine hyperplanes (hence Lebesgue measure zero).
Applied to `sectionPolytope n k`, this decomposes each radial sector `radialSector n k` up to null
sets into finitely many nondegenerate simplicial cones with positive Jacobian determinant.
-/

open MeasureTheory
open scoped Matrix Pointwise

namespace PlanarCycleGramRLCT

/-! ### Part 1: Affine Half-Spaces, Hyperplanes, and Simplices in `Fin m → ℝ` -/

/-- Standard Euclidean dot product on `Fin m → ℝ`. -/
public def linDot {m : ℕ} (a x : Fin m → ℝ) : ℝ :=
  ∑ r : Fin m, a r * x r

lemma linDot_add {m : ℕ} (a x y : Fin m → ℝ) :
    linDot a (x + y) = linDot a x + linDot a y := by
  simp only [linDot, Pi.add_apply, mul_add, Finset.sum_add_distrib]

lemma linDot_sub {m : ℕ} (a x y : Fin m → ℝ) :
    linDot a (x - y) = linDot a x - linDot a y := by
  simp only [linDot, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

lemma linDot_smul {m : ℕ} (a : Fin m → ℝ) (c : ℝ) (x : Fin m → ℝ) :
    linDot a (c • x) = c * linDot a x := by
  simp only [linDot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => by ring

lemma linDot_sum {m : ℕ} {ι : Type*} (s : Finset ι) (a : Fin m → ℝ) (f : ι → Fin m → ℝ) :
    linDot a (∑ i ∈ s, f i) = ∑ i ∈ s, linDot a (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [linDot]
  | @insert i s hi ih =>
      rw [Finset.sum_insert hi, linDot_add, ih, Finset.sum_insert hi]

lemma linDot_zero_right {m : ℕ} (a : Fin m → ℝ) : linDot a 0 = 0 := by
  simp [linDot]

/-- Linear functional `x ↦ linDot a x`. -/
def linDotMap {m : ℕ} (a : Fin m → ℝ) : (Fin m → ℝ) →ₗ[ℝ] ℝ where
  toFun := linDot a
  map_add' := linDot_add a
  map_smul' c x := by simp [linDot_smul]

/-- Every proper affine hyperplane `{x : linDot a x = c}` (`a ≠ 0`) has Lebesgue measure zero. -/
public lemma volume_hyperplane_eq_zero {m : ℕ} {a : Fin m → ℝ} (ha : a ≠ 0) (c : ℝ) :
    volume {x : Fin m → ℝ | linDot a x = c} = 0 := by
  have hker_ne : LinearMap.ker (linDotMap a) ≠ ⊤ := by
    intro htop
    have ⟨r, hr⟩ : ∃ r : Fin m, a r ≠ 0 := by
      by_contra hall; push Not at hall; exact ha (funext hall)
    have hmem : Pi.single r (1 : ℝ) ∈ LinearMap.ker (linDotMap a) := by rw [htop]; trivial
    simp only [LinearMap.mem_ker, linDotMap, LinearMap.coe_mk, AddHom.coe_mk, linDot] at hmem
    have hval : (∑ j : Fin m, a j * (Pi.single r (1 : ℝ) : Fin m → ℝ) j) = a r := by
      rw [Finset.sum_eq_single r]
      · simp
      · intro j _ hj; simp [Pi.single_eq_of_ne hj]
      · intro hr'; exact False.elim (hr' (Finset.mem_univ r))
    rw [hval] at hmem
    exact hr hmem
  by_cases hne : ({x : Fin m → ℝ | linDot a x = c}).Nonempty
  · obtain ⟨x1, hx1⟩ := hne
    simp only [Set.mem_ofPred_eq] at hx1
    have hset : {x : Fin m → ℝ | linDot a x = c} =
        (fun x => x - x1) ⁻¹' (LinearMap.ker (linDotMap a) : Set (Fin m → ℝ)) := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, SetLike.mem_coe, LinearMap.mem_ker,
        linDotMap, LinearMap.coe_mk, AddHom.coe_mk, linDot_sub]
      constructor <;> intro h <;> linarith
    rw [hset, (measurePreserving_sub_right volume x1).measure_preimage
      (LinearMap.ker (linDotMap a)).closed_of_finiteDimensional.measurableSet.nullMeasurableSet]
    exact Measure.addHaar_submodule volume (LinearMap.ker (linDotMap a)) hker_ne
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, measure_empty]

/-- H-polyhedron `{x ∈ ℝ^m : ∀ i, linDot (A i) x ≤ b i}`. -/
public def polySet {m N : ℕ} (A : Fin N → Fin m → ℝ) (b : Fin N → ℝ) : Set (Fin m → ℝ) :=
  {x | ∀ i : Fin N, linDot (A i) x ≤ b i}

/-- Closed `m`-simplex spanned by `m + 1` vertices `v : Fin (m + 1) → Fin m → ℝ`. -/
public def simplexSet {m : ℕ} (v : Fin (m + 1) → Fin m → ℝ) : Set (Fin m → ℝ) :=
  {x | ∃ w : Fin (m + 1) → ℝ, (∀ j, 0 ≤ w j) ∧ (∑ j, w j = 1) ∧ x = ∑ j, w j • v j}

/-- Open `m`-simplex (strictly positive barycentric coordinates). -/
public def simplexOpen {m : ℕ} (v : Fin (m + 1) → Fin m → ℝ) : Set (Fin m → ℝ) :=
  {x | ∃ w : Fin (m + 1) → ℝ, (∀ j, 0 < w j) ∧ (∑ j, w j = 1) ∧ x = ∑ j, w j • v j}

/-- `m × m` edge-difference matrix `(v j.succ - v 0)` of a simplex `v`. -/
public def simplexEdgeMat {m : ℕ} (v : Fin (m + 1) → Fin m → ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun r j => v j.succ r - v 0 r

lemma simplexOpen_subset_simplexSet {m : ℕ} (v : Fin (m + 1) → Fin m → ℝ) :
    simplexOpen v ⊆ simplexSet v := by
  rintro x ⟨w, hw, hsum, rfl⟩
  exact ⟨w, fun j => (hw j).le, hsum, rfl⟩

/-- Affine combination of points in `polySet A b` lies in `polySet A b`. -/
lemma convex_polySet {m N : ℕ} {A : Fin N → Fin m → ℝ} {b : Fin N → ℝ}
    {ι : Type*} (s : Finset ι) {w : ι → ℝ} {v : ι → Fin m → ℝ}
    (hw : ∀ j ∈ s, 0 ≤ w j) (hsum : ∑ j ∈ s, w j = 1) (hv : ∀ j ∈ s, v j ∈ polySet A b) :
    (∑ j ∈ s, w j • v j) ∈ polySet A b := by
  intro i
  rw [linDot_sum]
  calc ∑ j ∈ s, linDot (A i) (w j • v j)
      = ∑ j ∈ s, w j * linDot (A i) (v j) :=
        Finset.sum_congr rfl fun j _ => linDot_smul _ _ _
    _ ≤ ∑ j ∈ s, w j * b i :=
        Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (hv j hj i) (hw j hj)
    _ = (∑ j ∈ s, w j) * b i := (Finset.sum_mul _ _ _).symm
    _ = b i := by rw [hsum, one_mul]

/-- The boundary `simplexSet v \ simplexOpen v` of a nondegenerate simplex has measure zero. -/
public lemma volume_simplexSet_diff_open {m : ℕ} {v : Fin (m + 1) → Fin m → ℝ}
    (hdet : (simplexEdgeMat v).det ≠ 0) :
    volume (simplexSet v \ simplexOpen v) = 0 := by
  by_cases hm : m = 0
  · subst hm
    have hempty : simplexSet v \ simplexOpen v = ∅ := by
      ext x
      simp only [Set.mem_sdiff, Set.mem_empty_iff_false, iff_false, not_and, not_not]
      intro _
      refine ⟨fun _ => 1, fun _ => by norm_num, by simp, ?_⟩
      ext r; exact Fin.elim0 r
    rw [hempty, measure_empty]
  let M := simplexEdgeMat v
  have hM_unit : IsUnit M.det := isUnit_iff_ne_zero.mpr hdet
  let Minv := M⁻¹
  have hMinvM : Minv * M = 1 := Matrix.nonsing_inv_mul M hM_unit
  -- For any `x = ∑ w_j • v_j` with `∑ w_j = 1`, `x - v 0 = M.mulVec (fun j => w j.succ)`.
  have hrecover : ∀ (w : Fin (m + 1) → ℝ), (∑ j, w j = 1) →
      Minv.mulVec ((∑ j, w j • v j) - v 0) = fun j : Fin m => w j.succ := by
    intro w hsum
    have hdiff : (∑ j, w j • v j) - v 0 = M.mulVec (fun j : Fin m => w j.succ) := by
      ext r
      have hw0 : w 0 = 1 - ∑ j : Fin m, w j.succ := by
        rw [Fin.sum_univ_succ] at hsum; linarith
      have hL : (∑ j, w j • v j) r = w 0 * v 0 r + ∑ j : Fin m, w j.succ * v j.succ r := by
        rw [Finset.sum_apply, Fin.sum_univ_succ]
        simp only [Pi.smul_apply, smul_eq_mul]
      have hR : M.mulVec (fun j : Fin m => w j.succ) r =
          ∑ j : Fin m, (v j.succ r - v 0 r) * w j.succ := by
        simp only [Matrix.mulVec, dotProduct, M, simplexEdgeMat, Matrix.of_apply]
      have hR' : ∑ j : Fin m, (v j.succ r - v 0 r) * w j.succ =
          ∑ j : Fin m, w j.succ * v j.succ r - (∑ j : Fin m, w j.succ) * v 0 r := by
        rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun j _ => by ring
      rw [Pi.sub_apply, hL, hR, hR', hw0]
      ring
    rw [hdiff, Matrix.mulVec_mulVec, hMinvM, Matrix.one_mulVec]
  -- Each face `{w_j = 0}` is a proper affine hyperplane in `Fin m → ℝ`.
  have hrow_ne : ∀ j : Fin m, (fun r : Fin m => Minv j r) ≠ 0 := by
    intro j h0
    have hdiag : (Minv * M) j j = 1 := by rw [hMinvM]; simp
    rw [Matrix.mul_apply] at hdiag
    have hsum0 : ∑ r : Fin m, Minv j r * M r j = 0 :=
      Finset.sum_eq_zero fun r _ => by
        have hr : Minv j r = 0 := congrFun h0 r
        rw [hr, zero_mul]
    linarith
  have hsumrow_ne : (fun r : Fin m => ∑ j : Fin m, Minv j r) ≠ 0 := by
    intro h0
    have j0 : Fin m := ⟨0, Nat.pos_of_ne_zero hm⟩
    have h1 : ∑ j : Fin m, (Minv * M) j j0 = 1 := by
      rw [hMinvM]
      rw [Finset.sum_eq_single j0]
      · simp
      · intro j _ hj; simp [Matrix.one_apply_ne hj]
      · intro hj; exact False.elim (hj (Finset.mem_univ _))
    have h2 : ∑ j : Fin m, (Minv * M) j j0 =
        ∑ r : Fin m, (∑ j : Fin m, Minv j r) * M r j0 := by
      simp_rw [Matrix.mul_apply, Finset.sum_mul]
      exact Finset.sum_comm
    rw [h2] at h1
    have h3 : ∑ r : Fin m, (∑ j : Fin m, Minv j r) * M r j0 = 0 :=
      Finset.sum_eq_zero fun r _ => by
        have hr : ∑ j : Fin m, Minv j r = 0 := congrFun h0 r
        rw [hr, zero_mul]
    linarith
  have hsub : simplexSet v \ simplexOpen v ⊆
      {x : Fin m → ℝ | linDot (fun r => ∑ j : Fin m, Minv j r) x =
        1 + linDot (fun r => ∑ j : Fin m, Minv j r) (v 0)} ∪
      ⋃ j : Fin m, {x : Fin m → ℝ | linDot (fun r => Minv j r) x =
        linDot (fun r => Minv j r) (v 0)} := by
    rintro x ⟨⟨w, hw, hsum, rfl⟩, hnot⟩
    have hex0 : ∃ j : Fin (m + 1), w j = 0 := by
      by_contra hall; push Not at hall
      exact hnot ⟨w, fun j => lt_of_le_of_ne (hw j) (Ne.symm (hall j)), hsum, rfl⟩
    have hrec := hrecover w hsum
    obtain ⟨j, hj0⟩ := hex0
    refine Fin.cases ?_ (fun k => ?_) j hj0
    · intro hw0
      left
      simp only [Set.mem_ofPred_eq]
      have hsum_succ : ∑ k : Fin m, w k.succ = 1 := by
        rw [Fin.sum_univ_succ] at hsum; linarith
      have h1 : ∑ k : Fin m, Minv.mulVec ((∑ l, w l • v l) - v 0) k = 1 := by
        simp_rw [hrec]; exact hsum_succ
      have h2 : ∑ k : Fin m, Minv.mulVec ((∑ l, w l • v l) - v 0) k =
          linDot (fun r => ∑ k : Fin m, Minv k r) (∑ l, w l • v l) -
          linDot (fun r => ∑ k : Fin m, Minv k r) (v 0) := by
        rw [← linDot_sub]
        simp only [Matrix.mulVec, dotProduct, linDot, Finset.sum_mul]
        exact Finset.sum_comm
      linarith
    · intro hwk
      right
      refine Set.mem_iUnion.mpr ⟨k, ?_⟩
      simp only [Set.mem_ofPred_eq]
      have h1 : Minv.mulVec ((∑ l, w l • v l) - v 0) k = 0 := by
        rw [hrec]; exact hwk
      have h2 : Minv.mulVec ((∑ l, w l • v l) - v 0) k =
          linDot (fun r => Minv k r) (∑ l, w l • v l) -
          linDot (fun r => Minv k r) (v 0) := by
        rw [← linDot_sub]; rfl
      linarith
  exact measure_mono_null hsub (measure_union_null (volume_hyperplane_eq_zero hsumrow_ne _)
    (measure_iUnion_null fun j => volume_hyperplane_eq_zero (hrow_ne j) _))

/-! ### Part 2: Hyperplane Parametrization & Cone-over-Subhyperplane Lemma -/

/-- Parametrize the hyperplane `{x : Fin (m + 1) → ℝ | linDot a x = c}` given `a r0 ≠ 0`. -/
noncomputable def hyperParam {m : ℕ} (a : Fin (m + 1) → ℝ) (c : ℝ) (r0 : Fin (m + 1))
    (y : Fin m → ℝ) : Fin (m + 1) → ℝ :=
  Fin.insertNth r0 ((c - ∑ j : Fin m, a (r0.succAbove j) * y j) / a r0) y

/-- Linear part of `hyperParam a c r0`. -/
noncomputable def hyperLin {m : ℕ} (a : Fin (m + 1) → ℝ) (r0 : Fin (m + 1)) :
    (Fin m → ℝ) →ₗ[ℝ] (Fin (m + 1) → ℝ) where
  toFun y := Fin.insertNth r0 (-(∑ j : Fin m, a (r0.succAbove j) * y j) / a r0) y
  map_add' y1 y2 := by
    ext r
    refine Fin.succAboveCases r0 ?_ (fun j => ?_) r
    · simp only [Fin.insertNth_apply_same, Pi.add_apply, mul_add, Finset.sum_add_distrib]
      ring
    · simp only [Fin.insertNth_apply_succAbove, Pi.add_apply]
  map_smul' s y := by
    ext r
    refine Fin.succAboveCases r0 ?_ (fun j => ?_) r
    · simp only [Fin.insertNth_apply_same, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
      have h : ∑ j : Fin m, a (r0.succAbove j) * (s * y j) =
          s * ∑ j : Fin m, a (r0.succAbove j) * y j := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
      rw [h]; ring
    · simp only [Fin.insertNth_apply_succAbove, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]

lemma hyperParam_eq_add_lin {m : ℕ} (a : Fin (m + 1) → ℝ) (c : ℝ) (r0 : Fin (m + 1))
    (y : Fin m → ℝ) :
    hyperParam a c r0 y = hyperParam a c r0 0 + hyperLin a r0 y := by
  ext r
  refine Fin.succAboveCases r0 ?_ (fun j => ?_) r
  · simp only [hyperParam, hyperLin, LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply,
      Fin.insertNth_apply_same, Pi.zero_apply, mul_zero, Finset.sum_const_zero, sub_zero]
    ring
  · simp [hyperParam, hyperLin]

lemma hyperParam_succAbove {m : ℕ} (a : Fin (m + 1) → ℝ) (c : ℝ) (r0 : Fin (m + 1))
    (y : Fin m → ℝ) (j : Fin m) :
    hyperParam a c r0 y (r0.succAbove j) = y j := by
  simp [hyperParam]

lemma hyperParam_injective {m : ℕ} (a : Fin (m + 1) → ℝ) (c : ℝ) (r0 : Fin (m + 1)) :
    Function.Injective (hyperParam a c r0) := by
  intro y1 y2 h
  ext j
  have := congrFun h (r0.succAbove j)
  simpa [hyperParam_succAbove] using this

lemma hyperLin_injective {m : ℕ} (a : Fin (m + 1) → ℝ) (r0 : Fin (m + 1)) :
    Function.Injective (hyperLin a r0) := by
  intro y1 y2 h
  ext j
  have := congrFun h (r0.succAbove j)
  simpa [hyperLin] using this

lemma linDot_hyperParam_self {m : ℕ} {a : Fin (m + 1) → ℝ} (c : ℝ) {r0 : Fin (m + 1)}
    (hr0 : a r0 ≠ 0) (y : Fin m → ℝ) :
    linDot a (hyperParam a c r0 y) = c := by
  unfold linDot
  rw [Fin.sum_univ_succAbove _ r0]
  simp only [hyperParam, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
  field_simp [hr0]
  ring

lemma hyperParam_mem_surj {m : ℕ} {a : Fin (m + 1) → ℝ} {c : ℝ} {r0 : Fin (m + 1)}
    (hr0 : a r0 ≠ 0) {x : Fin (m + 1) → ℝ} (hx : linDot a x = c) :
    hyperParam a c r0 (fun j => x (r0.succAbove j)) = x := by
  ext r
  refine Fin.succAboveCases r0 ?_ (fun j => ?_) r
  · simp only [hyperParam, Fin.insertNth_apply_same]
    unfold linDot at hx
    rw [Fin.sum_univ_succAbove _ r0] at hx
    have h1 : a r0 * x r0 = c - ∑ j : Fin m, a (r0.succAbove j) * x (r0.succAbove j) := by linarith
    rw [← h1]
    field_simp [hr0]
  · simp [hyperParam]

/-- Pullback of an affine functional `x ↦ linDot a' x` along `hyperParam a c r0`:
`linDot a' (hyperParam a c r0 y) = linDot (pullVec a r0 a') y + (a' r0 * c / a r0)`. -/
noncomputable def pullVec {m : ℕ} (a : Fin (m + 1) → ℝ) (r0 : Fin (m + 1)) (a' : Fin (m + 1) → ℝ) :
    Fin m → ℝ :=
  fun j => a' (r0.succAbove j) - (a' r0 / a r0) * a (r0.succAbove j)

lemma linDot_hyperParam {m : ℕ} {a : Fin (m + 1) → ℝ} (c : ℝ) {r0 : Fin (m + 1)}
    (hr0 : a r0 ≠ 0) (a' : Fin (m + 1) → ℝ) (y : Fin m → ℝ) :
    linDot a' (hyperParam a c r0 y) =
      linDot (pullVec a r0 a') y + a' r0 * c / a r0 := by
  unfold linDot pullVec
  rw [Fin.sum_univ_succAbove _ r0]
  simp only [hyperParam, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove,
    sub_mul, Finset.sum_sub_distrib]
  have hsum : ∑ j : Fin m, a' r0 / a r0 * a (r0.succAbove j) * y j =
      (a' r0 / a r0) * ∑ j : Fin m, a (r0.succAbove j) * y j := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
  rw [hsum]
  field_simp [hr0]
  ring

/-- Affine combination preserved by `hyperParam`. -/
lemma hyperParam_affine_sum {m : ℕ} {a : Fin (m + 1) → ℝ} {c : ℝ} {r0 : Fin (m + 1)}
    {ι : Type*} (s : Finset ι) {w : ι → ℝ} {u : ι → Fin m → ℝ}
    (hsum : ∑ j ∈ s, w j = 1) :
    hyperParam a c r0 (∑ j ∈ s, w j • u j) = ∑ j ∈ s, w j • hyperParam a c r0 (u j) := by
  have hlin : hyperLin a r0 (∑ j ∈ s, w j • u j) = ∑ j ∈ s, w j • hyperLin a r0 (u j) := by
    rw [map_sum]; refine Finset.sum_congr rfl fun j _ => map_smul _ _ _
  rw [hyperParam_eq_add_lin, hlin]
  simp_rw [hyperParam_eq_add_lin a c r0 (u _), smul_add, Finset.sum_add_distrib, ← Finset.sum_smul,
    hsum, one_smul]

/-- **Cone-over-Subhyperplane Lemma:** If `linDot a x0 < c` (`a r0 ≠ 0`) and `h1 ≠ 0` defines a
proper hyperplane `{y : linDot h1 y = h2}` inside `H = {x : linDot a x = c}`, then there exists
a proper hyperplane `{z : linDot g1 z = g2}` (`g1 ≠ 0`) in `Fin (m + 1) → ℝ` containing every
convex combination `(1 - λ) • x0 + λ • hyperParam a c r0 y` with `linDot h1 y = h2`. -/
lemma cone_over_subhyperplane {m : ℕ} {a : Fin (m + 1) → ℝ} {c : ℝ} {r0 : Fin (m + 1)}
    (hr0 : a r0 ≠ 0) {x0 : Fin (m + 1) → ℝ} (hx0 : linDot a x0 < c)
    {h1 : Fin m → ℝ} (hh1 : h1 ≠ 0) (h2 : ℝ) :
    ∃ (g1 : Fin (m + 1) → ℝ) (g2 : ℝ), g1 ≠ 0 ∧
      ∀ (lam : ℝ) (y : Fin m → ℝ), linDot h1 y = h2 →
        linDot g1 ((1 - lam) • x0 + lam • hyperParam a c r0 y) = g2 := by
  -- Lift `h1 : Fin m → ℝ` to `H1 : Fin (m + 1) → ℝ` by inserting `0` at `r0`.
  let H1 : Fin (m + 1) → ℝ := Fin.insertNth r0 0 h1
  have hH1_param : ∀ y : Fin m → ℝ, linDot H1 (hyperParam a c r0 y) = linDot h1 y := fun y => by
    unfold linDot
    rw [Fin.sum_univ_succAbove _ r0]
    simp [H1, hyperParam]
  let f1_0 : ℝ := c - linDot a x0
  let f2_0 : ℝ := h2 - linDot H1 x0
  have hf1_pos : 0 < f1_0 := sub_pos.mpr hx0
  let g1 : Fin (m + 1) → ℝ := fun r => f1_0 * H1 r - f2_0 * a r
  let g2 : ℝ := f1_0 * h2 - f2_0 * c
  have hg1_ne : g1 ≠ 0 := by
    intro hg0
    have ⟨j0, hj0⟩ : ∃ j0 : Fin m, h1 j0 ≠ 0 := by
      by_contra hall; push Not at hall; exact hh1 (funext hall)
    -- Compute `linDot g1 (hyperLin a r0 (Pi.single j0 1)) = f1_0 * h1 j0 ≠ 0`:
    have ha_lin : linDot a (hyperLin a r0 (Pi.single j0 1)) = 0 := by
      have h1 := linDot_hyperParam_self c hr0 (Pi.single j0 1)
      have h2 := linDot_hyperParam_self c hr0 0
      rw [hyperParam_eq_add_lin, linDot_add] at h1
      linarith
    have hH1_lin : linDot H1 (hyperLin a r0 (Pi.single j0 1)) = h1 j0 := by
      have hp1 := hH1_param (Pi.single j0 1)
      have hp2 := hH1_param 0
      rw [hyperParam_eq_add_lin, linDot_add] at hp1
      rw [linDot_zero_right] at hp2
      have hsing : linDot h1 (Pi.single j0 1) = h1 j0 := by
        unfold linDot
        rw [Finset.sum_eq_single j0]
        · simp
        · intro j _ hj; simp [Pi.single_eq_of_ne hj]
        · intro hj; exact False.elim (hj (Finset.mem_univ _))
      linarith
    have hdot_g : linDot g1 (hyperLin a r0 (Pi.single j0 1)) =
        f1_0 * linDot H1 (hyperLin a r0 (Pi.single j0 1)) -
        f2_0 * linDot a (hyperLin a r0 (Pi.single j0 1)) := by
      simp only [linDot, g1, sub_mul, mul_assoc, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hzero : linDot g1 (hyperLin a r0 (Pi.single j0 1)) = 0 := by
      rw [hg0]; simp [linDot]
    rw [hdot_g, ha_lin, hH1_lin, mul_zero, sub_zero] at hzero
    exact mul_ne_zero hf1_pos.ne' hj0 hzero
  refine ⟨g1, g2, hg1_ne, fun lam y hy => ?_⟩
  have hdot_eval : ∀ z : Fin (m + 1) → ℝ, linDot g1 z = f1_0 * linDot H1 z - f2_0 * linDot a z :=
    fun z => by
      simp only [linDot, g1, sub_mul, mul_assoc, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [linDot_add, linDot_smul, linDot_smul, hdot_eval x0, hdot_eval (hyperParam a c r0 y),
    hH1_param y, hy, linDot_hyperParam_self c hr0 y]
  simp only [f1_0, f2_0, g2]
  ring

/-! ### Part 3: Cone Simplex Construction and Determinant Nonvanishing -/

/-- Cone an `m`-simplex `u` on `H = {linDot a x = c}` to apex `x0` to form an `(m+1)`-simplex. -/
noncomputable def coneSimplex {m : ℕ} (x0 : Fin (m + 1) → ℝ) (a : Fin (m + 1) → ℝ) (c : ℝ) (r0 : Fin (m + 1))
    (u : Fin (m + 1) → Fin m → ℝ) : Fin (m + 2) → Fin (m + 1) → ℝ :=
  Fin.cons x0 (fun j => hyperParam a c r0 (u j))

/-- `coneSimplex` has nonzero edge-difference determinant whenever `u` does and `linDot a x0 < c`. -/
lemma coneSimplex_det_ne_zero {m : ℕ} {x0 : Fin (m + 1) → ℝ} {a : Fin (m + 1) → ℝ} {c : ℝ}
    {r0 : Fin (m + 1)} (hr0 : a r0 ≠ 0) (hx0 : linDot a x0 < c)
    {u : Fin (m + 1) → Fin m → ℝ} (hdet : (simplexEdgeMat u).det ≠ 0) :
    (simplexEdgeMat (coneSimplex x0 a c r0 u)).det ≠ 0 := by
  -- A square matrix has `det = 0` iff some `w ≠ 0` has `M.mulVec w = 0`.
  intro hdet0
  obtain ⟨w, hw_ne, hw0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
  have hvec : ∑ j : Fin (m + 1), w j • (hyperParam a c r0 (u j) - x0) = 0 := by
    ext r
    have hr := congrFun hw0 r
    simp only [Matrix.mulVec, dotProduct, simplexEdgeMat, Matrix.of_apply, coneSimplex,
      Fin.cons_succ, Fin.cons_zero, Pi.zero_apply] at hr
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Pi.zero_apply]
    linarith [show (∑ j : Fin (m + 1), w j * (hyperParam a c r0 (u j) r - x0 r)) =
      ∑ j : Fin (m + 1), (hyperParam a c r0 (u j) r - x0 r) * w j from
      Finset.sum_congr rfl fun _ _ => mul_comm _ _]
  -- Apply `linDot a` to `hvec` to deduce `∑ j, w j = 0`.
  have hsum_w : ∑ j : Fin (m + 1), w j = 0 := by
    have hdot := congrArg (linDot a) hvec
    rw [linDot_sum, linDot_zero_right] at hdot
    have hterm : ∀ j : Fin (m + 1), linDot a (w j • (hyperParam a c r0 (u j) - x0)) =
        w j * (c - linDot a x0) := fun j => by
      rw [linDot_smul, linDot_sub, linDot_hyperParam_self c hr0 (u j)]
    simp_rw [hterm, ← Finset.sum_mul] at hdot
    exact (mul_eq_zero.mp hdot).resolve_right (sub_pos.mpr hx0).ne'
  -- Now `∑ j, w j • hyperParam a c r0 (u j) = 0`, so `∑_{k : Fin m} w k.succ • (u k.succ - u 0) = 0`.
  have hvec2 : ∑ j : Fin (m + 1), w j • hyperParam a c r0 (u j) = 0 := by
    simp_rw [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hsum_w, zero_smul, sub_zero] at hvec
    exact hvec
  have hw0_eq : w 0 = -∑ k : Fin m, w k.succ := by
    rw [Fin.sum_univ_succ] at hsum_w; linarith
  have hlin_zero : hyperLin a r0 (∑ k : Fin m, w k.succ • (u k.succ - u 0)) = 0 := by
    rw [map_sum]
    simp_rw [map_smul, map_sub]
    have hrew : ∀ k : Fin m, hyperLin a r0 (u k.succ) - hyperLin a r0 (u 0) =
        hyperParam a c r0 (u k.succ) - hyperParam a c r0 (u 0) := fun k => by
      rw [hyperParam_eq_add_lin a c r0 (u k.succ), hyperParam_eq_add_lin a c r0 (u 0)]
      abel
    simp_rw [hrew, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul]
    rw [Fin.sum_univ_succ] at hvec2
    rw [hw0_eq, neg_smul] at hvec2
    simpa [sub_eq_add_neg, add_comm] using hvec2
  have hu_zero : ∑ k : Fin m, w k.succ • (u k.succ - u 0) = 0 :=
    hyperLin_injective a r0 (by rw [hlin_zero, map_zero])
  have hM_mul : (simplexEdgeMat u).mulVec (fun k : Fin m => w k.succ) = 0 := by
    ext r
    have hr := congrFun hu_zero r
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Pi.zero_apply] at hr
    simp only [Matrix.mulVec, dotProduct, simplexEdgeMat, Matrix.of_apply, Pi.zero_apply]
    linarith [show (∑ k : Fin m, (u k.succ r - u 0 r) * w k.succ) =
      ∑ k : Fin m, w k.succ * (u k.succ r - u 0 r) from
      Finset.sum_congr rfl fun _ _ => mul_comm _ _]
  have hw_succ : (fun k : Fin m => w k.succ) = 0 := by
    by_contra hne
    exact hdet (Matrix.exists_mulVec_eq_zero_iff.mp ⟨fun k => w k.succ, hne, hM_mul⟩)
  have hw_all0 : w = 0 := by
    ext j
    refine Fin.cases ?_ (fun k => congrFun hw_succ k) j
    have : ∑ k : Fin m, w k.succ = 0 :=
      Finset.sum_eq_zero fun k _ => congrFun hw_succ k
    rw [hw0_eq, this, neg_zero]
    rfl
  exact hw_ne hw_all0

/-- Characterization of `simplexOpen (coneSimplex x0 a c r0 u)`. -/
lemma mem_simplexOpen_coneSimplex {m : ℕ} {x0 : Fin (m + 1) → ℝ} {a : Fin (m + 1) → ℝ} {c : ℝ}
    {r0 : Fin (m + 1)} {u : Fin (m + 1) → Fin m → ℝ} {x : Fin (m + 1) → ℝ}
    (hx : x ∈ simplexOpen (coneSimplex x0 a c r0 u)) :
    ∃ (lam : ℝ) (y : Fin m → ℝ), 0 < lam ∧ lam < 1 ∧ y ∈ simplexOpen u ∧
      x = (1 - lam) • x0 + lam • hyperParam a c r0 y := by
  obtain ⟨w, hw, hsum, rfl⟩ := hx
  let lam : ℝ := ∑ j : Fin (m + 1), w j.succ
  have hw0 : 0 < w 0 := hw 0
  have hsum_split : w 0 + lam = 1 := by
    rw [Fin.sum_univ_succ] at hsum; exact hsum
  have hlam_pos : 0 < lam := by
    have h0 : 0 < w (0 : Fin (m + 1)).succ := hw _
    have hle : w (0 : Fin (m + 1)).succ ≤ lam :=
      Finset.single_le_sum (fun j _ => (hw j.succ).le) (Finset.mem_univ (0 : Fin (m + 1)))
    linarith
  have hlam_lt1 : lam < 1 := by linarith
  let w' : Fin (m + 1) → ℝ := fun j => w j.succ / lam
  have hw'_pos : ∀ j, 0 < w' j := fun j => div_pos (hw j.succ) hlam_pos
  have hw'_sum : ∑ j, w' j = 1 := by
    show ∑ j : Fin (m + 1), w j.succ / lam = 1
    rw [← Finset.sum_div]
    exact div_self hlam_pos.ne'
  let y : Fin m → ℝ := ∑ j : Fin (m + 1), w' j • u j
  refine ⟨lam, y, hlam_pos, hlam_lt1, ⟨w', hw'_pos, hw'_sum, rfl⟩, ?_⟩
  rw [Fin.sum_univ_succ]
  simp only [coneSimplex, Fin.cons_zero, Fin.cons_succ]
  rw [show w 0 = 1 - lam by linarith]
  congr 1
  rw [hyperParam_affine_sum Finset.univ hw'_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [smul_smul, mul_div_cancel₀ _ hlam_pos.ne']

/-- Membership in `simplexSet (coneSimplex x0 a c r0 u)` from `lam ∈ [0, 1]` and `y ∈ simplexSet u`. -/
lemma mem_simplexSet_coneSimplex_of {m : ℕ} {x0 : Fin (m + 1) → ℝ} {a : Fin (m + 1) → ℝ} {c : ℝ}
    {r0 : Fin (m + 1)} {u : Fin (m + 1) → Fin m → ℝ}
    {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    {y : Fin m → ℝ} (hy : y ∈ simplexSet u) :
    (1 - lam) • x0 + lam • hyperParam a c r0 y ∈ simplexSet (coneSimplex x0 a c r0 u) := by
  obtain ⟨w', hw', hw'_sum, rfl⟩ := hy
  refine ⟨Fin.cons (1 - lam) (fun j => lam * w' j), ?_, ?_, ?_⟩
  · intro j
    refine Fin.cases ?_ (fun k => ?_) j
    · simp only [Fin.cons_zero]; linarith
    · simp only [Fin.cons_succ]; exact mul_nonneg hlam0 (hw' k)
  · rw [Fin.sum_univ_succ]; simp only [Fin.cons_zero, Fin.cons_succ, ← Finset.mul_sum, hw'_sum]
    ring
  · rw [hyperParam_affine_sum Finset.univ hw'_sum, Finset.smul_sum]
    conv_rhs => rw [Fin.sum_univ_succ]
    simp only [coneSimplex, Fin.cons_zero, Fin.cons_succ]
    congr 1
    refine Finset.sum_congr rfl fun j _ => by rw [smul_smul]

/-! ### Part 4: Inductive Polytope Triangulation Theorem -/

/-- Every bounded H-polyhedron with a strict interior point decomposes into finitely many
nondegenerate simplices with pairwise disjoint open interiors covering the polyhedron up to a
finite union of proper affine hyperplanes. -/
public theorem exists_polytope_triangulation :
    ∀ (m : ℕ) {N : ℕ} (A : Fin N → Fin m → ℝ) (b : Fin N → ℝ),
      (∃ R : ℝ, ∀ x ∈ polySet A b, ∀ r : Fin m, |x r| ≤ R) →
      (∃ x0 : Fin m → ℝ, ∀ i : Fin N, linDot (A i) x0 < b i) →
      ∃ (L : List (Fin (m + 1) → Fin m → ℝ)) (Hbad : List ((Fin m → ℝ) × ℝ)),
        (∀ v ∈ L, ∀ j : Fin (m + 1), v j ∈ polySet A b) ∧
        (∀ v ∈ L, (simplexEdgeMat v).det ≠ 0) ∧
        (∀ p q : Fin L.length, p ≠ q → Disjoint (simplexOpen (L.get p)) (simplexOpen (L.get q))) ∧
        (∀ h ∈ Hbad, h.1 ≠ 0) ∧
        (polySet A b \ ⋃ v ∈ L, simplexSet v) ⊆ ⋃ h ∈ Hbad, {x | linDot h.1 x = h.2}
  | 0, N, A, b, _, ⟨x0, hx0⟩ => by
      refine ⟨[fun _ => x0], [], ?_, ?_, ?_, ?_, ?_⟩
      · intro v hv j
        simp only [List.mem_singleton] at hv
        subst hv
        intro i; exact (hx0 i).le
      · intro v hv
        simp only [List.mem_singleton] at hv
        subst hv
        simp [simplexEdgeMat]
      · intro p q hpq
        have hp : p.val < 1 := p.isLt
        have hq : q.val < 1 := q.isLt
        exact False.elim (hpq (Fin.ext (by omega)))
      · intro h hh; simp at hh
      · intro x ⟨_, hnot⟩
        exfalso
        refine hnot (Set.mem_iUnion₂.mpr ⟨fun _ => x0, List.mem_singleton_self _, ?_⟩)
        refine ⟨fun _ => 1, fun _ => zero_le_one, by simp, ?_⟩
        ext r; exact Fin.elim0 r
  | m + 1, N, A, b, ⟨R, hR⟩, ⟨x0, hx0⟩ => by
      classical
      -- For each `i : Fin N`, classify facet `F_i = {x ∈ P : linDot (A i) x = b i}`.
      -- A facet `i` is *canonical nondegenerate* if:
      -- (1) `A i ≠ 0` (pick coordinate `r0 i` with `A i (r0 i) ≠ 0`),
      -- (2) `i` is the first index whose hyperplane equals `H_i`,
      -- (3) `Q_i = φ_i ⁻¹' F_i` is nonempty AND every constraint `i'` that is tight on all of `Q_i`
      --     has zero pulled-back normal `pullVec (A i) r0 (A i') = 0` (i.e. `H_{i'} = H_i`).
      -- Define for each `i : Fin N` a canonical witness if `A i ≠ 0`:
      let hasNZ (i : Fin N) : Prop := A i ≠ 0
      -- For each `i`, define `coord i` when `A i ≠ 0`.
      have hcoord : ∀ i : Fin N, hasNZ i → ∃ r : Fin (m + 1), A i r ≠ 0 := fun i hi => by
        by_contra hall; push Not at hall; exact hi (funext hall)
      let r0_fn (i : Fin N) : Fin (m + 1) :=
        if h : hasNZ i then Classical.choose (hcoord i h) else 0
      have hr0_ne : ∀ {i : Fin N}, hasNZ i → A i (r0_fn i) ≠ 0 := fun {i} hi => by
        simp only [r0_fn, dif_pos hi]; exact Classical.choose_spec (hcoord i hi)
      let φ (i : Fin N) : (Fin m → ℝ) → (Fin (m + 1) → ℝ) :=
        hyperParam (A i) (b i) (r0_fn i)
      let Q (i : Fin N) : Set (Fin m → ℝ) := {y | φ i y ∈ polySet A b}
      -- Pulled-back constraints on `Fin m → ℝ` for facet `i`:
      let A' (i i' : Fin N) : Fin m → ℝ := pullVec (A i) (r0_fn i) (A i')
      let b' (i i' : Fin N) : ℝ := b i' - A i' (r0_fn i) * b i / A i (r0_fn i)
      have hQ_iff : ∀ {i : Fin N}, hasNZ i → ∀ y : Fin m → ℝ,
          y ∈ Q i ↔ ∀ i' : Fin N, linDot (A' i i') y ≤ b' i i' := fun {i} hi y => by
        simp only [Q, Set.mem_ofPred_eq, polySet, φ, A', b']
        refine forall_congr' fun i' => ?_
        rw [linDot_hyperParam (b i) (hr0_ne hi) (A i') y]
        constructor <;> intro h <;> linarith
      -- Strict constraints on `Q i`:
      let isStrict (i i' : Fin N) : Prop := ∃ y ∈ Q i, linDot (A' i i') y < b' i i'
      -- Facet `i` is nondegenerate iff `A i ≠ 0`, `Q i` is nonempty, and every non-strict constraint
      -- is constant on `H_i` (`A' i i' = 0`), AND `i` is the first index with `H_i`.
      let sameHyper (i i' : Fin N) : Prop :=
        hasNZ i ∧ hasNZ i' ∧ A' i i' = 0 ∧ b' i i' = 0
      let isGoodFacet (i : Fin N) : Prop :=
        hasNZ i ∧ (Q i).Nonempty ∧
        (∀ i' : Fin N, ¬ isStrict i i' → A' i i' = 0) ∧
        (∀ i' : Fin N, i'.val < i.val → ¬ sameHyper i i')
      -- For every good facet `i`, apply the induction hypothesis to `Q i`!
      have hgood_ih : ∀ i : Fin N, isGoodFacet i →
          ∃ (Li : List (Fin (m + 1) → Fin m → ℝ)) (Hi : List ((Fin m → ℝ) × ℝ)),
            (∀ u ∈ Li, ∀ j : Fin (m + 1), u j ∈ Q i) ∧
            (∀ u ∈ Li, (simplexEdgeMat u).det ≠ 0) ∧
            (∀ p q : Fin Li.length, p ≠ q →
              Disjoint (simplexOpen (Li.get p)) (simplexOpen (Li.get q))) ∧
            (∀ h ∈ Hi, h.1 ≠ 0) ∧
            (Q i \ ⋃ u ∈ Li, simplexSet u) ⊆ ⋃ h ∈ Hi, {y | linDot h.1 y = h.2} := by
        intro i ⟨hi_nz, ⟨y_base, hy_base⟩, hconst, _⟩
        -- Keep only the strict constraints `i'` with `isStrict i i'`; replace non-strict ones by
        -- the dummy strictly-satisfied constraint `(0, 1)`.
        let A_filt : Fin N → Fin m → ℝ := fun i' => if isStrict i i' then A' i i' else 0
        let b_filt : Fin N → ℝ := fun i' => if isStrict i i' then b' i i' else 1
        have hpoly_eq : polySet A_filt b_filt = Q i := by
          ext y
          rw [hQ_iff hi_nz y]
          simp only [polySet, Set.mem_ofPred_eq, A_filt, b_filt]
          constructor
          · intro hy i'
            by_cases hs : isStrict i i'
            · simpa [hs] using hy i'
            · have hA0 : A' i i' = 0 := hconst i' hs
              have hbase := (hQ_iff hi_nz y_base).mp hy_base i'
              rw [hA0, linDot] at hbase ⊢
              simpa using hbase
          · intro hy i'
            split_ifs with hs
            · exact hy i'
            · simp [linDot]
        have hbdd : ∃ R' : ℝ, ∀ y ∈ polySet A_filt b_filt, ∀ r : Fin m, |y r| ≤ R' := by
          refine ⟨R, fun y hy r => ?_⟩
          rw [hpoly_eq] at hy
          have := hR (φ i y) hy ((r0_fn i).succAbove r)
          simpa [φ, hyperParam_succAbove] using this
        have hint : ∃ y0 : Fin m → ℝ, ∀ i' : Fin N, linDot (A_filt i') y0 < b_filt i' := by
          let S_str : Finset (Fin N) := Finset.univ.filter (fun i' => isStrict i i')
          by_cases hS : S_str.Nonempty
          · let wit : Fin N → Fin m → ℝ := fun i' =>
              if h : isStrict i i' then Classical.choose h else y_base
            have hwit_mem : ∀ i' ∈ S_str, wit i' ∈ Q i := fun i' hi' => by
              have hs : isStrict i i' := (Finset.mem_filter.mp hi').2
              simp only [wit, dif_pos hs]
              exact (Classical.choose_spec hs).1
            have hwit_lt : ∀ i' ∈ S_str, linDot (A' i i') (wit i') < b' i i' := fun i' hi' => by
              have hs : isStrict i i' := (Finset.mem_filter.mp hi').2
              simp only [wit, dif_pos hs]
              exact (Classical.choose_spec hs).2
            let c_wt : ℝ := (S_str.card : ℝ)⁻¹
            have hc_pos : 0 < c_wt := inv_pos.mpr (Nat.cast_pos.mpr hS.card_pos)
            let y0 : Fin m → ℝ := ∑ i' ∈ S_str, c_wt • wit i'
            refine ⟨y0, fun i' => ?_⟩
            simp only [A_filt, b_filt]
            split_ifs with hs
            · have hi'_mem : i' ∈ S_str := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs⟩
              rw [linDot_sum]
              have hle : ∀ j ∈ S_str, linDot (A' i i') (c_wt • wit j) ≤ c_wt * b' i i' := fun j hj => by
                rw [linDot_smul]
                exact mul_le_mul_of_nonneg_left ((hQ_iff hi_nz (wit j)).mp (hwit_mem j hj) i') hc_pos.le
              have hlt : linDot (A' i i') (c_wt • wit i') < c_wt * b' i i' := by
                rw [linDot_smul]
                exact mul_lt_mul_of_pos_left (hwit_lt i' hi'_mem) hc_pos
              calc ∑ j ∈ S_str, linDot (A' i i') (c_wt • wit j)
                  < ∑ _j ∈ S_str, c_wt * b' i i' :=
                    Finset.sum_lt_sum hle ⟨i', hi'_mem, hlt⟩
                _ = (S_str.card : ℝ) * (c_wt * b' i i') := by simp
                _ = b' i i' := by
                    simp only [c_wt]
                    field_simp [(Nat.cast_pos.mpr hS.card_pos).ne']
            · simp [linDot]
          · rw [Finset.not_nonempty_iff_eq_empty] at hS
            refine ⟨y_base, fun i' => ?_⟩
            simp only [A_filt, b_filt]
            have hns : ¬ isStrict i i' := fun hs => by
              have : i' ∈ S_str := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs⟩
              rw [hS] at this; exact Finset.notMem_empty _ this
            simp [hns, linDot]
        obtain ⟨Li, Hi, h1, h2, h3, h4, h5⟩ :=
          exists_polytope_triangulation m A_filt b_filt hbdd hint
        rw [hpoly_eq] at h1 h5
        exact ⟨Li, Hi, h1, h2, h3, h4, h5⟩
      -- Choose `Li`, `Hi` for each good facet `i`.
      let Li_fn (i : Fin N) : List (Fin (m + 1) → Fin m → ℝ) :=
        if h : isGoodFacet i then Classical.choose (hgood_ih i h) else []
      let Hi_fn (i : Fin N) : List ((Fin m → ℝ) × ℝ) :=
        if h : isGoodFacet i then Classical.choose (Classical.choose_spec (hgood_ih i h)) else []
      have hLi_spec : ∀ i (hi : isGoodFacet i),
          (∀ u ∈ Li_fn i, ∀ j, u j ∈ Q i) ∧
          (∀ u ∈ Li_fn i, (simplexEdgeMat u).det ≠ 0) ∧
          (∀ p q : Fin (Li_fn i).length, p ≠ q →
            Disjoint (simplexOpen ((Li_fn i).get p)) (simplexOpen ((Li_fn i).get q))) ∧
          (∀ h ∈ Hi_fn i, h.1 ≠ 0) ∧
          (Q i \ ⋃ u ∈ Li_fn i, simplexSet u) ⊆ ⋃ h ∈ Hi_fn i, {y | linDot h.1 y = h.2} := by
        intro i hi
        have hLe : Li_fn i = Classical.choose (hgood_ih i hi) := dif_pos hi
        have hHe : Hi_fn i = Classical.choose (Classical.choose_spec (hgood_ih i hi)) :=
          dif_pos hi
        rw [hLe, hHe]
        exact Classical.choose_spec (Classical.choose_spec (hgood_ih i hi))
      -- Build the lifted cone simplices for each facet `i`, tagged by `i` so we track provenance.
      let taggedL : List (Fin N × (Fin (m + 2) → Fin (m + 1) → ℝ)) :=
        (List.finRange N).flatMap fun i =>
          (Li_fn i).map fun u => (i, coneSimplex x0 (A i) (b i) (r0_fn i) u)
      let L : List (Fin (m + 2) → Fin (m + 1) → ℝ) := taggedL.map Prod.snd
      -- Build `Hbad`:
      -- (a) One hyperplane through `x0`: `(Pi.single 0 1, x0 0)`.
      -- (b) For every good facet `i` and every bad subhyperplane `h ∈ Hi_fn i`, its cone lift.
      -- (c) For every facet `i` with `A i ≠ 0` and every `i'` with `A' i i' ≠ 0`, the cone lift of
      --     `{y | linDot (A' i i') y = b' i i'}` (covers every degenerate facet `F_i`!).
      let H_x0 : List ((Fin (m + 1) → ℝ) × ℝ) := [(Pi.single 0 1, x0 0)]
      let H_sub : List ((Fin (m + 1) → ℝ) × ℝ) :=
        (List.finRange N).flatMap fun i =>
          if hi : isGoodFacet i then
            (Hi_fn i).attach.map fun ⟨h, hh⟩ =>
              let hne := (hLi_spec i hi).2.2.2.1 h hh
              let hex := cone_over_subhyperplane (hr0_ne hi.1) (hx0 i) hne h.2
              (Classical.choose hex, Classical.choose (Classical.choose_spec hex))
          else []
      let H_deg : List ((Fin (m + 1) → ℝ) × ℝ) :=
        (List.finRange N).flatMap fun i =>
          if hi : hasNZ i then
            (List.finRange N).flatMap fun i' =>
              if hne : A' i i' ≠ 0 then
                let hex := cone_over_subhyperplane (hr0_ne hi) (hx0 i) hne (b' i i')
                [(Classical.choose hex, Classical.choose (Classical.choose_spec hex))]
              else []
          else []
      let Hbad : List ((Fin (m + 1) → ℝ) × ℝ) := H_x0 ++ H_sub ++ H_deg
      refine ⟨L, Hbad, ?_, ?_, ?_, ?_, ?_⟩
      · -- (1) All vertices lie in `polySet A b`.
        intro v hv j
        simp only [L, taggedL, List.mem_map, List.mem_flatMap, List.mem_finRange, true_and] at hv
        rcases hv with ⟨⟨i, _⟩, ⟨i2, u, hu, hpair⟩, rfl⟩
        have hpair' : i2 = i ∧ coneSimplex x0 (A i2) (b i2) (r0_fn i2) u = _ :=
          Prod.mk.inj hpair
        have hi_good : isGoodFacet i2 := by
          by_contra hng; simp only [Li_fn, dif_neg hng, List.not_mem_nil] at hu
        rw [← hpair'.2]
        refine Fin.cases ?_ (fun k => ?_) j
        · intro i'; exact (hx0 i').le
        · exact (hLi_spec i2 hi_good).1 u hu k
      · -- (2) Every simplex in `L` has `det ≠ 0`.
        intro v hv
        simp only [L, taggedL, List.mem_map, List.mem_flatMap, List.mem_finRange, true_and] at hv
        rcases hv with ⟨⟨i, _⟩, ⟨i2, u, hu, hpair⟩, rfl⟩
        have hpair' := Prod.mk.inj hpair
        have hi_good : isGoodFacet i2 := by
          by_contra hng; simp only [Li_fn, dif_neg hng, List.not_mem_nil] at hu
        rw [← hpair'.2]
        exact coneSimplex_det_ne_zero (hr0_ne hi_good.1) (hx0 i2) ((hLi_spec i2 hi_good).2.1 u hu)
      · -- (3) Pairwise disjoint open simplices!
        -- Prove directly on `L` by checking the index pair `(p, q)` in the flatMap.
        have hdisj_list : List.Pairwise (fun v1 v2 => Disjoint (simplexOpen v1) (simplexOpen v2)) L := by
          -- Equiv: `taggedL` is `List.Pairwise` for `(i1, v1) ≠ (i2, v2)` -> disjoint open simplices.
          have htag : List.Pairwise
              (fun p1 p2 : Fin N × (Fin (m + 2) → Fin (m + 1) → ℝ) =>
                Disjoint (simplexOpen p1.2) (simplexOpen p2.2)) taggedL := by
            -- Prove on `(List.finRange N).flatMap` using `List.pairwise_flatMap`!
            rw [List.pairwise_flatMap]
            refine ⟨fun i _ => ?_, ?_⟩
            · -- Same facet `i`: distinct `u1, u2` in `Li_fn i` have disjoint open cones.
              by_cases hi : isGoodFacet i
              · rw [List.pairwise_map]
                have hpw : List.Pairwise (fun u1 u2 => Disjoint (simplexOpen u1) (simplexOpen u2))
                    (Li_fn i) := by
                  rw [List.pairwise_iff_get]
                  intro p q hpq
                  exact (hLi_spec i hi).2.2.1 p q (Fin.ne_of_lt hpq)
                refine hpw.imp fun {u1 u2} hdisj => ?_
                rw [Set.disjoint_left]
                intro x hx1 hx2
                obtain ⟨lam1, y1, hlam1_pos, _, hy1, hx_eq1⟩ := mem_simplexOpen_coneSimplex hx1
                obtain ⟨lam2, y2, hlam2_pos, _, hy2, hx_eq2⟩ := mem_simplexOpen_coneSimplex hx2
                have hdot1 : linDot (A i) x - linDot (A i) x0 = lam1 * (b i - linDot (A i) x0) := by
                  rw [hx_eq1, linDot_add, linDot_smul, linDot_smul,
                    linDot_hyperParam_self (b i) (hr0_ne hi.1) y1]; ring
                have hdot2 : linDot (A i) x - linDot (A i) x0 = lam2 * (b i - linDot (A i) x0) := by
                  rw [hx_eq2, linDot_add, linDot_smul, linDot_smul,
                    linDot_hyperParam_self (b i) (hr0_ne hi.1) y2]; ring
                have hlam_eq : lam1 = lam2 := by
                  have hpos : 0 < b i - linDot (A i) x0 := sub_pos.mpr (hx0 i)
                  nlinarith
                subst hlam_eq
                have hφ_eq : hyperParam (A i) (b i) (r0_fn i) y1 =
                    hyperParam (A i) (b i) (r0_fn i) y2 := by
                  have h1 : lam1 • hyperParam (A i) (b i) (r0_fn i) y1 =
                      lam1 • hyperParam (A i) (b i) (r0_fn i) y2 := by
                    have h := hx_eq1.symm.trans hx_eq2
                    exact add_left_cancel h
                  exact smul_right_injective _ hlam1_pos.ne' h1
                have hy_eq : y1 = y2 := hyperParam_injective (A i) (b i) (r0_fn i) hφ_eq
                subst hy_eq
                exact Set.disjoint_left.mp hdisj hy1 hy2
              · simp [Li_fn, dif_neg hi]
            · -- Different facets `i1 < i2`: their open cones are disjoint!
              have hfr : List.Pairwise (fun i1 i2 : Fin N => i1.val < i2.val) (List.finRange N) := by
                rw [List.pairwise_iff_get]
                intro p q hpq
                simpa using hpq
              refine hfr.imp fun {i1 i2} hlt p1 hp1 p2 hp2 => ?_
              simp only [List.mem_map] at hp1 hp2
              rcases hp1 with ⟨u1, hu1, rfl⟩
              rcases hp2 with ⟨u2, hu2, rfl⟩
              have hi1 : isGoodFacet i1 := by
                by_contra hng; simp only [Li_fn, dif_neg hng, List.not_mem_nil] at hu1
              have hi2 : isGoodFacet i2 := by
                by_contra hng; simp only [Li_fn, dif_neg hng, List.not_mem_nil] at hu2
              rw [Set.disjoint_left]
              intro x hx1 hx2
              obtain ⟨lam1, y1, hlam1_pos, _, hy1_open, hx_eq1⟩ := mem_simplexOpen_coneSimplex hx1
              obtain ⟨lam2, y2, hlam2_pos, _, hy2_open, hx_eq2⟩ := mem_simplexOpen_coneSimplex hx2
              have hφ1_mem : φ i1 y1 ∈ polySet A b := by
                obtain ⟨w, hw, hsum, rfl⟩ := simplexOpen_subset_simplexSet u1 hy1_open
                rw [show φ i1 (∑ j, w j • u1 j) = ∑ j, w j • φ i1 (u1 j) from
                  hyperParam_affine_sum Finset.univ hsum]
                exact convex_polySet Finset.univ (fun j _ => hw j) hsum
                  (fun j _ => (hLi_spec i1 hi1).1 u1 hu1 j)
              have hφ2_mem : φ i2 y2 ∈ polySet A b := by
                obtain ⟨w, hw, hsum, rfl⟩ := simplexOpen_subset_simplexSet u2 hy2_open
                rw [show φ i2 (∑ j, w j • u2 j) = ∑ j, w j • φ i2 (u2 j) from
                  hyperParam_affine_sum Finset.univ hsum]
                exact convex_polySet Finset.univ (fun j _ => hw j) hsum
                  (fun j _ => (hLi_spec i2 hi2).1 u2 hu2 j)
              -- Show `lam1 = lam2` by comparing `linDot (A i1)` and `linDot (A i2)` along the ray.
              have hray : lam1 • (φ i1 y1 - x0) = lam2 • (φ i2 y2 - x0) := by
                have h1 : x - x0 = lam1 • (φ i1 y1 - x0) := by
                  rw [hx_eq1]; ext r; simp [φ]; ring
                have h2 : x - x0 = lam2 • (φ i2 y2 - x0) := by
                  rw [hx_eq2]; ext r; simp [φ]; ring
                exact h1.symm.trans h2
              have hle21 : lam2 ≤ lam1 := by
                have hdot := congrArg (linDot (A i2)) hray
                rw [linDot_smul, linDot_smul, linDot_sub, linDot_sub,
                  linDot_hyperParam_self (b i2) (hr0_ne hi2.1) y2] at hdot
                have hpos : 0 < b i2 - linDot (A i2) x0 := sub_pos.mpr (hx0 i2)
                have hle : linDot (A i2) (φ i1 y1) - linDot (A i2) x0 ≤ b i2 - linDot (A i2) x0 := by
                  linarith [hφ1_mem i2]
                exact le_of_mul_le_mul_right
                  ((le_of_eq hdot.symm).trans (mul_le_mul_of_nonneg_left hle hlam1_pos.le)) hpos
              have hle12 : lam1 ≤ lam2 := by
                have hdot := congrArg (linDot (A i1)) hray
                rw [linDot_smul, linDot_smul, linDot_sub, linDot_sub,
                  linDot_hyperParam_self (b i1) (hr0_ne hi1.1) y1] at hdot
                have hpos : 0 < b i1 - linDot (A i1) x0 := sub_pos.mpr (hx0 i1)
                have hle : linDot (A i1) (φ i2 y2) - linDot (A i1) x0 ≤ b i1 - linDot (A i1) x0 := by
                  linarith [hφ2_mem i1]
                exact le_of_mul_le_mul_right
                  ((le_of_eq hdot).trans (mul_le_mul_of_nonneg_left hle hlam2_pos.le)) hpos
              have hlam_eq : lam1 = lam2 := le_antisymm hle12 hle21
              subst hlam_eq
              have hφ_eq : φ i1 y1 = φ i2 y2 := by
                have h := smul_right_injective _ hlam1_pos.ne' hray
                exact sub_left_injective h
              -- Hence `linDot (A i1) (φ i2 y2) = b i1`, so `linDot (A' i2 i1) y2 = b' i2 i1`.
              have htight_y2 : linDot (A' i2 i1) y2 = b' i2 i1 := by
                have h1 : linDot (A i1) (φ i2 y2) = b i1 := by
                  rw [← hφ_eq]; exact linDot_hyperParam_self (b i1) (hr0_ne hi1.1) y1
                rw [linDot_hyperParam (b i2) (hr0_ne hi2.1) (A i1) y2] at h1
                simp only [A', b']; linarith
              -- Since `y2 ∈ simplexOpen u2` and `∀ j, linDot (A' i2 i1) (u2 j) ≤ b' i2 i1`,
              -- EVERY vertex `u2 j` must satisfy `linDot (A' i2 i1) (u2 j) = b' i2 i1`!
              obtain ⟨w, hw_pos, hw_sum, hy2_eq⟩ := hy2_open
              have hv_tight : ∀ j : Fin (m + 1), linDot (A' i2 i1) (u2 j) = b' i2 i1 := by
                intro j
                have hall_le : ∀ l : Fin (m + 1),
                    w l * linDot (A' i2 i1) (u2 l) ≤ w l * b' i2 i1 := fun l =>
                  mul_le_mul_of_nonneg_left
                    ((hQ_iff hi2.1 (u2 l)).mp ((hLi_spec i2 hi2).1 u2 hu2 l) i1) (hw_pos l).le
                by_contra hne
                have hlt_j : linDot (A' i2 i1) (u2 j) < b' i2 i1 :=
                  lt_of_le_of_ne ((hQ_iff hi2.1 (u2 j)).mp ((hLi_spec i2 hi2).1 u2 hu2 j) i1) hne
                have hsum_lt : ∑ l : Fin (m + 1), w l * linDot (A' i2 i1) (u2 l) <
                    ∑ _l : Fin (m + 1), w _l * b' i2 i1 :=
                  Finset.sum_lt_sum (fun l _ => hall_le l)
                    ⟨j, Finset.mem_univ j, mul_lt_mul_of_pos_left hlt_j (hw_pos j)⟩
                have hLHS : ∑ l : Fin (m + 1), w l * linDot (A' i2 i1) (u2 l) = b' i2 i1 := by
                  rw [← htight_y2, hy2_eq, linDot_sum]
                  exact Finset.sum_congr rfl fun l _ => (linDot_smul _ _ _).symm
                have hRHS : ∑ l : Fin (m + 1), w l * b' i2 i1 = b' i2 i1 := by
                  rw [← Finset.sum_mul, hw_sum, one_mul]
                linarith
              -- Since `(simplexEdgeMat u2).det ≠ 0`, `A' i2 i1` vanishes on all `m` linearly
              -- independent edges `u2 k.succ - u2 0`, hence `A' i2 i1 = 0` AND `b' i2 i1 = 0`!
              have hA'_zero : A' i2 i1 = 0 := by
                have hvecM : (simplexEdgeMat u2)ᵀ.mulVec (A' i2 i1) = 0 := by
                  ext k
                  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, simplexEdgeMat,
                    Matrix.of_apply, Pi.zero_apply]
                  have hsub : linDot (A' i2 i1) (u2 k.succ - u2 0) = 0 := by
                    rw [linDot_sub, hv_tight k.succ, hv_tight 0, sub_self]
                  unfold linDot at hsub
                  refine Eq.trans ?_ hsub
                  exact Finset.sum_congr rfl fun r _ => by
                    rw [Pi.sub_apply]; exact mul_comm _ _
                by_contra hne
                have hdetT : (simplexEdgeMat u2)ᵀ.det ≠ 0 := by
                  rw [Matrix.det_transpose]; exact (hLi_spec i2 hi2).2.1 u2 hu2
                exact hdetT (Matrix.exists_mulVec_eq_zero_iff.mp ⟨A' i2 i1, hne, hvecM⟩)
              have hb'_zero : b' i2 i1 = 0 := by
                have := hv_tight 0
                rw [hA'_zero] at this
                simpa [linDot] using this.symm
              -- Contradiction with `hi2.2.2.2 i1 hlt` (`¬ sameHyper i2 i1`)!
              exact hi2.2.2.2 i1 hlt ⟨hi2.1, hi1.1, hA'_zero, hb'_zero⟩
          exact List.pairwise_map.mpr htag
        intro p q hpq
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hpq) with hlt | hgt
        · exact (List.pairwise_iff_get.mp hdisj_list) p q hlt
        · exact ((List.pairwise_iff_get.mp hdisj_list) q p hgt).symm
      · -- (4) Every bad hyperplane in `Hbad` has nonzero linear part.
        intro h hh
        simp only [Hbad, List.mem_append] at hh
        rcases hh with (hh | hh) | hh
        · simp only [H_x0, List.mem_singleton] at hh
          subst hh
          intro h0
          have := congrFun h0 (0 : Fin (m + 1))
          simp at this
        · simp only [H_sub, List.mem_flatMap, List.mem_finRange, true_and] at hh
          rcases hh with ⟨i, hi_mem⟩
          by_cases hi : isGoodFacet i
          · simp only [dif_pos hi, List.mem_map, List.mem_attach, true_and, Subtype.exists] at hi_mem
            rcases hi_mem with ⟨h', hh', rfl⟩
            exact (Classical.choose_spec (Classical.choose_spec
              (cone_over_subhyperplane (hr0_ne hi.1) (hx0 i)
                ((hLi_spec i hi).2.2.2.1 h' hh') h'.2))).1
          · simp [dif_neg hi] at hi_mem
        · simp only [H_deg, List.mem_flatMap, List.mem_finRange, true_and] at hh
          rcases hh with ⟨i, hi_mem⟩
          by_cases hi : hasNZ i
          · simp only [dif_pos hi, List.mem_flatMap, List.mem_finRange, true_and] at hi_mem
            rcases hi_mem with ⟨i', hi'_mem⟩
            by_cases hne : A' i i' ≠ 0
            · simp only [dif_pos hne, List.mem_singleton] at hi'_mem
              subst hi'_mem
              exact (Classical.choose_spec (Classical.choose_spec
                (cone_over_subhyperplane (hr0_ne hi) (hx0 i) hne (b' i i')))).1
            · simp [dif_neg hne] at hi'_mem
          · simp [dif_neg hi] at hi_mem
      · -- (5) Cover up to `Hbad`: ray-shooting from `x0` through `x ∈ P`!
        intro x ⟨hxP, hx_not⟩
        by_cases hx_eq : x = x0
        · rw [hx_eq]
          refine Set.mem_iUnion₂.mpr ⟨(Pi.single 0 1, x0 0), ?_, ?_⟩
          · simp [Hbad, H_x0]
          · simp only [Set.mem_ofPred_eq, linDot]
            rw [Finset.sum_eq_single (0 : Fin (m + 1))]
            · simp
            · intro r _ hr; simp [Pi.single_eq_of_ne hr]
            · intro h; exact False.elim (h (Finset.mem_univ _))
        · -- `x ≠ x0`: ray `x0 + t • (x - x0)` hits some constraint `i` with `linDot (A i) (x - x0) > 0`.
          let posSet : Finset (Fin N) := Finset.univ.filter fun i => 0 < linDot (A i) (x - x0)
          have hpos_ne : posSet.Nonempty := by
            by_contra hemp
            rw [Finset.not_nonempty_iff_eq_empty] at hemp
            have hle0 : ∀ i : Fin N, linDot (A i) (x - x0) ≤ 0 := fun i => by
              by_contra hgt; push Not at hgt
              have : i ∈ posSet := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩
              rw [hemp] at this; exact Finset.notMem_empty _ this
            have ⟨r1, hr1⟩ : ∃ r1 : Fin (m + 1), x r1 - x0 r1 ≠ 0 := by
              by_contra hall; push Not at hall
              exact hx_eq (funext fun r => sub_eq_zero.mp (hall r))
            let t_big : ℝ := (|R| + |x0 r1| + 1) / |x r1 - x0 r1|
            have ht_nn : 0 ≤ t_big := by positivity
            let z : Fin (m + 1) → ℝ := x0 + t_big • (x - x0)
            have hzP : z ∈ polySet A b := fun i => by
              rw [linDot_add, linDot_smul]
              nlinarith [hx0 i, hle0 i]
            have hz_bd := hR z hzP r1
            have hz_val : |z r1| ≥ |t_big * (x r1 - x0 r1)| - |x0 r1| := by
              have h1 : |t_big * (x r1 - x0 r1)| ≤ |z r1| + |x0 r1| := by
                have heq : t_big * (x r1 - x0 r1) = z r1 - x0 r1 := by simp [z]
                rw [heq]
                exact abs_sub _ _
              linarith
            have hprod : |t_big * (x r1 - x0 r1)| = |R| + |x0 r1| + 1 := by
              rw [abs_mul, abs_of_nonneg ht_nn]
              simp only [t_big]
              field_simp [(abs_pos.mpr hr1).ne']
            have hR_le : R ≤ |R| := le_abs_self R
            linarith
          let ratio : Fin N → ℝ := fun i => (b i - linDot (A i) x0) / linDot (A i) (x - x0)
          obtain ⟨i_star, hi_star_mem, hi_star_min⟩ := Finset.exists_min_image posSet ratio hpos_ne
          have hi_star_pos : 0 < linDot (A i_star) (x - x0) :=
            (Finset.mem_filter.mp hi_star_mem).2
          have hi_star_nz : hasNZ i_star := by
            intro h0; rw [h0] at hi_star_pos; simp [linDot] at hi_star_pos
          set t_star : ℝ := ratio i_star
          have ht_ge1 : 1 ≤ t_star := by
            simp only [t_star, ratio]
            rw [one_le_div hi_star_pos, linDot_sub]
            linarith [hxP i_star]
          have ht_pos : 0 < t_star := by linarith
          let y_star : Fin (m + 1) → ℝ := x0 + t_star • (x - x0)
          have hy_star_P : y_star ∈ polySet A b := fun i => by
            rw [linDot_add, linDot_smul]
            by_cases hpos : 0 < linDot (A i) (x - x0)
            · have hi_m : i ∈ posSet := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpos⟩
              have hmin := hi_star_min i hi_m
              simp only [ratio] at hmin
              have hmul : t_star * linDot (A i) (x - x0) ≤ b i - linDot (A i) x0 :=
                (le_div_iff₀ hpos).mp hmin
              linarith
            · push Not at hpos
              nlinarith [hx0 i]
          have hy_star_hit : linDot (A i_star) y_star = b i_star := by
            simp only [y_star, t_star, ratio]
            rw [linDot_add, linDot_smul]
            field_simp [hi_star_pos.ne']
            ring
          let lam : ℝ := t_star⁻¹
          have hlam0 : 0 ≤ lam := inv_nonneg.mpr ht_pos.le
          have hlam1 : lam ≤ 1 := inv_le_one_of_one_le₀ ht_ge1
          have hx_combo : x = (1 - lam) • x0 + lam • y_star := by
            ext r
            simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, y_star, Pi.sub_apply, lam]
            field_simp [ht_pos.ne']
            ring
          let y_coord : Fin m → ℝ := fun j => y_star ((r0_fn i_star).succAbove j)
          have hy_param : φ i_star y_coord = y_star :=
            hyperParam_mem_surj (hr0_ne hi_star_nz) hy_star_hit
          have hy_Q : y_coord ∈ Q i_star := by
            show φ i_star y_coord ∈ polySet A b
            rw [hy_param]; exact hy_star_P
          -- Check if `i_star` has a non-constant tight constraint `i'` (degenerate facet) or not.
          by_cases hdeg : ∃ i' : Fin N, ¬ isStrict i_star i' ∧ A' i_star i' ≠ 0
          · -- Degenerate facet: `y_coord` lies on `{linDot (A' i_star i') y = b' i_star i'}`,
            -- so `x` lies in the cone hyperplane in `H_deg`!
            obtain ⟨i', hns, hA'ne⟩ := hdeg
            have htight : linDot (A' i_star i') y_coord = b' i_star i' := by
              have hle := (hQ_iff hi_star_nz y_coord).mp hy_Q i'
              by_contra hne
              exact hns ⟨y_coord, hy_Q, lt_of_le_of_ne hle hne⟩
            let hex := cone_over_subhyperplane (hr0_ne hi_star_nz) (hx0 i_star) hA'ne (b' i_star i')
            let g1 := Classical.choose hex
            let g2 := Classical.choose (Classical.choose_spec hex)
            have hg_spec := (Classical.choose_spec (Classical.choose_spec hex)).2
            refine Set.mem_iUnion₂.mpr ⟨(g1, g2), ?_, ?_⟩
            · simp only [Hbad, List.mem_append, H_deg, List.mem_flatMap, List.mem_finRange, true_and]
              right
              refine ⟨i_star, ?_⟩
              simp only [dif_pos hi_star_nz, List.mem_flatMap, List.mem_finRange, true_and]
              refine ⟨i', ?_⟩
              simp [dif_pos hA'ne, g1, g2, hex]
            · simp only [Set.mem_ofPred_eq]
              rw [hx_combo, ← hy_param]
              exact hg_spec lam y_coord htight
          · -- Nondegenerate facet! Replace `i_star` with the minimal `i0` having `sameHyper i_star i0`.
            push Not at hdeg
            let sameSet : Finset (Fin N) := Finset.univ.filter fun i' => sameHyper i_star i'
            have hs_ne : sameSet.Nonempty := by
              refine ⟨i_star, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi_star_nz, hi_star_nz, ?_, ?_⟩⟩
              · ext j; simp only [A', pullVec, Pi.zero_apply]; field_simp [hr0_ne hi_star_nz]; ring
              · simp only [b']; field_simp [hr0_ne hi_star_nz]; ring
            obtain ⟨i0, hi0_mem, hi0_min⟩ := Finset.exists_min_image sameSet (fun i' => i'.val) hs_ne
            have hsame : sameHyper i_star i0 := (Finset.mem_filter.mp hi0_mem).2
            have hi0_nz : hasNZ i0 := hsame.2.1
            -- Show `H_{i0} = H_{i_star}` as hyperplanes (every `z` with `linDot (A i_star) z = b i_star`
            -- has `linDot (A i0) z = b i0`, and conversely!).
            have hH_sub1 : ∀ z : Fin (m + 1) → ℝ, linDot (A i_star) z = b i_star →
                linDot (A i0) z = b i0 := by
              intro z hz
              have hzp := hyperParam_mem_surj (hr0_ne hi_star_nz) hz
              rw [← hzp, linDot_hyperParam (b i_star) (hr0_ne hi_star_nz) (A i0)]
              have hA0 : pullVec (A i_star) (r0_fn i_star) (A i0) = 0 := hsame.2.2.1
              have hb0 : b i0 - A i0 (r0_fn i_star) * b i_star / A i_star (r0_fn i_star) = 0 :=
                hsame.2.2.2
              rw [hA0]; simp only [linDot, Pi.zero_apply, zero_mul, Finset.sum_const_zero, zero_add]
              linarith
            -- In fact `A i0 = c_scale • A i_star` with `c_scale = A i0 (r0_fn i_star) / A i_star (r0_fn i_star) ≠ 0`!
            have hscale : ∀ r : Fin (m + 1),
                A i0 r = (A i0 (r0_fn i_star) / A i_star (r0_fn i_star)) * A i_star r := by
              intro r
              refine Fin.succAboveCases (r0_fn i_star) ?_ (fun j => ?_) r
              · field_simp [hr0_ne hi_star_nz]
              · have h0 := congrFun hsame.2.2.1 j
                simp only [A', pullVec, Pi.zero_apply] at h0
                linarith
            have hscale_ne : A i0 (r0_fn i_star) / A i_star (r0_fn i_star) ≠ 0 := by
              intro h0
              apply hi0_nz
              ext r; rw [hscale r, h0, zero_mul]; rfl
            have hscale_b : b i0 = (A i0 (r0_fn i_star) / A i_star (r0_fn i_star)) * b i_star := by
              have hb0 := hsame.2.2.2
              simp only [b'] at hb0
              have : A i0 (r0_fn i_star) * b i_star / A i_star (r0_fn i_star) =
                  (A i0 (r0_fn i_star) / A i_star (r0_fn i_star)) * b i_star := by ring
              linarith
            have hH_iff : ∀ z : Fin (m + 1) → ℝ,
                linDot (A i0) z = b i0 ↔ linDot (A i_star) z = b i_star := fun z => by
              have hdot : linDot (A i0) z =
                  (A i0 (r0_fn i_star) / A i_star (r0_fn i_star)) * linDot (A i_star) z := by
                unfold linDot
                rw [Finset.mul_sum]
                exact Finset.sum_congr rfl fun r _ => by rw [hscale r]; ring
              rw [hdot, hscale_b]
              exact mul_right_inj' hscale_ne
            -- Show `i0` satisfies `isGoodFacet i0`!
            have hy0_hit : linDot (A i0) y_star = b i0 := (hH_iff y_star).mpr hy_star_hit
            let y0_coord : Fin m → ℝ := fun j => y_star ((r0_fn i0).succAbove j)
            have hy0_param : φ i0 y0_coord = y_star := hyperParam_mem_surj (hr0_ne hi0_nz) hy0_hit
            have hy0_Q : y0_coord ∈ Q i0 := by
              show φ i0 y0_coord ∈ polySet A b; rw [hy0_param]; exact hy_star_P
            have hi0_good : isGoodFacet i0 := by
              refine ⟨hi0_nz, ⟨y0_coord, hy0_Q⟩, ?_, ?_⟩
              · intro i' hns0
                -- `¬ isStrict i0 i'` implies `¬ isStrict i_star i'`, hence `A' i_star i' = 0`,
                -- hence `A i' = c' • A i_star = c'' • A i0`, hence `A' i0 i' = 0`!
                have hns_s : ¬ isStrict i_star i' := by
                  rintro ⟨ys, hys, hlt_s⟩
                  let z := φ i_star ys
                  have hz_hit : linDot (A i0) z = b i0 :=
                    (hH_iff z).mpr (linDot_hyperParam_self (b i_star) (hr0_ne hi_star_nz) ys)
                  let y' : Fin m → ℝ := fun j => z ((r0_fn i0).succAbove j)
                  have hy'_p : φ i0 y' = z := hyperParam_mem_surj (hr0_ne hi0_nz) hz_hit
                  have hy'_Q : y' ∈ Q i0 := by show φ i0 y' ∈ polySet A b; rw [hy'_p]; exact hys
                  have hlt_z : linDot (A i') z < b i' := by
                    have := linDot_hyperParam (b i_star) (hr0_ne hi_star_nz) (A i') ys
                    simp only [A', b'] at hlt_s
                    linarith
                  have hlt_0 : linDot (A' i0 i') y' < b' i0 i' := by
                    have := linDot_hyperParam (b i0) (hr0_ne hi0_nz) (A i') y'
                    have hp : hyperParam (A i0) (b i0) (r0_fn i0) y' = z := hy'_p
                    rw [hp] at this
                    simp only [A', b']; linarith
                  exact hns0 ⟨y', hy'_Q, hlt_0⟩
                have hA'_s0 : A' i_star i' = 0 := hdeg i' hns_s
                have hAi'_scale : ∀ r : Fin (m + 1),
                    A i' r = (A i' (r0_fn i_star) / A i_star (r0_fn i_star)) * A i_star r := by
                  intro r
                  refine Fin.succAboveCases (r0_fn i_star) ?_ (fun j => ?_) r
                  · field_simp [hr0_ne hi_star_nz]
                  · have h0 := congrFun hA'_s0 j
                    simp only [A', pullVec, Pi.zero_apply] at h0; linarith
                obtain ⟨c0, hc0, hc0e⟩ : ∃ c0 : ℝ, c0 ≠ 0 ∧ ∀ r, A i0 r = c0 * A i_star r :=
                  ⟨_, hscale_ne, hscale⟩
                obtain ⟨c1, hc1e⟩ : ∃ c1 : ℝ, ∀ r, A i' r = c1 * A i_star r := ⟨_, hAi'_scale⟩
                have h2 : A i_star (r0_fn i0) ≠ 0 := by
                  intro h0
                  exact hr0_ne hi0_nz (by rw [hc0e (r0_fn i0), h0, mul_zero])
                ext j
                show A i' ((r0_fn i0).succAbove j) -
                  A i' (r0_fn i0) / A i0 (r0_fn i0) * A i0 ((r0_fn i0).succAbove j) = 0
                rw [hc1e ((r0_fn i0).succAbove j), hc1e (r0_fn i0),
                  hc0e ((r0_fn i0).succAbove j), hc0e (r0_fn i0)]
                have key : c1 * A i_star (r0_fn i0) / (c0 * A i_star (r0_fn i0)) *
                    (c0 * A i_star ((r0_fn i0).succAbove j)) =
                    c1 * A i_star ((r0_fn i0).succAbove j) := by
                  rw [mul_div_mul_right _ _ h2, div_mul_eq_mul_div, div_eq_iff hc0]
                  ring
                rw [key, sub_self]
              · intro i' hlt_val hsame0
                -- `sameHyper i0 i'` implies `sameHyper i_star i'`, contradicting minimality of `i0`!
                have hscale' : ∀ r : Fin (m + 1),
                    A i' r = (A i' (r0_fn i0) / A i0 (r0_fn i0)) * A i0 r := by
                  intro r
                  refine Fin.succAboveCases (r0_fn i0) ?_ (fun j => ?_) r
                  · field_simp [hr0_ne hi0_nz]
                  · have h0 := congrFun hsame0.2.2.1 j
                    simp only [A', pullVec, Pi.zero_apply] at h0; linarith
                have hb'0 : b i' = (A i' (r0_fn i0) / A i0 (r0_fn i0)) * b i0 := by
                  have h0 := hsame0.2.2.2
                  simp only [b'] at h0
                  have : A i' (r0_fn i0) * b i0 / A i0 (r0_fn i0) =
                      (A i' (r0_fn i0) / A i0 (r0_fn i0)) * b i0 := by ring
                  linarith
                have hsame_s : sameHyper i_star i' := by
                  obtain ⟨c0, hc0e, hc0b⟩ : ∃ c0 : ℝ,
                      (∀ r, A i0 r = c0 * A i_star r) ∧ b i0 = c0 * b i_star :=
                    ⟨_, hscale, hscale_b⟩
                  obtain ⟨d, hde, hdb⟩ : ∃ d : ℝ,
                      (∀ r, A i' r = d * A i0 r) ∧ b i' = d * b i0 := ⟨_, hscale', hb'0⟩
                  have hY : A i_star (r0_fn i_star) ≠ 0 := hr0_ne hi_star_nz
                  refine ⟨hi_star_nz, hsame0.2.1, ?_, ?_⟩
                  · ext j
                    show A i' ((r0_fn i_star).succAbove j) -
                      A i' (r0_fn i_star) / A i_star (r0_fn i_star) *
                        A i_star ((r0_fn i_star).succAbove j) = 0
                    rw [hde ((r0_fn i_star).succAbove j), hde (r0_fn i_star),
                      hc0e ((r0_fn i_star).succAbove j), hc0e (r0_fn i_star)]
                    have key : d * (c0 * A i_star (r0_fn i_star)) / A i_star (r0_fn i_star) =
                        d * c0 := by
                      rw [div_eq_iff hY]; ring
                    rw [key]; ring
                  · show b i' - A i' (r0_fn i_star) * b i_star / A i_star (r0_fn i_star) = 0
                    rw [hdb, hc0b, hde (r0_fn i_star), hc0e (r0_fn i_star)]
                    have key : d * (c0 * b i_star) =
                        d * (c0 * A i_star (r0_fn i_star)) * b i_star /
                          A i_star (r0_fn i_star) := by
                      rw [eq_div_iff hY]; ring
                    rw [← key, sub_self]
                have hi'_in : i' ∈ sameSet := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsame_s⟩
                have := hi0_min i' hi'_in
                omega
            -- Now `y0_coord ∈ Q i0` CANNOT be in `⋃ u ∈ Li_fn i0, simplexSet u` (else `x ∈ ⋃ v ∈ L, simplexSet v`)!
            have hy0_not : y0_coord ∉ ⋃ u ∈ Li_fn i0, simplexSet u := by
              intro hmem
              rcases Set.mem_iUnion₂.mp hmem with ⟨u, hu, hy_u⟩
              apply hx_not
              refine Set.mem_iUnion₂.mpr ⟨coneSimplex x0 (A i0) (b i0) (r0_fn i0) u, ?_, ?_⟩
              · simp only [L, taggedL, List.mem_map, List.mem_flatMap, List.mem_finRange, true_and]
                exact ⟨(i0, coneSimplex x0 (A i0) (b i0) (r0_fn i0) u), ⟨i0, u, hu, rfl⟩, rfl⟩
              · rw [hx_combo, ← hy0_param]
                exact mem_simplexSet_coneSimplex_of hlam0 hlam1 hy_u
            -- Hence by IH on `i0`, `y0_coord` lies on some `h ∈ Hi_fn i0`, so `x` lies in `H_sub`!
            have hy0_bad := (hLi_spec i0 hi0_good).2.2.2.2 ⟨hy0_Q, hy0_not⟩
            rcases Set.mem_iUnion₂.mp hy0_bad with ⟨h, hh, hy_h⟩
            simp only [Set.mem_ofPred_eq] at hy_h
            let hex := cone_over_subhyperplane (hr0_ne hi0_good.1) (hx0 i0)
              ((hLi_spec i0 hi0_good).2.2.2.1 h hh) h.2
            let g1 := Classical.choose hex
            let g2 := Classical.choose (Classical.choose_spec hex)
            have hg_spec := (Classical.choose_spec (Classical.choose_spec hex)).2
            refine Set.mem_iUnion₂.mpr ⟨(g1, g2), ?_, ?_⟩
            · simp only [Hbad, List.mem_append, H_sub, List.mem_flatMap, List.mem_finRange, true_and]
              left; right
              refine ⟨i0, ?_⟩
              simp only [dif_pos hi0_good, List.mem_map, List.mem_attach, true_and, Subtype.exists]
              exact ⟨h, hh, rfl⟩
            · simp only [Set.mem_ofPred_eq]
              rw [hx_combo, ← hy0_param]
              exact hg_spec lam y0_coord hy_h

/-! ### Part 5: Application to `radialSector n k` (Simplicial Cone Decomposition) -/

/-- Closed simplicial cone `{∑ l, r l • z l : ∀ l, 0 ≤ r l}` spanned by `n` vectors `z`. -/
public def coneSet {n : ℕ} (z : Fin n → Fin n → ℝ) : Set (Fin n → ℝ) :=
  {q | ∃ r : Fin n → ℝ, (∀ l : Fin n, 0 ≤ r l) ∧ q = ∑ l : Fin n, r l • z l}

/-- `n × n` column matrix `M_{i, j} = z j i` of `n` cone generators `z : Fin n → Fin n → ℝ`. -/
public def coneMat {n : ℕ} (z : Fin n → Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => z j i

/-- For `y_0, ..., y_{n-1} ∈ ℝ^{n-1}`, lifting them to `{edgeSum z k = 1}` produces an `n × n`
column matrix with `det ≠ 0` whenever `simplexEdgeMat y` has `det ≠ 0`. -/
lemma coneMat_liftSection_det_ne_zero {n : ℕ} (hn : 2 ≤ n) (k : Fin n)
    {v : Fin n → Fin (n - 1) → ℝ}
    (hdet : (simplexEdgeMat (v ∘ finCongr (by omega : (n - 1) + 1 = n))).det ≠ 0) :
    (coneMat (fun l => liftSection k (v l))).det ≠ 0 := by
  intro hdet0
  obtain ⟨c, hc_ne, hc0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
  have hvec : ∑ l : Fin n, c l • liftSection k (v l) = 0 := by
    ext i
    have hi := congrFun hc0 i
    simp only [Matrix.mulVec, dotProduct, coneMat, Matrix.of_apply, Pi.zero_apply] at hi
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    linarith [show (∑ l : Fin n, c l * liftSection k (v l) i) =
      ∑ l : Fin n, liftSection k (v l) i * c l from Finset.sum_congr rfl fun _ _ => mul_comm _ _]
  -- Apply `edgeSum · k` to get `∑ l, c l = 0`.
  have hsum_c : ∑ l : Fin n, c l = 0 := by
    have hk1 := congrFun hvec k
    have hk2 := congrFun hvec (cycNext k)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hk1 hk2
    have hadd : ∑ l : Fin n, c l * edgeSum (liftSection k (v l)) k = 0 := by
      simp only [edgeSum, mul_add, Finset.sum_add_distrib]; linarith
    simp_rw [liftSection_edgeSum_self hn k, mul_one] at hadd
    exact hadd
  -- Project onto the `n - 1` free coordinates `omitIdx (cycNext k) r`.
  have hvec_v : ∑ l : Fin n, c l • v l = 0 := by
    ext r
    have hr := congrFun hvec (omitIdx (cycNext k) r)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
      liftSection_apply_omitIdx] at hr
    simpa [Finset.sum_apply] using hr
  let e : Fin ((n - 1) + 1) ≃ Fin n := finCongr (by omega)
  let c' : Fin ((n - 1) + 1) → ℝ := c ∘ e
  let v' : Fin ((n - 1) + 1) → Fin (n - 1) → ℝ := v ∘ e
  have hsum_c' : ∑ l : Fin ((n - 1) + 1), c' l = 0 := by
    exact (Equiv.sum_comp e c).trans hsum_c
  have hvec_v' : ∑ l : Fin ((n - 1) + 1), c' l • v' l = 0 := by
    exact (Equiv.sum_comp e (fun l => c l • v l)).trans hvec_v
  have hc'0 : c' 0 = -∑ j : Fin (n - 1), c' j.succ := by
    rw [Fin.sum_univ_succ] at hsum_c'; linarith
  have hM_mul : (simplexEdgeMat v').mulVec (fun j : Fin (n - 1) => c' j.succ) = 0 := by
    ext r
    have hr := congrFun hvec_v' r
    rw [Finset.sum_apply, Fin.sum_univ_succ] at hr
    simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply, hc'0] at hr
    simp only [Matrix.mulVec, dotProduct, simplexEdgeMat, Matrix.of_apply, Pi.zero_apply,
      sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
    linarith [show (∑ j : Fin (n - 1), v' j.succ r * c' j.succ) =
      ∑ j : Fin (n - 1), c' j.succ * v' j.succ r from Finset.sum_congr rfl fun _ _ => mul_comm _ _,
      show (∑ j : Fin (n - 1), c' j.succ) * v' 0 r = v' 0 r * ∑ j : Fin (n - 1), c' j.succ from
      mul_comm _ _]
  have hc'_succ : (fun j : Fin (n - 1) => c' j.succ) = 0 := by
    by_contra hne
    exact hdet (Matrix.exists_mulVec_eq_zero_iff.mp ⟨fun j => c' j.succ, hne, hM_mul⟩)
  have hc'_all0 : c' = 0 := by
    ext j
    refine Fin.cases ?_ (fun r => congrFun hc'_succ r) j
    have : ∑ r : Fin (n - 1), c' r.succ = 0 := Finset.sum_eq_zero fun r _ => congrFun hc'_succ r
    rw [hc'0, this, neg_zero]
    rfl
  apply hc_ne
  ext l
  have := congrFun hc'_all0 (e.symm l)
  simpa [c'] using this

/-- If `z : Fin n → Fin n → ℝ` has `det (coneMat z) ≠ 0` and `∀ l, edgeSum (z l) k = 1` and
`∀ l i, edgeSum (z l) i ≤ 1`, then for `n ≥ 3` and every `i ≠ k`, at least one `l` has
`edgeSum (z l) i < 1`. -/
public lemma exists_strict_edgeSum_of_det_ne_zero {n : ℕ} (hn : 3 ≤ n) (k : Fin n)
    {z : Fin n → Fin n → ℝ} (hdet : (coneMat z).det ≠ 0)
    (hk : ∀ l : Fin n, edgeSum (z l) k = 1)
    (hle : ∀ l i : Fin n, edgeSum (z l) i ≤ 1) {i : Fin n} (hik : i ≠ k) :
    ∃ l : Fin n, edgeSum (z l) i < 1 := by
  by_contra hall
  push Not at hall
  have heq : ∀ l : Fin n, edgeSum (z l) i = edgeSum (z l) k := fun l => by
    rw [hk l]; exact le_antisymm (hle l i) (hall l)
  -- The vector `w` representing `q ↦ edgeSum q i - edgeSum q k` satisfies `(coneMat z)ᵀ.mulVec w = 0`.
  let w : Fin n → ℝ := fun r =>
    (if r = i then 1 else 0) + (if r = cycNext i then 1 else 0) -
    (if r = k then 1 else 0) - (if r = cycNext k then 1 else 0)
  have hdot_w : ∀ q : Fin n → ℝ, ∑ r : Fin n, w r * q r = edgeSum q i - edgeSum q k := fun q => by
    have h1 : ∀ a : Fin n, ∑ r : Fin n, (if r = a then (1 : ℝ) else 0) * q r = q a := fun a => by
      rw [Finset.sum_eq_single a]
      · simp
      · intro r _ hr; simp [hr]
      · intro ha; exact False.elim (ha (Finset.mem_univ _))
    simp only [w, sub_mul, add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib, h1, edgeSum]
    ring
  have hw_ne : w ≠ 0 := by
    intro h0
    have hne_pair : i ≠ cycNext k ∨ cycNext i ≠ k := by
      by_contra h; push Not at h
      have h1 := congrArg Fin.val h.1; have h2 := congrArg Fin.val h.2
      unfold cycNext at h1 h2; split_ifs at h1 h2 <;> dsimp only at h1 h2 <;> omega
    have hself : ∀ a : Fin n, a ≠ cycNext a := fun a => cycNext_ne_self (by omega) a
    rcases hne_pair with hi_ne | hci_ne
    · have := congrFun h0 i
      simp only [w, Pi.zero_apply, ↓reduceIte, if_neg (hself i), if_neg hik, if_neg hi_ne] at this
      norm_num at this
    · have := congrFun h0 (cycNext i)
      have hci_ck : cycNext i ≠ cycNext k := fun h => hik (by
        have hv := congrArg Fin.val h; unfold cycNext at hv
        split_ifs at hv <;> (apply Fin.ext; dsimp only at hv; omega))
      simp only [w, Pi.zero_apply, ↓reduceIte, if_neg (hself i).symm, if_neg hci_ne,
        if_neg hci_ck] at this
      norm_num at this
  have hmul0 : (coneMat z)ᵀ.mulVec w = 0 := by
    ext l
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, coneMat, Matrix.of_apply,
      Pi.zero_apply]
    have hcomm : ∑ r : Fin n, z l r * w r = ∑ r : Fin n, w r * z l r :=
      Finset.sum_congr rfl fun _ _ => mul_comm _ _
    rw [hcomm, hdot_w (z l), heq l, sub_self]
  have hdetT : (coneMat z)ᵀ.det ≠ 0 := by rw [Matrix.det_transpose]; exact hdet
  exact hdetT (Matrix.exists_mulVec_eq_zero_iff.mp ⟨w, hw_ne, hmul0⟩)

/-- **Sector Simplicial-Cone Decomposition:** For every `n ≥ 3` and every `k : Fin n`, there exists
a finite list `Z` of `n`-tuples of vertices `z : Fin n → Fin n → ℝ` on `{z ≥ 0, b_k(z) = 1, b_i(z) ≤ 1}`
such that each `coneMat z` has `det ≠ 0`, each `coneSet z ⊆ radialSector n k`, the cones cover
`radialSector n k` up to Lebesgue measure zero, and distinct cones have measure-zero overlap. -/
public theorem exists_sector_cone_triangulation {n : ℕ} (hn : 3 ≤ n) (k : Fin n) :
    ∃ Z : List (Fin n → Fin n → ℝ),
      (∀ z ∈ Z, ∀ l : Fin n, (∀ i : Fin n, 0 ≤ z l i) ∧ edgeSum (z l) k = 1 ∧
        ∀ i : Fin n, edgeSum (z l) i ≤ 1) ∧
      (∀ z ∈ Z, (coneMat z).det ≠ 0) ∧
      (∀ z ∈ Z, coneSet z ⊆ radialSector n k) ∧
      volume (radialSector n k \ ⋃ z ∈ Z, coneSet z) = 0 ∧
      (∀ p q : Fin Z.length, p ≠ q →
        volume (coneSet (Z.get p) ∩ coneSet (Z.get q)) = 0) := by
  set d := n - 1
  have hnd : d + 1 = n := by omega
  let e : Fin (d + 1) ≃ Fin n := finCongr hnd
  -- Express `sectionPolytope n k` as an H-polyhedron with `N = n + d` inequalities in `Fin d → ℝ`,
  -- all strictly satisfied at `sectionCenter n k`.
  let liftLin : (Fin d → ℝ) → Fin n → Fin d → ℝ := fun _ i r =>
    if hi : i = cycNext k then
      if hk : k = cycNext k then 0 else if r = unomitIdx (cycNext k) k hk then -1 else 0
    else if r = unomitIdx (cycNext k) i hi then 1 else 0
  let liftC : Fin n → ℝ := fun i =>
    if i = cycNext k then (if k = cycNext k then 0 else 1) else 0
  have hlift_dot : ∀ (i : Fin n) (y : Fin d → ℝ),
      liftSection k y i = linDot (liftLin 0 i) y + liftC i := fun i y => by
    show liftSection k y i = (∑ r : Fin d, liftLin 0 i r * y r) + liftC i
    by_cases hi : i = cycNext k
    · have hk : k ≠ cycNext k := cycNext_ne_self (by omega) k
      have hL : ∀ r : Fin d, liftLin 0 i r =
          if r = unomitIdx (cycNext k) k hk then -1 else 0 := fun r => by
        simp only [liftLin, dif_pos hi, dif_neg hk]
      have hC : liftC i = 1 := by simp only [liftC, if_pos hi, if_neg hk]
      have hS : liftSection k y i = 1 - y (unomitIdx (cycNext k) k hk) := by
        simp only [liftSection, dif_pos hi, dif_neg hk]
      have hsum : ∑ r : Fin d, liftLin 0 i r * y r = -y (unomitIdx (cycNext k) k hk) := by
        rw [Finset.sum_eq_single (unomitIdx (cycNext k) k hk)]
        · rw [hL, if_pos rfl]; ring
        · intro r _ hr; rw [hL, if_neg hr, zero_mul]
        · intro h; exact False.elim (h (Finset.mem_univ _))
      rw [hS, hC, hsum]; ring
    · have hL : ∀ r : Fin d, liftLin 0 i r =
          if r = unomitIdx (cycNext k) i hi then 1 else 0 := fun r => by
        simp only [liftLin, dif_neg hi]
      have hC : liftC i = 0 := by simp only [liftC, if_neg hi]
      have hS : liftSection k y i = y (unomitIdx (cycNext k) i hi) := by
        simp only [liftSection, dif_neg hi]
      have hsum : ∑ r : Fin d, liftLin 0 i r * y r = y (unomitIdx (cycNext k) i hi) := by
        rw [Finset.sum_eq_single (unomitIdx (cycNext k) i hi)]
        · rw [hL, if_pos rfl, one_mul]
        · intro r _ hr; rw [hL, if_neg hr, zero_mul]
        · intro h; exact False.elim (h (Finset.mem_univ _))
      rw [hS, hC, hsum, add_zero]
  -- Stack `n` nonnegativity inequalities `-liftSection k y i ≤ 0` and `d` edge inequalities
  -- `edgeSum (liftSection k y) (omitIdx k j) ≤ 1`.
  let A : Fin (n + d) → Fin d → ℝ := fun idx =>
    if h : idx.val < n then fun r => -liftLin 0 ⟨idx.val, h⟩ r
    else
      let j : Fin d := ⟨idx.val - n, by omega⟩
      fun r => liftLin 0 (omitIdx k j) r + liftLin 0 (cycNext (omitIdx k j)) r
  let b : Fin (n + d) → ℝ := fun idx =>
    if h : idx.val < n then liftC ⟨idx.val, h⟩
    else
      let j : Fin d := ⟨idx.val - n, by omega⟩
      1 - (liftC (omitIdx k j) + liftC (cycNext (omitIdx k j)))
  have hA_eval : ∀ (idx : Fin (n + d)) (y : Fin d → ℝ),
      linDot (A idx) y - b idx =
        if h : idx.val < n then -liftSection k y ⟨idx.val, h⟩
        else edgeSum (liftSection k y) (omitIdx k ⟨idx.val - n, by omega⟩) - 1 := by
    intro idx y
    simp only [A, b]
    split_ifs with h
    · rw [hlift_dot ⟨idx.val, h⟩ y]
      simp only [linDot, neg_mul, Finset.sum_neg_distrib]; ring
    · unfold edgeSum
      rw [hlift_dot (omitIdx k ⟨idx.val - n, by omega⟩) y,
        hlift_dot (cycNext (omitIdx k ⟨idx.val - n, by omega⟩)) y]
      simp only [linDot, add_mul, Finset.sum_add_distrib]; ring
  have hpoly_eq : polySet A b = sectionPolytope n k := by
    ext y
    simp only [polySet, sectionPolytope, Set.mem_ofPred_eq]
    constructor
    · intro hy
      refine ⟨fun i => ?_, fun i => ?_⟩
      · have h1 := hy ⟨i.val, by omega⟩
        have h2 := hA_eval ⟨i.val, by omega⟩ y
        simp only [i.isLt, ↓reduceDIte] at h2
        linarith
      · by_cases hik : i = k
        · subst hik; rw [liftSection_edgeSum_self (by omega) i y]
        · set j : Fin d := unomitIdx k i hik
          have h1 := hy ⟨n + j.val, by omega⟩
          have h2 := hA_eval ⟨n + j.val, by omega⟩ y
          have hnot : ¬ (n + j.val < n) := by omega
          simp only [hnot, ↓reduceDIte] at h2
          have hsub : (⟨n + j.val - n, by omega⟩ : Fin d) = j :=
            Fin.ext (by show n + j.val - n = j.val; omega)
          rw [hsub, omitIdx_unomitIdx k hik] at h2
          linarith
    · rintro ⟨h1, h2⟩ idx
      have he := hA_eval idx y
      split_ifs at he with h
      · linarith [h1 ⟨idx.val, h⟩]
      · linarith [h2 (omitIdx k ⟨idx.val - n, by omega⟩)]
  have hbdd : ∃ R : ℝ, ∀ y ∈ polySet A b, ∀ r : Fin d, |y r| ≤ R := by
    refine ⟨1, fun y hy r => ?_⟩
    rw [hpoly_eq] at hy
    have hcube := sectionPolytope_subset_unitCube k hy r trivial
    rw [abs_le]
    exact ⟨by linarith [hcube.1], hcube.2⟩
  have hint : ∃ y0 : Fin d → ℝ, ∀ idx : Fin (n + d), linDot (A idx) y0 < b idx := by
    refine ⟨sectionCenter n k, fun idx => ?_⟩
    have he := hA_eval idx (sectionCenter n k)
    split_ifs at he with h
    · have hpos : 0 < liftSection k (sectionCenter n k) ⟨idx.val, h⟩ := by
        have hsub := cube_subset_sectionPolytope hn k
        have hc := liftSection_sectionCenter hn k ⟨idx.val, h⟩
        rw [hc]; split_ifs <;> norm_num
      linarith
    · have hlt := edgeSum_sectionCenter_lt_one hn (omitIdx_ne k ⟨idx.val - n, by omega⟩)
      linarith
  obtain ⟨L, Hbad, hL_mem, hL_det, hL_disj, hH_ne, hL_cov⟩ :=
    exists_polytope_triangulation d A b hbdd hint
  rw [hpoly_eq] at hL_mem hL_cov
  -- Lift each `d`-simplex `v : Fin (d + 1) → Fin d → ℝ` to `z : Fin n → Fin n → ℝ`.
  let liftV (v : Fin (d + 1) → Fin d → ℝ) : Fin n → Fin n → ℝ :=
    fun l => liftSection k (v (e.symm l))
  let Z : List (Fin n → Fin n → ℝ) := L.map liftV
  -- Helper: if `E ⊆ sectionPolytope n k` has `volume E = 0`, then its positive cone in `Q_k` has
  -- `n`-dimensional Lebesgue measure zero (via `sectorShearEquiv` + scalar dilation!).
  have hcone_null : ∀ E : Set (Fin d → ℝ), MeasurableSet E → volume E = 0 →
      volume {q : Fin n → ℝ | q ∈ radialSector n k ∧ 0 < edgeSum q k ∧
        (fun r : Fin d => (edgeSum q k)⁻¹ * q (omitIdx (cycNext k) r)) ∈ E} = 0 := by
    intro E hE_meas hE0
    let S := sectorShearEquiv (by omega : 2 ≤ n) k
    have hS_mp := volume_preserving_sectorShearEquiv (by omega : 2 ≤ n) k
    let Tset : Set (Fin n → ℝ) := {q | q ∈ radialSector n k ∧ 0 < edgeSum q k ∧
      (fun r : Fin d => (edgeSum q k)⁻¹ * q (omitIdx (cycNext k) r)) ∈ E}
    have hT_meas : MeasurableSet Tset := by
      have h1 : Measurable (fun q : Fin n → ℝ => edgeSum q k) := by unfold edgeSum; fun_prop
      have h2 : Measurable (fun q : Fin n → ℝ =>
          fun r : Fin d => (edgeSum q k)⁻¹ * q (omitIdx (cycNext k) r)) :=
        measurable_pi_iff.mpr fun r => (h1.inv).mul (measurable_pi_apply _)
      have hpos : MeasurableSet {q : Fin n → ℝ | 0 < edgeSum q k} :=
        measurableSet_lt measurable_const h1
      have hE' : MeasurableSet ((fun q : Fin n → ℝ =>
          fun r : Fin d => (edgeSum q k)⁻¹ * q (omitIdx (cycNext k) r)) ⁻¹' E) := h2 hE_meas
      exact (measurableSet_radialSector n k).inter (hpos.inter hE')
    rw [← hS_mp.measure_preimage hT_meas.nullMeasurableSet, Measure.volume_eq_prod,
      Measure.prod_apply (S.measurable hT_meas)]
    refine lintegral_eq_zero_iff (measurable_measure_prodMk_left (S.measurable hT_meas)) |>.mpr ?_
    refine Filter.Eventually.of_forall fun p => ?_
    by_cases hp : 0 < p
    · have hpre_x : Prod.mk p ⁻¹' (S ⁻¹' Tset) ⊆ (fun y : Fin d → ℝ => p • y) '' E := by
        intro x hx
        have hqT : S (p, x) ∈ Tset := hx
        have hp_eq : edgeSum (S (p, x)) k = p := sectorShearEquiv_edgeSum_k (by omega) k p x
        let y : Fin d → ℝ := p⁻¹ • x
        have hS_eq : S (p, x) = p • liftSection k y := by
          have hx_eq : x = p • y := by ext r; simp [y, hp.ne']
          rw [hx_eq, sectorShearEquiv_smul (by omega) k p y]
        refine ⟨y, ?_, by ext r; simp [y, hp.ne']⟩
        have hy_mem := hqT.2.2
        rw [hp_eq, hS_eq] at hy_mem
        have hy_eq : (fun r : Fin d => p⁻¹ * (p • liftSection k y) (omitIdx (cycNext k) r)) = y := by
          ext r
          simp only [Pi.smul_apply, smul_eq_mul, liftSection_apply_omitIdx]
          field_simp [hp.ne']
        rwa [hy_eq] at hy_mem
      have himg0 : volume ((fun y : Fin d → ℝ => p • y) '' E) = 0 := by
        have himg : (fun y : Fin d → ℝ => p • y) '' E = p • E := Set.image_smul
        rw [himg, Measure.addHaar_smul (volume : Measure (Fin d → ℝ)) p E, hE0, mul_zero]
      exact measure_mono_null hpre_x himg0
    · have hempty : Prod.mk p ⁻¹' (S ⁻¹' Tset) = ∅ := by
        ext x
        simp only [Set.mem_preimage, Set.mem_empty_iff_false, iff_false]
        intro hx
        have hpos := hx.2.1
        rw [sectorShearEquiv_edgeSum_k (by omega) k p x] at hpos
        exact hp hpos
      show volume (Prod.mk p ⁻¹' (S ⁻¹' Tset)) = 0
      rw [hempty, measure_empty]
  -- Helper: `{q | edgeSum q k = 0}` has measure zero.
  have hzero_edge_null : volume {q : Fin n → ℝ | edgeSum q k = 0} = 0 := by
    let a0 : Fin n → ℝ := fun r => (if r = k then 1 else 0) + (if r = cycNext k then 1 else 0)
    have ha0_ne : a0 ≠ 0 := by
      intro h0
      have := congrFun h0 k
      simp only [a0, Pi.zero_apply, ↓reduceIte, if_neg (cycNext_ne_self (by omega) k)] at this
      norm_num at this
    have hset : {q : Fin n → ℝ | edgeSum q k = 0} = {q : Fin n → ℝ | linDot a0 q = 0} := by
      ext q
      simp only [Set.mem_ofPred_eq, linDot, a0, add_mul, Finset.sum_add_distrib, edgeSum]
      have h1 : ∀ c : Fin n, ∑ r : Fin n, (if r = c then (1 : ℝ) else 0) * q r = q c := fun c => by
        rw [Finset.sum_eq_single c]
        · simp
        · intro r _ hr; simp [hr]
        · intro hc; exact False.elim (hc (Finset.mem_univ _))
      rw [h1 k, h1 (cycNext k)]
    rw [hset]
    exact volume_hyperplane_eq_zero ha0_ne 0
  -- Helper relating `q ∈ coneSet (liftV v)` with `edgeSum q k > 0` to `simplexSet v`.
  have hcone_iff : ∀ (v : Fin (d + 1) → Fin d → ℝ) (q : Fin n → ℝ), 0 < edgeSum q k →
      (q ∈ coneSet (liftV v) ↔
        (fun r : Fin d => (edgeSum q k)⁻¹ * q (omitIdx (cycNext k) r)) ∈ simplexSet v ∧
        q = edgeSum q k • liftSection k (fun r : Fin d => (edgeSum q k)⁻¹ * q (omitIdx (cycNext k) r))) := by
    intro v q hq_pos
    set p := edgeSum q k
    set y : Fin d → ℝ := fun r => p⁻¹ * q (omitIdx (cycNext k) r)
    constructor
    · rintro ⟨r, hr, rfl⟩
      have hp_eq : edgeSum (∑ l : Fin n, r l • liftV v l) k = ∑ l : Fin n, r l := by
        unfold edgeSum
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun l _ => ?_
        have h1 := liftSection_edgeSum_self (by omega : 2 ≤ n) k (v (e.symm l))
        unfold edgeSum at h1
        have : r l * liftV v l k + r l * liftV v l (cycNext k) =
            r l * (liftSection k (v (e.symm l)) k + liftSection k (v (e.symm l)) (cycNext k)) := by
          simp only [liftV]; ring
        rw [this, h1, mul_one]
      have hy_eq : y = ∑ j : Fin (d + 1), (p⁻¹ * r (e j)) • v j := by
        ext idx
        simp only [y, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, liftV,
          liftSection_apply_omitIdx, Finset.mul_sum]
        rw [← Equiv.sum_comp e]
        refine Finset.sum_congr rfl fun j _ => by simp [mul_assoc]
      have hw_sum : ∑ j : Fin (d + 1), p⁻¹ * r (e j) = 1 := by
        rw [← Finset.mul_sum, Equiv.sum_comp e, ← hp_eq]
        exact inv_mul_cancel₀ hq_pos.ne'
      refine ⟨⟨fun j => p⁻¹ * r (e j), fun j => mul_nonneg (inv_nonneg.mpr hq_pos.le) (hr _),
        hw_sum, hy_eq⟩, ?_⟩
      ext i
      simp only [Pi.smul_apply, smul_eq_mul]
      by_cases hi : i = cycNext k
      · subst hi
        rw [liftSection_apply_cycNext (by omega) k y]
        set j0 := unomitIdx (cycNext k) k (cycNext_ne_self (by omega) k)
        have hj0 : omitIdx (cycNext k) j0 = k :=
          omitIdx_unomitIdx (cycNext k) (cycNext_ne_self (by omega) k)
        have hyj0 : y j0 = p⁻¹ * (∑ l : Fin n, r l • liftV v l) k := by
          simp only [y]
          rw [hj0]
        rw [hyj0]
        have heq : (∑ l : Fin n, r l • liftV v l) (cycNext k) =
            p - (∑ l : Fin n, r l • liftV v l) k := by
          have : p = (∑ l : Fin n, r l • liftV v l) k + (∑ l : Fin n, r l • liftV v l) (cycNext k) := rfl
          linarith
        rw [heq]; field_simp [hq_pos.ne']
      · set j0 := unomitIdx (cycNext k) i hi
        have hi_eq : i = omitIdx (cycNext k) j0 := (omitIdx_unomitIdx (cycNext k) hi).symm
        rw [hi_eq, liftSection_apply_omitIdx]
        simp only [y]; field_simp [hq_pos.ne']
    · rintro ⟨⟨w, hw, hw_sum, hy_eq⟩, hq_eq⟩
      refine ⟨fun l => p * w (e.symm l), fun l => mul_nonneg hq_pos.le (hw _), ?_⟩
      rw [hq_eq]
      ext i
      have hlift_sum : liftSection k y i = ∑ j : Fin (d + 1), w j * liftSection k (v j) i := by
        rw [hy_eq]
        by_cases hi : i = cycNext k
        · subst hi
          simp_rw [liftSection_apply_cycNext (by omega) k]
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_sub, mul_one,
            Finset.sum_sub_distrib, hw_sum]
        · set j0 := unomitIdx (cycNext k) i hi
          have hi_eq : i = omitIdx (cycNext k) j0 := (omitIdx_unomitIdx (cycNext k) hi).symm
          rw [hi_eq]
          simp_rw [liftSection_apply_omitIdx]
          simp [Finset.sum_apply]
      simp only [Pi.smul_apply, smul_eq_mul, hlift_sum, Finset.mul_sum, Finset.sum_apply, liftV]
      rw [← Equiv.sum_comp e]
      refine Finset.sum_congr rfl fun j _ => by simp [mul_assoc]
  -- Also: for any `q ∈ radialSector n k` with `p = edgeSum q k > 0`, `q = p • liftSection k y`.
  have hq_recon : ∀ q ∈ radialSector n k, 0 < edgeSum q k →
      q = edgeSum q k • liftSection k (fun r : Fin d => (edgeSum q k)⁻¹ * q (omitIdx (cycNext k) r)) := by
    intro q _ hq_pos
    ext i
    simp only [Pi.smul_apply, smul_eq_mul]
    by_cases hi : i = cycNext k
    · subst hi
      rw [liftSection_apply_cycNext (by omega) k]
      simp only [omitIdx_unomitIdx]
      unfold edgeSum at hq_pos ⊢
      field_simp [hq_pos.ne']; ring
    · set j0 := unomitIdx (cycNext k) i hi
      have hi_eq : i = omitIdx (cycNext k) j0 := (omitIdx_unomitIdx (cycNext k) hi).symm
      rw [hi_eq, liftSection_apply_omitIdx]
      field_simp [hq_pos.ne']
  refine ⟨Z, ?_, ?_, ?_, ?_, ?_⟩
  · -- (1) Vertex properties.
    intro z hz l
    simp only [Z, List.mem_map] at hz
    rcases hz with ⟨v, hv, rfl⟩
    have hv_mem := hL_mem v hv (e.symm l)
    exact ⟨hv_mem.1, liftSection_edgeSum_self (by omega) k _, hv_mem.2⟩
  · -- (2) Nonzero determinant.
    intro z hz
    simp only [Z, List.mem_map] at hz
    rcases hz with ⟨v, hv, rfl⟩
    refine coneMat_liftSection_det_ne_zero (by omega) k ?_
    have hcomp : ((fun l => v (e.symm l)) ∘ finCongr (by omega : (n - 1) + 1 = n)) = v := by
      funext j
      show v (e.symm (finCongr _ j)) = v j
      exact congrArg v (Fin.ext (by first | rfl | simp [e]))
    have hdet := hL_det v hv
    rw [← hcomp] at hdet
    exact hdet
  · -- (3) `coneSet z ⊆ radialSector n k`.
    intro z hz q hq
    simp only [Z, List.mem_map] at hz
    rcases hz with ⟨v, hv, rfl⟩
    rcases hq with ⟨r, hr, rfl⟩
    refine ⟨fun i => ?_, fun i => ?_⟩
    · simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      exact Finset.sum_nonneg fun l _ => mul_nonneg (hr l) ((hL_mem v hv (e.symm l)).1 i)
    · unfold edgeSum
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun l _ => ?_
      have hle := (hL_mem v hv (e.symm l)).2 i
      have hk1 := liftSection_edgeSum_self (by omega) k (v (e.symm l))
      unfold edgeSum at hle hk1
      nlinarith [hr l]
  · -- (4) Cover `radialSector n k` up to Lebesgue measure zero.
    let E_bad : Set (Fin d → ℝ) := ⋃ h ∈ Hbad, {y : Fin d → ℝ | linDot h.1 y = h.2}
    have hcount : {h : (Fin d → ℝ) × ℝ | h ∈ Hbad}.Countable :=
      (List.finite_toSet Hbad).countable
    have hE_meas : MeasurableSet E_bad :=
      MeasurableSet.biUnion hcount fun h _ =>
        (isClosed_eq (by unfold linDot; fun_prop) continuous_const).measurableSet
    have hE0 : volume E_bad = 0 :=
      (measure_biUnion_null_iff hcount).mpr fun h hh =>
        volume_hyperplane_eq_zero (hH_ne h hh) h.2
    have hsub : radialSector n k \ ⋃ z ∈ Z, coneSet z ⊆
        {q : Fin n → ℝ | edgeSum q k = 0} ∪
        {q : Fin n → ℝ | q ∈ radialSector n k ∧ 0 < edgeSum q k ∧
          (fun r : Fin d => (edgeSum q k)⁻¹ * q (omitIdx (cycNext k) r)) ∈ E_bad} := by
      intro q ⟨hqQ, hq_not⟩
      have hnn : 0 ≤ edgeSum q k := add_nonneg (hqQ.1 k) (hqQ.1 (cycNext k))
      by_cases hp0 : edgeSum q k = 0
      · exact Or.inl hp0
      · have hp_pos : 0 < edgeSum q k := lt_of_le_of_ne hnn (Ne.symm hp0)
        right
        refine ⟨hqQ, hp_pos, ?_⟩
        set y : Fin d → ℝ := fun r => (edgeSum q k)⁻¹ * q (omitIdx (cycNext k) r)
        have hrec := hq_recon q hqQ hp_pos
        have hyP : y ∈ sectionPolytope n k := by
          have := (smul_liftSection_mem_radialSector_iff (by omega) k hp_pos y).mp (hrec ▸ hqQ)
          exact this
        have hy_not : y ∉ ⋃ v ∈ L, simplexSet v := by
          intro hmem
          rcases Set.mem_iUnion₂.mp hmem with ⟨v, hv, hyv⟩
          apply hq_not
          refine Set.mem_iUnion₂.mpr ⟨liftV v, List.mem_map_of_mem hv, ?_⟩
          exact (hcone_iff v q hp_pos).mpr ⟨hyv, hrec⟩
        exact hL_cov ⟨hyP, hy_not⟩
    exact measure_mono_null hsub (measure_union_null hzero_edge_null (hcone_null E_bad hE_meas hE0))
  · -- (5) Distinct cones have measure-zero overlap.
    intro p q hpq
    have hp_lt : p.val < L.length := by simpa [Z] using p.isLt
    have hq_lt : q.val < L.length := by simpa [Z] using q.isLt
    let p' : Fin L.length := ⟨p.val, hp_lt⟩
    let q' : Fin L.length := ⟨q.val, hq_lt⟩
    have hpq' : p' ≠ q' := fun h => by
      have h' : p'.val = q'.val := congrArg Fin.val h
      exact hpq (Fin.ext h')
    have hZp : Z.get p = liftV (L.get p') := by simp [Z, p']
    have hZq : Z.get q = liftV (L.get q') := by simp [Z, q']
    rw [hZp, hZq]
    set v1 := L.get p'
    set v2 := L.get q'
    have hv1_det : (simplexEdgeMat v1).det ≠ 0 := hL_det v1 (List.get_mem L p')
    have hv2_det : (simplexEdgeMat v2).det ≠ 0 := hL_det v2 (List.get_mem L q')
    have hdisj : Disjoint (simplexOpen v1) (simplexOpen v2) := hL_disj p' q' hpq'
    let B12 : Set (Fin d → ℝ) := (simplexSet v1 \ simplexOpen v1) ∪ (simplexSet v2 \ simplexOpen v2)
    have hB12_zero : volume B12 = 0 :=
      measure_union_null (volume_simplexSet_diff_open hv1_det) (volume_simplexSet_diff_open hv2_det)
    -- Use `exists_measurable_superset_of_null` to get a measurable null superset `E12 ⊇ B12`.
    obtain ⟨E12, hB_sub, hE12_meas, hE12_zero⟩ := exists_measurable_superset_of_null hB12_zero
    have hsub : coneSet (liftV v1) ∩ coneSet (liftV v2) ⊆
        {q : Fin n → ℝ | edgeSum q k = 0} ∪
        {q : Fin n → ℝ | q ∈ radialSector n k ∧ 0 < edgeSum q k ∧
          (fun r : Fin d => (edgeSum q k)⁻¹ * q (omitIdx (cycNext k) r)) ∈ E12} := by
      intro x ⟨hx1, hx2⟩
      have hxQ : x ∈ radialSector n k := by
        rcases hx1 with ⟨r, hr, rfl⟩
        refine ⟨fun i => ?_, fun i => ?_⟩
        · simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
          exact Finset.sum_nonneg fun l _ =>
            mul_nonneg (hr l) ((hL_mem v1 (List.get_mem L p') (e.symm l)).1 i)
        · unfold edgeSum
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ← Finset.sum_add_distrib]
          refine Finset.sum_le_sum fun l _ => ?_
          have hle := (hL_mem v1 (List.get_mem L p') (e.symm l)).2 i
          have hk1 := liftSection_edgeSum_self (by omega) k (v1 (e.symm l))
          unfold edgeSum at hle hk1; nlinarith [hr l]
      have hnn : 0 ≤ edgeSum x k := add_nonneg (hxQ.1 k) (hxQ.1 (cycNext k))
      by_cases hp0 : edgeSum x k = 0
      · exact Or.inl hp0
      · have hp_pos : 0 < edgeSum x k := lt_of_le_of_ne hnn (Ne.symm hp0)
        right
        refine ⟨hxQ, hp_pos, hB_sub ?_⟩
        have hy1 := ((hcone_iff v1 x hp_pos).mp hx1).1
        have hy2 := ((hcone_iff v2 x hp_pos).mp hx2).1
        by_cases ho1 : (fun r : Fin d => (edgeSum x k)⁻¹ * x (omitIdx (cycNext k) r)) ∈ simplexOpen v1
        · exact Or.inr ⟨hy2, fun ho2 => Set.disjoint_left.mp hdisj ho1 ho2⟩
        · exact Or.inl ⟨hy1, ho1⟩
    exact measure_mono_null hsub (measure_union_null hzero_edge_null (hcone_null E12 hE12_meas hE12_zero))

end PlanarCycleGramRLCT
