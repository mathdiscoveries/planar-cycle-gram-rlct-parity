/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import PlanarCycleGramRLCT.Defs
public import PlanarCycleGramRLCT.Section1
public import PlanarCycleGramRLCT.Section2
public import PlanarCycleGramRLCT.Section4
public import PlanarCycleGramRLCT.PolytopeTriangulation
import all PlanarCycleGramRLCT.Section4
import all PlanarCycleGramRLCT.PolytopeTriangulation
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Degree.Defs
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Data.Finset.Powerset
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Section 5: Odd-Cycle Polynomial Expansion with Exponential Remainder

Proves Eqs. (7)–(9) and `theorem_odd_cycle_poly_expansion`:
for every odd `n ≥ 3`, there exist `ρ > 0`, `M > 0`, and `P : Polynomial ℝ` of exact degree
`n - 1` and leading coefficient `oddConst n` such that
`|Z_n(t) - t^{-n/2} P(log t)| ≤ M t^{-n/2 - ρ}` for all `t ≥ 2n`.
-/

open MeasureTheory Filter Topology

namespace PlanarCycleGramRLCT

/-! ### Part 1: Single-Coordinate Zeroing Lipschitz Bound (Eq. (7)) -/

/-- `|sincFun x ^ 2 - 1| ≤ |x|` for every `x : ℝ`. -/
lemma abs_sincFun_sq_sub_one_le_abs (x : ℝ) : |sincFun x ^ 2 - 1| ≤ |x| := by
  by_cases hx : |x| ≤ 1
  · calc |sincFun x ^ 2 - 1| ≤ x ^ 2 := abs_sincFun_sq_sub_one_le x
      _ = |x| * |x| := by rw [← sq_abs, sq]
      _ ≤ 1 * |x| := mul_le_mul_of_nonneg_right hx (abs_nonneg x)
      _ = |x| := one_mul _
  · push Not at hx
    have hnn : 0 ≤ sincFun x ^ 2 := sq_nonneg _
    have hle1 : sincFun x ^ 2 ≤ 1 := by
      unfold sincFun
      by_cases hx0 : x = 0
      · simp [hx0]
      · rw [if_neg hx0, div_pow, div_le_one (sq_pos_of_ne_zero hx0)]
        have habs := Real.abs_sin_le_abs (x := x)
        calc Real.sin x ^ 2 = |Real.sin x| ^ 2 := (sq_abs _).symm
          _ ≤ |x| ^ 2 := pow_le_pow_left₀ (abs_nonneg _) habs 2
          _ = x ^ 2 := sq_abs x
    rw [abs_le]
    exact ⟨by linarith, by linarith⟩

/-- Trigonometric identity `cos² a - cos² b = -sin(a + b) sin(a - b)`. -/
lemma cos_sq_sub_cos_sq_eq (a b : ℝ) :
    Real.cos a ^ 2 - Real.cos b ^ 2 = -Real.sin (a + b) * Real.sin (a - b) := by
  rw [Real.sin_add, Real.sin_sub]
  have h1 := Real.sin_sq_add_cos_sq a
  have h2 := Real.sin_sq_add_cos_sq b
  nlinarith

/-- Lipschitz bound `|cos² a - cos² b| ≤ |a - b|`. -/
lemma abs_cos_sq_sub_cos_sq_le (a b : ℝ) :
    |Real.cos a ^ 2 - Real.cos b ^ 2| ≤ |a - b| := by
  rw [cos_sq_sub_cos_sq_eq, neg_mul, abs_neg, abs_mul]
  calc |Real.sin (a + b)| * |Real.sin (a - b)|
      ≤ 1 * |a - b| :=
        mul_le_mul (Real.abs_sin_le_one _) (Real.abs_sin_le_abs) (abs_nonneg _) zero_le_one
    _ = |a - b| := one_mul _

/-- For `u ≥ 0` and `a > 0`, `u * exp(-a * u) ≤ 1 / a`. -/
lemma mul_exp_neg_le_inv {a u : ℝ} (ha : 0 < a) (hu : 0 ≤ u) :
    u * Real.exp (-a * u) ≤ 1 / a := by
  have h1 : a * u ≤ Real.exp (a * u) := by linarith [Real.add_one_le_exp (a * u)]
  have h2 : a * u * Real.exp (-a * u) ≤ 1 := by
    have hmul := mul_le_mul_of_nonneg_right h1 (Real.exp_nonneg (-a * u))
    have hcan : Real.exp (a * u) * Real.exp (-a * u) = 1 := by
      rw [← Real.exp_add]; simp
    linarith
  rw [le_div_iff₀' ha]
  linarith

/-- **Section 5, Eq. (7b):** Zeroing a single coordinate `h_j ↦ 0` perturbs `oddG n m h` by at
most `C * exp(-|m| / 2) * √(h_j)` uniformly over `m : ℝ` and `h ∈ [0, 1]^{n-1}`. -/
public lemma oddG_update_zero_sub_le {n : ℕ} (hn : 3 ≤ n) (hodd : Odd n) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (m : ℝ) (h : Fin (n - 1) → ℝ) (j : Fin (n - 1)),
        (∀ i, 0 ≤ h i ∧ h i ≤ 1) →
        |oddG n m h - oddG n m (Function.update h j 0)| ≤
          C * Real.exp (-|m| / 2) * Real.sqrt (h j) := by
  set d := n - 1
  have hd : 1 ≤ d := by omega
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  obtain ⟨C0, hC0, hG0⟩ := oddG_abs_le_exp_neg_abs hn hodd
  let a_w : ℝ := 2 / Real.pi ^ 2
  let c_v : ℝ := 1 / (8 * (d : ℝ))
  have haw : 0 < a_w := by positivity
  have hcv : 0 < c_v := by positivity
  -- Constant `K1` from Gaussian moments against `exp(-a_w * ∑ w_i²)`.
  let I0 : ℝ := ∫ w : Fin d → ℝ, Real.exp (-a_w * ∑ i : Fin d, w i ^ 2)
  let I1 : ℝ := ∫ w : Fin d → ℝ, (∑ i : Fin d, w i ^ 2) * Real.exp (-a_w * ∑ i : Fin d, w i ^ 2)
  let I2 : ℝ := ∫ w : Fin d → ℝ, (∑ i : Fin d, w i ^ 2) ^ 2 * Real.exp (-a_w * ∑ i : Fin d, w i ^ 2)
  have hI0_nn : 0 ≤ I0 := integral_nonneg fun _ => Real.exp_nonneg _
  have hI1_nn : 0 ≤ I1 := integral_nonneg fun _ =>
    mul_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Real.exp_nonneg _)
  have hI2_nn : 0 ≤ I2 := integral_nonneg fun _ => mul_nonneg (sq_nonneg _) (Real.exp_nonneg _)
  let K_lin : ℝ := (I0 + I2) + (1 / c_v) * (I0 + I1) + (2 / Real.pi) * (I0 + I1) + 1
  have hK_pos : 0 < K_lin := by positivity
  -- First prove the linear-in-`h_j` bound `|oddG n m h - oddG n m h'| ≤ K_lin * h j`.
  have hlin_bd : ∀ (m : ℝ) (h : Fin d → ℝ) (j : Fin d), (∀ i, 0 ≤ h i ∧ h i ≤ 1) →
      |oddG n m h - oddG n m (Function.update h j 0)| ≤ K_lin * h j := by
    intro m h j hh
    set v : ℝ := Real.exp m
    have hv : 0 < v := Real.exp_pos m
    set h' : Fin d → ℝ := Function.update h j 0
    have hh' : ∀ i, 0 ≤ h' i ∧ h' i ≤ 1 := fun i => by
      by_cases hi : i = j
      · subst hi; simp [h']
      · simp [h', Function.update_of_ne hi, hh i]
    have hbox_sub : angBox d v h ⊆ angBox d v h' := by
      intro w hw i
      by_cases hi : i = j
      · subst hi; simp only [h', Function.update_self, zero_mul, abs_zero]; positivity
      · simp only [h', Function.update_of_ne hi]; exact hw i
    have hint_h : IntegrableOn (fun w => Real.exp (-angPot n d v h w)) (angBox d v h) :=
      integrableOn_exp_neg_angPot n d hv h
    have hint_h' : IntegrableOn (fun w => Real.exp (-angPot n d v h' w)) (angBox d v h') :=
      integrableOn_exp_neg_angPot n d hv h'
    have hint_h'_on_h : IntegrableOn (fun w => Real.exp (-angPot n d v h' w)) (angBox d v h) :=
      hint_h'.mono_set hbox_sub
    have hdiff_split : angInt n d v h' - angInt n d v h =
        (∫ w in angBox d v h, (Real.exp (-angPot n d v h' w) - Real.exp (-angPot n d v h w))) +
        (∫ w in angBox d v h' \ angBox d v h, Real.exp (-angPot n d v h' w)) := by
      unfold angInt
      have hunion : angBox d v h' = angBox d v h ∪ (angBox d v h' \ angBox d v h) :=
        (Set.union_diff_cancel hbox_sub).symm
      have hdisj : Disjoint (angBox d v h) (angBox d v h' \ angBox d v h) :=
        disjoint_sdiff_self_right
      have hsplit := setIntegral_union hdisj
        ((measurableSet_angBox d v h').diff (measurableSet_angBox d v h))
        hint_h'_on_h (hint_h'.mono_set Set.diff_subset)
      rw [← hunion] at hsplit
      rw [hsplit, integral_sub hint_h'_on_h hint_h]
      ring
    -- Part A: common box integral bound.
    have hdom_A_int : Integrable (fun w : Fin d → ℝ =>
        h j * ((1 + (∑ i : Fin d, w i ^ 2) ^ 2) + (1 / c_v) * (1 + ∑ i : Fin d, w i ^ 2)) *
          Real.exp (-a_w * ∑ i : Fin d, w i ^ 2)) volume := by
      have h0 := integrable_pi_exp_neg_mul_sum_sq d haw
      have h1 := integrable_pi_sum_sq_mul_exp d haw
      have h2 := integrable_pi_sum_sq_sq_mul_exp d haw
      have hrew : (fun w : Fin d → ℝ =>
          h j * ((1 + (∑ i : Fin d, w i ^ 2) ^ 2) + (1 / c_v) * (1 + ∑ i : Fin d, w i ^ 2)) *
            Real.exp (-a_w * ∑ i : Fin d, w i ^ 2)) =
          (fun w : Fin d → ℝ =>
            (h j * (1 + 1 / c_v)) * Real.exp (-a_w * ∑ i : Fin d, w i ^ 2) +
            (h j * (1 / c_v)) * ((∑ i : Fin d, w i ^ 2) * Real.exp (-a_w * ∑ i : Fin d, w i ^ 2)) +
            h j * ((∑ i : Fin d, w i ^ 2) ^ 2 * Real.exp (-a_w * ∑ i : Fin d, w i ^ 2))) := by
        ext w; ring
      rw [hrew]
      exact ((h0.const_mul _).add (h1.const_mul _)).add (h2.const_mul _)
    have hpartA : v * |∫ w in angBox d v h,
        (Real.exp (-angPot n d v h' w) - Real.exp (-angPot n d v h w))| ≤
        h j * ((I0 + I2) + (1 / c_v) * (I0 + I1)) := by
      have hpt : ∀ w ∈ angBox d v h,
          v * |Real.exp (-angPot n d v h' w) - Real.exp (-angPot n d v h w)| ≤
            h j * ((1 + (∑ i : Fin d, w i ^ 2) ^ 2) + (1 / c_v) * (1 + ∑ i : Fin d, w i ^ 2)) *
              Real.exp (-a_w * ∑ i : Fin d, w i ^ 2) := by
        intro w hw
        have hw' : w ∈ angBox d v h' := hbox_sub hw
        have hlow1 : a_w * ∑ i : Fin d, w i ^ 2 + c_v * v ^ 2 ≤ angPot n d v h w :=
          angPot_odd_ge hodd hd hv hh hw
        have hlow2 : a_w * ∑ i : Fin d, w i ^ 2 + c_v * v ^ 2 ≤ angPot n d v h' w :=
          angPot_odd_ge hodd hd hv hh' hw'
        have hexp_diff := abs_exp_neg_sub_le hlow2 hlow1
        -- Bound `|angPot h' - angPot h|`:
        have hpot_diff : |angPot n d v h' w - angPot n d v h w| ≤
            h j * (|w j| ^ 3 / v + v * |w j|) := by
          unfold angPot
          have hsum_diff :
              (∑ i : Fin d, w i ^ 2 * sincFun (h' i * w i / v) ^ 2) -
              (∑ i : Fin d, w i ^ 2 * sincFun (h i * w i / v) ^ 2) =
              w j ^ 2 * (1 - sincFun (h j * w j / v) ^ 2) := by
            rw [← Finset.sum_sub_distrib, Finset.sum_eq_single j]
            · simp [h', sincFun]; split_ifs <;> ring
            · intro i _ hi; simp [h', Function.update_of_ne hi]
            · intro hj; exact False.elim (hj (Finset.mem_univ _))
          have hct_eq : ∀ x : ℝ, closingTrig n x = Real.cos x ^ 2 := fun x => by
            unfold closingTrig; rw [if_neg (Nat.not_even_iff_odd.mpr hodd)]
          have harg_diff : (∑ i : Fin d, h' i * w i / v) - (∑ i : Fin d, h i * w i / v) =
              -(h j * w j / v) := by
            rw [← Finset.sum_sub_distrib, Finset.sum_eq_single j]
            · simp [h']
            · intro i _ hi; simp [h', Function.update_of_ne hi]
            · intro hj; exact False.elim (hj (Finset.mem_univ _))
          have hterm1 : |w j ^ 2 * (1 - sincFun (h j * w j / v) ^ 2)| ≤ h j * (|w j| ^ 3 / v) := by
            rw [abs_mul, abs_of_nonneg (sq_nonneg _), abs_sub_comm]
            have hs := abs_sincFun_sq_sub_one_le_abs (h j * w j / v)
            rw [abs_div, abs_mul, abs_of_nonneg (hh j).1, abs_of_pos hv] at hs
            have hw2 : w j ^ 2 = |w j| ^ 2 := (sq_abs _).symm
            calc w j ^ 2 * |sincFun (h j * w j / v) ^ 2 - 1|
                ≤ w j ^ 2 * (h j * |w j| / v) := mul_le_mul_of_nonneg_left hs (sq_nonneg _)
              _ = h j * (|w j| ^ 3 / v) := by rw [hw2]; ring
          have hterm2 : |v ^ 2 * (closingTrig n (∑ i : Fin d, h' i * w i / v) -
              closingTrig n (∑ i : Fin d, h i * w i / v))| ≤ h j * (v * |w j|) := by
            rw [hct_eq, hct_eq, abs_mul, abs_of_nonneg (sq_nonneg _)]
            have hc := abs_cos_sq_sub_cos_sq_le
              (∑ i : Fin d, h' i * w i / v) (∑ i : Fin d, h i * w i / v)
            rw [harg_diff, abs_neg, abs_div, abs_mul, abs_of_nonneg (hh j).1, abs_of_pos hv] at hc
            calc v ^ 2 * |Real.cos _ ^ 2 - Real.cos _ ^ 2|
                ≤ v ^ 2 * (h j * |w j| / v) := mul_le_mul_of_nonneg_left hc (sq_nonneg _)
              _ = h j * (v * |w j|) := by field_simp [hv.ne']
          have hrew : (∑ i : Fin d, w i ^ 2 * sincFun (h' i * w i / v) ^ 2) +
                v ^ 2 * closingTrig n (∑ i : Fin d, h' i * w i / v) -
              ((∑ i : Fin d, w i ^ 2 * sincFun (h i * w i / v) ^ 2) +
                v ^ 2 * closingTrig n (∑ i : Fin d, h i * w i / v)) =
              w j ^ 2 * (1 - sincFun (h j * w j / v) ^ 2) +
              v ^ 2 * (closingTrig n (∑ i : Fin d, h' i * w i / v) -
                closingTrig n (∑ i : Fin d, h i * w i / v)) := by
            linarith [hsum_diff]
          rw [hrew]
          exact (abs_add_le _ _).trans (by linarith)
        -- Bound `|w j|^3 ≤ 1 + (∑ w_i^2)^2`, `|w j| ≤ 1 + ∑ w_i^2`, and `v^2 * exp(-c_v * v^2) ≤ 1 / c_v`.
        set S := ∑ i : Fin d, w i ^ 2
        have hwj2_le : w j ^ 2 ≤ S :=
          Finset.single_le_sum (fun i _ => sq_nonneg (w i)) (Finset.mem_univ j)
        have hwj_abs_le : |w j| ≤ 1 + S := by
          have : |w j| ≤ 1 + |w j| ^ 2 := by nlinarith [abs_nonneg (w j)]
          rw [sq_abs] at this; linarith
        have hwj3_le : |w j| ^ 3 ≤ 1 + S ^ 2 := by
          have h1 : |w j| ^ 3 ≤ 1 + |w j| ^ 4 := by
            by_cases hw1 : |w j| ≤ 1
            · have : |w j| ^ 3 ≤ 1 := by
                have := pow_le_pow_left₀ (abs_nonneg (w j)) hw1 3; simpa using this
              linarith [pow_nonneg (abs_nonneg (w j)) 4]
            · push Not at hw1
              have : |w j| ^ 3 ≤ |w j| ^ 4 := by nlinarith [pow_nonneg (abs_nonneg (w j)) 3]
              linarith
          have h4 : |w j| ^ 4 ≤ S ^ 2 := by
            have : |w j| ^ 4 = (w j ^ 2) ^ 2 := by rw [← sq_abs (w j)]; ring
            rw [this]
            exact pow_le_pow_left₀ (sq_nonneg _) hwj2_le 2
          linarith
        have hv2_exp : v ^ 2 * Real.exp (-c_v * v ^ 2) ≤ 1 / c_v :=
          mul_exp_neg_le_inv hcv (sq_nonneg v)
        have hv_exp1 : Real.exp (-c_v * v ^ 2) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg v])
        have hexp_split : Real.exp (-(a_w * S + c_v * v ^ 2)) =
            Real.exp (-c_v * v ^ 2) * Real.exp (-a_w * S) := by
          rw [← Real.exp_add]; congr 1; ring
        have h1 : v * |Real.exp (-angPot n d v h' w) - Real.exp (-angPot n d v h w)| ≤
            v * (Real.exp (-(a_w * S + c_v * v ^ 2)) * (h j * (|w j| ^ 3 / v + v * |w j|))) :=
          mul_le_mul_of_nonneg_left
            (hexp_diff.trans (mul_le_mul_of_nonneg_left hpot_diff (Real.exp_nonneg _))) hv.le
        rw [hexp_split] at h1
        have halg : v * (Real.exp (-c_v * v ^ 2) * Real.exp (-a_w * S) *
              (h j * (|w j| ^ 3 / v + v * |w j|))) =
            h j * (|w j| ^ 3 * Real.exp (-c_v * v ^ 2) +
              (v ^ 2 * Real.exp (-c_v * v ^ 2)) * |w j|) * Real.exp (-a_w * S) := by
          field_simp [hv.ne']
        rw [halg] at h1
        have hbracket : |w j| ^ 3 * Real.exp (-c_v * v ^ 2) +
              (v ^ 2 * Real.exp (-c_v * v ^ 2)) * |w j| ≤
            (1 + S ^ 2) + (1 / c_v) * (1 + S) := by
          have ha : |w j| ^ 3 * Real.exp (-c_v * v ^ 2) ≤ 1 + S ^ 2 := by
            calc |w j| ^ 3 * Real.exp (-c_v * v ^ 2)
                ≤ |w j| ^ 3 * 1 := mul_le_mul_of_nonneg_left hv_exp1 (pow_nonneg (abs_nonneg _) 3)
              _ ≤ 1 + S ^ 2 := by linarith
          have hb : (v ^ 2 * Real.exp (-c_v * v ^ 2)) * |w j| ≤ (1 / c_v) * (1 + S) :=
            mul_le_mul hv2_exp hwj_abs_le (abs_nonneg _) (by positivity)
          linarith
        exact h1.trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hbracket (hh j).1) (Real.exp_nonneg _))
      have habs_int : |∫ w in angBox d v h, (Real.exp (-angPot n d v h' w) - Real.exp (-angPot n d v h w))| ≤
          ∫ w in angBox d v h, |Real.exp (-angPot n d v h' w) - Real.exp (-angPot n d v h w)| :=
        abs_integral_le_integral_abs
      have hmul_int : v * ∫ w in angBox d v h, |Real.exp (-angPot n d v h' w) - Real.exp (-angPot n d v h w)| ≤
          ∫ w : Fin d → ℝ,
            h j * ((1 + (∑ i : Fin d, w i ^ 2) ^ 2) + (1 / c_v) * (1 + ∑ i : Fin d, w i ^ 2)) *
              Real.exp (-a_w * ∑ i : Fin d, w i ^ 2) := by
        rw [← integral_const_mul]
        calc (∫ w in angBox d v h, v * |Real.exp (-angPot n d v h' w) - Real.exp (-angPot n d v h w)|)
            ≤ ∫ w in angBox d v h,
                h j * ((1 + (∑ i : Fin d, w i ^ 2) ^ 2) + (1 / c_v) * (1 + ∑ i : Fin d, w i ^ 2)) *
                  Real.exp (-a_w * ∑ i : Fin d, w i ^ 2) := by
              refine setIntegral_mono_on ((hint_h'_on_h.sub hint_h).abs.const_mul v)
                hdom_A_int.integrableOn (measurableSet_angBox d v h) hpt
          _ ≤ ∫ w : Fin d → ℝ,
                h j * ((1 + (∑ i : Fin d, w i ^ 2) ^ 2) + (1 / c_v) * (1 + ∑ i : Fin d, w i ^ 2)) *
                  Real.exp (-a_w * ∑ i : Fin d, w i ^ 2) := by
              refine setIntegral_le_integral hdom_A_int (Filter.Eventually.of_forall fun w => ?_)
              have hS : 0 ≤ ∑ i : Fin d, w i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
              have hh0 := (hh j).1
              positivity
      have hdom_eval : (∫ w : Fin d → ℝ,
          h j * ((1 + (∑ i : Fin d, w i ^ 2) ^ 2) + (1 / c_v) * (1 + ∑ i : Fin d, w i ^ 2)) *
            Real.exp (-a_w * ∑ i : Fin d, w i ^ 2)) =
          h j * ((I0 + I2) + (1 / c_v) * (I0 + I1)) := by
        have h0 := integrable_pi_exp_neg_mul_sum_sq d haw
        have h1 := integrable_pi_sum_sq_mul_exp d haw
        have h2 := integrable_pi_sum_sq_sq_mul_exp d haw
        have hrew : (fun w : Fin d → ℝ =>
            h j * ((1 + (∑ i : Fin d, w i ^ 2) ^ 2) + (1 / c_v) * (1 + ∑ i : Fin d, w i ^ 2)) *
              Real.exp (-a_w * ∑ i : Fin d, w i ^ 2)) =
            (fun w : Fin d → ℝ =>
              (h j * (1 + 1 / c_v)) * Real.exp (-a_w * ∑ i : Fin d, w i ^ 2) +
              (h j * (1 / c_v)) * ((∑ i : Fin d, w i ^ 2) * Real.exp (-a_w * ∑ i : Fin d, w i ^ 2)) +
              h j * ((∑ i : Fin d, w i ^ 2) ^ 2 * Real.exp (-a_w * ∑ i : Fin d, w i ^ 2))) := by
          ext w; ring
        have hA : Integrable (fun w : Fin d → ℝ =>
            (h j * (1 + 1 / c_v)) * Real.exp (-a_w * ∑ i : Fin d, w i ^ 2) +
            (h j * (1 / c_v)) * ((∑ i : Fin d, w i ^ 2) * Real.exp (-a_w * ∑ i : Fin d, w i ^ 2))) :=
          (h0.const_mul _).add (h1.const_mul _)
        rw [hrew, integral_add hA (h2.const_mul _),
          integral_add (h0.const_mul _) (h1.const_mul _),
          integral_const_mul, integral_const_mul, integral_const_mul]
        simp only [I0, I1, I2]; ring
      exact (mul_le_mul_of_nonneg_left habs_int hv.le).trans (hmul_int.trans hdom_eval.le)
    -- Part B: extra box `angBox d v h' \ angBox d v h`.
    have hdom_B_int : Integrable (fun w : Fin d → ℝ =>
        (2 / Real.pi) * h j * (1 + ∑ i : Fin d, w i ^ 2) *
          Real.exp (-a_w * ∑ i : Fin d, w i ^ 2)) volume := by
      have h0 := integrable_pi_exp_neg_mul_sum_sq d haw
      have h1 := integrable_pi_sum_sq_mul_exp d haw
      have hrew : (fun w : Fin d → ℝ =>
          (2 / Real.pi) * h j * (1 + ∑ i : Fin d, w i ^ 2) *
            Real.exp (-a_w * ∑ i : Fin d, w i ^ 2)) =
          (fun w : Fin d → ℝ =>
            ((2 / Real.pi) * h j) * Real.exp (-a_w * ∑ i : Fin d, w i ^ 2) +
            ((2 / Real.pi) * h j) * ((∑ i : Fin d, w i ^ 2) * Real.exp (-a_w * ∑ i : Fin d, w i ^ 2))) := by
        ext w; ring
      rw [hrew]
      exact (h0.const_mul _).add (h1.const_mul _)
    have hpartB : v * |∫ w in angBox d v h' \ angBox d v h, Real.exp (-angPot n d v h' w)| ≤
        h j * ((2 / Real.pi) * (I0 + I1)) := by
      have hnn_int : 0 ≤ ∫ w in angBox d v h' \ angBox d v h, Real.exp (-angPot n d v h' w) :=
        setIntegral_nonneg_of_ae (Filter.Eventually.of_forall fun _ => Real.exp_nonneg _)
      rw [abs_of_nonneg hnn_int, ← integral_const_mul]
      have hpt : ∀ w ∈ angBox d v h' \ angBox d v h,
          v * Real.exp (-angPot n d v h' w) ≤
            (2 / Real.pi) * h j * (1 + ∑ i : Fin d, w i ^ 2) *
              Real.exp (-a_w * ∑ i : Fin d, w i ^ 2) := by
        intro w ⟨hw', hwnot⟩
        have hgt : Real.pi * v / 2 < |h j * w j| := by
          by_contra hle; push Not at hle
          apply hwnot
          intro i
          by_cases hi : i = j
          · subst hi; exact hle
          · have := hw' i; simpa [h', Function.update_of_ne hi] using this
        rw [abs_mul, abs_of_nonneg (hh j).1] at hgt
        have hv_le : v ≤ (2 / Real.pi) * h j * |w j| := by
          have hpi : 0 < Real.pi := Real.pi_pos
          have h1 : Real.pi * v ≤ 2 * (h j * |w j|) := by linarith
          calc v = (Real.pi * v) / Real.pi := by field_simp [hpi.ne']
            _ ≤ (2 * (h j * |w j|)) / Real.pi := div_le_div_of_nonneg_right h1 hpi.le
            _ = (2 / Real.pi) * h j * |w j| := by ring
        have hlow := angPot_odd_ge hodd hd hv hh' hw'
        have hexp_le : Real.exp (-angPot n d v h' w) ≤ Real.exp (-a_w * ∑ i : Fin d, w i ^ 2) := by
          apply Real.exp_le_exp.mpr
          have : 0 ≤ c_v * v ^ 2 := by positivity
          linarith
        have hwj_le : |w j| ≤ 1 + ∑ i : Fin d, w i ^ 2 := by
          have h1 : |w j| ≤ 1 + |w j| ^ 2 := by nlinarith [abs_nonneg (w j)]
          rw [sq_abs] at h1
          have h2 : w j ^ 2 ≤ ∑ i : Fin d, w i ^ 2 :=
            Finset.single_le_sum (fun i _ => sq_nonneg (w i)) (Finset.mem_univ j)
          linarith
        calc v * Real.exp (-angPot n d v h' w)
            ≤ ((2 / Real.pi) * h j * |w j|) * Real.exp (-a_w * ∑ i : Fin d, w i ^ 2) :=
              mul_le_mul hv_le hexp_le (Real.exp_nonneg _) (by have := (hh j).1; positivity)
          _ ≤ ((2 / Real.pi) * h j * (1 + ∑ i : Fin d, w i ^ 2)) *
                Real.exp (-a_w * ∑ i : Fin d, w i ^ 2) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hwj_le (by have := (hh j).1; positivity))
                (Real.exp_nonneg _)
      calc (∫ w in angBox d v h' \ angBox d v h, v * Real.exp (-angPot n d v h' w))
          ≤ ∫ w in angBox d v h' \ angBox d v h,
              (2 / Real.pi) * h j * (1 + ∑ i : Fin d, w i ^ 2) *
                Real.exp (-a_w * ∑ i : Fin d, w i ^ 2) :=
            setIntegral_mono_on ((hint_h'.mono_set Set.diff_subset).const_mul v)
              hdom_B_int.integrableOn
              ((measurableSet_angBox d v h').diff (measurableSet_angBox d v h)) hpt
        _ ≤ ∫ w : Fin d → ℝ,
              (2 / Real.pi) * h j * (1 + ∑ i : Fin d, w i ^ 2) *
                Real.exp (-a_w * ∑ i : Fin d, w i ^ 2) :=
            setIntegral_le_integral hdom_B_int (Filter.Eventually.of_forall fun w => by
              have hS : 0 ≤ ∑ i : Fin d, w i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
              have := (hh j).1; positivity)
        _ = h j * ((2 / Real.pi) * (I0 + I1)) := by
            have h0 := integrable_pi_exp_neg_mul_sum_sq d haw
            have h1 := integrable_pi_sum_sq_mul_exp d haw
            have hrew : (fun w : Fin d → ℝ =>
                (2 / Real.pi) * h j * (1 + ∑ i : Fin d, w i ^ 2) *
                  Real.exp (-a_w * ∑ i : Fin d, w i ^ 2)) =
                (fun w : Fin d → ℝ =>
                  ((2 / Real.pi) * h j) * Real.exp (-a_w * ∑ i : Fin d, w i ^ 2) +
                  ((2 / Real.pi) * h j) * ((∑ i : Fin d, w i ^ 2) * Real.exp (-a_w * ∑ i : Fin d, w i ^ 2))) := by
              ext w; ring
            rw [hrew, integral_add (h0.const_mul _) (h1.const_mul _),
              integral_const_mul, integral_const_mul]
            simp only [I0, I1]; ring
    -- Combine Parts A & B.
    unfold oddG
    rw [abs_sub_comm, ← mul_sub, abs_mul, abs_of_pos hv, hdiff_split]
    calc v * |(∫ w in angBox d v h, (Real.exp (-angPot n d v h' w) - Real.exp (-angPot n d v h w))) +
            (∫ w in angBox d v h' \ angBox d v h, Real.exp (-angPot n d v h' w))|
        ≤ v * (|∫ w in angBox d v h, (Real.exp (-angPot n d v h' w) - Real.exp (-angPot n d v h w))| +
            |∫ w in angBox d v h' \ angBox d v h, Real.exp (-angPot n d v h' w)|) :=
          mul_le_mul_of_nonneg_left (abs_add_le _ _) hv.le
      _ = v * |∫ w in angBox d v h, (Real.exp (-angPot n d v h' w) - Real.exp (-angPot n d v h w))| +
          v * |∫ w in angBox d v h' \ angBox d v h, Real.exp (-angPot n d v h' w)| := mul_add _ _ _
      _ ≤ h j * ((I0 + I2) + (1 / c_v) * (I0 + I1)) + h j * ((2 / Real.pi) * (I0 + I1)) :=
          add_le_add hpartA hpartB
      _ ≤ K_lin * h j := by
          have := (hh j).1
          simp only [K_lin]; nlinarith
  -- Geometric mean of `hlin_bd` and `2 * C0 * exp(-|m|)`.
  refine ⟨Real.sqrt (2 * C0 * K_lin), Real.sqrt_pos.mpr (by positivity), fun m h j hh => ?_⟩
  set h' := Function.update h j 0
  have hh' : ∀ i, 0 ≤ h' i ∧ h' i ≤ 1 := fun i => by
    by_cases hi : i = j
    · subst hi; simp [h']
    · simp [h', Function.update_of_ne hi, hh i]
  have hB1 : |oddG n m h - oddG n m h'| ≤ K_lin * h j := hlin_bd m h j hh
  have hB2 : |oddG n m h - oddG n m h'| ≤ 2 * C0 * Real.exp (-|m|) := by
    calc |oddG n m h - oddG n m h'|
        ≤ |oddG n m h| + |oddG n m h'| := abs_sub _ _
      _ ≤ C0 * Real.exp (-|m|) + C0 * Real.exp (-|m|) := add_le_add (hG0 m h hh) (hG0 m h' hh')
      _ = 2 * C0 * Real.exp (-|m|) := by ring
  have hsq : |oddG n m h - oddG n m h'| ^ 2 ≤
      (2 * C0 * K_lin) * Real.exp (-|m|) * h j := by
    have hmul := mul_le_mul hB2 hB1 (abs_nonneg _) (by positivity)
    linarith [sq (|oddG n m h - oddG n m h'|)]
  have hsqrt := Real.sqrt_le_sqrt hsq
  rw [Real.sqrt_sq (abs_nonneg _), Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity)] at hsqrt
  have hexp_sqrt : Real.sqrt (Real.exp (-|m|)) = Real.exp (-|m| / 2) := by
    rw [Real.sqrt_eq_iff_eq_sq (Real.exp_nonneg _) (Real.exp_nonneg _), ← Real.exp_nat_mul]
    congr 1; push_cast; ring
  rwa [hexp_sqrt] at hsqrt

/-- Iterated coordinate-zeroing bound: zeroing a finite subset `F` of coordinates perturbs `oddG`
by at most `C * exp(-|m| / 2) * ∑ j ∈ F, √(h j)`. -/
lemma oddG_zero_finset_sub_le {n : ℕ} (hn : 3 ≤ n) (hodd : Odd n) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (m : ℝ) (h : Fin (n - 1) → ℝ) (F : Finset (Fin (n - 1))),
        (∀ i, 0 ≤ h i ∧ h i ≤ 1) →
        |oddG n m h - oddG n m (fun i => if i ∈ F then 0 else h i)| ≤
          C * Real.exp (-|m| / 2) * ∑ j ∈ F, Real.sqrt (h j) := by
  classical
  obtain ⟨C, hC, hstep⟩ := oddG_update_zero_sub_le hn hodd
  refine ⟨C, hC, fun m h F hh => ?_⟩
  induction F using Finset.induction_on with
  | empty => simp
  | @insert j0 F hj0 ih =>
      let hF : Fin (n - 1) → ℝ := fun i => if i ∈ F then 0 else h i
      have hhF : ∀ i, 0 ≤ hF i ∧ hF i ≤ 1 := fun i => by
        simp only [hF]; split_ifs <;> [exact ⟨le_rfl, zero_le_one⟩; exact hh i]
      have hupd : Function.update hF j0 0 = fun i => if i ∈ insert j0 F then 0 else h i := by
        ext i
        by_cases hi : i = j0
        · subst hi; simp [Function.update_self]
        · simp [Function.update_of_ne hi, hF, hi]
      have hj0_val : hF j0 = h j0 := by simp [hF, hj0]
      have h1 := hstep m hF j0 hhF
      rw [hupd, hj0_val] at h1
      calc |oddG n m h - oddG n m (fun i => if i ∈ insert j0 F then 0 else h i)|
          = |(oddG n m h - oddG n m hF) +
              (oddG n m hF - oddG n m (fun i => if i ∈ insert j0 F then 0 else h i))| := by ring_nf
        _ ≤ |oddG n m h - oddG n m hF| +
            |oddG n m hF - oddG n m (fun i => if i ∈ insert j0 F then 0 else h i)| := abs_add_le _ _
        _ ≤ C * Real.exp (-|m| / 2) * (∑ j ∈ F, Real.sqrt (h j)) +
            C * Real.exp (-|m| / 2) * Real.sqrt (h j0) := add_le_add ih h1
        _ = C * Real.exp (-|m| / 2) * ∑ j ∈ insert j0 F, Real.sqrt (h j) := by
            rw [Finset.sum_insert hj0]; ring

/-! ### Part 2: Simplex-Sum Orthant Integration Identity -/

/-- Integrating `φ(∑_{j : Fin ℓ} x_j)` over `[0, ∞)^ℓ` reduces to
`((ℓ - 1)! )⁻¹ * ∫_{R > 0} R^{ℓ-1} φ(R) dR` for `ℓ ≥ 1`. -/
lemma integral_orthant_comp_sum :
    ∀ (l : ℕ) (_hl : 1 ≤ l) (φ : ℝ → ℝ),
      Measurable φ →
      IntegrableOn (fun R : ℝ => R ^ (l - 1) * φ R) (Set.Ioi (0 : ℝ)) →
      IntegrableOn (fun x : Fin l → ℝ => φ (∑ j : Fin l, x j))
        {x : Fin l → ℝ | ∀ j : Fin l, 0 ≤ x j} ∧
      (∫ x in {x : Fin l → ℝ | ∀ j : Fin l, 0 ≤ x j}, φ (∑ j : Fin l, x j)) =
        ((Nat.factorial (l - 1) : ℝ))⁻¹ *
          ∫ R in Set.Ioi (0 : ℝ), R ^ (l - 1) * φ R
  | 0, hl, _, _, _ => by omega
  | 1, _, φ, _, hφ_int => by
      simp only [Nat.sub_self, pow_zero, one_mul, Nat.factorial_zero, Nat.cast_one, inv_one] at hφ_int ⊢
      let e : (Fin 1 → ℝ) ≃ᵐ ℝ := MeasurableEquiv.funUnique (Fin 1) ℝ
      have hmp : MeasurePreserving e volume volume :=
        MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ
      have hpre : e ⁻¹' Set.Ici (0 : ℝ) = {x : Fin 1 → ℝ | ∀ j : Fin 1, 0 ≤ x j} := by
        ext x; simp [e, Fin.forall_fin_one]
      have hIci : IntegrableOn φ (Set.Ici (0 : ℝ)) := by
        rwa [IntegrableOn, ← Measure.restrict_congr_set Ioi_ae_eq_Ici]
      have hcomp_int : IntegrableOn (fun x : Fin 1 → ℝ => φ (e x))
          {x : Fin 1 → ℝ | ∀ j : Fin 1, 0 ≤ x j} := by
        rw [← hpre]
        exact (hmp.integrableOn_comp_preimage e.measurableEmbedding (s := Set.Ici 0)).mpr hIci
      have hsum_eq : ∀ x : Fin 1 → ℝ, ∑ j : Fin 1, x j = e x := fun x => by
        simp [e]
      simp_rw [hsum_eq]
      refine ⟨hcomp_int, ?_⟩
      rw [← hpre, hmp.setIntegral_preimage_emb e.measurableEmbedding φ (Set.Ici 0),
        Measure.restrict_congr_set Ioi_ae_eq_Ici.symm]
  | l + 2, _, φ, hφ_meas, hφ_int => by
      -- Induct from `l + 1` to `l + 2`: split off coordinate `0` (`x0 ≥ 0`) and tail `y ∈ [0, ∞)^{l+1}`.
      set k := l + 1
      have hk1 : 1 ≤ k := by omega
      have hφ_int_k : IntegrableOn (fun R : ℝ => R ^ k * φ R) (Set.Ioi (0 : ℝ)) := by
        simpa [k] using hφ_int
      -- First prove joint integrability on `(0, ∞) × (0, ∞)` of `(x0, u) ↦ u^{k-1} * φ(x0 + u)`
      -- via the shear `(x0, u) ↦ (R = x0 + u, u)` on `{0 < u < R}`!
      let S2 : Set (ℝ × ℝ) := {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2}
      let T2 : Set (ℝ × ℝ) := {p : ℝ × ℝ | 0 < p.2 ∧ p.2 < p.1}
      let sh : ℝ × ℝ ≃ᵐ ℝ × ℝ :=
        { toFun := fun p => (p.1 + p.2, p.2)
          invFun := fun p => (p.1 - p.2, p.2)
          left_inv := fun p => by ext <;> simp
          right_inv := fun p => by ext <;> simp
          measurable_toFun := by exact (measurable_fst.add measurable_snd).prodMk measurable_snd
          measurable_invFun := by exact (measurable_fst.sub measurable_snd).prodMk measurable_snd }
      have hsh_mp : MeasurePreserving sh volume volume := by
        refine ⟨sh.measurable, ?_⟩
        ext s hs
        rw [Measure.map_apply sh.measurable hs, Measure.volume_eq_prod,
          Measure.prod_apply_symm (sh.measurable hs), Measure.prod_apply_symm hs]
        refine lintegral_congr fun u => ?_
        have hpre : (Prod.mk · u) ⁻¹' (sh ⁻¹' s) = (fun x => x + u) ⁻¹' ((Prod.mk · u) ⁻¹' s) := by
          ext x; simp [sh]
        rw [hpre]
        exact (measurePreserving_add_right volume u).measure_preimage
          (measurable_prodMk_right hs).nullMeasurableSet
      have hpre_T2 : sh ⁻¹' T2 = S2 := by
        ext ⟨x0, u⟩; simp [sh, S2, T2, and_comm]
      have hT2_meas : MeasurableSet T2 :=
        (isOpen_lt continuous_const continuous_snd).measurableSet.inter
          (isOpen_lt continuous_snd continuous_fst).measurableSet
      have hS2_meas : MeasurableSet S2 :=
        (isOpen_lt continuous_const continuous_fst).measurableSet.inter
          (isOpen_lt continuous_const continuous_snd).measurableSet
      -- Integrability of `(R, u) ↦ u^{k-1} * φ R` on `T2`.
      have hT2_int : IntegrableOn (fun p : ℝ × ℝ => p.2 ^ (k - 1) * φ p.1) T2 := by
        rw [← integrable_indicator_iff hT2_meas, Measure.volume_eq_prod]
        have hT2_aesm : AEStronglyMeasurable
            (T2.indicator fun p : ℝ × ℝ => p.2 ^ (k - 1) * φ p.1) (volume.prod volume) :=
          ((by fun_prop : Measurable fun p : ℝ × ℝ => p.2 ^ (k - 1) * φ p.1).indicator
            hT2_meas).aestronglyMeasurable
        rw [integrable_prod_iff hT2_aesm]
        have hslice_int : ∀ R : ℝ,
            Integrable (fun u : ℝ => T2.indicator (fun p : ℝ × ℝ => p.2 ^ (k - 1) * φ p.1) (R, u)) volume := by
          intro R
          by_cases hR : 0 < R
          · have hset : Prod.mk R ⁻¹' T2 = Set.Ioo (0 : ℝ) R := by ext u; simp [T2]
            have hind : (fun u : ℝ => T2.indicator (fun p : ℝ × ℝ => p.2 ^ (k - 1) * φ p.1) (R, u)) =
                (Set.Ioo (0 : ℝ) R).indicator (fun u : ℝ => u ^ (k - 1) * φ R) := by
              ext u
              by_cases hu : u ∈ Set.Ioo (0 : ℝ) R
              · rw [Set.indicator_of_mem hu, Set.indicator_of_mem (show (R, u) ∈ T2 from hu)]
              · rw [Set.indicator_of_notMem hu, Set.indicator_of_notMem (show (R, u) ∉ T2 from hu)]
            rw [hind, integrable_indicator_iff measurableSet_Ioo]
            exact ((continuous_pow (k - 1)).mul continuous_const).continuousOn.integrableOn_Icc.mono_set
              Set.Ioo_subset_Icc_self
          · have h0 : (fun u : ℝ => T2.indicator (fun p : ℝ × ℝ => p.2 ^ (k - 1) * φ p.1) (R, u)) = 0 := by
              ext u
              have hnot : (R, u) ∉ T2 := fun h => hR (lt_trans h.1 h.2)
              simp [Set.indicator_of_notMem hnot]
            rw [h0]; exact integrable_zero _ _ _
        refine ⟨Filter.Eventually.of_forall hslice_int, ?_⟩
        -- Outer norm integral: for `R > 0`, `∫_{u ∈ (0, R)} u^{k-1} |φ R| du = (R^k / k) |φ R|`.
        have houter_eq : ∀ R : ℝ,
            (∫ u : ℝ, ‖T2.indicator (fun p : ℝ × ℝ => p.2 ^ (k - 1) * φ p.1) (R, u)‖) =
              (Set.Ioi (0 : ℝ)).indicator (fun R => (k : ℝ)⁻¹ * (R ^ k * |φ R|)) R := by
          intro R
          by_cases hR : 0 < R
          · rw [Set.indicator_of_mem (show R ∈ Set.Ioi (0 : ℝ) from hR)]
            have hind : (fun u : ℝ => ‖T2.indicator (fun p : ℝ × ℝ => p.2 ^ (k - 1) * φ p.1) (R, u)‖) =
                (Set.Ioo (0 : ℝ) R).indicator (fun u : ℝ => u ^ (k - 1) * |φ R|) := by
              ext u
              by_cases hu : u ∈ Set.Ioo (0 : ℝ) R
              · rw [Set.indicator_of_mem hu, Set.indicator_of_mem (show (R, u) ∈ T2 from hu),
                  Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hu.1.le _)]
              · rw [Set.indicator_of_notMem hu, Set.indicator_of_notMem (show (R, u) ∉ T2 from hu),
                  norm_zero]
            rw [hind, integral_indicator measurableSet_Ioo, integral_mul_const,
              Measure.restrict_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le hR.le,
              integral_pow]
            have hk_eq : k - 1 + 1 = k := by omega
            rw [hk_eq, zero_pow (by omega : k ≠ 0), sub_zero]
            simp only [Nat.cast_sub hk1, Nat.cast_one]
            ring
          · rw [Set.indicator_of_notMem (show R ∉ Set.Ioi (0 : ℝ) from hR)]
            refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun u => ?_)
            have hnot : (R, u) ∉ T2 := fun h => hR (lt_trans h.1 h.2)
            simp [Set.indicator_of_notMem hnot]
        simp_rw [houter_eq]
        rw [integrable_indicator_iff measurableSet_Ioi]
        have hnorm : IntegrableOn (fun R : ℝ => R ^ k * |φ R|) (Set.Ioi (0 : ℝ)) := by
          refine IntegrableOn.congr_fun hφ_int_k.abs (fun R hR => ?_) measurableSet_Ioi
          rw [abs_mul, abs_of_pos (pow_pos hR k)]
        exact hnorm.const_mul _
      -- Pull back integrability & integral to `S2` via `sh`.
      have hS2_int : IntegrableOn (fun p : ℝ × ℝ => p.2 ^ (k - 1) * φ (p.1 + p.2)) S2 := by
        rw [← hpre_T2]
        exact (hsh_mp.integrableOn_comp_preimage sh.measurableEmbedding (s := T2)
          (f := fun p : ℝ × ℝ => p.2 ^ (k - 1) * φ p.1)).mpr hT2_int
      have hS2_eq : (∫ p in S2, p.2 ^ (k - 1) * φ (p.1 + p.2)) =
          (k : ℝ)⁻¹ * ∫ R in Set.Ioi (0 : ℝ), R ^ k * φ R := by
        rw [← hpre_T2]
        have h1 := hsh_mp.setIntegral_preimage_emb sh.measurableEmbedding
          (fun p : ℝ × ℝ => p.2 ^ (k - 1) * φ p.1) T2
        have h1' : (∫ p in sh ⁻¹' T2, p.2 ^ (k - 1) * φ (p.1 + p.2)) =
            ∫ p in T2, p.2 ^ (k - 1) * φ p.1 := h1
        rw [h1', ← integral_indicator hT2_meas, Measure.volume_eq_prod]
        rw [MeasureTheory.integral_prod _ ((integrable_indicator_iff hT2_meas).mpr hT2_int)]
        have hinner : ∀ R : ℝ,
            (∫ u : ℝ, T2.indicator (fun p : ℝ × ℝ => p.2 ^ (k - 1) * φ p.1) (R, u)) =
              (Set.Ioi (0 : ℝ)).indicator (fun R => (k : ℝ)⁻¹ * (R ^ k * φ R)) R := by
          intro R
          by_cases hR : 0 < R
          · rw [Set.indicator_of_mem (show R ∈ Set.Ioi (0 : ℝ) from hR)]
            have hind : (fun u : ℝ => T2.indicator (fun p : ℝ × ℝ => p.2 ^ (k - 1) * φ p.1) (R, u)) =
                (Set.Ioo (0 : ℝ) R).indicator (fun u : ℝ => u ^ (k - 1) * φ R) := by
              ext u
              by_cases hu : u ∈ Set.Ioo (0 : ℝ) R
              · rw [Set.indicator_of_mem hu, Set.indicator_of_mem (show (R, u) ∈ T2 from hu)]
              · rw [Set.indicator_of_notMem hu, Set.indicator_of_notMem (show (R, u) ∉ T2 from hu)]
            rw [hind, integral_indicator measurableSet_Ioo, integral_mul_const,
              Measure.restrict_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le hR.le,
              integral_pow]
            have hk_eq : k - 1 + 1 = k := by omega
            rw [hk_eq, zero_pow (by omega : k ≠ 0), sub_zero]
            simp only [Nat.cast_sub hk1, Nat.cast_one]
            ring
          · rw [Set.indicator_of_notMem (show R ∉ Set.Ioi (0 : ℝ) from hR)]
            refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun u => ?_)
            have hnot : (R, u) ∉ T2 := fun h => hR (lt_trans h.1 h.2)
            simp [Set.indicator_of_notMem hnot]
        simp_rw [hinner]
        rw [integral_indicator measurableSet_Ioi, integral_const_mul]
      -- Now split `Fin (k + 1) → ℝ` into `ℝ × (Fin k → ℝ)` via `piFinSuccAbove 0`.
      let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => ℝ) (0 : Fin (k + 1))
      have hmp := MeasureTheory.volume_preserving_piFinSuccAbove
        (fun _ : Fin (k + 1) => ℝ) (0 : Fin (k + 1))
      let orthK : Set (Fin k → ℝ) := {y : Fin k → ℝ | ∀ j : Fin k, 0 ≤ y j}
      let orthK1 : Set (Fin (k + 1) → ℝ) := {x : Fin (k + 1) → ℝ | ∀ j : Fin (k + 1), 0 ≤ x j}
      have hpre_orth : e ⁻¹' (Set.Ici (0 : ℝ) ×ˢ orthK) = orthK1 := by
        ext x
        have he1 : (e x).1 = x 0 := rfl
        have he2 : (e x).2 = fun j : Fin k => x j.succ := rfl
        simp only [Set.mem_preimage, Set.mem_prod, Set.mem_Ici, orthK, orthK1, Set.mem_ofPred_eq,
          he1, he2, Fin.forall_fin_succ]
      have hS2_prod : (volume.restrict (Set.Ioi (0 : ℝ))).prod (volume.restrict (Set.Ioi (0 : ℝ))) =
          volume.restrict S2 := by
        rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
        congr 1
      have hS2_int_prod : Integrable (fun p : ℝ × ℝ => p.2 ^ (k - 1) * φ (p.1 + p.2))
          ((volume.restrict (Set.Ioi (0 : ℝ))).prod (volume.restrict (Set.Ioi (0 : ℝ)))) := by
        rwa [hS2_prod]
      have hae_slice : ∀ᵐ x0 ∂volume.restrict (Set.Ioi (0 : ℝ)),
          IntegrableOn (fun u : ℝ => u ^ (k - 1) * φ (x0 + u)) (Set.Ioi (0 : ℝ)) :=
        hS2_int_prod.prod_right_ae
      -- Apply IH to `|φ(x0 + ·)|` and `φ(x0 + ·)` for a.e. `x0 > 0`.
      have hprod_int : Integrable (fun p : ℝ × (Fin k → ℝ) => φ (p.1 + ∑ j : Fin k, p.2 j))
          ((volume.restrict (Set.Ioi (0 : ℝ))).prod (volume.restrict orthK)) := by
        rw [integrable_prod_iff
          (by fun_prop : Measurable fun p : ℝ × (Fin k → ℝ) =>
            φ (p.1 + ∑ j : Fin k, p.2 j)).aestronglyMeasurable]
        refine ⟨?_, ?_⟩
        · filter_upwards [hae_slice] with x0 hx0
          exact (integral_orthant_comp_sum k hk1 (fun u => φ (x0 + u))
            (hφ_meas.comp (measurable_const.add measurable_id)) hx0).1
        · have hnorm_eq : ∀ᵐ x0 ∂volume.restrict (Set.Ioi (0 : ℝ)),
              (∫ y in orthK, ‖φ (x0 + ∑ j : Fin k, y j)‖) =
                ((Nat.factorial (k - 1) : ℝ))⁻¹ *
                  ∫ u in Set.Ioi (0 : ℝ), u ^ (k - 1) * |φ (x0 + u)| := by
            filter_upwards [hae_slice] with x0 hx0
            have hx0_abs : IntegrableOn (fun u : ℝ => u ^ (k - 1) * |φ (x0 + u)|) (Set.Ioi (0 : ℝ)) := by
              refine IntegrableOn.congr_fun hx0.abs (fun u hu => ?_) measurableSet_Ioi
              rw [abs_mul, abs_of_pos (pow_pos hu _)]
            have hih := (integral_orthant_comp_sum k hk1 (fun u => |φ (x0 + u)|)
              (hφ_meas.comp (measurable_const.add measurable_id)).norm hx0_abs).2
            simpa only [Real.norm_eq_abs] using hih
          have houter_abs : Integrable (fun x0 : ℝ =>
              ((Nat.factorial (k - 1) : ℝ))⁻¹ *
                ∫ u in Set.Ioi (0 : ℝ), u ^ (k - 1) * |φ (x0 + u)|)
              (volume.restrict (Set.Ioi (0 : ℝ))) := by
            have habs_S2 : Integrable (fun p : ℝ × ℝ => p.2 ^ (k - 1) * |φ (p.1 + p.2)|)
                ((volume.restrict (Set.Ioi (0 : ℝ))).prod (volume.restrict (Set.Ioi (0 : ℝ)))) := by
              rw [hS2_prod]
              refine IntegrableOn.congr_fun hS2_int.abs (fun p hp => ?_) hS2_meas
              rw [abs_mul, abs_of_pos (pow_pos hp.2 _)]
            exact habs_S2.integral_prod_left.const_mul _
          exact houter_abs.congr (hnorm_eq.mono fun _ h => h.symm)
      have hIci_prod : (volume.restrict (Set.Ioi (0 : ℝ))).prod (volume.restrict orthK) =
          (volume.restrict (Set.Ici (0 : ℝ))).prod (volume.restrict orthK) := by
        rw [Measure.restrict_congr_set Ioi_ae_eq_Ici]
      rw [hIci_prod, Measure.prod_restrict, ← Measure.volume_eq_prod] at hprod_int
      have horth_int : IntegrableOn (fun x : Fin (k + 1) → ℝ => φ (∑ j : Fin (k + 1), x j)) orthK1 := by
        have hcomp := (hmp.integrableOn_comp_preimage e.measurableEmbedding
          (s := Set.Ici (0 : ℝ) ×ˢ orthK)
          (f := fun p : ℝ × (Fin k → ℝ) => φ (p.1 + ∑ j : Fin k, p.2 j))).mpr hprod_int
        rw [hpre_orth] at hcomp
        refine hcomp.congr_fun (fun x _ => ?_) (by
          have : orthK1 = ⋂ j : Fin (k + 1), {x | 0 ≤ x j} := by ext x; simp [orthK1]
          rw [this]
          exact MeasurableSet.iInter fun j =>
            (isClosed_le continuous_const (continuous_apply j)).measurableSet)
        simp [Function.comp_apply, e, Fin.sum_univ_succ, Fin.tail]
      show IntegrableOn (fun x : Fin (k + 1) → ℝ => φ (∑ j : Fin (k + 1), x j)) orthK1 ∧
        (∫ x in orthK1, φ (∑ j : Fin (k + 1), x j)) =
          ((Nat.factorial (k + 1 - 1) : ℝ))⁻¹ *
            ∫ R in Set.Ioi (0 : ℝ), R ^ (k + 1 - 1) * φ R
      refine ⟨horth_int, ?_⟩
      have hsum_eq : ∀ x : Fin (k + 1) → ℝ,
          φ (∑ j : Fin (k + 1), x j) = (fun p : ℝ × (Fin k → ℝ) => φ (p.1 + ∑ j : Fin k, p.2 j)) (e x) :=
        fun x => by simp [e, Fin.sum_univ_succ, Fin.tail]
      have hint_eq : (∫ x in orthK1, φ (∑ j : Fin (k + 1), x j)) =
          ∫ x in orthK1, (fun p : ℝ × (Fin k → ℝ) => φ (p.1 + ∑ j : Fin k, p.2 j)) (e x) :=
        integral_congr_ae (Filter.Eventually.of_forall hsum_eq)
      have hprod_int' : Integrable (fun p : ℝ × (Fin k → ℝ) => φ (p.1 + ∑ j : Fin k, p.2 j))
          ((volume.restrict (Set.Ioi (0 : ℝ))).prod (volume.restrict orthK)) := by
        rwa [hIci_prod, Measure.prod_restrict, ← Measure.volume_eq_prod]
      rw [hint_eq, ← hpre_orth, hmp.setIntegral_preimage_emb e.measurableEmbedding
        (fun p : ℝ × (Fin k → ℝ) => φ (p.1 + ∑ j : Fin k, p.2 j)) (Set.Ici 0 ×ˢ orthK)]
      rw [Measure.volume_eq_prod, ← Measure.prod_restrict, ← hIci_prod]
      rw [MeasureTheory.integral_prod _ hprod_int']
      have hinner_eval : ∀ᵐ x0 ∂volume.restrict (Set.Ioi (0 : ℝ)),
          (∫ y in orthK, φ (x0 + ∑ j : Fin k, y j)) =
            ((Nat.factorial (k - 1) : ℝ))⁻¹ *
              ∫ u in Set.Ioi (0 : ℝ), u ^ (k - 1) * φ (x0 + u) := by
        filter_upwards [hae_slice] with x0 hx0
        exact (integral_orthant_comp_sum k hk1 (fun u => φ (x0 + u))
          (hφ_meas.comp (measurable_const.add measurable_id)) hx0).2
      rw [integral_congr_ae hinner_eval, integral_const_mul, ← MeasureTheory.integral_prod _ hS2_int_prod,
        hS2_prod, hS2_eq, ← mul_assoc]
      have hfac : (Nat.factorial k : ℝ) = (k : ℝ) * (Nat.factorial (k - 1) : ℝ) := by
        rw [← Nat.mul_factorial_pred (by omega : k ≠ 0), Nat.cast_mul]
      have hsub : k + 1 - 1 = k := by omega
      rw [hsub, hfac, mul_inv, mul_comm ((Nat.factorial (k - 1) : ℝ))⁻¹ ((k : ℝ))⁻¹]

/-! ### Part 3: Möbius Inversion and Per-Cone Polynomial Expansion (Eqs. (8)–(9)) -/

/-- Cone-coordinate `h_T(r)` obtained by sending `r_j → ∞` for all `j ∉ T`. -/
noncomputable def coneHT {n : ℕ} (a_mat : Fin (n - 1) → Fin n → ℝ)
    (T : Finset (Fin n)) (r : Fin n → ℝ) : Fin (n - 1) → ℝ :=
  fun i => if ∀ j ∈ Tᶜ, a_mat i j = 0 then Real.exp (-∑ j ∈ T, a_mat i j * r j) else 0

/-- Möbius-inverted block `B_S(m, r) = ∑_{T ⊆ S} (-1)^{|S| - |T|} G(m, h_T(r))`. -/
noncomputable def mobiusB {n : ℕ} (a_mat : Fin (n - 1) → Fin n → ℝ)
    (S : Finset (Fin n)) (m : ℝ) (r : Fin n → ℝ) : ℝ :=
  ∑ T ∈ S.powerset, ((-1 : ℝ) ^ (S.card - T.card)) * oddG n m (coneHT a_mat T r)

/-- Inclusion-exclusion cancellation: `∑_S B_S(m, r) = G(m, h_univ(r))`. -/
lemma sum_mobiusB_eq {n : ℕ} (a_mat : Fin (n - 1) → Fin n → ℝ) (m : ℝ) (r : Fin n → ℝ) :
    ∑ S : Finset (Fin n), mobiusB a_mat S m r = oddG n m (coneHT a_mat Finset.univ r) := by
  classical
  unfold mobiusB
  -- Rewrite as a double sum over `(S, T)` with `T ⊆ S`, then swap order.
  have h1 : ∑ S : Finset (Fin n), ∑ T ∈ S.powerset,
        ((-1 : ℝ) ^ (S.card - T.card)) * oddG n m (coneHT a_mat T r) =
      ∑ T : Finset (Fin n),
        (∑ S ∈ Finset.univ.filter (fun S => T ⊆ S), (-1 : ℝ) ^ (S.card - T.card)) *
          oddG n m (coneHT a_mat T r) := by
    have hrew : ∀ S : Finset (Fin n),
        (∑ T ∈ S.powerset, ((-1 : ℝ) ^ (S.card - T.card)) * oddG n m (coneHT a_mat T r)) =
        ∑ T : Finset (Fin n), if T ⊆ S then ((-1 : ℝ) ^ (S.card - T.card)) * oddG n m (coneHT a_mat T r) else 0 :=
      fun S => by
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext T; simp
    simp_rw [hrew]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun T _ => ?_
    rw [← Finset.sum_filter, Finset.sum_mul]
  rw [h1, Finset.sum_eq_single Finset.univ]
  · have hf : Finset.univ.filter (fun S : Finset (Fin n) => Finset.univ ⊆ S) = {Finset.univ} := by
      ext S; simp [Finset.univ_subset_iff]
    rw [hf]; simp
  · intro T _ hT_ne
    -- Biject `{S | T ⊆ S}` with `Tᶜ.powerset` via `U ↦ T ∪ U`.
    have hbij : (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => T ⊆ S), (-1 : ℝ) ^ (S.card - T.card)) =
        ∑ U ∈ Tᶜ.powerset, (-1 : ℝ) ^ U.card := by
      refine Finset.sum_bij (fun S _ => S \ T) ?_ ?_ ?_ ?_
      · intro S hS
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
        rw [Finset.mem_powerset]
        intro x hx; rw [Finset.mem_sdiff] at hx; exact Finset.mem_compl.mpr hx.2
      · intro S1 hS1 S2 hS2 heq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS1 hS2
        rw [← Finset.union_sdiff_of_subset hS1, ← Finset.union_sdiff_of_subset hS2, heq]
      · intro U hU
        rw [Finset.mem_powerset] at hU
        refine ⟨T ∪ U, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.subset_union_left⟩, ?_⟩
        have hdisj : Disjoint T U :=
          Finset.disjoint_left.mpr fun x hxT hxU => (Finset.mem_compl.mp (hU hxU)) hxT
        exact Finset.union_sdiff_cancel_left hdisj
      · intro S hS
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
        rw [Finset.card_sdiff_of_subset hS]
    have hTc_ne : Tᶜ.Nonempty :=
      Finset.nonempty_iff_ne_empty.mpr fun h => hT_ne ((Finset.compl_eq_empty_iff T).mp h)
    have hpow_zero : ∑ U ∈ Tᶜ.powerset, (-1 : ℝ) ^ U.card = 0 := by
      obtain ⟨x0, hx0⟩ := hTc_ne
      let R := Tᶜ.erase x0
      have hsplit : Tᶜ.powerset = R.powerset ∪ R.powerset.image (insert x0) := by
        have hins : insert x0 R = Tᶜ := Finset.insert_erase hx0
        rw [← hins, Finset.powerset_insert]
      have hdisj : Disjoint R.powerset (R.powerset.image (insert x0)) := by
        rw [Finset.disjoint_left]
        intro A hA1 hA2
        rw [Finset.mem_powerset] at hA1
        rw [Finset.mem_image] at hA2
        rcases hA2 with ⟨B, _, rfl⟩
        exact (Finset.notMem_erase x0 Tᶜ) (hA1 (Finset.mem_insert_self x0 B))
      rw [hsplit, Finset.sum_union hdisj, Finset.sum_image]
      · rw [← Finset.sum_add_distrib]
        refine Finset.sum_eq_zero fun U hU => ?_
        have hnot : x0 ∉ U := fun h =>
          (Finset.notMem_erase x0 Tᶜ) ((Finset.mem_powerset.mp hU) h)
        rw [Finset.card_insert_of_notMem hnot, pow_succ]
        ring
      · intro U1 hU1 U2 hU2 heq
        have h1 : x0 ∉ U1 := fun h => (Finset.notMem_erase x0 Tᶜ) ((Finset.mem_powerset.mp hU1) h)
        have h2 : x0 ∉ U2 := fun h => (Finset.notMem_erase x0 Tᶜ) ((Finset.mem_powerset.mp hU2) h)
        have := congrArg (fun s => s.erase x0) heq
        rwa [Finset.erase_insert h1, Finset.erase_insert h2] at this
    rw [hbij, hpow_zero, zero_mul]
  · intro h; exact False.elim (h (Finset.mem_univ _))

/-- `mobiusB a_mat S m r` depends only on the coordinates `r j` for `j ∈ S`. -/
lemma mobiusB_congr_on_S {n : ℕ} (a_mat : Fin (n - 1) → Fin n → ℝ) (S : Finset (Fin n)) (m : ℝ)
    {r1 r2 : Fin n → ℝ} (hr : ∀ j ∈ S, r1 j = r2 j) :
    mobiusB a_mat S m r1 = mobiusB a_mat S m r2 := by
  unfold mobiusB
  refine Finset.sum_congr rfl fun T hT => ?_
  have hTS : T ⊆ S := Finset.mem_powerset.mp hT
  congr 2
  ext i
  unfold coneHT
  split_ifs
  · congr 2
    exact Finset.sum_congr rfl fun j hj => by rw [hr j (hTS hj)]
  · rfl

/-- **Section 5, Eq. (9) (Uniform Exponential Decay of `mobiusB`):**
Given `a_mat ≥ 0` with at least one positive entry in every row, there exist `η > 0` and `C > 0`
such that `|B_S(m, r)| ≤ C * exp(-η * (|m| + ∑_{j ∈ S} r_j))` for all `S`, `m`, and `r ≥ 0`. -/
lemma mobiusB_decay {n : ℕ} (hn : 3 ≤ n) (hodd : Odd n)
    (a_mat : Fin (n - 1) → Fin n → ℝ)
    (ha_nn : ∀ i j, 0 ≤ a_mat i j)
    (ha_row : ∀ i : Fin (n - 1), ∃ j : Fin n, 0 < a_mat i j) :
    ∃ η C : ℝ, 0 < η ∧ 0 < C ∧
      ∀ (S : Finset (Fin n)) (m : ℝ) (r : Fin n → ℝ), (∀ j, 0 ≤ r j) →
        |mobiusB a_mat S m r| ≤ C * Real.exp (-η * (|m| + ∑ j ∈ S, r j)) := by
  classical
  have hn1 : 1 ≤ n - 1 := by omega
  obtain ⟨C0, hC0, hG0⟩ := oddG_abs_le_exp_neg_abs hn hodd
  obtain ⟨C1, hC1, hG1⟩ := oddG_zero_finset_sub_le hn hodd
  -- Least strictly positive entry `a_star` of `a_mat`.
  let posPairs : Finset (Fin (n - 1) × Fin n) := Finset.univ.filter fun p => 0 < a_mat p.1 p.2
  have hpos_ne : posPairs.Nonempty := by
    have i0 : Fin (n - 1) := ⟨0, by omega⟩
    obtain ⟨j0, hj0⟩ := ha_row i0
    exact ⟨(i0, j0), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj0⟩⟩
  obtain ⟨p_min, hp_mem, hp_min⟩ := Finset.exists_min_image posPairs (fun p => a_mat p.1 p.2) hpos_ne
  let a_star : ℝ := a_mat p_min.1 p_min.2
  have ha_star_pos : 0 < a_star := (Finset.mem_filter.mp hp_mem).2
  have ha_star_le : ∀ i j, 0 < a_mat i j → a_star ≤ a_mat i j := fun i j hij =>
    hp_min (i, j) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩)
  let η : ℝ := min (1 / 2) (a_star / (2 * (n : ℝ)))
  have hη_pos : 0 < η := lt_min (by norm_num) (by positivity)
  have hη_half : η ≤ 1 / 2 := min_le_left _ _
  have hη_a : η * (n : ℝ) ≤ a_star / 2 := by
    have h1 : η ≤ a_star / (2 * (n : ℝ)) := min_le_right _ _
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    calc η * (n : ℝ) ≤ (a_star / (2 * (n : ℝ))) * (n : ℝ) := mul_le_mul_of_nonneg_right h1 hn_pos.le
      _ = a_star / 2 := by field_simp [hn_pos.ne']
  let C_tot : ℝ := max C0 ((2 : ℝ) ^ n * (C1 * ((n - 1 : ℕ) : ℝ)))
  have hC_pos : 0 < C_tot := lt_of_lt_of_le hC0 (le_max_left _ _)
  refine ⟨η, C_tot, hη_pos, hC_pos, fun S m r hr => ?_⟩
  by_cases hS : S.Nonempty
  · -- Pick `j0 ∈ S` maximizing `r j` on `S`.
    obtain ⟨j0, hj0_mem, hj0_max⟩ := Finset.exists_max_image S r hS
    have hsum_le : ∑ j ∈ S, r j ≤ (n : ℝ) * r j0 := by
      calc ∑ j ∈ S, r j ≤ ∑ _j ∈ S, r j0 := Finset.sum_le_sum fun j hj => hj0_max j hj
        _ = (S.card : ℝ) * r j0 := by simp
        _ ≤ (n : ℝ) * r j0 := by
            refine mul_le_mul_of_nonneg_right ?_ (hr j0)
            exact_mod_cast (show S.card ≤ n by simpa using S.card_le_univ)
    -- Pair `T` and `insert j0 T` for `T ∈ (S.erase j0).powerset`.
    let S' := S.erase j0
    have hsplit : S.powerset = S'.powerset ∪ S'.powerset.image (insert j0) := by
      have hins : insert j0 S' = S := Finset.insert_erase hj0_mem
      rw [← hins, Finset.powerset_insert]
    have hdisj : Disjoint S'.powerset (S'.powerset.image (insert j0)) := by
      rw [Finset.disjoint_left]
      intro A hA1 hA2
      rw [Finset.mem_powerset] at hA1
      rw [Finset.mem_image] at hA2
      rcases hA2 with ⟨B, _, rfl⟩
      exact (Finset.notMem_erase j0 S) (hA1 (Finset.mem_insert_self j0 B))
    have hpair_sum : mobiusB a_mat S m r =
        ∑ T ∈ S'.powerset, ((-1 : ℝ) ^ (S'.card - T.card)) *
          (oddG n m (coneHT a_mat (insert j0 T) r) - oddG n m (coneHT a_mat T r)) := by
      unfold mobiusB
      rw [hsplit, Finset.sum_union hdisj, Finset.sum_image]
      · rw [add_comm, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun T hT => ?_
        have hT_sub : T ⊆ S' := Finset.mem_powerset.mp hT
        have hnot : j0 ∉ T := fun h => (Finset.notMem_erase j0 S) (hT_sub h)
        have hSc : S.card = S'.card + 1 := (Finset.card_erase_add_one hj0_mem).symm
        have hTc_le : T.card ≤ S'.card := Finset.card_le_card hT_sub
        rw [Finset.card_insert_of_notMem hnot, hSc]
        have h1 : S'.card + 1 - (T.card + 1) = S'.card - T.card := by omega
        have h2 : S'.card + 1 - T.card = (S'.card - T.card) + 1 := by omega
        rw [h1, h2, pow_succ]
        ring
      · intro T1 hT1 T2 hT2 heq
        have h1 : j0 ∉ T1 := fun h => (Finset.notMem_erase j0 S) ((Finset.mem_powerset.mp hT1) h)
        have h2 : j0 ∉ T2 := fun h => (Finset.notMem_erase j0 S) ((Finset.mem_powerset.mp hT2) h)
        have := congrArg (fun s => s.erase j0) heq
        rwa [Finset.erase_insert h1, Finset.erase_insert h2] at this
    rw [hpair_sum]
    -- Bound each pair term using `oddG_zero_finset_sub_le`.
    have hpair_bd : ∀ T ∈ S'.powerset,
        |((-1 : ℝ) ^ (S'.card - T.card)) *
          (oddG n m (coneHT a_mat (insert j0 T) r) - oddG n m (coneHT a_mat T r))| ≤
        (C1 * ((n - 1 : ℕ) : ℝ)) * Real.exp (-η * (|m| + ∑ j ∈ S, r j)) := by
      intro T hT
      have hnot : j0 ∉ T := fun h => (Finset.notMem_erase j0 S) ((Finset.mem_powerset.mp hT) h)
      rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
      let h1 := coneHT a_mat (insert j0 T) r
      have hh1 : ∀ i, 0 ≤ h1 i ∧ h1 i ≤ 1 := fun i => by
        simp only [h1, coneHT]
        split_ifs
        · refine ⟨Real.exp_nonneg _, Real.exp_le_one_iff.mpr ?_⟩
          have : 0 ≤ ∑ j ∈ insert j0 T, a_mat i j * r j :=
            Finset.sum_nonneg fun j _ => mul_nonneg (ha_nn i j) (hr j)
          linarith
        · exact ⟨le_rfl, zero_le_one⟩
      let F : Finset (Fin (n - 1)) := Finset.univ.filter fun i => 0 < a_mat i j0
      have hT_eq : coneHT a_mat T r = fun i => if i ∈ F then 0 else h1 i := by
        ext i
        simp only [h1, coneHT, F, Finset.mem_filter, Finset.mem_univ, true_and]
        by_cases hai : 0 < a_mat i j0
        · rw [if_pos hai, if_neg]
          intro hall
          have hj0c : j0 ∈ Tᶜ := Finset.mem_compl.mpr hnot
          linarith [hall j0 hj0c]
        · have hai0 : a_mat i j0 = 0 := le_antisymm (not_lt.mp hai) (ha_nn i j0)
          rw [if_neg hai]
          have hiff : (∀ j ∈ Tᶜ, a_mat i j = 0) ↔ (∀ j ∈ (insert j0 T)ᶜ, a_mat i j = 0) := by
            constructor
            · intro hall j hj
              refine hall j (Finset.mem_compl.mpr fun h => (Finset.mem_compl.mp hj) (Finset.mem_insert_of_mem h))
            · intro hall j hj
              by_cases hjj0 : j = j0
              · subst hjj0; exact hai0
              · refine hall j (Finset.mem_compl.mpr ?_)
                rw [Finset.mem_insert]; push Not; exact ⟨hjj0, Finset.mem_compl.mp hj⟩
          by_cases hcond : ∀ j ∈ (insert j0 T)ᶜ, a_mat i j = 0
          · rw [if_pos hcond, if_pos (hiff.mpr hcond), Finset.sum_insert hnot, hai0, zero_mul, zero_add]
          · rw [if_neg hcond, if_neg (fun h => hcond (hiff.mp h))]
      rw [hT_eq]
      have hdiff := hG1 m h1 F hh1
      have hsqrt_le : ∑ i ∈ F, Real.sqrt (h1 i) ≤ ((n - 1 : ℕ) : ℝ) * Real.exp (-(a_star / 2) * r j0) := by
        have hterm : ∀ i ∈ F, Real.sqrt (h1 i) ≤ Real.exp (-(a_star / 2) * r j0) := fun i hi => by
          have hai : 0 < a_mat i j0 := (Finset.mem_filter.mp hi).2
          have hle_exp : h1 i ≤ Real.exp (-a_star * r j0) := by
            simp only [h1, coneHT]
            split_ifs
            · apply Real.exp_le_exp.mpr
              have hge : a_mat i j0 * r j0 ≤ ∑ j ∈ insert j0 T, a_mat i j * r j :=
                Finset.single_le_sum (fun j _ => mul_nonneg (ha_nn i j) (hr j))
                  (Finset.mem_insert_self j0 T)
              have ha_le : a_star * r j0 ≤ a_mat i j0 * r j0 :=
                mul_le_mul_of_nonneg_right (ha_star_le i j0 hai) (hr j0)
              linarith
            · exact Real.exp_nonneg _
          calc Real.sqrt (h1 i) ≤ Real.sqrt (Real.exp (-a_star * r j0)) := Real.sqrt_le_sqrt hle_exp
            _ = Real.exp (-(a_star / 2) * r j0) := by
                rw [Real.sqrt_eq_iff_eq_sq (Real.exp_nonneg _) (Real.exp_nonneg _), ← Real.exp_nat_mul]
                congr 1; push_cast; ring
        calc ∑ i ∈ F, Real.sqrt (h1 i)
            ≤ ∑ _i ∈ F, Real.exp (-(a_star / 2) * r j0) := Finset.sum_le_sum hterm
          _ = (F.card : ℝ) * Real.exp (-(a_star / 2) * r j0) := by simp
          _ ≤ ((n - 1 : ℕ) : ℝ) * Real.exp (-(a_star / 2) * r j0) := by
              refine mul_le_mul_of_nonneg_right ?_ (Real.exp_nonneg _)
              exact_mod_cast (show F.card ≤ n - 1 by simpa using F.card_le_univ)
      have hexp_comb : Real.exp (-|m| / 2) * Real.exp (-(a_star / 2) * r j0) ≤
          Real.exp (-η * (|m| + ∑ j ∈ S, r j)) := by
        rw [← Real.exp_add]
        apply Real.exp_le_exp.mpr
        have h1 : η * |m| ≤ |m| / 2 := by nlinarith [abs_nonneg m]
        have h2 : η * (∑ j ∈ S, r j) ≤ (a_star / 2) * r j0 := by
          calc η * (∑ j ∈ S, r j) ≤ η * ((n : ℝ) * r j0) := mul_le_mul_of_nonneg_left hsum_le hη_pos.le
            _ = (η * (n : ℝ)) * r j0 := by ring
            _ ≤ (a_star / 2) * r j0 := mul_le_mul_of_nonneg_right hη_a (hr j0)
        linarith
      calc |oddG n m h1 - oddG n m (fun i => if i ∈ F then 0 else h1 i)|
          ≤ C1 * Real.exp (-|m| / 2) * ∑ i ∈ F, Real.sqrt (h1 i) := hdiff
        _ ≤ C1 * Real.exp (-|m| / 2) * (((n - 1 : ℕ) : ℝ) * Real.exp (-(a_star / 2) * r j0)) :=
            mul_le_mul_of_nonneg_left hsqrt_le (by positivity)
        _ = (C1 * ((n - 1 : ℕ) : ℝ)) * (Real.exp (-|m| / 2) * Real.exp (-(a_star / 2) * r j0)) := by ring
        _ ≤ (C1 * ((n - 1 : ℕ) : ℝ)) * Real.exp (-η * (|m| + ∑ j ∈ S, r j)) :=
            mul_le_mul_of_nonneg_left hexp_comb (by positivity)
    calc |∑ T ∈ S'.powerset, ((-1 : ℝ) ^ (S'.card - T.card)) *
            (oddG n m (coneHT a_mat (insert j0 T) r) - oddG n m (coneHT a_mat T r))|
        ≤ ∑ T ∈ S'.powerset, |((-1 : ℝ) ^ (S'.card - T.card)) *
            (oddG n m (coneHT a_mat (insert j0 T) r) - oddG n m (coneHT a_mat T r))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _T ∈ S'.powerset, (C1 * ((n - 1 : ℕ) : ℝ)) * Real.exp (-η * (|m| + ∑ j ∈ S, r j)) :=
          Finset.sum_le_sum hpair_bd
      _ = ((S'.powerset.card : ℝ) * (C1 * ((n - 1 : ℕ) : ℝ))) * Real.exp (-η * (|m| + ∑ j ∈ S, r j)) := by
          simp [mul_assoc]
      _ ≤ C_tot * Real.exp (-η * (|m| + ∑ j ∈ S, r j)) := by
          refine mul_le_mul_of_nonneg_right ?_ (Real.exp_nonneg _)
          have hcard : (S'.powerset.card : ℝ) ≤ (2 : ℝ) ^ n := by
            rw [Finset.card_powerset]
            have hle : S'.card ≤ n := by simpa using S'.card_le_univ
            exact_mod_cast Nat.pow_le_pow_right (by norm_num) hle
          calc (S'.powerset.card : ℝ) * (C1 * ((n - 1 : ℕ) : ℝ))
              ≤ (2 : ℝ) ^ n * (C1 * ((n - 1 : ℕ) : ℝ)) := mul_le_mul_of_nonneg_right hcard (by positivity)
            _ ≤ C_tot := le_max_right _ _
  · -- Empty set `S = ∅`: use `oddG_abs_le_exp_neg_abs`.
    rw [Finset.not_nonempty_iff_eq_empty] at hS
    subst hS
    simp only [mobiusB, Finset.powerset_empty, Finset.sum_singleton, Finset.card_empty,
      Nat.sub_self, pow_zero, one_mul, Finset.sum_empty, add_zero]
    have hh0 : ∀ i, 0 ≤ coneHT a_mat ∅ r i ∧ coneHT a_mat ∅ r i ≤ 1 := fun i => by
      simp only [coneHT]; split_ifs <;> [exact ⟨Real.exp_nonneg _, by simp⟩; exact ⟨le_rfl, zero_le_one⟩]
    calc |oddG n m (coneHT a_mat ∅ r)|
        ≤ C0 * Real.exp (-|m|) := hG0 m _ hh0
      _ ≤ C_tot * Real.exp (-η * |m|) := by
          refine mul_le_mul (le_max_left _ _) (Real.exp_le_exp.mpr ?_) (Real.exp_nonneg _) hC_pos.le
          nlinarith [abs_nonneg m]

/-- Polynomial + exponential-remainder expansion for a single `(cone z, subset S)` term. -/
lemma single_cone_subset_expansion {n : ℕ} (hn : 3 ≤ n) (hodd : Odd n)
    (a_mat : Fin (n - 1) → Fin n → ℝ)
    (ha_nn : ∀ i j, 0 ≤ a_mat i j)
    (ha_row : ∀ i : Fin (n - 1), ∃ j : Fin n, 0 < a_mat i j)
    (S : Finset (Fin n)) :
    ∃ (γ M : ℝ) (Q : Polynomial ℝ),
      0 < γ ∧ 0 < M ∧ Q.natDegree ≤ n - 1 ∧
      (∀ L : ℝ, 0 ≤ L →
        IntegrableOn (fun r : Fin n → ℝ => mobiusB a_mat S (L - ∑ j : Fin n, r j) r)
          {r : Fin n → ℝ | ∀ j : Fin n, 0 ≤ r j} ∧
        |(∫ r in {r : Fin n → ℝ | ∀ j : Fin n, 0 ≤ r j},
            mobiusB a_mat S (L - ∑ j : Fin n, r j) r) - Q.eval L| ≤
          M * Real.exp (-γ * L)) := by
  classical
  obtain ⟨η, C_B, hη, hCB, hBbd⟩ := mobiusB_decay hn hodd a_mat ha_nn ha_row
  have hB_meas : Measurable (fun p : ℝ × (Fin n → ℝ) => mobiusB a_mat S p.1 p.2) := by
    unfold mobiusB
    refine Finset.measurable_sum _ fun T _ => measurable_const.mul ?_
    unfold oddG
    have hv : Measurable (fun p : ℝ × (Fin n → ℝ) => Real.exp p.1) := by fun_prop
    have hh : Measurable (fun p : ℝ × (Fin n → ℝ) => coneHT a_mat T p.2) := by
      refine measurable_pi_iff.mpr fun i => ?_
      unfold coneHT
      split_ifs
      · refine Real.continuous_exp.measurable.comp (Measurable.neg ?_)
        exact Finset.measurable_sum T fun j _ => measurable_const.mul ((measurable_pi_apply j).comp measurable_snd)
      · exact measurable_const
    exact hv.mul ((measurable_angInt n (n - 1)).comp (hv.prodMk hh))
  -- Split into `S = Finset.univ` (`ℓ = 0`) vs `S ≠ Finset.univ` (`ℓ = n - |S| ≥ 1`).
  by_cases hSuniv : S = Finset.univ
  · subst hSuniv
    -- Pure remainder `Q = 0`, `γ = η / 2`.
    have hint_exp : IntegrableOn (fun r : Fin n → ℝ => Real.exp (-(η / 2) * ∑ j : Fin n, r j))
        {r : Fin n → ℝ | ∀ j : Fin n, 0 ≤ r j} := by
      have hset : {r : Fin n → ℝ | ∀ j : Fin n, 0 ≤ r j} =
          Set.univ.pi fun _ : Fin n => Set.Ici (0 : ℝ) := by
        ext r; simp only [Set.mem_ofPred_eq, Set.mem_univ_pi, Set.mem_Ici]
      rw [IntegrableOn, hset, ← boxMeas_eq_volume_restrict]
      have hrew : (fun r : Fin n → ℝ => Real.exp (-(η / 2) * ∑ j : Fin n, r j)) =
          (fun r : Fin n → ℝ => ∏ j : Fin n, Real.exp (-(η / 2) * r j)) := by
        ext r; rw [Finset.mul_sum, Real.exp_sum]
      rw [hrew]
      have hind : ∀ m : ℕ, Integrable (fun r : Fin m → ℝ =>
          ∏ j : Fin m, Real.exp (-(η / 2) * r j)) (boxMeas (Set.Ici (0 : ℝ)) m) := by
        intro m; induction m with
        | zero =>
            simp only [Finset.univ_eq_empty, Finset.prod_empty]
            have : IsFiniteMeasure (boxMeas (Set.Ici (0 : ℝ)) 0) := ⟨by simp [boxMeas]⟩
            exact integrable_const 1
        | succ k ihk =>
            have hmp := MeasureTheory.measurePreserving_piFinSuccAbove
              (fun _ : Fin (k + 1) => volume.restrict (Set.Ici (0 : ℝ))) 0
            have h1d : Integrable (fun x : ℝ => Real.exp (-(η / 2) * x))
                (volume.restrict (Set.Ici (0 : ℝ))) := by
              rw [← Measure.restrict_congr_set Ioi_ae_eq_Ici]
              exact integrableOn_exp_neg_mul_Ioi_pos (half_pos hη)
            have hc := hmp.integrable_comp_emb
              (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => ℝ) 0).measurableEmbedding
              |>.mpr (h1d.mul_prod ihk)
            refine hc.congr (Filter.Eventually.of_forall fun r => ?_)
            simp [Fin.prod_univ_succ, Fin.tail]
      exact hind n
    let I_exp : ℝ := ∫ r in {r : Fin n → ℝ | ∀ j : Fin n, 0 ≤ r j},
      Real.exp (-(η / 2) * ∑ j : Fin n, r j)
    have hI_nn : 0 ≤ I_exp := setIntegral_nonneg_of_ae (Filter.Eventually.of_forall fun _ => Real.exp_nonneg _)
    refine ⟨η / 2, C_B * I_exp + 1, 0, half_pos hη, by positivity, by simp, fun L hL => ?_⟩
    have hmeas_L : Measurable (fun r : Fin n → ℝ => mobiusB a_mat Finset.univ (L - ∑ j, r j) r) :=
      hB_meas.comp ((measurable_const.sub (Finset.measurable_sum Finset.univ fun j _ =>
        measurable_pi_apply j)).prodMk measurable_id)
    have hpt : ∀ r ∈ {r : Fin n → ℝ | ∀ j : Fin n, 0 ≤ r j},
        |mobiusB a_mat Finset.univ (L - ∑ j : Fin n, r j) r| ≤
          (C_B * Real.exp (-(η / 2) * L)) * Real.exp (-(η / 2) * ∑ j : Fin n, r j) := by
      intro r hr
      have h1 := hBbd Finset.univ (L - ∑ j : Fin n, r j) r hr
      have htri : L ≤ |L - ∑ j : Fin n, r j| + ∑ j : Fin n, r j := by
        linarith [le_abs_self (L - ∑ j : Fin n, r j)]
      have hexp : Real.exp (-η * (|L - ∑ j : Fin n, r j| + ∑ j : Fin n, r j)) ≤
          Real.exp (-(η / 2) * L) * Real.exp (-(η / 2) * ∑ j : Fin n, r j) := by
        rw [← Real.exp_add]
        apply Real.exp_le_exp.mpr
        have hsum_nn : 0 ≤ ∑ j : Fin n, r j := Finset.sum_nonneg fun j _ => hr j
        nlinarith [abs_nonneg (L - ∑ j : Fin n, r j), hsum_nn,
          mul_le_mul_of_nonneg_left htri hη.le,
          mul_nonneg hη.le (abs_nonneg (L - ∑ j : Fin n, r j)), mul_nonneg hη.le hsum_nn]
      calc |mobiusB a_mat Finset.univ (L - ∑ j : Fin n, r j) r|
          ≤ C_B * Real.exp (-η * (|L - ∑ j : Fin n, r j| + ∑ j : Fin n, r j)) := h1
        _ ≤ C_B * (Real.exp (-(η / 2) * L) * Real.exp (-(η / 2) * ∑ j : Fin n, r j)) :=
            mul_le_mul_of_nonneg_left hexp hCB.le
        _ = (C_B * Real.exp (-(η / 2) * L)) * Real.exp (-(η / 2) * ∑ j : Fin n, r j) := by ring
    have horth_meas : MeasurableSet {r : Fin n → ℝ | ∀ j : Fin n, 0 ≤ r j} := by
      have : {r : Fin n → ℝ | ∀ j : Fin n, 0 ≤ r j} = ⋂ j : Fin n, {r | 0 ≤ r j} := by ext r; simp
      rw [this]
      exact MeasurableSet.iInter fun j =>
        (isClosed_le continuous_const (continuous_apply j)).measurableSet
    have hint_L : IntegrableOn (fun r : Fin n → ℝ => mobiusB a_mat Finset.univ (L - ∑ j, r j) r)
        {r : Fin n → ℝ | ∀ j : Fin n, 0 ≤ r j} :=
      (hint_exp.const_mul _).mono' hmeas_L.aestronglyMeasurable
        ((ae_restrict_mem horth_meas).mono fun r hr => by simpa [Real.norm_eq_abs] using hpt r hr)
    refine ⟨hint_L, ?_⟩
    simp only [Polynomial.eval_zero, sub_zero]
    calc |∫ r in {r : Fin n → ℝ | ∀ j : Fin n, 0 ≤ r j}, mobiusB a_mat Finset.univ (L - ∑ j, r j) r|
        ≤ ∫ r in {r : Fin n → ℝ | ∀ j : Fin n, 0 ≤ r j},
            |mobiusB a_mat Finset.univ (L - ∑ j, r j) r| := abs_integral_le_integral_abs
      _ ≤ ∫ r in {r : Fin n → ℝ | ∀ j : Fin n, 0 ≤ r j},
            (C_B * Real.exp (-(η / 2) * L)) * Real.exp (-(η / 2) * ∑ j : Fin n, r j) :=
          setIntegral_mono_on hint_L.abs (hint_exp.const_mul _) horth_meas hpt
      _ = (C_B * I_exp) * Real.exp (-(η / 2) * L) := by
          rw [integral_const_mul]; simp only [I_exp]; ring
      _ ≤ (C_B * I_exp + 1) * Real.exp (-(η / 2) * L) := by
          nlinarith [Real.exp_pos (-(η / 2) * L)]
  · -- Case `S ≠ Finset.univ`: `ℓ = Sᶜ.card ≥ 1`.
    let sCard := S.card
    let l := Sᶜ.card
    have hl_pos : 1 ≤ l := by
      have hne : Sᶜ.Nonempty :=
        Finset.nonempty_iff_ne_empty.mpr fun h => hSuniv ((Finset.compl_eq_empty_iff S).mp h)
      exact Finset.card_pos.mpr hne
    have hcard_add : sCard + l = n := by
      simp only [sCard, l]
      simpa using Finset.card_add_card_compl S
    have hl_le : l ≤ n := by omega
    -- Equivalences `eS : Fin sCard ≃ S` and `eC : Fin l ≃ Sᶜ`, combining to `eSplit : Fin sCard ⊕ Fin l ≃ Fin n`.
    let eS : Fin sCard ≃ {j : Fin n // j ∈ S} := (Fintype.equivFinOfCardEq (by simp [sCard])).symm
    let eC : Fin l ≃ {j : Fin n // j ∈ Sᶜ} := (Fintype.equivFinOfCardEq (Fintype.card_coe Sᶜ)).symm
    let eIdx : Fin sCard ⊕ Fin l ≃ Fin n :=
      (Equiv.sumCongr eS eC).trans
        { toFun := fun x => Sum.elim Subtype.val Subtype.val x
          invFun := fun j => if hj : j ∈ S then Sum.inl ⟨j, hj⟩ else Sum.inr ⟨j, Finset.mem_compl.mpr hj⟩
          left_inv := fun x => by
            cases x with
            | inl a => simp [a.2]
            | inr b => simp [Finset.mem_compl.mp b.2]
          right_inv := fun j => by by_cases hj : j ∈ S <;> simp [hj] }
    -- Volume-preserving split `Φ_split : (Fin n → ℝ) ≃ᵐ (Fin sCard → ℝ) × (Fin l → ℝ)`.
    let Φ_split : (Fin n → ℝ) ≃ᵐ (Fin sCard → ℝ) × (Fin l → ℝ) :=
      (MeasurableEquiv.piCongrLeft (fun _ => ℝ) eIdx).symm.trans
        (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin sCard ⊕ Fin l => ℝ))
    have hΦ_mp : MeasurePreserving Φ_split volume volume := by
      have h1 := MeasurePreserving.symm _
        (volume_measurePreserving_piCongrLeft (fun _ : Fin n => ℝ) eIdx)
      have h2 := volume_measurePreserving_sumPiEquivProdPi (fun _ : Fin sCard ⊕ Fin l => ℝ)
      exact h2.comp h1
    -- Coordinate formulas for `Φ_split` and its inverse.
    have hΦ_apply : ∀ r : Fin n → ℝ,
        Φ_split r = (fun i => r (eIdx (Sum.inl i)), fun j => r (eIdx (Sum.inr j))) :=
      fun r => rfl
    have hΦ_symm_apply : ∀ (x : Fin sCard → ℝ) (y : Fin l → ℝ) (z : Fin sCard ⊕ Fin l),
        Φ_split.symm (x, y) (eIdx z) = Sum.elim x y z := by
      intro x y z
      show (MeasurableEquiv.piCongrLeft (fun _ : Fin n => ℝ) eIdx)
          ((MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin sCard ⊕ Fin l => ℝ)).symm (x, y))
          (eIdx z) = _
      rw [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_apply]
      cases z <;> rfl
    -- Helper: `u^p ≤ p! * a⁻¹^p * exp(a * u)` for `a > 0, u ≥ 0`.
    have hpow_exp : ∀ (p : ℕ) {a u : ℝ}, 0 < a → 0 ≤ u →
        u ^ p ≤ (Nat.factorial p : ℝ) * a⁻¹ ^ p * Real.exp (a * u) := by
      intro p a u ha hu
      have hau : 0 ≤ a * u := mul_nonneg ha.le hu
      have h1 : (a * u) ^ p / (Nat.factorial p : ℝ) ≤ Real.exp (a * u) := by
        have hsum := Real.sum_le_exp_of_nonneg hau (p + 1)
        have hle : (a * u) ^ p / (Nat.factorial p : ℝ) ≤
            ∑ k ∈ Finset.range (p + 1), (a * u) ^ k / (Nat.factorial k : ℝ) :=
          Finset.single_le_sum (f := fun k => (a * u) ^ k / (Nat.factorial k : ℝ))
            (fun k _ => by positivity) (Finset.mem_range.mpr (Nat.lt_succ_self p))
        exact hle.trans hsum
      have hfac_pos : (0 : ℝ) < (Nat.factorial p : ℝ) := by positivity
      have hap_pos : (0 : ℝ) < a ^ p := pow_pos ha p
      have hmul : (a * u) ^ p ≤ (Nat.factorial p : ℝ) * Real.exp (a * u) := by
        rw [mul_comm (Nat.factorial p : ℝ)]; exact (div_le_iff₀ hfac_pos).mp h1
      rw [mul_pow] at hmul
      calc u ^ p = a⁻¹ ^ p * (a ^ p * u ^ p) := by
            rw [inv_pow]; field_simp [hap_pos.ne']
        _ ≤ a⁻¹ ^ p * ((Nat.factorial p : ℝ) * Real.exp (a * u)) :=
            mul_le_mul_of_nonneg_left hmul (pow_nonneg (inv_nonneg.mpr ha.le) p)
        _ = (Nat.factorial p : ℝ) * a⁻¹ ^ p * Real.exp (a * u) := by ring
    -- Integrability of `x ↦ exp(-c * ∑ x_i)` on `orthS = {x : Fin sCard → ℝ | ∀ i, 0 ≤ x i}`.
    let orthS : Set (Fin sCard → ℝ) := {x | ∀ i : Fin sCard, 0 ≤ x i}
    let orthL : Set (Fin l → ℝ) := {y | ∀ j : Fin l, 0 ≤ y j}
    let orthN : Set (Fin n → ℝ) := {r | ∀ j : Fin n, 0 ≤ r j}
    have horthS_meas : MeasurableSet orthS := by
      have : orthS = ⋂ i : Fin sCard, {x | 0 ≤ x i} := by ext x; simp [orthS]
      rw [this]
      exact MeasurableSet.iInter fun i =>
        (isClosed_le continuous_const (continuous_apply i)).measurableSet
    have hae_fst : ∀ᵐ s ∂((volume.restrict orthS).prod (volume : Measure ℝ)), s.1 ∈ orthS :=
      (Measure.quasiMeasurePreserving_fst).ae (p := fun x => x ∈ orthS)
        (ae_restrict_mem horthS_meas)
    have horthL_meas : MeasurableSet orthL := by
      have : orthL = ⋂ j : Fin l, {y | 0 ≤ y j} := by ext y; simp [orthL]
      rw [this]
      exact MeasurableSet.iInter fun j =>
        (isClosed_le continuous_const (continuous_apply j)).measurableSet
    have horthN_meas : MeasurableSet orthN := by
      have : orthN = ⋂ j : Fin n, {r | 0 ≤ r j} := by ext r; simp [orthN]
      rw [this]
      exact MeasurableSet.iInter fun j =>
        (isClosed_le continuous_const (continuous_apply j)).measurableSet
    have hint_orthS : ∀ {c : ℝ}, 0 < c →
        IntegrableOn (fun x : Fin sCard → ℝ => Real.exp (-c * ∑ i : Fin sCard, x i)) orthS := by
      intro c hc
      have hset : orthS = Set.univ.pi fun _ : Fin sCard => Set.Ici (0 : ℝ) := by
        ext x; simp only [orthS, Set.mem_ofPred_eq, Set.mem_univ_pi, Set.mem_Ici]
      rw [IntegrableOn, hset, ← boxMeas_eq_volume_restrict]
      have hrew : (fun x : Fin sCard → ℝ => Real.exp (-c * ∑ i : Fin sCard, x i)) =
          (fun x : Fin sCard → ℝ => ∏ i : Fin sCard, Real.exp (-c * x i)) := by
        ext x; rw [Finset.mul_sum, Real.exp_sum]
      rw [hrew]
      have hind : ∀ m : ℕ, Integrable (fun x : Fin m → ℝ =>
          ∏ i : Fin m, Real.exp (-c * x i)) (boxMeas (Set.Ici (0 : ℝ)) m) := by
        intro m; induction m with
        | zero =>
            simp only [Finset.univ_eq_empty, Finset.prod_empty]
            have : IsFiniteMeasure (boxMeas (Set.Ici (0 : ℝ)) 0) := ⟨by simp [boxMeas]⟩
            exact integrable_const 1
        | succ k ihk =>
            have hmp := MeasureTheory.measurePreserving_piFinSuccAbove
              (fun _ : Fin (k + 1) => volume.restrict (Set.Ici (0 : ℝ))) 0
            have h1d : Integrable (fun x : ℝ => Real.exp (-c * x))
                (volume.restrict (Set.Ici (0 : ℝ))) := by
              rw [← Measure.restrict_congr_set Ioi_ae_eq_Ici]
              exact integrableOn_exp_neg_mul_Ioi_pos hc
            have hc' := hmp.integrable_comp_emb
              (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => ℝ) 0).measurableEmbedding
              |>.mpr (h1d.mul_prod ihk)
            refine hc'.congr (Filter.Eventually.of_forall fun x => ?_)
            simp [Fin.prod_univ_succ, Fin.tail]
      exact hind sCard
    -- Coordinate projection/embedding properties of `Φ_split`.
    let r_lift : (Fin sCard → ℝ) → Fin n → ℝ := fun x => Φ_split.symm (x, 0)
    have hΦ_pre : Φ_split ⁻¹' (orthS ×ˢ orthL) = orthN := by
      ext r
      show ((∀ i : Fin sCard, 0 ≤ r (eIdx (Sum.inl i))) ∧ ∀ j : Fin l, 0 ≤ r (eIdx (Sum.inr j))) ↔
        ∀ j : Fin n, 0 ≤ r j
      constructor
      · rintro ⟨h1, h2⟩ j
        have heq := Equiv.apply_symm_apply eIdx j
        rcases hcase : eIdx.symm j with i | i
        · have := h1 i; rwa [← hcase, heq] at this
        · have := h2 i; rwa [← hcase, heq] at this
      · intro hr; exact ⟨fun i => hr _, fun j => hr _⟩
    have hΦ_sum : ∀ (x : Fin sCard → ℝ) (y : Fin l → ℝ),
        (∑ j : Fin n, Φ_split.symm (x, y) j) = (∑ i : Fin sCard, x i) + (∑ j : Fin l, y j) := by
      intro x y
      rw [← Equiv.sum_comp eIdx]
      simp_rw [hΦ_symm_apply x y, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
    have hΦ_sum_S : ∀ (x : Fin sCard → ℝ),
        (∑ j ∈ S, r_lift x j) = ∑ i : Fin sCard, x i := by
      intro x
      have hbij : ∑ j ∈ S, r_lift x j = ∑ i : Fin sCard, r_lift x (eIdx (Sum.inl i)) := by
        refine (Finset.sum_bij (fun (i : Fin sCard) _ => (eS i).val) ?_ ?_ ?_ ?_).symm
        · intro i _; exact (eS i).2
        · intro i1 _ i2 _ heq; exact eS.injective (Subtype.ext heq)
        · intro j hj; exact ⟨eS.symm ⟨j, hj⟩, Finset.mem_univ _, by simp⟩
        · intro i _; rfl
      rw [hbij]
      refine Finset.sum_congr rfl fun i _ => ?_
      exact hΦ_symm_apply x 0 (Sum.inl i)
    have hΦ_congr : ∀ (x : Fin sCard → ℝ) (y : Fin l → ℝ) (m : ℝ),
        mobiusB a_mat S m (Φ_split.symm (x, y)) = mobiusB a_mat S m (r_lift x) := by
      intro x y m
      refine mobiusB_congr_on_S a_mat S m fun j hj => ?_
      have hj_eq : j = eIdx (Sum.inl (eS.symm ⟨j, hj⟩)) := by
        simp [eIdx]
      conv_lhs => rw [hj_eq]
      conv_rhs => rw [hj_eq]
      have hx_l : Φ_split.symm (x, y) (eIdx (Sum.inl (eS.symm ⟨j, hj⟩))) = x (eS.symm ⟨j, hj⟩) :=
        hΦ_symm_apply x y (Sum.inl (eS.symm ⟨j, hj⟩))
      have hx_r : r_lift x (eIdx (Sum.inl (eS.symm ⟨j, hj⟩))) = x (eS.symm ⟨j, hj⟩) :=
        hΦ_symm_apply x 0 (Sum.inl (eS.symm ⟨j, hj⟩))
      rw [hx_l, hx_r]
    let g : (Fin sCard → ℝ) → ℝ → ℝ := fun x m => mobiusB a_mat S m (r_lift x)
    have hg_meas : Measurable (fun p : (Fin sCard → ℝ) × ℝ => g p.1 p.2) :=
      hB_meas.comp (measurable_snd.prodMk
        (Φ_split.symm.measurable.comp (measurable_fst.prodMk measurable_const)))
    have hg_comp : ∀ {β : Type} [MeasurableSpace β] (u : β → Fin sCard → ℝ) (v : β → ℝ),
        Measurable u → Measurable v → Measurable (fun b => g (u b) (v b)) :=
      fun _ _ hu hv => hg_meas.comp (hu.prodMk hv)
    have hg_slice : ∀ (x : Fin sCard → ℝ) (c : ℝ), Measurable (fun R : ℝ => g x (c - R)) :=
      fun x c => hg_comp (fun _ => x) (fun R => c - R) measurable_const
        (measurable_const.sub measurable_id)
    have hg_slice_abs : ∀ (x : Fin sCard → ℝ) (c : ℝ),
        Measurable (fun R : ℝ => |g x (c - R)|) :=
      fun x c => by simpa only [Real.norm_eq_abs] using (hg_slice x c).norm
    have hg_x : ∀ (x : Fin sCard → ℝ), Measurable (fun m : ℝ => g x m) :=
      fun x => hg_comp (fun _ => x) (fun m => m) measurable_const measurable_id
    have hg_bd : ∀ x ∈ orthS, ∀ m : ℝ,
        |g x m| ≤ C_B * Real.exp (-η * (|m| + ∑ i : Fin sCard, x i)) := by
      intro x hx m
      have hr_nn : ∀ j : Fin n, 0 ≤ r_lift x j := by
        intro j
        have hmem : (x, (0 : Fin l → ℝ)) ∈ orthS ×ˢ orthL := ⟨hx, fun _ => le_rfl⟩
        have hmem2 : r_lift x ∈ Φ_split ⁻¹' (orthS ×ˢ orthL) := by
          simp only [Set.mem_preimage, r_lift, MeasurableEquiv.apply_symm_apply]; exact hmem
        rw [hΦ_pre] at hmem2
        exact hmem2 j
      have h1 := hBbd S m (r_lift x) hr_nn
      rwa [hΦ_sum_S x] at h1
    -- Integrability of `(x, m) ↦ (|m| + ∑ x_i)^p * exp(-(η/2) * (|m| + ∑ x_i))` on `orthS × ℝ`.
    have hdom_int : ∀ (p : ℕ),
        Integrable (fun s : (Fin sCard → ℝ) × ℝ =>
            (|s.2| + ∑ i : Fin sCard, s.1 i) ^ p *
              Real.exp (-(η / 2) * (|s.2| + ∑ i : Fin sCard, s.1 i)))
          ((volume.restrict orthS).prod volume) := by
      intro p
      have hexp_prod : Integrable (fun s : (Fin sCard → ℝ) × ℝ =>
            Real.exp (-(η / 4) * (|s.2| + ∑ i : Fin sCard, s.1 i)))
          ((volume.restrict orthS).prod volume) := by
        have h1 := hint_orthS (by linarith : (0 : ℝ) < η / 4)
        have h2 := integrable_exp_neg_mul_abs (by linarith : (0 : ℝ) < η / 4)
        refine (h1.mul_prod h2).congr (Filter.Eventually.of_forall fun s => ?_)
        beta_reduce; rw [← Real.exp_add]; congr 1; ring
      refine (hexp_prod.const_mul ((Nat.factorial p : ℝ) * (η / 4)⁻¹ ^ p)).mono'
        (by fun_prop) ?_
      have hae_x : ∀ᵐ s ∂(volume.restrict orthS).prod volume, s.1 ∈ orthS :=
        hae_fst
      filter_upwards [hae_x] with s hx
      have hu : 0 ≤ |s.2| + ∑ i : Fin sCard, s.1 i :=
        add_nonneg (abs_nonneg _) (Finset.sum_nonneg fun i _ => hx i)
      rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg hu p) (Real.exp_nonneg _))]
      have hp := hpow_exp p (by linarith : (0 : ℝ) < η / 4) hu
      calc (|s.2| + ∑ i : Fin sCard, s.1 i) ^ p *
              Real.exp (-(η / 2) * (|s.2| + ∑ i : Fin sCard, s.1 i))
          ≤ ((Nat.factorial p : ℝ) * (η / 4)⁻¹ ^ p *
              Real.exp ((η / 4) * (|s.2| + ∑ i : Fin sCard, s.1 i))) *
              Real.exp (-(η / 2) * (|s.2| + ∑ i : Fin sCard, s.1 i)) :=
            mul_le_mul_of_nonneg_right hp (Real.exp_nonneg _)
        _ = (Nat.factorial p : ℝ) * (η / 4)⁻¹ ^ p *
              Real.exp (-(η / 4) * (|s.2| + ∑ i : Fin sCard, s.1 i)) := by
            rw [mul_assoc, ← Real.exp_add]; congr 2; ring
    -- Define the polynomial `Q` of degree `≤ l - 1 ≤ n - 1` by integrating over all `m ∈ ℝ`.
    let coeff_fn : ℕ → ℝ := fun p =>
      ((Nat.factorial (l - 1) : ℝ))⁻¹ * (Nat.choose (l - 1) p : ℝ) *
        ∫ s : (Fin sCard → ℝ) × ℝ,
          (-((∑ i : Fin sCard, s.1 i) + s.2)) ^ (l - 1 - p) * g s.1 s.2
          ∂((volume.restrict orthS).prod volume)
    let Q : Polynomial ℝ := ∑ p ∈ Finset.range l, Polynomial.C (coeff_fn p) * Polynomial.X ^ p
    have hQ_deg : Q.natDegree ≤ n - 1 := by
      refine (Polynomial.natDegree_sum_le _ _).trans ?_
      rw [Finset.fold_max_le]
      refine ⟨Nat.zero_le _, fun p hp => ?_⟩
      have hp_lt : p < l := Finset.mem_range.mp hp
      calc (Polynomial.C (coeff_fn p) * Polynomial.X ^ p).natDegree
          ≤ (Polynomial.C (coeff_fn p)).natDegree + (Polynomial.X ^ p).natDegree :=
            Polynomial.natDegree_mul_le
        _ ≤ 0 + p := by rw [Polynomial.natDegree_C, Polynomial.natDegree_X_pow]
        _ ≤ n - 1 := by omega
    -- Integrability of each monomial piece `(s.1, s.2) ↦ (-(s_x + m))^{l-1-p} * g x m`.
    have hmono_int : ∀ p ∈ Finset.range l,
        Integrable (fun s : (Fin sCard → ℝ) × ℝ =>
            (-((∑ i : Fin sCard, s.1 i) + s.2)) ^ (l - 1 - p) * g s.1 s.2)
          ((volume.restrict orthS).prod volume) := by
      intro p _
      refine ((hdom_int (l - 1 - p)).const_mul C_B).mono'
        (((by fun_prop : Measurable fun s : (Fin sCard → ℝ) × ℝ =>
          (-((∑ i : Fin sCard, s.1 i) + s.2)) ^ (l - 1 - p)).mul hg_meas).aestronglyMeasurable) ?_
      have hae_x : ∀ᵐ s ∂(volume.restrict orthS).prod volume, s.1 ∈ orthS :=
        hae_fst
      filter_upwards [hae_x] with s hx
      rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_neg]
      have hsum_nn : 0 ≤ ∑ i : Fin sCard, s.1 i := Finset.sum_nonneg fun i _ => hx i
      have habs_le : |(∑ i : Fin sCard, s.1 i) + s.2| ≤ |s.2| + ∑ i : Fin sCard, s.1 i := by
        calc |(∑ i : Fin sCard, s.1 i) + s.2|
            ≤ |∑ i : Fin sCard, s.1 i| + |s.2| := abs_add_le _ _
          _ = (∑ i : Fin sCard, s.1 i) + |s.2| := by rw [abs_of_nonneg hsum_nn]
          _ = |s.2| + ∑ i : Fin sCard, s.1 i := add_comm _ _
      have hexp_le : Real.exp (-η * (|s.2| + ∑ i : Fin sCard, s.1 i)) ≤
          Real.exp (-(η / 2) * (|s.2| + ∑ i : Fin sCard, s.1 i)) :=
        Real.exp_le_exp.mpr (by nlinarith [abs_nonneg s.2])
      calc |(∑ i : Fin sCard, s.1 i) + s.2| ^ (l - 1 - p) * |g s.1 s.2|
          ≤ (|s.2| + ∑ i : Fin sCard, s.1 i) ^ (l - 1 - p) *
              (C_B * Real.exp (-(η / 2) * (|s.2| + ∑ i : Fin sCard, s.1 i))) :=
            mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) habs_le _)
              ((hg_bd s.1 hx s.2).trans (mul_le_mul_of_nonneg_left hexp_le hCB.le))
              (abs_nonneg _) (pow_nonneg (add_nonneg (abs_nonneg _) hsum_nn) _)
        _ = C_B * ((|s.2| + ∑ i : Fin sCard, s.1 i) ^ (l - 1 - p) *
              Real.exp (-(η / 2) * (|s.2| + ∑ i : Fin sCard, s.1 i))) := by ring
    -- Evaluate `Q.eval L` as the full-line integral `((l-1)!)⁻¹ * ∫ (L - s_x - m)^{l-1} g x m`.
    have hQ_eval : ∀ L : ℝ,
        Q.eval L = ((Nat.factorial (l - 1) : ℝ))⁻¹ *
          ∫ s : (Fin sCard → ℝ) × ℝ,
            (L - (∑ i : Fin sCard, s.1 i) - s.2) ^ (l - 1) * g s.1 s.2
          ∂((volume.restrict orthS).prod volume) := by
      intro L
      simp only [Q, Polynomial.eval_finset_sum, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X, coeff_fn]
      have hterm : ∀ p ∈ Finset.range l,
          ((Nat.factorial (l - 1) : ℝ))⁻¹ * (Nat.choose (l - 1) p : ℝ) *
            (∫ s : (Fin sCard → ℝ) × ℝ,
              (-((∑ i : Fin sCard, s.1 i) + s.2)) ^ (l - 1 - p) * g s.1 s.2
              ∂((volume.restrict orthS).prod volume)) * L ^ p =
          ((Nat.factorial (l - 1) : ℝ))⁻¹ *
            ∫ s : (Fin sCard → ℝ) × ℝ,
              ((Nat.choose (l - 1) p : ℝ) * L ^ p *
                (-((∑ i : Fin sCard, s.1 i) + s.2)) ^ (l - 1 - p) * g s.1 s.2)
              ∂((volume.restrict orthS).prod volume) := fun p _ => by
        rw [show (fun s : (Fin sCard → ℝ) × ℝ =>
            (Nat.choose (l - 1) p : ℝ) * L ^ p *
              (-((∑ i : Fin sCard, s.1 i) + s.2)) ^ (l - 1 - p) * g s.1 s.2) =
          (fun s : (Fin sCard → ℝ) × ℝ =>
            ((Nat.choose (l - 1) p : ℝ) * L ^ p) *
              ((-((∑ i : Fin sCard, s.1 i) + s.2)) ^ (l - 1 - p) * g s.1 s.2)) from
          by ext s; ring]
        rw [integral_const_mul]; ring
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
      congr 1
      rw [← integral_finset_sum (Finset.range l) (fun p hp => by
        have h1 := (hmono_int p hp).const_mul ((Nat.choose (l - 1) p : ℝ) * L ^ p)
        refine h1.congr (Filter.Eventually.of_forall fun s => by ring))]
      refine integral_congr_ae (Filter.Eventually.of_forall fun s => ?_)
      beta_reduce; rw [← Finset.sum_mul]
      congr 1
      have hbin := add_pow L (-((∑ i : Fin sCard, s.1 i) + s.2)) (l - 1)
      have hl_eq : l - 1 + 1 = l := by omega
      rw [hl_eq] at hbin
      rw [show L - (∑ i : Fin sCard, s.1 i) - s.2 = L + (-((∑ i : Fin sCard, s.1 i) + s.2)) by ring, hbin]
      refine Finset.sum_congr rfl fun p _ => by ring
    -- Constant `I_tail` for the exponential remainder bound.
    let I_tail : ℝ := ∫ s : (Fin sCard → ℝ) × ℝ,
        (|s.2| + ∑ i : Fin sCard, s.1 i) ^ (l - 1) *
          Real.exp (-(η / 2) * (|s.2| + ∑ i : Fin sCard, s.1 i))
      ∂((volume.restrict orthS).prod volume)
    have hI_tail_nn : 0 ≤ I_tail :=
      integral_nonneg_of_ae (by
        filter_upwards [hae_fst] with s hx
        exact mul_nonneg (pow_nonneg (add_nonneg (abs_nonneg _)
          (Finset.sum_nonneg fun i _ => hx i)) _) (Real.exp_nonneg _))
    let M_const : ℝ := ((Nat.factorial (l - 1) : ℝ))⁻¹ * C_B * I_tail + 1
    refine ⟨η / 2, M_const, Q, half_pos hη, by positivity, hQ_deg, fun L hL => ?_⟩
    -- Full-line integrand `F_full s = (L - s_x - m)^{l-1} * g x m` is integrable on `orthS × ℝ`.
    have hF_full_int : Integrable (fun s : (Fin sCard → ℝ) × ℝ =>
        (L - (∑ i : Fin sCard, s.1 i) - s.2) ^ (l - 1) * g s.1 s.2)
        ((volume.restrict orthS).prod volume) := by
      have hrew : (fun s : (Fin sCard → ℝ) × ℝ =>
          (L - (∑ i : Fin sCard, s.1 i) - s.2) ^ (l - 1) * g s.1 s.2) =
          (fun s : (Fin sCard → ℝ) × ℝ =>
            ∑ p ∈ Finset.range l,
              ((Nat.choose (l - 1) p : ℝ) * L ^ p) *
                ((-((∑ i : Fin sCard, s.1 i) + s.2)) ^ (l - 1 - p) * g s.1 s.2)) := by
        ext s
        have hbin := add_pow L (-((∑ i : Fin sCard, s.1 i) + s.2)) (l - 1)
        have hl_eq : l - 1 + 1 = l := by omega
        rw [hl_eq] at hbin
        rw [show L - (∑ i : Fin sCard, s.1 i) - s.2 = L + (-((∑ i : Fin sCard, s.1 i) + s.2)) by ring,
          hbin, Finset.sum_mul]
        refine Finset.sum_congr rfl fun p _ => by ring
      rw [hrew]
      exact integrable_finset_sum (Finset.range l) fun p hp => (hmono_int p hp).const_mul _
    -- For every `x ∈ orthS`, `R ↦ R^{l-1} * g x (L - s_x - R)` is integrable on `(0, ∞)`.
    have hslice_R : ∀ x ∈ orthS,
        IntegrableOn (fun R : ℝ => R ^ (l - 1) * g x (L - (∑ i : Fin sCard, x i) - R))
          (Set.Ioi (0 : ℝ)) := by
      intro x hx
      have hR_dom : IntegrableOn (fun R : ℝ =>
          (C_B * (Nat.factorial (l - 1) : ℝ) * (η / 2)⁻¹ ^ (l - 1) *
            Real.exp (η * (L + ∑ i : Fin sCard, x i))) *
            Real.exp (-(η / 2) * R)) (Set.Ioi (0 : ℝ)) :=
        (integrableOn_exp_neg_mul_Ioi_pos (half_pos hη)).const_mul _
      refine hR_dom.mono'
        (((by fun_prop : Measurable fun R : ℝ => R ^ (l - 1)).mul
          (hg_slice x (L - ∑ i : Fin sCard, x i))).aestronglyMeasurable) ?_
      refine (ae_restrict_mem measurableSet_Ioi).mono fun R hR => ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (pow_pos hR _)]
      have h1 := hg_bd x hx (L - (∑ i : Fin sCard, x i) - R)
      have htri : R - (L + ∑ i : Fin sCard, x i) ≤ |L - (∑ i : Fin sCard, x i) - R| + ∑ i : Fin sCard, x i := by
        have hneg : -(L - (∑ i : Fin sCard, x i) - R) ≤ |L - (∑ i : Fin sCard, x i) - R| :=
          neg_le_abs _
        have hsnn : 0 ≤ ∑ i : Fin sCard, x i := Finset.sum_nonneg fun i _ => hx i
        linarith
      have hexp : Real.exp (-η * (|L - (∑ i : Fin sCard, x i) - R| + ∑ i : Fin sCard, x i)) ≤
          Real.exp (η * (L + ∑ i : Fin sCard, x i)) * Real.exp (-η * R) := by
        rw [← Real.exp_add]
        exact Real.exp_le_exp.mpr (by nlinarith)
      have hpow := hpow_exp (l - 1) (half_pos hη) hR.le
      calc R ^ (l - 1) * |g x (L - (∑ i : Fin sCard, x i) - R)|
          ≤ ((Nat.factorial (l - 1) : ℝ) * (η / 2)⁻¹ ^ (l - 1) * Real.exp ((η / 2) * R)) *
              (C_B * (Real.exp (η * (L + ∑ i : Fin sCard, x i)) * Real.exp (-η * R))) :=
            mul_le_mul hpow (h1.trans (mul_le_mul_of_nonneg_left hexp hCB.le))
              (abs_nonneg _) (by positivity)
        _ = (C_B * (Nat.factorial (l - 1) : ℝ) * (η / 2)⁻¹ ^ (l - 1) *
              Real.exp (η * (L + ∑ i : Fin sCard, x i))) *
              (Real.exp ((η / 2) * R) * Real.exp (-η * R)) := by ring
        _ = (C_B * (Nat.factorial (l - 1) : ℝ) * (η / 2)⁻¹ ^ (l - 1) *
              Real.exp (η * (L + ∑ i : Fin sCard, x i))) * Real.exp (-(η / 2) * R) := by
            rw [← Real.exp_add]; congr 2; ring
    -- Apply `integral_orthant_comp_sum` to the `y`-slices for each `x ∈ orthS` to get integrability on `orthS × orthL`.
    have hprod_xy_int : Integrable (fun p : (Fin sCard → ℝ) × (Fin l → ℝ) =>
        g p.1 (L - (∑ i : Fin sCard, p.1 i) - ∑ j : Fin l, p.2 j))
        ((volume.restrict orthS).prod (volume.restrict orthL)) := by
      have hmeas_xy : Measurable (fun p : (Fin sCard → ℝ) × (Fin l → ℝ) =>
          g p.1 (L - (∑ i : Fin sCard, p.1 i) - ∑ j : Fin l, p.2 j)) :=
        hg_comp (fun p : (Fin sCard → ℝ) × (Fin l → ℝ) => p.1)
          (fun p : (Fin sCard → ℝ) × (Fin l → ℝ) =>
            L - (∑ i : Fin sCard, p.1 i) - ∑ j : Fin l, p.2 j) measurable_fst (by fun_prop)
      rw [integrable_prod_iff hmeas_xy.aestronglyMeasurable]
      refine ⟨?_, ?_⟩
      · filter_upwards [ae_restrict_mem horthS_meas] with x hx
        exact (integral_orthant_comp_sum l hl_pos
          (fun R => g x (L - (∑ i : Fin sCard, x i) - R))
          (hg_slice x (L - ∑ i : Fin sCard, x i))
          (hslice_R x hx)).1
      · -- Outer norm integral bounded by `((l-1)!)⁻¹ * ∫_ℝ |L - s_x - m|^{l-1} |g x m| dm`, integrable in `x`!
        have houter_dom : Integrable (fun x : Fin sCard → ℝ =>
            ((Nat.factorial (l - 1) : ℝ))⁻¹ *
              ∫ m : ℝ, ‖(L - (∑ i : Fin sCard, x i) - m) ^ (l - 1) * g x m‖)
            (volume.restrict orthS) :=
          hF_full_int.norm.integral_prod_left.const_mul _
        refine houter_dom.mono' ?_ ?_
        · exact hmeas_xy.norm.stronglyMeasurable.integral_prod_right.aestronglyMeasurable
        · filter_upwards [ae_restrict_mem horthS_meas] with x hx
          rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
          have hslice_abs : IntegrableOn (fun R : ℝ => R ^ (l - 1) * |g x (L - (∑ i : Fin sCard, x i) - R)|)
              (Set.Ioi (0 : ℝ)) := by
            refine IntegrableOn.congr_fun (hslice_R x hx).abs (fun R hR => ?_) measurableSet_Ioi
            rw [abs_mul, abs_of_pos (pow_pos hR _)]
          have hih := (integral_orthant_comp_sum l hl_pos
            (fun R => |g x (L - (∑ i : Fin sCard, x i) - R)|)
            (hg_slice_abs x (L - ∑ i : Fin sCard, x i))
            hslice_abs).2
          simp_rw [Real.norm_eq_abs]
          rw [hih]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          -- Substitute `m = L - s_x - R` (`R > 0 ↔ m < L - s_x`) and bound `∫_{Iio} ≤ ∫_ℝ`.
          have hmp_sub := Measure.measurePreserving_sub_left volume (L - ∑ i : Fin sCard, x i)
          have hpre_Ioi : (fun m : ℝ => (L - ∑ i : Fin sCard, x i) - m) ⁻¹' Set.Ioi (0 : ℝ) =
              Set.Iio (L - ∑ i : Fin sCard, x i) := by
            ext m; simp [sub_pos]
          have hcov := hmp_sub.setIntegral_preimage_emb
            (Homeomorph.subLeft (L - ∑ i : Fin sCard, x i)).measurableEmbedding
            (fun R : ℝ => R ^ (l - 1) * |g x (L - (∑ i : Fin sCard, x i) - R)|) (Set.Ioi (0 : ℝ))
          rw [hpre_Ioi] at hcov
          rw [← hcov]
          have hslice_m : Integrable (fun m : ℝ => |(L - (∑ i : Fin sCard, x i) - m) ^ (l - 1) * g x m|) volume := by
            have h1 := hF_full_int.norm.prod_right_ae
            -- Actually bound directly from `hdom_int`! Wait: `hF_full_int` only gives `ae` in `x`,
            -- so check directly via `hpow_exp` for EVERY `x ∈ orthS`!
            have hdom_m : Integrable (fun m : ℝ =>
                C_B * (Nat.factorial (l - 1) : ℝ) * (η / 2)⁻¹ ^ (l - 1) *
                  Real.exp ((η / 2) * (L + ∑ i : Fin sCard, x i)) *
                  Real.exp (-(η / 2) * |m|)) volume :=
              (integrable_exp_neg_mul_abs (half_pos hη)).const_mul _
            refine hdom_m.mono' (by
              have hmeas_m : Measurable (fun m : ℝ =>
                  (L - (∑ i : Fin sCard, x i) - m) ^ (l - 1) * g x m) :=
                (by fun_prop : Measurable fun m : ℝ =>
                  (L - (∑ i : Fin sCard, x i) - m) ^ (l - 1)).mul (hg_x x)
              simpa only [Real.norm_eq_abs] using hmeas_m.norm.aestronglyMeasurable)
              (Filter.Eventually.of_forall fun m => ?_)
            rw [Real.norm_of_nonneg (abs_nonneg _), abs_mul, abs_pow]
            have htri : |L - (∑ i : Fin sCard, x i) - m| ≤ (L + ∑ i : Fin sCard, x i) + |m| := by
              have h1 : |L - (∑ i : Fin sCard, x i) - m| ≤ |L - ∑ i : Fin sCard, x i| + |m| :=
                abs_sub _ _
              have h2 : |L - ∑ i : Fin sCard, x i| ≤ L + ∑ i : Fin sCard, x i := by
                have hsnn : 0 ≤ ∑ i : Fin sCard, x i := Finset.sum_nonneg fun i _ => hx i
                rw [abs_le]; exact ⟨by linarith, by linarith⟩
              linarith
            have hu : 0 ≤ (L + ∑ i : Fin sCard, x i) + |m| :=
              add_nonneg (add_nonneg hL (Finset.sum_nonneg fun i _ => hx i)) (abs_nonneg m)
            have hp := (pow_le_pow_left₀ (abs_nonneg _) htri (l - 1)).trans (hpow_exp (l - 1) (half_pos hη) hu)
            have hg1 := hg_bd x hx m
            have hsnn' : 0 ≤ ∑ i : Fin sCard, x i := Finset.sum_nonneg fun i _ => hx i
            have hexp_m : Real.exp (-η * (|m| + ∑ i : Fin sCard, x i)) ≤ Real.exp (-η * |m|) :=
              Real.exp_le_exp.mpr (by nlinarith [mul_nonneg hη.le hsnn'])
            calc |L - (∑ i : Fin sCard, x i) - m| ^ (l - 1) * |g x m|
                ≤ ((Nat.factorial (l - 1) : ℝ) * (η / 2)⁻¹ ^ (l - 1) *
                    Real.exp ((η / 2) * ((L + ∑ i : Fin sCard, x i) + |m|))) *
                    (C_B * Real.exp (-η * |m|)) :=
                  mul_le_mul hp (hg1.trans (mul_le_mul_of_nonneg_left hexp_m hCB.le))
                    (abs_nonneg _) (by positivity)
              _ = C_B * (Nat.factorial (l - 1) : ℝ) * (η / 2)⁻¹ ^ (l - 1) *
                    Real.exp ((η / 2) * (L + ∑ i : Fin sCard, x i)) *
                    (Real.exp ((η / 2) * |m|) * Real.exp (-η * |m|)) := by
                  rw [mul_add, Real.exp_add]; ring
              _ = C_B * (Nat.factorial (l - 1) : ℝ) * (η / 2)⁻¹ ^ (l - 1) *
                    Real.exp ((η / 2) * (L + ∑ i : Fin sCard, x i)) *
                    Real.exp (-(η / 2) * |m|) := by
                  rw [← Real.exp_add]; congr 2; ring
          have hcongr : ∀ m ∈ Set.Iio (L - ∑ i : Fin sCard, x i),
              ((L - ∑ i : Fin sCard, x i) - m) ^ (l - 1) *
                |g x (L - (∑ i : Fin sCard, x i) - ((L - ∑ i : Fin sCard, x i) - m))| =
              |(L - (∑ i : Fin sCard, x i) - m) ^ (l - 1) * g x m| := fun m hm => by
            have hpos : 0 < (L - ∑ i : Fin sCard, x i) - m := sub_pos.mpr hm
            rw [sub_sub_cancel, abs_mul, abs_pow, abs_of_pos hpos]
          rw [setIntegral_congr_fun measurableSet_Iio hcongr]
          exact setIntegral_le_integral hslice_m (Filter.Eventually.of_forall fun _ => abs_nonneg _)
    -- Pull back integrability and integral from `orthS × orthL` to `orthN` via `Φ_split`.
    have horthN_int : IntegrableOn (fun r : Fin n → ℝ => mobiusB a_mat S (L - ∑ j : Fin n, r j) r) orthN := by
      rw [Measure.prod_restrict, ← Measure.volume_eq_prod] at hprod_xy_int
      have hcomp := (hΦ_mp.integrableOn_comp_preimage Φ_split.measurableEmbedding
        (s := orthS ×ˢ orthL)).mpr hprod_xy_int
      rw [hΦ_pre] at hcomp
      refine hcomp.congr_fun (fun r _ => ?_) horthN_meas
      simp only [Function.comp_apply]
      have hsymm : Φ_split.symm (Φ_split r) = r := Φ_split.symm_apply_apply r
      have hsum := hΦ_sum (Φ_split r).1 (Φ_split r).2
      have hcongr := hΦ_congr (Φ_split r).1 (Φ_split r).2 (L - ∑ j : Fin n, r j)
      rw [hsymm] at hsum hcongr
      rw [hcongr, hsum, sub_add_eq_sub_sub]
    refine ⟨horthN_int, ?_⟩
    -- Compute the integral over `orthN` as `((l-1)!)⁻¹ * ∫_{(x, m) : m < L - s_x} (L - s_x - m)^{l-1} g x m`.
    have hLHS_rewrite :
        (∫ r in orthN, mobiusB a_mat S (L - ∑ j : Fin n, r j) r) =
        ((Nat.factorial (l - 1) : ℝ))⁻¹ *
          ∫ s : (Fin sCard → ℝ) × ℝ,
            ({s : (Fin sCard → ℝ) × ℝ | s.2 < L - ∑ i : Fin sCard, s.1 i}).indicator
              (fun s => (L - (∑ i : Fin sCard, s.1 i) - s.2) ^ (l - 1) * g s.1 s.2) s
          ∂((volume.restrict orthS).prod volume) := by
      have hrew_r : ∀ r : Fin n → ℝ,
          mobiusB a_mat S (L - ∑ j : Fin n, r j) r =
          (fun p : (Fin sCard → ℝ) × (Fin l → ℝ) =>
            g p.1 (L - (∑ i : Fin sCard, p.1 i) - ∑ j : Fin l, p.2 j)) (Φ_split r) := fun r => by
        have hsymm : Φ_split.symm (Φ_split r) = r := Φ_split.symm_apply_apply r
        have hsum := hΦ_sum (Φ_split r).1 (Φ_split r).2
        have hcongr := hΦ_congr (Φ_split r).1 (Φ_split r).2 (L - ∑ j : Fin n, r j)
        rw [hsymm] at hsum hcongr
        rw [hcongr, hsum, sub_add_eq_sub_sub]
      simp_rw [hrew_r]
      rw [← hΦ_pre, hΦ_mp.setIntegral_preimage_emb Φ_split.measurableEmbedding
        (fun p : (Fin sCard → ℝ) × (Fin l → ℝ) =>
          g p.1 (L - (∑ i : Fin sCard, p.1 i) - ∑ j : Fin l, p.2 j)) (orthS ×ˢ orthL)]
      rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
      rw [MeasureTheory.integral_prod _ hprod_xy_int]
      have hslice_eq : ∀ x ∈ orthS,
          (∫ y in orthL, g x (L - (∑ i : Fin sCard, x i) - ∑ j : Fin l, y j)) =
          ((Nat.factorial (l - 1) : ℝ))⁻¹ *
            ∫ m : ℝ, ({s : (Fin sCard → ℝ) × ℝ | s.2 < L - ∑ i : Fin sCard, s.1 i}).indicator
              (fun s => (L - (∑ i : Fin sCard, s.1 i) - s.2) ^ (l - 1) * g s.1 s.2) (x, m) := by
        intro x hx
        have hih := (integral_orthant_comp_sum l hl_pos
          (fun R => g x (L - (∑ i : Fin sCard, x i) - R))
          (hg_slice x (L - ∑ i : Fin sCard, x i))
          (hslice_R x hx)).2
        rw [hih]
        congr 1
        have hmp_sub := Measure.measurePreserving_sub_left volume (L - ∑ i : Fin sCard, x i)
        have hpre_Ioi : (fun m : ℝ => (L - ∑ i : Fin sCard, x i) - m) ⁻¹' Set.Ioi (0 : ℝ) =
            Set.Iio (L - ∑ i : Fin sCard, x i) := by ext m; simp [sub_pos]
        have hcov := hmp_sub.setIntegral_preimage_emb
          (Homeomorph.subLeft (L - ∑ i : Fin sCard, x i)).measurableEmbedding
          (fun R : ℝ => R ^ (l - 1) * g x (L - (∑ i : Fin sCard, x i) - R)) (Set.Ioi (0 : ℝ))
        rw [hpre_Ioi] at hcov
        rw [← hcov, ← integral_indicator measurableSet_Iio]
        refine integral_congr_ae (Filter.Eventually.of_forall fun m => ?_)
        by_cases hm : m < L - ∑ i : Fin sCard, x i
        · have hm1 : m ∈ Set.Iio (L - ∑ i : Fin sCard, x i) := hm
          have hm2 : (x, m) ∈ {s : (Fin sCard → ℝ) × ℝ | s.2 < L - ∑ i : Fin sCard, s.1 i} := hm
          simp only [Set.indicator_of_mem hm1, Set.indicator_of_mem hm2, sub_sub_cancel]
        · have hm1 : m ∉ Set.Iio (L - ∑ i : Fin sCard, x i) := hm
          have hm2 : (x, m) ∉ {s : (Fin sCard → ℝ) × ℝ | s.2 < L - ∑ i : Fin sCard, s.1 i} := hm
          simp only [Set.indicator_of_notMem hm1, Set.indicator_of_notMem hm2]
      rw [setIntegral_congr_fun horthS_meas hslice_eq, integral_const_mul]
      congr 1
      let Aset : Set ((Fin sCard → ℝ) × ℝ) := {s | s.2 < L - ∑ i : Fin sCard, s.1 i}
      have hA_meas : MeasurableSet Aset :=
        (isOpen_lt continuous_snd (continuous_const.sub
          (continuous_finset_sum _ fun i _ => (continuous_apply i).comp continuous_fst))).measurableSet
      have hF_ind_int : Integrable (Aset.indicator fun s : (Fin sCard → ℝ) × ℝ =>
          (L - (∑ i : Fin sCard, s.1 i) - s.2) ^ (l - 1) * g s.1 s.2)
          ((volume.restrict orthS).prod volume) :=
        hF_full_int.indicator hA_meas
      exact (MeasureTheory.integral_prod _ hF_ind_int).symm
    -- Subtract `Q.eval L` and bound the tail `{s.2 ≥ L - ∑ s.1}`.
    rw [hLHS_rewrite, hQ_eval L, ← mul_sub]
    let Aset : Set ((Fin sCard → ℝ) × ℝ) := {s | s.2 < L - ∑ i : Fin sCard, s.1 i}
    have hA_meas : MeasurableSet Aset :=
      (isOpen_lt continuous_snd (continuous_const.sub
        (continuous_finset_sum _ fun i _ => (continuous_apply i).comp continuous_fst))).measurableSet
    have hF_ind_int : Integrable (Aset.indicator fun s : (Fin sCard → ℝ) × ℝ =>
        (L - (∑ i : Fin sCard, s.1 i) - s.2) ^ (l - 1) * g s.1 s.2)
        ((volume.restrict orthS).prod volume) :=
      hF_full_int.indicator hA_meas
    rw [← integral_sub hF_ind_int hF_full_int, abs_mul,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((Nat.factorial (l - 1) : ℝ))⁻¹)]
    have htail_bound :
        |∫ s : (Fin sCard → ℝ) × ℝ,
          (Aset.indicator (fun s => (L - (∑ i : Fin sCard, s.1 i) - s.2) ^ (l - 1) * g s.1 s.2) s -
            (L - (∑ i : Fin sCard, s.1 i) - s.2) ^ (l - 1) * g s.1 s.2)
          ∂((volume.restrict orthS).prod volume)| ≤
        (C_B * I_tail) * Real.exp (-(η / 2) * L) := by
      have habs := abs_integral_le_integral_abs
        (f := fun s : (Fin sCard → ℝ) × ℝ =>
          Aset.indicator (fun s => (L - (∑ i : Fin sCard, s.1 i) - s.2) ^ (l - 1) * g s.1 s.2) s -
            (L - (∑ i : Fin sCard, s.1 i) - s.2) ^ (l - 1) * g s.1 s.2)
        (μ := (volume.restrict orthS).prod volume)
      refine habs.trans ?_
      have hdom_L := (hdom_int (l - 1)).const_mul (C_B * Real.exp (-(η / 2) * L))
      calc (∫ s : (Fin sCard → ℝ) × ℝ,
              |Aset.indicator (fun s => (L - (∑ i : Fin sCard, s.1 i) - s.2) ^ (l - 1) * g s.1 s.2) s -
                (L - (∑ i : Fin sCard, s.1 i) - s.2) ^ (l - 1) * g s.1 s.2|
              ∂((volume.restrict orthS).prod volume))
          ≤ ∫ s : (Fin sCard → ℝ) × ℝ,
              (C_B * Real.exp (-(η / 2) * L)) *
                ((|s.2| + ∑ i : Fin sCard, s.1 i) ^ (l - 1) *
                  Real.exp (-(η / 2) * (|s.2| + ∑ i : Fin sCard, s.1 i)))
              ∂((volume.restrict orthS).prod volume) := by
            refine integral_mono_ae (hF_ind_int.sub hF_full_int).abs hdom_L ?_
            filter_upwards [hae_fst] with s hx
            by_cases hs : s ∈ Aset
            · rw [Set.indicator_of_mem hs, sub_self, abs_zero]
              have hsnn : 0 ≤ ∑ i : Fin sCard, s.1 i := Finset.sum_nonneg fun i _ => hx i
              exact mul_nonneg (by positivity)
                (mul_nonneg (pow_nonneg (add_nonneg (abs_nonneg _) hsnn) _) (Real.exp_nonneg _))
            · rw [Set.indicator_of_notMem hs, zero_sub, abs_neg, abs_mul, abs_pow]
              have hge : L ≤ (∑ i : Fin sCard, s.1 i) + s.2 := by
                have : ¬ (s.2 < L - ∑ i : Fin sCard, s.1 i) := hs
                linarith
              have hsnn : 0 ≤ ∑ i : Fin sCard, s.1 i := Finset.sum_nonneg fun i _ => hx i
              have hL_le : L ≤ |s.2| + ∑ i : Fin sCard, s.1 i := by
                linarith [le_abs_self s.2]
              have hdiff_le : |L - (∑ i : Fin sCard, s.1 i) - s.2| ≤ |s.2| + ∑ i : Fin sCard, s.1 i := by
                rw [abs_of_nonpos (by linarith)]
                linarith [le_abs_self s.2]
              have hexp_split : Real.exp (-η * (|s.2| + ∑ i : Fin sCard, s.1 i)) ≤
                  Real.exp (-(η / 2) * L) * Real.exp (-(η / 2) * (|s.2| + ∑ i : Fin sCard, s.1 i)) := by
                rw [← Real.exp_add]
                exact Real.exp_le_exp.mpr (by nlinarith)
              calc |L - (∑ i : Fin sCard, s.1 i) - s.2| ^ (l - 1) * |g s.1 s.2|
                  ≤ (|s.2| + ∑ i : Fin sCard, s.1 i) ^ (l - 1) *
                      (C_B * (Real.exp (-(η / 2) * L) *
                        Real.exp (-(η / 2) * (|s.2| + ∑ i : Fin sCard, s.1 i)))) :=
                    mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hdiff_le _)
                      ((hg_bd s.1 hx s.2).trans (mul_le_mul_of_nonneg_left hexp_split hCB.le))
                      (abs_nonneg _) (pow_nonneg (add_nonneg (abs_nonneg _) hsnn) _)
                _ = (C_B * Real.exp (-(η / 2) * L)) *
                      ((|s.2| + ∑ i : Fin sCard, s.1 i) ^ (l - 1) *
                        Real.exp (-(η / 2) * (|s.2| + ∑ i : Fin sCard, s.1 i))) := by ring
        _ = (C_B * I_tail) * Real.exp (-(η / 2) * L) := by
            rw [integral_const_mul]; simp only [I_tail]; ring
    calc ((Nat.factorial (l - 1) : ℝ))⁻¹ *
            |∫ s : (Fin sCard → ℝ) × ℝ,
              (Aset.indicator (fun s => (L - (∑ i : Fin sCard, s.1 i) - s.2) ^ (l - 1) * g s.1 s.2) s -
                (L - (∑ i : Fin sCard, s.1 i) - s.2) ^ (l - 1) * g s.1 s.2)
              ∂((volume.restrict orthS).prod volume)|
        ≤ ((Nat.factorial (l - 1) : ℝ))⁻¹ * ((C_B * I_tail) * Real.exp (-(η / 2) * L)) :=
          mul_le_mul_of_nonneg_left htail_bound (by positivity)
      _ ≤ M_const * Real.exp (-(η / 2) * L) := by
          simp only [M_const]; nlinarith [Real.exp_pos (-(η / 2) * L)]

/-- Polynomial + exponential-remainder expansion for a single simplicial cone `z` in sector `k`. -/
lemma single_cone_expansion {n : ℕ} (hn : 3 ≤ n) (hodd : Odd n) (k : Fin n)
    (z : Fin n → Fin n → ℝ)
    (hz_mem : ∀ l : Fin n, (∀ i : Fin n, 0 ≤ z l i) ∧ edgeSum (z l) k = 1 ∧
      ∀ i : Fin n, edgeSum (z l) i ≤ 1)
    (hz_det : (coneMat z).det ≠ 0) :
    ∃ (γ M : ℝ) (Q : Polynomial ℝ),
      0 < γ ∧ 0 < M ∧ Q.natDegree ≤ n - 1 ∧
      ∀ L : ℝ, 0 ≤ L →
        |(Real.exp L * ∫ q in coneSet z,
            Real.exp (-edgeSum q k) *
              angInt n (n - 1) (Real.exp (L - edgeSum q k)) (pathH k q)) - Q.eval L| ≤
          M * Real.exp (-γ * L) := by
  classical
  let a_mat : Fin (n - 1) → Fin n → ℝ := fun i j => 1 - edgeSum (z j) (omitIdx k i)
  have ha_nn : ∀ i j, 0 ≤ a_mat i j := fun i j => by linarith [(hz_mem j).2.2 (omitIdx k i)]
  have ha_row : ∀ i : Fin (n - 1), ∃ j : Fin n, 0 < a_mat i j := fun i => by
    obtain ⟨j, hj⟩ := exists_strict_edgeSum_of_det_ne_zero hn k hz_det
      (fun l => (hz_mem l).2.1) (fun l r => (hz_mem l).2.2 r) (omitIdx_ne k i)
    exact ⟨j, by simp only [a_mat]; linarith⟩
  -- Apply `single_cone_subset_expansion` to each subset `S : Finset (Fin n)` and sum them!
  have hall : ∀ S : Finset (Fin n),
      ∃ (γ M : ℝ) (Q : Polynomial ℝ),
        0 < γ ∧ 0 < M ∧ Q.natDegree ≤ n - 1 ∧
        ∀ L : ℝ, 0 ≤ L →
          IntegrableOn (fun r : Fin n → ℝ => mobiusB a_mat S (L - ∑ j : Fin n, r j) r)
            {r : Fin n → ℝ | ∀ j : Fin n, 0 ≤ r j} ∧
          |(∫ r in {r : Fin n → ℝ | ∀ j : Fin n, 0 ≤ r j},
              mobiusB a_mat S (L - ∑ j : Fin n, r j) r) - Q.eval L| ≤
            M * Real.exp (-γ * L) :=
    fun S => single_cone_subset_expansion hn hodd a_mat ha_nn ha_row S
  let γ_fn (S : Finset (Fin n)) : ℝ := Classical.choose (hall S)
  let M_fn (S : Finset (Fin n)) : ℝ := Classical.choose (Classical.choose_spec (hall S))
  let Q_fn (S : Finset (Fin n)) : Polynomial ℝ :=
    Classical.choose (Classical.choose_spec (Classical.choose_spec (hall S)))
  have hspec : ∀ S : Finset (Fin n),
      0 < γ_fn S ∧ 0 < M_fn S ∧ (Q_fn S).natDegree ≤ n - 1 ∧
      ∀ L : ℝ, 0 ≤ L →
        IntegrableOn (fun r : Fin n → ℝ => mobiusB a_mat S (L - ∑ j : Fin n, r j) r)
          {r : Fin n → ℝ | ∀ j : Fin n, 0 ≤ r j} ∧
        |(∫ r in {r : Fin n → ℝ | ∀ j : Fin n, 0 ≤ r j},
            mobiusB a_mat S (L - ∑ j : Fin n, r j) r) - (Q_fn S).eval L| ≤
          M_fn S * Real.exp (-γ_fn S * L) :=
    fun S => Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hall S)))
  -- Minimum decay rate `γ_min > 0` across all `S : Finset (Fin n)`.
  have huniv_ne : (Finset.univ : Finset (Finset (Fin n))).Nonempty := ⟨∅, Finset.mem_univ _⟩
  obtain ⟨S_min, _, hS_min⟩ := Finset.exists_min_image Finset.univ γ_fn huniv_ne
  let γ_min : ℝ := γ_fn S_min
  have hγ_pos : 0 < γ_min := (hspec S_min).1
  let J : ℝ := |(coneMat z).det|
  have hJ_pos : 0 < J := abs_pos.mpr hz_det
  let Q_tot : Polynomial ℝ := Polynomial.C J * ∑ S : Finset (Fin n), Q_fn S
  have hQ_deg : Q_tot.natDegree ≤ n - 1 := by
    calc Q_tot.natDegree
        ≤ (Polynomial.C J).natDegree + (∑ S : Finset (Fin n), Q_fn S).natDegree :=
          Polynomial.natDegree_mul_le
      _ ≤ 0 + (n - 1) := by
          rw [Polynomial.natDegree_C]
          refine Nat.add_le_add_left ?_ 0
          refine (Polynomial.natDegree_sum_le _ _).trans ?_
          rw [Finset.fold_max_le]
          exact ⟨Nat.zero_le _, fun S _ => (hspec S).2.2.1⟩
      _ = n - 1 := zero_add _
  let M_tot : ℝ := J * (∑ S : Finset (Fin n), M_fn S) + 1
  have hM_pos : 0 < M_tot := by
    have hsum : 0 ≤ ∑ S : Finset (Fin n), M_fn S := Finset.sum_nonneg fun S _ => (hspec S).2.1.le
    positivity
  -- Linear change of variables `q = Tlin r = (coneMat z).mulVec r` on `{r ≥ 0} → coneSet z`.
  let M := coneMat z
  let M_inv := M⁻¹
  have hM_unit : IsUnit M.det := isUnit_iff_ne_zero.mpr hz_det
  have hMM_inv : M * M_inv = 1 := Matrix.mul_nonsing_inv M hM_unit
  have hM_invM : M_inv * M = 1 := Matrix.nonsing_inv_mul M hM_unit
  let Tlin : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ) :=
    { toFun := M.mulVec
      invFun := M_inv.mulVec
      map_add' := Matrix.mulVec_add M
      map_smul' := fun c x => by simp [Matrix.mulVec_smul]
      left_inv := fun x => by rw [Matrix.mulVec_mulVec, hM_invM, Matrix.one_mulVec]
      right_inv := fun x => by rw [Matrix.mulVec_mulVec, hMM_inv, Matrix.one_mulVec] }
  have hT_apply : ∀ r : Fin n → ℝ, Tlin r = ∑ l : Fin n, r l • z l := fun r => by
    ext i
    simp only [Tlin, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mulVec, dotProduct,
      M, coneMat, Matrix.of_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  have hT_det : LinearMap.det Tlin.toLinearMap = M.det := by
    have hm : LinearMap.toMatrix' Tlin.toLinearMap = M := by
      ext i j
      simp [Tlin, LinearMap.toMatrix'_apply, Matrix.mulVec, dotProduct, Pi.single_apply]
    rw [← LinearMap.det_toMatrix', hm]
  have hT_det_ne : LinearMap.det Tlin.toLinearMap ≠ 0 := by rw [hT_det]; exact hz_det
  have hT_map : Measure.map Tlin volume = ENNReal.ofReal J⁻¹ • volume := by
    ext u hu
    have hmeas : Measurable (Tlin : (Fin n → ℝ) → (Fin n → ℝ)) :=
      Tlin.toContinuousLinearEquiv.continuous.measurable
    rw [Measure.map_apply hmeas hu]
    change volume (Tlin.toLinearMap ⁻¹' u) = _
    rw [Measure.addHaar_preimage_linearMap volume hT_det_ne u, hT_det, abs_inv]
    rfl
  have hT_me : MeasurableEmbedding Tlin :=
    Tlin.toContinuousLinearEquiv.toHomeomorph.measurableEmbedding
  have hT_pre : Tlin ⁻¹' coneSet z = {r : Fin n → ℝ | ∀ j : Fin n, 0 ≤ r j} := by
    ext r
    simp only [Set.mem_preimage, coneSet, Set.mem_setOf_eq]
    constructor
    · rintro ⟨r', hr', heq⟩
      have heq' : Tlin r = Tlin r' := by rw [heq, hT_apply]
      have hrr' : r = r' := Tlin.injective heq'
      rwa [hrr']
    · intro hr; exact ⟨r, hr, hT_apply r⟩
  refine ⟨γ_min, M_tot, Q_tot, hγ_pos, hM_pos, hQ_deg, fun L hL => ?_⟩
  -- Change variable `q = Tlin r` on `coneSet z`.
  have hcone_eval :
      Real.exp L * (∫ q in coneSet z,
        Real.exp (-edgeSum q k) *
          angInt n (n - 1) (Real.exp (L - edgeSum q k)) (pathH k q)) =
      J * ∫ r in {r : Fin n → ℝ | ∀ j : Fin n, 0 ≤ r j},
        oddG n (L - ∑ j : Fin n, r j) (coneHT a_mat Finset.univ r) := by
    have hcov :
        (∫ r in {r : Fin n → ℝ | ∀ j : Fin n, 0 ≤ r j},
          Real.exp (-edgeSum (Tlin r) k) *
            angInt n (n - 1) (Real.exp (L - edgeSum (Tlin r) k)) (pathH k (Tlin r))) =
        J⁻¹ * ∫ q in coneSet z,
          Real.exp (-edgeSum q k) *
            angInt n (n - 1) (Real.exp (L - edgeSum q k)) (pathH k q) := by
      rw [← hT_pre, ← hT_me.setIntegral_map (fun q : Fin n → ℝ => Real.exp (-edgeSum q k) *
        angInt n (n - 1) (Real.exp (L - edgeSum q k)) (pathH k q)) (coneSet z)]
      rw [hT_map, Measure.restrict_smul, integral_smul_measure, smul_eq_mul,
        ENNReal.toReal_ofReal (inv_nonneg.mpr hJ_pos.le)]
    have hcov' :
        (∫ q in coneSet z,
          Real.exp (-edgeSum q k) *
            angInt n (n - 1) (Real.exp (L - edgeSum q k)) (pathH k q)) =
        J * ∫ r in {r : Fin n → ℝ | ∀ j : Fin n, 0 ≤ r j},
          Real.exp (-edgeSum (Tlin r) k) *
            angInt n (n - 1) (Real.exp (L - edgeSum (Tlin r) k)) (pathH k (Tlin r)) := by
      rw [hcov]; field_simp [hJ_pos.ne']
    rw [hcov', mul_left_comm, ← integral_const_mul]
    congr 1
    refine setIntegral_congr_fun (by
      have : {r : Fin n → ℝ | ∀ j : Fin n, 0 ≤ r j} = ⋂ j : Fin n, {r | 0 ≤ r j} := by ext r; simp
      rw [this]; exact MeasurableSet.iInter fun j =>
        (isClosed_le continuous_const (continuous_apply j)).measurableSet) fun r _ => ?_
    have hedge_k : edgeSum (Tlin r) k = ∑ j : Fin n, r j := by
      rw [hT_apply]
      unfold edgeSum
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hk1 := (hz_mem j).2.1
      unfold edgeSum at hk1
      linear_combination r j * hk1
    have hpath_eq : pathH k (Tlin r) = coneHT a_mat Finset.univ r := by
      ext i
      unfold pathH coneHT
      simp only [Finset.compl_univ, Finset.notMem_empty, false_implies, implies_true, ↓reduceIte]
      rw [hedge_k]
      have hedge_i : edgeSum (Tlin r) (omitIdx k i) =
          ∑ j : Fin n, r j * edgeSum (z j) (omitIdx k i) := by
        rw [hT_apply]; unfold edgeSum
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun _ _ => by ring
      rw [hedge_i, ← Finset.sum_sub_distrib]
      congr 2
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [a_mat]; ring
    rw [hedge_k, hpath_eq]
    unfold oddG
    rw [← mul_assoc, ← Real.exp_add]
    congr 2
  rw [hcone_eval]
  -- Replace `oddG ... (coneHT a_mat univ r)` by `∑ S, mobiusB a_mat S ...`!
  simp_rw [← sum_mobiusB_eq a_mat]
  rw [integral_finset_sum Finset.univ fun S _ => (hspec S).2.2.2 L hL |>.1]
  simp only [Q_tot, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_finset_sum]
  rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_pos hJ_pos]
  calc J * |∑ S : Finset (Fin n),
          ((∫ r in {r : Fin n → ℝ | ∀ j : Fin n, 0 ≤ r j},
              mobiusB a_mat S (L - ∑ j : Fin n, r j) r) - (Q_fn S).eval L)|
      ≤ J * ∑ S : Finset (Fin n),
          |(∫ r in {r : Fin n → ℝ | ∀ j : Fin n, 0 ≤ r j},
              mobiusB a_mat S (L - ∑ j : Fin n, r j) r) - (Q_fn S).eval L| :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) hJ_pos.le
    _ ≤ J * ∑ S : Finset (Fin n), M_fn S * Real.exp (-γ_min * L) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun S _ => ?_) hJ_pos.le
        have h1 := ((hspec S).2.2.2 L hL).2
        have hle : γ_min ≤ γ_fn S := hS_min S (Finset.mem_univ S)
        have hexp : Real.exp (-γ_fn S * L) ≤ Real.exp (-γ_min * L) :=
          Real.exp_le_exp.mpr (by nlinarith)
        exact h1.trans (mul_le_mul_of_nonneg_left hexp (hspec S).2.1.le)
    _ = (J * ∑ S : Finset (Fin n), M_fn S) * Real.exp (-γ_min * L) := by
        rw [← Finset.sum_mul, mul_assoc]
    _ ≤ M_tot * Real.exp (-γ_min * L) := by
        simp only [M_tot]; nlinarith [Real.exp_pos (-γ_min * L)]

/-! ### Part 4: Assembly Over Sectors & Main Theorem of Section 5 -/

/-- **Section 5, Eqs. (7)–(9) (Odd-Cycle Polynomial Expansion with Power Remainder):**
For odd `n ≥ 3`, `Z_n(t) = t^{-n/2} P(log t) + O(t^{-n/2 - ρ})` for some `ρ > 0` and a
polynomial `P` of exact degree `n - 1` with leading coefficient `oddConst n`. -/
public theorem theorem_odd_cycle_poly_expansion (n : ℕ) (hn : 3 ≤ n) (hodd : Odd n) :
    ∃ (ρ M : ℝ) (P : Polynomial ℝ),
      0 < ρ ∧ 0 < M ∧ P.natDegree = n - 1 ∧ P.leadingCoeff = oddConst n ∧
      ∀ t : ℝ, 2 * (n : ℝ) ≤ t →
        |laplaceZ n t - t ^ (-((n : ℝ) / 2)) * P.eval (Real.log t)| ≤
          M * t ^ (-((n : ℝ) / 2) - ρ) := by
  classical
  -- Step 1: For each sector `k : Fin n`, obtain a polynomial `Q_k` (`deg ≤ n-1`) and `γ_k, M_k > 0`
  -- such that `|exp L * ∫_{Q_k} exp(-b_k(q)) H(exp(L - b_k(q)), h_k(q)) - Q_k(L)| ≤ M_k exp(-γ_k L)`.
  have hsector : ∀ k : Fin n,
      ∃ (γ M : ℝ) (Q : Polynomial ℝ),
        0 < γ ∧ 0 < M ∧ Q.natDegree ≤ n - 1 ∧
        ∀ L : ℝ, 0 ≤ L →
          |(Real.exp L * ∫ q in radialSector n k,
              Real.exp (-edgeSum q k) *
                angInt n (n - 1) (Real.exp (L - edgeSum q k)) (pathH k q)) - Q.eval L| ≤
            M * Real.exp (-γ * L) := by
    intro k
    obtain ⟨Z, hZ_mem, hZ_det, hZ_sub, hZ_cov, hZ_disj⟩ := exists_sector_cone_triangulation hn k
    -- For each index `idx : Fin Z.length`, apply `single_cone_expansion`!
    have hcone_ex : ∀ idx : Fin Z.length,
        ∃ (γ M : ℝ) (Q : Polynomial ℝ),
          0 < γ ∧ 0 < M ∧ Q.natDegree ≤ n - 1 ∧
          ∀ L : ℝ, 0 ≤ L →
            |(Real.exp L * ∫ q in coneSet (Z.get idx),
                Real.exp (-edgeSum q k) *
                  angInt n (n - 1) (Real.exp (L - edgeSum q k)) (pathH k q)) - Q.eval L| ≤
              M * Real.exp (-γ * L) := fun idx =>
      single_cone_expansion hn hodd k (Z.get idx)
        (hZ_mem _ (List.get_mem Z idx)) (hZ_det _ (List.get_mem Z idx))
    let γ_c (idx : Fin Z.length) : ℝ := Classical.choose (hcone_ex idx)
    let M_c (idx : Fin Z.length) : ℝ := Classical.choose (Classical.choose_spec (hcone_ex idx))
    let Q_c (idx : Fin Z.length) : Polynomial ℝ :=
      Classical.choose (Classical.choose_spec (Classical.choose_spec (hcone_ex idx)))
    have hcspec : ∀ idx : Fin Z.length,
        0 < γ_c idx ∧ 0 < M_c idx ∧ (Q_c idx).natDegree ≤ n - 1 ∧
        ∀ L : ℝ, 0 ≤ L →
          |(Real.exp L * ∫ q in coneSet (Z.get idx),
              Real.exp (-edgeSum q k) *
                angInt n (n - 1) (Real.exp (L - edgeSum q k)) (pathH k q)) - (Q_c idx).eval L| ≤
            M_c idx * Real.exp (-γ_c idx * L) :=
      fun idx => Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hcone_ex idx)))
    -- Split `∫_{Q_k} f = ∑_{idx : Fin Z.length} ∫_{coneSet (Z.get idx)} f` using a.e. covering & disjointness.
    have hcone_meas : ∀ idx : Fin Z.length, MeasurableSet (coneSet (Z.get idx)) := by
      intro idx
      let M := coneMat (Z.get idx)
      have hdet : M.det ≠ 0 := hZ_det _ (List.get_mem Z idx)
      have hunit : IsUnit M.det := isUnit_iff_ne_zero.mpr hdet
      have heq : coneSet (Z.get idx) = (M⁻¹.mulVec) ⁻¹' {r : Fin n → ℝ | ∀ j : Fin n, 0 ≤ r j} := by
        ext q
        simp only [coneSet, Set.mem_preimage, Set.mem_setOf_eq]
        constructor
        · rintro ⟨r, hr, rfl⟩
          have hmul : (∑ l : Fin n, r l • Z.get idx l) = M.mulVec r := by
            ext i; simp [M, coneMat, Matrix.mulVec, dotProduct, mul_comm]
          rw [hmul, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M hunit, Matrix.one_mulVec]
          exact hr
        · intro hr
          refine ⟨M⁻¹.mulVec q, hr, ?_⟩
          have hmul : (∑ l : Fin n, (M⁻¹.mulVec q) l • Z.get idx l) = M.mulVec (M⁻¹.mulVec q) := by
            ext i; simp [M, coneMat, Matrix.mulVec, dotProduct, mul_comm]
          rw [hmul, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M hunit, Matrix.one_mulVec]
      rw [heq]
      have hcont : Continuous (fun q : Fin n → ℝ => M⁻¹.mulVec q) :=
        (Matrix.toLin' M⁻¹).continuous_of_finiteDimensional
      have horth : MeasurableSet {r : Fin n → ℝ | ∀ j : Fin n, 0 ≤ r j} := by
        have : {r : Fin n → ℝ | ∀ j : Fin n, 0 ≤ r j} = ⋂ j : Fin n, {r | 0 ≤ r j} := by ext r; simp
        rw [this]; exact MeasurableSet.iInter fun j =>
          (isClosed_le continuous_const (continuous_apply j)).measurableSet
      exact hcont.measurable horth
    obtain ⟨c_ang, C_ang, hc_ang, hC_ang, hAng_bd⟩ := theorem_angular_bounds_odd n hn hodd
    have hsplit_k : ∀ L : ℝ,
        (∫ q in radialSector n k,
          Real.exp (-edgeSum q k) *
            angInt n (n - 1) (Real.exp (L - edgeSum q k)) (pathH k q)) =
        ∑ idx : Fin Z.length,
          ∫ q in coneSet (Z.get idx),
            Real.exp (-edgeSum q k) *
              angInt n (n - 1) (Real.exp (L - edgeSum q k)) (pathH k q) := by
      intro L
      let f : (Fin n → ℝ) → ℝ := fun q =>
        Real.exp (-edgeSum q k) * angInt n (n - 1) (Real.exp (L - edgeSum q k)) (pathH k q)
      have hf_int : IntegrableOn f (radialSector n k) := by
        have hf_meas : Measurable f := by
          unfold f
          have hv : Measurable (fun q : Fin n → ℝ => Real.exp (L - edgeSum q k)) := by
            unfold edgeSum; fun_prop
          have hh : Measurable (fun q : Fin n → ℝ => pathH k q) :=
            measurable_pi_iff.mpr fun j => by unfold pathH edgeSum; fun_prop
          exact (by unfold edgeSum; fun_prop : Measurable fun q : Fin n → ℝ =>
            Real.exp (-edgeSum q k)).mul ((measurable_angInt n (n - 1)).comp (hv.prodMk hh))
        refine ((integrableOn_exp_neg_mul_edgeSum_sector_s4 (by omega) k
          (by norm_num : (0 : ℝ) < 1)).const_mul C_ang).mono' hf_meas.aestronglyMeasurable ?_
        refine (ae_restrict_mem (measurableSet_radialSector n k)).mono fun q hq => ?_
        rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_nonneg _) (angInt_nonneg _ _ _ _))]
        have hph : ∀ j, 0 ≤ pathH k q j ∧ pathH k q j ≤ 1 := fun j =>
          ⟨Real.exp_nonneg _, Real.exp_le_one_iff.mpr (by linarith [hq.2 (omitIdx k j)])⟩
        have hbd := hAng_bd (Real.exp (L - edgeSum q k)) (Real.exp_pos _) (pathH k q) hph
        have hexp1 : Real.exp (-c_ang * Real.exp (L - edgeSum q k) ^ 2) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg (Real.exp (L - edgeSum q k))])
        have hle : angInt n (n - 1) (Real.exp (L - edgeSum q k)) (pathH k q) ≤ C_ang :=
          hbd.trans (by nlinarith)
        have := mul_le_mul_of_nonneg_left hle (Real.exp_nonneg (-edgeSum q k))
        simpa [neg_mul, one_mul, mul_comm] using this
      -- Step A: `radialSector n k =ᵐ ⋃ idx : Fin Z.length, coneSet (Z.get idx)`.
      have hunion_eq : (⋃ idx : Fin Z.length, coneSet (Z.get idx)) = ⋃ z ∈ Z, coneSet z := by
        ext q; simp only [Set.mem_iUnion]
        constructor
        · rintro ⟨idx, hq⟩; exact ⟨Z.get idx, List.get_mem Z idx, hq⟩
        · rintro ⟨z, hz, hq⟩
          obtain ⟨idx, rfl⟩ := List.mem_iff_get.mp hz
          exact ⟨idx, hq⟩
      have hae_eq : (radialSector n k : Set (Fin n → ℝ)) =ᵐ[volume]
          ⋃ idx : Fin Z.length, coneSet (Z.get idx) := by
        rw [hunion_eq]
        have hsub : (⋃ z ∈ Z, coneSet z) ⊆ radialSector n k := by
          intro q hq
          rcases Set.mem_iUnion₂.mp hq with ⟨z, hz, hqz⟩
          exact hZ_sub z hz hqz
        exact MeasureTheory.ae_eq_set.mpr ⟨hZ_cov, by rw [Set.sdiff_eq_empty.mpr hsub]; simp⟩
      change (∫ q in radialSector n k, f q) = ∑ idx : Fin Z.length, ∫ q in coneSet (Z.get idx), f q
      rw [Measure.restrict_congr_set hae_eq]
      -- Step B: Split finite union of a.e.-disjoint measurable cones by Finset induction.
      have hind : ∀ S : Finset (Fin Z.length),
          (∫ q in ⋃ idx ∈ S, coneSet (Z.get idx), f q) =
          ∑ idx ∈ S, ∫ q in coneSet (Z.get idx), f q := by
        intro S
        induction S using Finset.induction_on with
        | empty => simp
        | @insert idx0 S hidx0 ih =>
            rw [Finset.set_biUnion_insert, Finset.sum_insert hidx0, ← ih]
            set A := coneSet (Z.get idx0)
            set B := ⋃ j ∈ S, coneSet (Z.get j)
            have hA : MeasurableSet A := hcone_meas idx0
            have hB : MeasurableSet B :=
              MeasurableSet.biUnion S.countable_toSet fun j _ => hcone_meas j
            have hnull : volume (A ∩ B) = 0 := by
              simp only [A, B, Set.inter_iUnion₂]
              exact (measure_biUnion_null_iff S.countable_toSet).mpr fun j hj =>
                hZ_disj idx0 j (fun heq => hidx0 (heq ▸ hj))
            have hfA : Integrable (A.indicator f) volume :=
              (integrable_indicator_iff hA).mpr (hf_int.mono_set (hZ_sub _ (List.get_mem Z idx0)))
            have hfB : Integrable (B.indicator f) volume :=
              (integrable_indicator_iff hB).mpr (hf_int.mono_set fun q hq => by
                rcases Set.mem_iUnion₂.mp hq with ⟨j, _, hj⟩
                exact hZ_sub _ (List.get_mem Z j) hj)
            rw [← integral_indicator (hA.union hB), ← integral_indicator hA, ← integral_indicator hB,
              ← integral_add hfA hfB]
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
      have hbi : (⋃ idx : Fin Z.length, coneSet (Z.get idx)) =
          ⋃ idx ∈ (Finset.univ : Finset (Fin Z.length)), coneSet (Z.get idx) := by simp
      rw [hbi]
      exact hind Finset.univ
    -- Combine bounds across `idx : Fin Z.length`.
    by_cases hZne : (Finset.univ : Finset (Fin Z.length)).Nonempty
    · obtain ⟨i_min, _, hi_min⟩ := Finset.exists_min_image Finset.univ γ_c hZne
      refine ⟨γ_c i_min, (∑ idx : Fin Z.length, M_c idx) + 1, ∑ idx : Fin Z.length, Q_c idx,
        (hcspec i_min).1,
        by have : 0 ≤ ∑ idx : Fin Z.length, M_c idx := Finset.sum_nonneg fun i _ => (hcspec i).2.1.le
           linarith,
        by refine (Polynomial.natDegree_sum_le _ _).trans ?_
           rw [Finset.fold_max_le]
           exact ⟨Nat.zero_le _, fun i _ => (hcspec i).2.2.1⟩,
        fun L hL => ?_⟩
      rw [hsplit_k L, Finset.mul_sum, Polynomial.eval_finset_sum, ← Finset.sum_sub_distrib]
      calc |∑ idx : Fin Z.length, ((Real.exp L * ∫ q in coneSet (Z.get idx), _) - (Q_c idx).eval L)|
          ≤ ∑ idx : Fin Z.length, |(Real.exp L * ∫ q in coneSet (Z.get idx), _) - (Q_c idx).eval L| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ idx : Fin Z.length, M_c idx * Real.exp (-γ_c i_min * L) := by
            refine Finset.sum_le_sum fun idx _ => ?_
            have h1 := (hcspec idx).2.2.2 L hL
            have hle := hi_min idx (Finset.mem_univ idx)
            exact h1.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith))
              (hcspec idx).2.1.le)
        _ = (∑ idx : Fin Z.length, M_c idx) * Real.exp (-γ_c i_min * L) := (Finset.sum_mul _ _ _).symm
        _ ≤ ((∑ idx : Fin Z.length, M_c idx) + 1) * Real.exp (-γ_c i_min * L) := by
            nlinarith [Real.exp_pos (-γ_c i_min * L)]
    · rw [Finset.not_nonempty_iff_eq_empty] at hZne
      refine ⟨1, 1, 0, zero_lt_one, zero_lt_one, by simp, fun L _ => ?_⟩
      rw [hsplit_k L, hZne]
      simp [Real.exp_nonneg]
  -- Step 2: Sum across all `k : Fin n` and assemble `e^{n L} Z_n(t) = Q_all(L) + O(exp(-γ_all * L))`.
  let γ_k (k : Fin n) : ℝ := Classical.choose (hsector k)
  let M_k (k : Fin n) : ℝ := Classical.choose (Classical.choose_spec (hsector k))
  let Q_k (k : Fin n) : Polynomial ℝ :=
    Classical.choose (Classical.choose_spec (Classical.choose_spec (hsector k)))
  have hkspec : ∀ k : Fin n,
      0 < γ_k k ∧ 0 < M_k k ∧ (Q_k k).natDegree ≤ n - 1 ∧
      ∀ L : ℝ, 0 ≤ L →
        |(Real.exp L * ∫ q in radialSector n k,
            Real.exp (-edgeSum q k) *
              angInt n (n - 1) (Real.exp (L - edgeSum q k)) (pathH k q)) - (Q_k k).eval L| ≤
          M_k k * Real.exp (-γ_k k * L) :=
    fun k => Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hsector k)))
  have hfin_ne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  obtain ⟨k_min, _, hk_min⟩ := Finset.exists_min_image Finset.univ γ_k hfin_ne
  let γ_all : ℝ := γ_k k_min
  have hγ_all : 0 < γ_all := (hkspec k_min).1
  let A_const : ℝ := (2 : ℝ) ^ n * Real.pi ^ (-((n : ℝ) - 1))
  have hA_pos : 0 < A_const := mul_pos (by positivity) (Real.rpow_pos_of_pos Real.pi_pos _)
  let Q_all : Polynomial ℝ := Polynomial.C A_const * ∑ k : Fin n, Q_k k
  have hQ_all_deg : Q_all.natDegree ≤ n - 1 := by
    calc Q_all.natDegree
        ≤ (Polynomial.C A_const).natDegree + (∑ k : Fin n, Q_k k).natDegree :=
          Polynomial.natDegree_mul_le
      _ ≤ 0 + (n - 1) := by
          rw [Polynomial.natDegree_C]
          refine Nat.add_le_add_left ?_ 0
          refine (Polynomial.natDegree_sum_le _ _).trans ?_
          rw [Finset.fold_max_le]
          exact ⟨Nat.zero_le _, fun k _ => (hkspec k).2.2.1⟩
      _ = n - 1 := zero_add _
  let M_L : ℝ := A_const * (∑ k : Fin n, M_k k) + 1
  have hM_L_pos : 0 < M_L := by
    have : 0 ≤ ∑ k : Fin n, M_k k := Finset.sum_nonneg fun k _ => (hkspec k).2.1.le
    positivity
  -- Step 3: Change polynomial variable `L = (1/2) * (log t - log (2n))` to get `P : Polynomial ℝ`.
  let c_2n : ℝ := (2 * (n : ℝ)) ^ ((n : ℝ) / 2)
  have hc2n_pos : 0 < c_2n := Real.rpow_pos_of_pos (by positivity) _
  let linPoly : Polynomial ℝ :=
    Polynomial.C (1 / 2 : ℝ) * (Polynomial.X - Polynomial.C (Real.log (2 * (n : ℝ))))
  let P : Polynomial ℝ := Polynomial.C c_2n * Q_all.comp linPoly
  have hlin_deg : linPoly.natDegree ≤ 1 := by
    calc linPoly.natDegree
        ≤ (Polynomial.C (1 / 2 : ℝ)).natDegree +
            (Polynomial.X - Polynomial.C (Real.log (2 * (n : ℝ)))).natDegree :=
          Polynomial.natDegree_mul_le
      _ ≤ 0 + 1 := by
          rw [Polynomial.natDegree_C]
          refine Nat.add_le_add_left ?_ 0
          exact (Polynomial.natDegree_sub_le _ _).trans (by simp)
      _ = 1 := zero_add 1
  have hP_deg_le : P.natDegree ≤ n - 1 := by
    calc P.natDegree
        ≤ (Polynomial.C c_2n).natDegree + (Q_all.comp linPoly).natDegree :=
          Polynomial.natDegree_mul_le
      _ ≤ 0 + Q_all.natDegree * linPoly.natDegree := by
          rw [Polynomial.natDegree_C]
          exact Nat.add_le_add_left Polynomial.natDegree_comp_le 0
      _ = Q_all.natDegree * linPoly.natDegree := zero_add _
      _ ≤ (n - 1) * 1 := Nat.mul_le_mul hQ_all_deg hlin_deg
      _ = n - 1 := mul_one _
  let ρ : ℝ := γ_all / 2
  have hρ_pos : 0 < ρ := half_pos hγ_all
  let M_t : ℝ := M_L * (2 * (n : ℝ)) ^ ((n : ℝ) / 2 + ρ)
  have hM_t_pos : 0 < M_t := mul_pos hM_L_pos (Real.rpow_pos_of_pos (by positivity) _)
  -- Step 4: Verify the quantitative error bound for all `t ≥ 2 * n`.
  have herr_t : ∀ t : ℝ, 2 * (n : ℝ) ≤ t →
      |laplaceZ n t - t ^ (-((n : ℝ) / 2)) * P.eval (Real.log t)| ≤
        M_t * t ^ (-((n : ℝ) / 2) - ρ) := by
    intro t ht
    have hn_pos : (0 : ℝ) < 2 * (n : ℝ) := by positivity
    have ht_pos : 0 < t := lt_of_lt_of_le hn_pos ht
    let L : ℝ := (1 / 2) * Real.log (t / (2 * (n : ℝ)))
    have hL_nn : 0 ≤ L := by
      have hge1 : 1 ≤ t / (2 * (n : ℝ)) := (one_le_div hn_pos).mpr ht
      have := Real.log_nonneg hge1
      simp only [L]; linarith
    have hlin_eval : linPoly.eval (Real.log t) = L := by
      simp only [linPoly, L, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub,
        Polynomial.eval_X, Real.log_div ht_pos.ne' hn_pos.ne']
    have hP_eval : P.eval (Real.log t) = c_2n * Q_all.eval L := by
      simp only [P, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp, hlin_eval]
    have h2L : Real.exp (2 * L) = t / (2 * (n : ℝ)) := by
      have h : 2 * L = Real.log (t / (2 * (n : ℝ))) := by simp only [L]; ring
      rw [h, Real.exp_log (div_pos ht_pos hn_pos)]
    have henL : Real.exp (-(n : ℝ) * L) = t ^ (-((n : ℝ) / 2)) * c_2n := by
      show _ = t ^ (-((n : ℝ) / 2)) * (2 * (n : ℝ)) ^ ((n : ℝ) / 2)
      have h1 : -(n : ℝ) * L = (2 * L) * (-((n : ℝ) / 2)) := by ring
      rw [h1, Real.exp_mul, h2L, Real.div_rpow ht_pos.le hn_pos.le,
        Real.rpow_neg hn_pos.le, div_inv_eq_mul]
    have heγL : Real.exp (-γ_all * L) = t ^ (-ρ) * (2 * (n : ℝ)) ^ ρ := by
      have h1 : -γ_all * L = (2 * L) * (-ρ) := by simp only [ρ]; ring
      rw [h1, Real.exp_mul, h2L, Real.div_rpow ht_pos.le hn_pos.le,
        Real.rpow_neg hn_pos.le, div_inv_eq_mul]
    have hZ_eq : laplaceZ n t = Real.exp (-(n : ℝ) * L) *
        (A_const * ∑ k : Fin n, Real.exp L * ∫ q in radialSector n k,
          Real.exp (-edgeSum q k) *
            angInt n (n - 1) (Real.exp (L - edgeSum q k)) (pathH k q)) := by
      rw [theorem_exact_integral_reduction n hn t ht_pos]
      change _ = Real.exp (-(n : ℝ) * L) * (A_const * ∑ k : Fin n, Real.exp L * _)
      rw [← Finset.mul_sum]
      have hexp : Real.exp (-((n : ℝ) - 1) * L) = Real.exp (-(n : ℝ) * L) * Real.exp L := by
        rw [← Real.exp_add]; congr 1; ring
      rw [hexp]; simp only [A_const]; ring
    rw [hZ_eq, hP_eval, ← mul_assoc (t ^ (-((n : ℝ) / 2))) c_2n, ← henL, ← mul_sub, abs_mul, abs_of_pos (Real.exp_pos _)]
    have hL_err :
        |(A_const * ∑ k : Fin n, Real.exp L * ∫ q in radialSector n k,
            Real.exp (-edgeSum q k) *
              angInt n (n - 1) (Real.exp (L - edgeSum q k)) (pathH k q)) - Q_all.eval L| ≤
        M_L * Real.exp (-γ_all * L) := by
      simp only [Q_all, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_finset_sum]
      rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_pos hA_pos]
      calc A_const * |∑ k : Fin n, ((Real.exp L * ∫ q in radialSector n k, _) - (Q_k k).eval L)|
          ≤ A_const * ∑ k : Fin n, |(Real.exp L * ∫ q in radialSector n k, _) - (Q_k k).eval L| :=
            mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) hA_pos.le
        _ ≤ A_const * ∑ k : Fin n, M_k k * Real.exp (-γ_all * L) := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => ?_) hA_pos.le
            have h1 := (hkspec k).2.2.2 L hL_nn
            have hle := hk_min k (Finset.mem_univ k)
            exact h1.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith))
              (hkspec k).2.1.le)
        _ = (A_const * ∑ k : Fin n, M_k k) * Real.exp (-γ_all * L) := by
            rw [← Finset.sum_mul]; simp only [A_const]; ring
        _ ≤ M_L * Real.exp (-γ_all * L) := by
            simp only [M_L]; nlinarith [Real.exp_pos (-γ_all * L)]
    calc Real.exp (-(n : ℝ) * L) * |_|
        ≤ Real.exp (-(n : ℝ) * L) * (M_L * Real.exp (-γ_all * L)) :=
          mul_le_mul_of_nonneg_left hL_err (Real.exp_nonneg _)
      _ = M_L * (t ^ (-((n : ℝ) / 2)) * t ^ (-ρ)) * (c_2n * (2 * (n : ℝ)) ^ ρ) := by
          rw [henL, heγL]; ring
      _ = M_t * t ^ (-((n : ℝ) / 2) - ρ) := by
          simp only [M_t, c_2n]
          rw [← Real.rpow_add ht_pos, ← Real.rpow_add hn_pos]
          rw [show -((n : ℝ) / 2) + -ρ = -((n : ℝ) / 2) - ρ by ring]
          ring
  -- Step 5: Match exact degree `n - 1` and leading coefficient `oddConst n` via Section 4!
  have hlead_lim := (theorem_odd_cycle_leading_const n hn hodd).2.2
  have hodd_pos := (theorem_odd_cycle_leading_const n hn hodd).2.1
  -- Show `P.eval (log t) / (log t)^{n - 1} → oddConst n` as `t → ∞`.
  have hP_lim_t : Tendsto (fun t : ℝ => P.eval (Real.log t) / (Real.log t) ^ (n - 1))
      atTop (nhds (oddConst n)) := by
    have hdiff0 : Tendsto (fun t : ℝ =>
        laplaceZ n t / (t ^ (-((n : ℝ) / 2)) * (Real.log t) ^ (n - 1)) -
        P.eval (Real.log t) / (Real.log t) ^ (n - 1)) atTop (nhds 0) := by
      refine squeeze_zero_norm' ?_ (by
        have h1 : Tendsto (fun t : ℝ => t ^ (-ρ)) atTop (nhds 0) :=
          tendsto_rpow_neg_atTop hρ_pos
        simpa using (tendsto_const_nhds (x := M_t)).mul h1)
      filter_upwards [eventually_ge_atTop (max (2 * (n : ℝ)) (Real.exp 1))] with t ht
      have ht1 : 2 * (n : ℝ) ≤ t := le_trans (le_max_left _ _) ht
      have hte : Real.exp 1 ≤ t := le_trans (le_max_right _ _) ht
      have ht_pos : 0 < t := lt_of_lt_of_le (by positivity) ht1
      have hlog_ge1 : 1 ≤ Real.log t := by
        have := Real.log_le_log (Real.exp_pos 1) hte
        rwa [Real.log_exp] at this
      have hlog_pos : 0 < Real.log t := by linarith
      have hpow_ge1 : 1 ≤ (Real.log t) ^ (n - 1) := one_le_pow₀ hlog_ge1
      have htr_pos : 0 < t ^ (-((n : ℝ) / 2)) := Real.rpow_pos_of_pos ht_pos _
      rw [Real.norm_eq_abs]
      have hsub_eq :
          laplaceZ n t / (t ^ (-((n : ℝ) / 2)) * (Real.log t) ^ (n - 1)) -
          P.eval (Real.log t) / (Real.log t) ^ (n - 1) =
          (laplaceZ n t - t ^ (-((n : ℝ) / 2)) * P.eval (Real.log t)) /
            (t ^ (-((n : ℝ) / 2)) * (Real.log t) ^ (n - 1)) := by
        field_simp [htr_pos.ne', (pow_pos hlog_pos (n - 1)).ne']
      rw [hsub_eq, abs_div, abs_of_pos (mul_pos htr_pos (pow_pos hlog_pos (n - 1)))]
      have he := herr_t t ht1
      have hrpow_split : t ^ (-((n : ℝ) / 2) - ρ) = t ^ (-((n : ℝ) / 2)) * t ^ (-ρ) := by
        rw [← Real.rpow_add ht_pos, ← sub_eq_add_neg]
      rw [hrpow_split] at he
      calc |laplaceZ n t - t ^ (-((n : ℝ) / 2)) * P.eval (Real.log t)| /
              (t ^ (-((n : ℝ) / 2)) * (Real.log t) ^ (n - 1))
          ≤ (M_t * (t ^ (-((n : ℝ) / 2)) * t ^ (-ρ))) /
              (t ^ (-((n : ℝ) / 2)) * (Real.log t) ^ (n - 1)) :=
            div_le_div_of_nonneg_right he (mul_pos htr_pos (pow_pos hlog_pos _)).le
        _ = (M_t * t ^ (-ρ)) / (Real.log t) ^ (n - 1) := by
            field_simp [htr_pos.ne']
        _ ≤ M_t * t ^ (-ρ) :=
            div_le_self (mul_nonneg hM_t_pos.le (Real.rpow_nonneg ht_pos.le _)) hpow_ge1
    have hrew := hlead_lim.sub hdiff0
    simp only [sub_zero, sub_sub_cancel] at hrew
    exact hrew
  -- Also `P.eval x / x^{n - 1} → P.coeff (n - 1)` directly from `P.natDegree ≤ n - 1`!
  have hP_lim_coeff : Tendsto (fun t : ℝ => P.eval (Real.log t) / (Real.log t) ^ (n - 1))
      atTop (nhds (P.coeff (n - 1))) := by
    have hlim_x : Tendsto (fun x : ℝ => P.eval x / x ^ (n - 1)) atTop (nhds (P.coeff (n - 1))) := by
      have hexpand : ∀ x : ℝ, 0 < x →
          P.eval x / x ^ (n - 1) =
            ∑ i ∈ Finset.range n, P.coeff i * (x ^ i / x ^ (n - 1)) := by
        intro x _
        rw [Polynomial.eval_eq_sum_range' (by omega : P.natDegree < n), Finset.sum_div]
        refine Finset.sum_congr rfl fun i _ => by ring
      have hsum_lim : Tendsto (fun x : ℝ =>
          ∑ i ∈ Finset.range n, P.coeff i * (x ^ i / x ^ (n - 1)))
          atTop (nhds (∑ i ∈ Finset.range n, if i = n - 1 then P.coeff (n - 1) else 0)) := by
        refine tendsto_finset_sum _ fun i hi => ?_
        have hi_lt : i < n := Finset.mem_range.mp hi
        by_cases htop : i = n - 1
        · subst htop
          rw [if_pos rfl]
          refine (tendsto_const_nhds (x := P.coeff (n - 1))).congr' ?_
          filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
          rw [div_self (pow_pos hx _).ne', mul_one]
        · rw [if_neg htop]
          have hsub : 1 ≤ n - 1 - i := by omega
          have h0 : Tendsto (fun x : ℝ => P.coeff i * (x ^ (n - 1 - i))⁻¹) atTop (nhds 0) := by
            have hpow : Tendsto (fun x : ℝ => x ^ (n - 1 - i)) atTop atTop :=
              tendsto_pow_atTop (by omega : n - 1 - i ≠ 0)
            simpa using (tendsto_const_nhds (x := P.coeff i)).mul (tendsto_inv_atTop_zero.comp hpow)
          refine h0.congr' ?_
          filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
          show P.coeff i * (x ^ (n - 1 - i))⁻¹ = P.coeff i * (x ^ i / x ^ (n - 1))
          congr 1
          have hadd : i + (n - 1 - i) = n - 1 := by omega
          have hxpow : x ^ (n - 1) = x ^ i * x ^ (n - 1 - i) := by rw [← pow_add, hadd]
          rw [hxpow, ← div_div, div_self (pow_pos hx i).ne', one_div]
      have hsum_val : (∑ i ∈ Finset.range n, if i = n - 1 then P.coeff (n - 1) else 0) =
          P.coeff (n - 1) := by
        rw [Finset.sum_ite_eq' (Finset.range n) (n - 1)]
        rw [if_pos (Finset.mem_range.mpr (by omega))]
      rw [hsum_val] at hsum_lim
      exact hsum_lim.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun x hx => (hexpand x hx).symm)
    exact hlim_x.comp Real.tendsto_log_atTop
  have hcoeff_eq : P.coeff (n - 1) = oddConst n := tendsto_nhds_unique hP_lim_coeff hP_lim_t
  have hP_deg_ge : n - 1 ≤ P.natDegree :=
    Polynomial.le_natDegree_of_ne_zero (by rw [hcoeff_eq]; exact hodd_pos.ne')
  have hP_deg : P.natDegree = n - 1 := le_antisymm hP_deg_le hP_deg_ge
  have hP_lead : P.leadingCoeff = oddConst n := by
    rw [Polynomial.leadingCoeff, hP_deg, hcoeff_eq]
  exact ⟨ρ, M_t, P, hρ_pos, hM_t_pos, hP_deg, hP_lead, herr_t⟩

end PlanarCycleGramRLCT
