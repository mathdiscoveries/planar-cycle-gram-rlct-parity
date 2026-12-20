/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Cycle Parity and Pole Multiplicity in Planar Gram Regression

Standalone statement-first pure-kernel Lean 4.35 specification for
`planar-cycle-gram-rlct-parity` (`evidence/target.md` and `evidence/proof.md`).

For every fixed integer `n ≥ 3`, take independent uniform vectors `u₁, ..., uₙ` in the
closed planar unit disk `D = {(x, y) ∈ ℝ² : x² + y² ≤ 1}` with cyclic indexing `u_{n+1} = u₁`.
Set `K(u) = (1 / (2n)) ∑_{i=1}^n (u_i · u_{i+1})²` and `Z_n(t) = ∫_{D^n} exp(-t K(u)) dμ_n(u)`.
Then the global real log canonical threshold and pole multiplicity are
`(λ_n, m_n) = ((n - 1)/2, 1)` for even `n` and `(n/2, n)` for odd `n`:
1. `Z_n(t) / (t^{-λ_n} (log t)^{m_n - 1}) → C_n ∈ (0, ∞)` as `t → +∞` (`theorem_laplace_asymptotic`).
2. `λ_n = sup {a ≥ 0 : ∫ K(u)^{-a} dμ_n(u) < ∞}` (`theorem_rlct_supremum`).
3. `ζ_n(s) = ∫_{K > 0} exp(-s log K(u)) dμ_n(u)`, initially on `Re s < λ_n`, extends
   meromorphically to `{Re s < λ_n + ρ}` (`ρ > 0`) with a pole of exact order `m_n` at `s = λ_n`
   (`theorem_zeta_meromorphic_pole`).

Generated and checked by AI systems. No human mathematician has yet refereed the proof.
-/

@[expose] public section

namespace PlanarCycleGramRLCT

open MeasureTheory

/-! ### Planar Unit Disk, Product Prior, and Population KL Divergence -/

/-- The closed planar unit disk `D = {(x, y) ∈ ℝ² : x² + y² ≤ 1}`. -/
def unitDisk : Set (ℝ × ℝ) :=
  {v : ℝ × ℝ | v.1 ^ 2 + v.2 ^ 2 ≤ 1}

/-- Standard Euclidean inner product `u · v = u₁ v₁ + u₂ v₂` on `ℝ²`. -/
def dot2 (u v : ℝ × ℝ) : ℝ :=
  u.1 * v.1 + u.2 * v.2

/-- Normalized uniform probability measure `μ₁ = π⁻¹ · (λ₂ |_{D})` on the closed planar unit disk. -/
noncomputable def diskMeasure : Measure (ℝ × ℝ) :=
  (ENNReal.ofReal Real.pi)⁻¹ • (volume.restrict unitDisk)

/-- Product prior measure `μ_n = μ₁^{⊗ n}` on `(ℝ²)^n` (supported on `D^n`). -/
noncomputable def priorMeasure (n : ℕ) : Measure (Fin n → ℝ × ℝ) :=
  Measure.pi fun _ : Fin n => diskMeasure

/-- Cyclic successor index `i + 1 (mod n)` on `Fin n`. -/
def cycNext {n : ℕ} (i : Fin n) : Fin n :=
  if h : i.val + 1 < n then ⟨i.val + 1, h⟩ else ⟨0, Fin.pos i⟩

/-- Unit-variance Gaussian probability density with mean `m` at `y ∈ ℝ`. -/
noncomputable def unitVarNormalPDF (m y : ℝ) : ℝ :=
  (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-((y - m) ^ 2) / 2)

/-- Kullback–Leibler divergence `KL(N(0, 1) ‖ N(m, 1))`. -/
noncomputable def unitVarGaussianKL (m : ℝ) : ℝ :=
  ∫ y : ℝ, Real.log (unitVarNormalPDF 0 y / unitVarNormalPDF m y) * unitVarNormalPDF 0 y

/-- Population Kullback–Leibler divergence `K(u) = (1 / (2n)) ∑_{i=1}^n (u_i · u_{i+1})²`. -/
noncomputable def klDiv {n : ℕ} (u : Fin n → ℝ × ℝ) : ℝ :=
  (1 / (2 * (n : ℝ))) * ∑ i : Fin n, (dot2 (u i) (u (cycNext i))) ^ 2

/-- Prior Laplace integral `Z_n(t) = ∫_{D^n} exp(-t K(u)) dμ_n(u)`. -/
noncomputable def laplaceZ (n : ℕ) (t : ℝ) : ℝ :=
  ∫ u, Real.exp (-t * klDiv u) ∂(priorMeasure n)

/-- Global real log canonical threshold `λ_n`: `(n - 1)/2` for even `n`, `n/2` for odd `n`. -/
noncomputable def rlctVal (n : ℕ) : ℝ :=
  if Even n then ((n : ℝ) - 1) / 2 else (n : ℝ) / 2

/-- Pole multiplicity `m_n`: `1` for even `n`, `n` for odd `n`. -/
def multVal (n : ℕ) : ℕ :=
  if Even n then 1 else n

/-- Threshold supremum `sup {a ≥ 0 : ∫ K(u)^{-a} dμ_n(u) < ∞}` using the extended nonnegative
Lebesgue integral (where `0^{-a} = ∞` for `a > 0`). -/
noncomputable def rlctSup (n : ℕ) : ℝ :=
  sSup {a : ℝ | 0 ≤ a ∧ ∫⁻ u, (ENNReal.ofReal (klDiv u)) ^ (-a) ∂(priorMeasure n) < ⊤}

/-- Zeta function `ζ_n(s) = ∫_{K > 0} exp(-s log K(u)) dμ_n(u)` on `ℂ`. -/
noncomputable def zetaFun (n : ℕ) (s : ℂ) : ℂ :=
  ∫ u in {u | 0 < klDiv u}, Complex.exp (-s * Complex.log (klDiv u : ℂ)) ∂(priorMeasure n)

/-! ### Log-Radial Sectors, Angular Integrals, and Explicit Constants -/

/-- Edge log-radius sum `b_i(q) = q_i + q_{i+1}` around the cycle `C_n`. -/
def edgeSum {n : ℕ} (q : Fin n → ℝ) (i : Fin n) : ℝ :=
  q i + q (cycNext i)

/-- Radial sector `Q_k = {q ∈ [0, ∞)^n : ∀ i, b_i(q) ≤ b_k(q)}`. -/
def radialSector (n : ℕ) (k : Fin n) : Set (Fin n → ℝ) :=
  {q : Fin n → ℝ | (∀ i : Fin n, 0 ≤ q i) ∧ ∀ i : Fin n, edgeSum q i ≤ edgeSum q k}

/-- Order-preserving embedding `Fin (n - 1) → Fin n` omitting index `k`. -/
def omitIdx {n : ℕ} (k : Fin n) (j : Fin (n - 1)) : Fin n :=
  if h : j.val < k.val then ⟨j.val, Nat.lt_trans h k.isLt⟩
  else ⟨j.val + 1, Nat.add_lt_of_lt_sub j.isLt⟩

/-- Inverse of `omitIdx m` on `{i : Fin n // i ≠ m}`. -/
def unomitIdx {n : ℕ} (m i : Fin n) (h : i ≠ m) : Fin (n - 1) :=
  if hi : i.val < m.val then
    ⟨i.val, Nat.lt_of_lt_of_le hi (Nat.le_sub_one_of_lt m.isLt)⟩
  else
    ⟨i.val - 1, Nat.sub_lt_sub_right
      (Nat.lt_of_le_of_lt (Nat.zero_le m.val)
        (Nat.lt_of_le_of_ne (Nat.le_of_not_lt hi) (fun heq => h (Fin.ext heq.symm))))
      i.isLt⟩

/-- Path weight vector `h_j(q) = exp(-(b_k(q) - b_{omitIdx k j}(q)))` on sector `Q_k`. -/
noncomputable def pathH {n : ℕ} (k : Fin n) (q : Fin n → ℝ) (j : Fin (n - 1)) : ℝ :=
  Real.exp (-(edgeSum q k - edgeSum q (omitIdx k j)))

/-- Unnormalized cardinal sine `sincFun(x) = sin(x) / x` with `sincFun(0) = 1`. -/
noncomputable def sincFun (x : ℝ) : ℝ :=
  if x = 0 then 1 else Real.sin x / x

/-- Closing-edge squared trigonometric factor `f(a)`: `sin² a` for even `n`, `cos² a` for odd `n`. -/
noncomputable def closingTrig (n : ℕ) (a : ℝ) : ℝ :=
  if Even n then (Real.sin a) ^ 2 else (Real.cos a) ^ 2

/-- Scaled angular integration box `D(v, h) = {w ∈ ℝ^d : ∀ i, |h_i w_i| ≤ π v / 2}`. -/
def angBox (d : ℕ) (v : ℝ) (h : Fin d → ℝ) : Set (Fin d → ℝ) :=
  {w : Fin d → ℝ | ∀ i : Fin d, |h i * w i| ≤ Real.pi * v / 2}

/-- Scaled angular potential `F(v, h, w) = ∑_i w_i² sinc²(h_i w_i / v) + v² f(h · w / v)`. -/
noncomputable def angPot (n d : ℕ) (v : ℝ) (h w : Fin d → ℝ) : ℝ :=
  (∑ i : Fin d, w i ^ 2 * (sincFun (h i * w i / v)) ^ 2) +
    v ^ 2 * closingTrig n (∑ i : Fin d, h i * w i / v)

/-- Scaled angular integral `H(v, h) = ∫_{D(v, h)} exp(-F(v, h, w)) dw`. -/
noncomputable def angInt (n d : ℕ) (v : ℝ) (h : Fin d → ℝ) : ℝ :=
  ∫ w in angBox d v h, Real.exp (-angPot n d v h w)

/-- Limiting even-cycle Gaussian integral `H_∞(h) = ∫_{ℝ^d} exp(-|w|² - (h · w)²) dw`. -/
noncomputable def angIntLimit (d : ℕ) (h : Fin d → ℝ) : ℝ :=
  ∫ w : Fin d → ℝ, Real.exp (-(∑ i : Fin d, w i ^ 2) - (∑ i : Fin d, h i * w i) ^ 2)

/-- Even-cycle radial integral `I_n = ∫_{[0, ∞)^n} (∑_i exp(2 b_i(q)))^{-1/2} dq`. -/
noncomputable def evenIntegral (n : ℕ) : ℝ :=
  ∫ q in {q : Fin n → ℝ | ∀ i : Fin n, 0 ≤ q i},
    (Real.sqrt (∑ i : Fin n, Real.exp (2 * edgeSum q i)))⁻¹

/-- Explicit leading constant `C_n = 2^n π^{-(n-1)/2} (2n)^{(n-1)/2} I_n` for even cycles. -/
noncomputable def evenConst (n : ℕ) : ℝ :=
  (2 : ℝ) ^ n * Real.pi ^ (-(((n : ℝ) - 1) / 2)) *
    (2 * (n : ℝ)) ^ (((n : ℝ) - 1) / 2) * evenIntegral n

/-- Reconstruct `z ∈ ℝ^n` on `{b_k(z) = 1}` from its `n - 1` free coordinates omitting `z_{k+1}`. -/
def liftSection {n : ℕ} (k : Fin n) (y : Fin (n - 1) → ℝ) (i : Fin n) : ℝ :=
  if hi : i = cycNext k then
    if hk : k = cycNext k then 0 else 1 - y (unomitIdx (cycNext k) k hk)
  else
    y (unomitIdx (cycNext k) i hi)

/-- Section polytope `P_k = {z ≥ 0 : b_k(z) = 1, ∀ i, b_i(z) ≤ 1}` in its `n - 1` free coordinates. -/
def sectionPolytope (n : ℕ) (k : Fin n) : Set (Fin (n - 1) → ℝ) :=
  {y : Fin (n - 1) → ℝ |
    (∀ i : Fin n, 0 ≤ liftSection k y i) ∧ ∀ i : Fin n, edgeSum (liftSection k y) i ≤ 1}

/-- `(n - 1)`-dimensional Lebesgue volume `V_k` of the section polytope `P_k`. -/
noncomputable def sectionVol (n : ℕ) (k : Fin n) : ℝ :=
  (volume (sectionPolytope n k)).toReal

/-- Explicit leading constant `C_n = (2n)^{n/2} π^{1 - n/2} ∑_k V_k` for odd cycles. -/
noncomputable def oddConst (n : ℕ) : ℝ :=
  (2 * (n : ℝ)) ^ ((n : ℝ) / 2) * Real.pi ^ (1 - (n : ℝ) / 2) * ∑ k : Fin n, sectionVol n k

/-! ### Compared Theorems (11 of 11) -/

/-- **Section 1 (Gaussian KL Identity):** Uniform edge averaging of `KL(N(0, 1) ‖ N(u_i · u_{i+1}, 1))`
equals `K(u) = (1 / (2n)) ∑_i (u_i · u_{i+1})²`. -/
theorem lemma_gaussian_kl_identity {n : ℕ} (hn : 1 ≤ n) (u : Fin n → ℝ × ℝ) :
    (1 / (n : ℝ)) * ∑ i : Fin n, unitVarGaussianKL (dot2 (u i) (u (cycNext i))) = klDiv u := by
  sorry

/-- **Section 1, Eq. (1) (Exact Integral Reduction):** Polar log-radius coordinates and path-angle
change of variables reduce `Z_n(t)` exactly to the sum over sectors `Q_k`. -/
theorem theorem_exact_integral_reduction (n : ℕ) (hn : 3 ≤ n) (t : ℝ) (ht : 0 < t) :
    let L : ℝ := (1 / 2) * Real.log (t / (2 * (n : ℝ)))
    laplaceZ n t =
      (2 : ℝ) ^ n * Real.pi ^ (-((n : ℝ) - 1)) * Real.exp (-((n : ℝ) - 1) * L) *
        ∑ k : Fin n, ∫ q in radialSector n k,
          Real.exp (-edgeSum q k) * angInt n (n - 1) (Real.exp (L - edgeSum q k)) (pathH k q) := by
  sorry

/-- **Section 2, Eq. (2) (Uniform Angular Bound for Odd Cycles):** For odd `n ≥ 3`, `H(v, h)`
decays uniformly like `C exp(-c v²)` over all `v > 0` and `h ∈ [0, 1]^{n-1}`. -/
theorem theorem_angular_bounds_odd (n : ℕ) (hn : 3 ≤ n) (hodd : Odd n) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ v : ℝ, 0 < v → ∀ h : Fin (n - 1) → ℝ, (∀ i, 0 ≤ h i ∧ h i ≤ 1) →
        angInt n (n - 1) v h ≤ C * Real.exp (-c * v ^ 2) := by
  sorry

/-- **Section 2, Eq. (3) (Gaussian Limit and Uniform Rate for Even Cycles):** For even `n ≥ 4`,
`H_∞(h) = π^{(n-1)/2} / √(1 + |h|²)` and `|H(v, h) - H_∞(h)| ≤ C min(1, v^{-2})` uniformly. -/
theorem theorem_angular_bounds_even (n : ℕ) (hn : 4 ≤ n) (heven : Even n) :
    (∀ h : Fin (n - 1) → ℝ,
      angIntLimit (n - 1) h =
        Real.pi ^ (((n : ℝ) - 1) / 2) / Real.sqrt (1 + ∑ i : Fin (n - 1), h i ^ 2)) ∧
    ∃ C : ℝ, 0 < C ∧
      ∀ v : ℝ, 0 < v → ∀ h : Fin (n - 1) → ℝ, (∀ i, 0 ≤ h i ∧ h i ≤ 1) →
        |angInt n (n - 1) v h - angIntLimit (n - 1) h| ≤ C * min 1 (v ^ (-2 : ℝ)) := by
  sorry

/-- **Section 3, Eq. (4) (Even-Cycle Asymptotic with `O(t^{-1/4})` Relative Remainder):**
For even `n ≥ 4`, `0 < C_n < ∞` and `Z_n(t) = C_n t^{-(n-1)/2} + O(t^{-(n-1)/2 - 1/4})`. -/
theorem theorem_even_cycle_expansion (n : ℕ) (hn : 4 ≤ n) (heven : Even n) :
    0 < evenConst n ∧
    ∃ M : ℝ, 0 < M ∧
      ∀ t : ℝ, 2 * (n : ℝ) ≤ t →
        |laplaceZ n t - evenConst n * t ^ (-(((n : ℝ) - 1) / 2))| ≤
          M * t ^ (-(((n : ℝ) - 1) / 2) - (1 : ℝ) / 4) := by
  sorry

/-- **Section 4, Eq. (6) (Odd-Cycle Leading Constant):** For odd `n ≥ 3`, each section volume
`V_k` is strictly positive, `oddConst n > 0`, and `Z_n(t) / (t^{-n/2} (log t)^{n-1}) → oddConst n`. -/
theorem theorem_odd_cycle_leading_const (n : ℕ) (hn : 3 ≤ n) (hodd : Odd n) :
    (∀ k : Fin n, 0 < sectionVol n k) ∧
    0 < oddConst n ∧
    Filter.Tendsto
      (fun t : ℝ => laplaceZ n t / (t ^ (-((n : ℝ) / 2)) * (Real.log t) ^ (n - 1)))
      Filter.atTop (nhds (oddConst n)) := by
  sorry

/-- **Section 5, Eqs. (7)–(9) (Odd-Cycle Polynomial Expansion with Power Remainder):**
For odd `n ≥ 3`, `Z_n(t) = t^{-n/2} P(log t) + O(t^{-n/2 - ρ})` for some `ρ > 0` and a
polynomial `P` of exact degree `n - 1` with leading coefficient `oddConst n`. -/
theorem theorem_odd_cycle_poly_expansion (n : ℕ) (hn : 3 ≤ n) (hodd : Odd n) :
    ∃ (ρ M : ℝ) (P : Polynomial ℝ),
      0 < ρ ∧ 0 < M ∧ P.natDegree = n - 1 ∧ P.leadingCoeff = oddConst n ∧
      ∀ t : ℝ, 2 * (n : ℝ) ≤ t →
        |laplaceZ n t - t ^ (-((n : ℝ) / 2)) * P.eval (Real.log t)| ≤
          M * t ^ (-((n : ℝ) / 2) - ρ) := by
  sorry

/-- **Section 6 (Mellin–Gamma Identity):** For every `n ≥ 3` and every `s ∈ ℂ` with
`0 < Re s < λ_n`, `Γ(s) ζ_n(s) = ∫_0^∞ t^{s - 1} Z_n(t) dt`. -/
theorem theorem_mellin_gamma_identity (n : ℕ) (hn : 3 ≤ n) (s : ℂ)
    (hs0 : 0 < s.re) (hs1 : s.re < rlctVal n) :
    Complex.Gamma s * zetaFun n s =
      ∫ t in Set.Ioi (0 : ℝ), ((t : ℂ) ^ (s - 1)) * (laplaceZ n t : ℂ) := by
  sorry

/-- **Main Theorem 1 (Laplace Integral Asymptotics):** For every fixed integer `n ≥ 3`, there
exists `0 < C_n < ∞` such that `Z_n(t) / (t^{-λ_n} (log t)^{m_n - 1}) → C_n` as `t → +∞`. -/
theorem theorem_laplace_asymptotic (n : ℕ) (hn : 3 ≤ n) :
    ∃ C : ℝ, 0 < C ∧
      Filter.Tendsto
        (fun t : ℝ => laplaceZ n t / (t ^ (-(rlctVal n)) * (Real.log t) ^ (multVal n - 1)))
        Filter.atTop (nhds C) := by
  sorry

/-- **Main Theorem 2 (Global Real Log Canonical Threshold):** For every fixed integer `n ≥ 3`,
`μ_n({K = 0}) = 0`, `∫ K^{-a} dμ_n < ∞ ↔ a < λ_n` for all `a ≥ 0`, and
`sup {a ≥ 0 : ∫ K^{-a} dμ_n < ∞} = λ_n`. -/
theorem theorem_rlct_supremum (n : ℕ) (hn : 3 ≤ n) :
    priorMeasure n {u | klDiv u = 0} = 0 ∧
    (∀ a : ℝ, 0 ≤ a →
      (∫⁻ u, (ENNReal.ofReal (klDiv u)) ^ (-a) ∂(priorMeasure n) < ⊤ ↔ a < rlctVal n)) ∧
    rlctSup n = rlctVal n := by
  sorry

/-- **Main Theorem 3 (Meromorphic Continuation and Exact Pole Order of `ζ_n`):** For every fixed
integer `n ≥ 3`, `ζ_n(s)` admits a meromorphic continuation `F` from `{Re s < λ_n}` to
`{Re s < λ_n + ρ}` (`ρ > 0`) that is holomorphic away from `s = λ_n` and has a pole of exact
order `m_n` at `s = λ_n` (`F(s) = g(s) / (s - λ_n)^{m_n}` near `λ_n` with `g` analytic and
nonzero at `λ_n`). -/
theorem theorem_zeta_meromorphic_pole (n : ℕ) (hn : 3 ≤ n) :
    ∃ (ρ : ℝ) (F g : ℂ → ℂ),
      0 < ρ ∧
      (∀ s : ℂ, s.re < rlctVal n → F s = zetaFun n s) ∧
      DifferentiableOn ℂ F ({s : ℂ | s.re < rlctVal n + ρ} \ {(rlctVal n : ℂ)}) ∧
      AnalyticAt ℂ g (rlctVal n : ℂ) ∧
      g (rlctVal n : ℂ) ≠ 0 ∧
      ∀ᶠ s in nhdsWithin (rlctVal n : ℂ) {(rlctVal n : ℂ)}ᶜ,
        F s = g s / (s - (rlctVal n : ℂ)) ^ (multVal n) := by
  sorry

end PlanarCycleGramRLCT
