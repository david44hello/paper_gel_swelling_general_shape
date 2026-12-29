-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PolymerGelSwelling.Defs
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic

/-!
# Self-Contained Construction of Spherical Bessel Functions `j_ℓ`

Proves from first principles (zero external hypotheses) every analytic property of the
spherical Bessel functions `j_ℓ(x)` needed for Theorem 1(3):
1. Convergent power series `sphericalBesselJ ℓ x = x^ℓ * sphericalBesselG ℓ x`,
2. Exact derivative recurrences `(g_ℓ)'(x) = -x g_{ℓ+1}(x)` and
   `(x^{2ℓ+3} g_{ℓ+1}(x))' = x^{2ℓ+2} g_ℓ(x)`,
3. Exact radial moment integral `∫_0^1 ρ^{ℓ+2} j_ℓ(α ρ) dρ = j_{ℓ+1}(α) / α`,
4. Spherical Bessel ODE `(x j_ℓ)'' + (1 - ℓ(ℓ+1)/x²)(x j_ℓ) = 0`,
5. Non-existence of common positive zeros of `j_ℓ` and `j_{ℓ+1}` (via Grönwall uniqueness),
6. Existence and positivity of the first positive zero `z_{ℓ,1}` (via Sturm comparison),
7. Strict monotonicity of `F_ℓ(α) = (2ℓ+3) j_{ℓ+1}(α) / (α j_ℓ(α))` on `(0, z_{ℓ,1})`
   (via the exact Lommel-type identity `H'(α) = α² j_{ℓ+1}(α)² > 0`),
8. Exact small-`α` expansion `F_ℓ(α) = 1 + α² / ((2ℓ+3)(2ℓ+5)) + o(α²)` and `z_{ℓ,1}⁻` blow-up.

Assembles `concreteSphericalBessel : SphericalBesselDLMF`, completely eliminating all
Bessel-function external inputs from Theorem 1(3).
-/

@[expose] public section

noncomputable section

namespace PolymerGelSwelling

open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal RealInnerProductSpace BigOperators Nat

lemma doubleFactOdd_pos (n : ℕ) : 0 < doubleFactOdd n := by
  unfold doubleFactOdd
  induction n with
  | zero => decide
  | succ k ih =>
    have h : 2 * (k + 1) + 1 = (2 * k + 1) + 2 := by ring
    rw [h, Nat.doubleFactorial_add_two]
    exact Nat.mul_pos (by omega) ih

lemma doubleFactOdd_succ (n : ℕ) :
    doubleFactOdd (n + 1) = (2 * n + 3) * doubleFactOdd n := by
  unfold doubleFactOdd
  have h : 2 * (n + 1) + 1 = (2 * n + 1) + 2 := by ring
  rw [h, Nat.doubleFactorial_add_two]

lemma doubleFactOdd_ge_one (n : ℕ) : 1 ≤ doubleFactOdd n :=
  Nat.succ_le_of_lt (doubleFactOdd_pos n)

lemma sphericalBesselG_summable (ℓ : ℕ) (x : ℝ) :
    Summable (fun k : ℕ => sphericalBesselCoeff ℓ k * x ^ (2 * k)) := by
  refine Summable.of_norm_bounded (g := fun k : ℕ => (x ^ 2) ^ k / (k.factorial : ℝ))
    (Real.summable_pow_div_factorial (x ^ 2)) fun k => ?_
  unfold sphericalBesselCoeff
  rw [norm_mul, norm_div, norm_pow, norm_neg, norm_one, one_pow, norm_pow]
  simp only [Real.norm_eq_abs, pow_mul, sq_abs]
  have hpos1 : (0 : ℝ) < (2 ^ k : ℝ) := by positivity
  have hpos2 : (0 : ℝ) < (k.factorial : ℝ) := by positivity
  have hpos3 : (0 : ℝ) < (doubleFactOdd (ℓ + k) : ℝ) := Nat.cast_pos.mpr (doubleFactOdd_pos _)
  have hden_pos : (0 : ℝ) < (2 ^ k * k.factorial : ℝ) * (doubleFactOdd (ℓ + k) : ℝ) := by positivity
  rw [abs_of_pos hden_pos, one_div, inv_mul_eq_div]
  have hge : (k.factorial : ℝ) ≤ (2 ^ k * k.factorial : ℝ) * (doubleFactOdd (ℓ + k) : ℝ) := by
    have h1 : (1 : ℝ) ≤ (2 ^ k : ℝ) := one_le_pow₀ (by norm_num)
    have h2 : (1 : ℝ) ≤ (doubleFactOdd (ℓ + k) : ℝ) := by
      exact_mod_cast doubleFactOdd_ge_one (ℓ + k)
    have h12 : (k.factorial : ℝ) ≤ (2 ^ k : ℝ) * (k.factorial : ℝ) :=
      le_mul_of_one_le_left hpos2.le h1
    calc (k.factorial : ℝ) ≤ (2 ^ k : ℝ) * (k.factorial : ℝ) := h12
      _ = (2 ^ k * k.factorial : ℝ) * 1 := by ring
      _ ≤ (2 ^ k * k.factorial : ℝ) * (doubleFactOdd (ℓ + k) : ℝ) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
  exact div_le_div_of_nonneg_left (by positivity) hpos2 hge

lemma sphericalBesselG_zero (ℓ : ℕ) :
    sphericalBesselG ℓ 0 = 1 / (doubleFactOdd ℓ : ℝ) := by
  unfold sphericalBesselG
  rw [tsum_eq_single 0]
  · simp [sphericalBesselCoeff]
  · intro k hk
    have h2k : 2 * k ≠ 0 := by omega
    simp [zero_pow h2k]

private lemma nat_le_two_pow (n : ℕ) : n ≤ 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by omega)
    rw [pow_succ]
    omega

private lemma nat_sq_add_one_le_two_mul_four_pow (n : ℕ) :
    ((n : ℝ) ^ 2 + 1) ≤ 2 * (4 : ℝ) ^ n := by
  have h1 : (n : ℝ) ≤ (2 : ℝ) ^ n := by
    exact_mod_cast nat_le_two_pow n
  have h2 : (n : ℝ) ^ 2 ≤ (4 : ℝ) ^ n := by
    calc (n : ℝ) ^ 2 ≤ ((2 : ℝ) ^ n) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
      _ = ((2 : ℝ) ^ 2) ^ n := by rw [← pow_mul, mul_comm, pow_mul]
      _ = (4 : ℝ) ^ n := by norm_num
  have h3 : (1 : ℝ) ≤ (4 : ℝ) ^ n := one_le_pow₀ (by norm_num)
  linarith

private lemma abs_sphericalBesselCoeff_le (ℓ k : ℕ) :
    |sphericalBesselCoeff ℓ k| ≤ 1 / (k.factorial : ℝ) := by
  unfold sphericalBesselCoeff
  rw [abs_div, abs_pow, abs_neg, abs_one, one_pow]
  have hpos1 : (0 : ℝ) < (2 ^ k : ℝ) := by positivity
  have hpos2 : (0 : ℝ) < (k.factorial : ℝ) := by positivity
  have hpos3 : (0 : ℝ) < (doubleFactOdd (ℓ + k) : ℝ) := Nat.cast_pos.mpr (doubleFactOdd_pos _)
  have hden_pos : (0 : ℝ) < (2 ^ k * k.factorial : ℝ) * (doubleFactOdd (ℓ + k) : ℝ) := by positivity
  rw [abs_of_pos hden_pos]
  have hge : (k.factorial : ℝ) ≤ (2 ^ k * k.factorial : ℝ) * (doubleFactOdd (ℓ + k) : ℝ) := by
    have h1 : (1 : ℝ) ≤ (2 ^ k : ℝ) := one_le_pow₀ (by norm_num)
    have h2 : (1 : ℝ) ≤ (doubleFactOdd (ℓ + k) : ℝ) := by
      exact_mod_cast doubleFactOdd_ge_one (ℓ + k)
    have h12 : (k.factorial : ℝ) ≤ (2 ^ k : ℝ) * (k.factorial : ℝ) :=
      le_mul_of_one_le_left hpos2.le h1
    calc (k.factorial : ℝ) ≤ (2 ^ k : ℝ) * (k.factorial : ℝ) := h12
      _ = (2 ^ k * k.factorial : ℝ) * 1 := by ring
      _ ≤ (2 ^ k * k.factorial : ℝ) * (doubleFactOdd (ℓ + k) : ℝ) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
  exact div_le_div_of_nonneg_left (by norm_num) hpos2 hge

private lemma abs_add_pow_sub_pow_le {x h R : ℝ}
    (hxR : |x| ≤ R) (hxhR : |x + h| ≤ R) (hR1 : 1 ≤ R) (n : ℕ) :
    |(x + h) ^ n - x ^ n| ≤ (n : ℝ) * R ^ n * |h| := by
  have hR0 : 0 ≤ R := by linarith
  induction n with
  | zero => simp
  | succ n ih =>
    have hsplit : (x + h) ^ (n + 1) - x ^ (n + 1) =
        (x + h) * ((x + h) ^ n - x ^ n) + h * x ^ n := by ring
    rw [hsplit]
    have hRn : R ^ n ≤ R ^ (n + 1) := pow_le_pow_right₀ hR1 (Nat.le_succ n)
    have hxn : |x ^ n| ≤ R ^ n := by
      rw [abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg x) hxR n
    calc |(x + h) * ((x + h) ^ n - x ^ n) + h * x ^ n|
        ≤ |(x + h) * ((x + h) ^ n - x ^ n)| + |h * x ^ n| := abs_add_le _ _
      _ = |x + h| * |(x + h) ^ n - x ^ n| + |h| * |x ^ n| := by rw [abs_mul, abs_mul]
      _ ≤ R * ((n : ℝ) * R ^ n * |h|) + |h| * R ^ n :=
          add_le_add (mul_le_mul hxhR ih (abs_nonneg _) hR0)
            (mul_le_mul_of_nonneg_left hxn (abs_nonneg h))
      _ = (n : ℝ) * R ^ (n + 1) * |h| + R ^ n * |h| := by rw [pow_succ R n]; ring
      _ ≤ (n : ℝ) * R ^ (n + 1) * |h| + R ^ (n + 1) * |h| :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_right hRn (abs_nonneg h))
      _ = ((n + 1 : ℕ) : ℝ) * R ^ (n + 1) * |h| := by push_cast; ring

private lemma abs_add_pow_sub_linear_le {x h R : ℝ}
    (hxR : |x| ≤ R) (hxhR : |x + h| ≤ R) (hR1 : 1 ≤ R) (n : ℕ) :
    |(x + h) ^ n - x ^ n - (n : ℝ) * x ^ (n - 1) * h| ≤ (n : ℝ) ^ 2 * R ^ n * h ^ 2 := by
  have hR0 : 0 ≤ R := by linarith
  induction n with
  | zero => simp
  | succ n ih =>
    cases n with
    | zero =>
      have h0 : (x + h) ^ 1 - x ^ 1 - ((1 : ℕ) : ℝ) * x ^ (1 - 1) * h = 0 := by
        simp
      rw [h0, abs_zero]
      positivity
    | succ m =>
      have hsub1 : m + 1 + 1 - 1 = m + 1 := by omega
      have hsub0 : m + 1 - 1 = m := by omega
      rw [hsub1]
      rw [hsub0] at ih
      have hsplit : (x + h) ^ (m + 1 + 1) - x ^ (m + 1 + 1) -
          ((m + 1 + 1 : ℕ) : ℝ) * x ^ (m + 1) * h =
          x * ((x + h) ^ (m + 1) - x ^ (m + 1) - ((m + 1 : ℕ) : ℝ) * x ^ m * h) +
            h * ((x + h) ^ (m + 1) - x ^ (m + 1)) := by
        push_cast; ring
      rw [hsplit]
      have hlin := abs_add_pow_sub_pow_le hxR hxhR hR1 (m + 1)
      have hRm : R ^ (m + 1) ≤ R ^ (m + 1 + 1) := pow_le_pow_right₀ hR1 (Nat.le_succ (m + 1))
      have hstep1 : |x * ((x + h) ^ (m + 1) - x ^ (m + 1) - ((m + 1 : ℕ) : ℝ) * x ^ m * h)| ≤
          ((m + 1 : ℕ) : ℝ) ^ 2 * R ^ (m + 1 + 1) * h ^ 2 := by
        rw [abs_mul]
        calc |x| * |(x + h) ^ (m + 1) - x ^ (m + 1) - ((m + 1 : ℕ) : ℝ) * x ^ m * h|
            ≤ R * (((m + 1 : ℕ) : ℝ) ^ 2 * R ^ (m + 1) * h ^ 2) :=
              mul_le_mul hxR ih (abs_nonneg _) hR0
          _ = ((m + 1 : ℕ) : ℝ) ^ 2 * R ^ (m + 1 + 1) * h ^ 2 := by
              rw [pow_succ R (m + 1)]; ring
      have hstep2 : |h * ((x + h) ^ (m + 1) - x ^ (m + 1))| ≤
          ((m + 1 : ℕ) : ℝ) * R ^ (m + 1 + 1) * h ^ 2 := by
        rw [abs_mul]
        calc |h| * |(x + h) ^ (m + 1) - x ^ (m + 1)|
            ≤ |h| * (((m + 1 : ℕ) : ℝ) * R ^ (m + 1) * |h|) :=
              mul_le_mul_of_nonneg_left hlin (abs_nonneg h)
          _ = ((m + 1 : ℕ) : ℝ) * R ^ (m + 1) * |h| ^ 2 := by ring
          _ = ((m + 1 : ℕ) : ℝ) * R ^ (m + 1) * h ^ 2 := by rw [sq_abs]
          _ ≤ ((m + 1 : ℕ) : ℝ) * R ^ (m + 1 + 1) * h ^ 2 :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hRm (Nat.cast_nonneg _)) (sq_nonneg h)
      have hcoef : ((m + 1 : ℕ) : ℝ) ^ 2 + ((m + 1 : ℕ) : ℝ) ≤ ((m + 1 + 1 : ℕ) : ℝ) ^ 2 := by
        push_cast; nlinarith
      calc |x * ((x + h) ^ (m + 1) - x ^ (m + 1) - ((m + 1 : ℕ) : ℝ) * x ^ m * h) +
              h * ((x + h) ^ (m + 1) - x ^ (m + 1))|
          ≤ |x * ((x + h) ^ (m + 1) - x ^ (m + 1) - ((m + 1 : ℕ) : ℝ) * x ^ m * h)| +
              |h * ((x + h) ^ (m + 1) - x ^ (m + 1))| := abs_add_le _ _
        _ ≤ ((m + 1 : ℕ) : ℝ) ^ 2 * R ^ (m + 1 + 1) * h ^ 2 +
              ((m + 1 : ℕ) : ℝ) * R ^ (m + 1 + 1) * h ^ 2 := add_le_add hstep1 hstep2
        _ = (((m + 1 : ℕ) : ℝ) ^ 2 + ((m + 1 : ℕ) : ℝ)) * (R ^ (m + 1 + 1) * h ^ 2) := by ring
        _ ≤ ((m + 1 + 1 : ℕ) : ℝ) ^ 2 * (R ^ (m + 1 + 1) * h ^ 2) :=
            mul_le_mul_of_nonneg_right hcoef (by positivity)
        _ = ((m + 1 + 1 : ℕ) : ℝ) ^ 2 * R ^ (m + 1 + 1) * h ^ 2 := by ring

private lemma hasDerivAt_tsum_pow {a : ℕ → ℝ} {p : ℕ → ℕ} {x : ℝ}
    (hbound : Summable (fun k => |a k| * (((p k : ℝ) ^ 2 + 1) * (|x| + 1) ^ p k))) :
    HasDerivAt (fun t => ∑' k, a k * t ^ p k)
      (∑' k, a k * ((p k : ℝ) * x ^ (p k - 1))) x := by
  let R : ℝ := |x| + 1
  have hR1 : 1 ≤ R := by dsimp [R]; linarith [abs_nonneg x]
  have hR0 : 0 ≤ R := by linarith
  have hxR : |x| ≤ R := by dsimp [R]; linarith
  have hs_at : ∀ t : ℝ, |t - x| ≤ 1 → Summable (fun k => a k * t ^ p k) := by
    intro t ht
    have htR : |t| ≤ R := by
      have h1 : t = x + (t - x) := by ring
      rw [h1]
      calc |x + (t - x)| ≤ |x| + |t - x| := abs_add_le x (t - x)
        _ ≤ |x| + 1 := by linarith
    refine Summable.of_norm_bounded hbound fun k => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_pow]
    have hpow : |t| ^ p k ≤ R ^ p k := pow_le_pow_left₀ (abs_nonneg t) htR (p k)
    have h1 : (1 : ℝ) ≤ (p k : ℝ) ^ 2 + 1 := by linarith [sq_nonneg (p k : ℝ)]
    calc |a k| * |t| ^ p k = |a k| * (1 * |t| ^ p k) := by ring
      _ ≤ |a k| * (((p k : ℝ) ^ 2 + 1) * R ^ p k) :=
          mul_le_mul_of_nonneg_left (mul_le_mul h1 hpow (by positivity) (by positivity))
            (abs_nonneg _)
  have hs_x : Summable (fun k => a k * x ^ p k) := hs_at x (by simp)
  have hs_deriv : Summable (fun k => a k * ((p k : ℝ) * x ^ (p k - 1))) := by
    refine Summable.of_norm_bounded hbound fun k => ?_
    have hp_abs : |(p k : ℝ)| = (p k : ℝ) := abs_of_nonneg (Nat.cast_nonneg (p k))
    rw [Real.norm_eq_abs, abs_mul, abs_mul, hp_abs, abs_pow]
    have hpow : |x| ^ (p k - 1) ≤ R ^ p k :=
      le_trans (pow_le_pow_left₀ (abs_nonneg x) hxR (p k - 1))
        (pow_le_pow_right₀ hR1 (Nat.sub_le (p k) 1))
    have hlin : (p k : ℝ) ≤ (p k : ℝ) ^ 2 + 1 := by
      nlinarith [sq_nonneg ((p k : ℝ) - 1)]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul hlin hpow (by positivity) (by positivity)) (abs_nonneg _)
  let C : ℝ := ∑' k, |a k| * (((p k : ℝ) ^ 2 + 1) * R ^ p k)
  have hC0 : 0 ≤ C := tsum_nonneg fun k => by positivity
  have h_rem_bound : ∀ t : ℝ, |t - x| ≤ 1 →
      ‖(∑' k, a k * t ^ p k) - (∑' k, a k * x ^ p k) -
        (t - x) • (∑' k, a k * ((p k : ℝ) * x ^ (p k - 1)))‖ ≤ C * |t - x| ^ 2 := by
    intro t ht
    let h : ℝ := t - x
    have ht_eq : t = x + h := by dsimp [h]; ring
    have hxhR : |x + h| ≤ R := by
      calc |x + h| ≤ |x| + |h| := abs_add_le x h
        _ ≤ |x| + 1 := by linarith
    have hst := hs_at t ht
    have h_eq : (∑' k, a k * t ^ p k) - (∑' k, a k * x ^ p k) -
        (t - x) • (∑' k, a k * ((p k : ℝ) * x ^ (p k - 1))) =
        ∑' k, a k * ((x + h) ^ p k - x ^ p k - (p k : ℝ) * x ^ (p k - 1) * h) := by
      rw [smul_eq_mul, ← tsum_mul_left, ← hst.tsum_sub hs_x,
          ← (hst.sub hs_x).tsum_sub (hs_deriv.mul_left (t - x))]
      congr 1
      ext k
      rw [ht_eq]
      ring
    rw [h_eq]
    let d : ℕ → ℝ := fun k => a k * ((x + h) ^ p k - x ^ p k - (p k : ℝ) * x ^ (p k - 1) * h)
    have hd_le : ∀ k : ℕ, ‖d k‖ ≤ |a k| * (((p k : ℝ) ^ 2 + 1) * R ^ p k) * h ^ 2 := by
      intro k
      dsimp [d]
      rw [abs_mul]
      have hpoly := abs_add_pow_sub_linear_le hxR hxhR hR1 (p k)
      have hsq : (p k : ℝ) ^ 2 ≤ (p k : ℝ) ^ 2 + 1 := by linarith
      calc |a k| * |(x + h) ^ p k - x ^ p k - (p k : ℝ) * x ^ (p k - 1) * h|
          ≤ |a k| * ((p k : ℝ) ^ 2 * R ^ p k * h ^ 2) :=
            mul_le_mul_of_nonneg_left hpoly (abs_nonneg _)
        _ = |a k| * ((p k : ℝ) ^ 2 * R ^ p k) * h ^ 2 := by ring
        _ ≤ |a k| * (((p k : ℝ) ^ 2 + 1) * R ^ p k) * h ^ 2 :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right hsq (by positivity)) (abs_nonneg _))
              (sq_nonneg h)
    have hd_norm : Summable (fun k => ‖d k‖) :=
      Summable.of_norm_bounded (hbound.mul_right (h ^ 2)) fun k => by
        rw [norm_norm]
        exact hd_le k
    calc ‖∑' k, d k‖ ≤ ∑' k, ‖d k‖ := norm_tsum_le_tsum_norm hd_norm
      _ ≤ ∑' k, |a k| * (((p k : ℝ) ^ 2 + 1) * R ^ p k) * h ^ 2 :=
          hasSum_le hd_le hd_norm.hasSum (hbound.mul_right (h ^ 2)).hasSum
      _ = C * h ^ 2 := tsum_mul_right
      _ = C * |t - x| ^ 2 := by dsimp [h]; rw [sq_abs]
  rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  have hδ : 0 < min 1 (c / (C + 1)) := lt_min zero_lt_one (by positivity)
  filter_upwards [Metric.ball_mem_nhds x hδ] with t ht
  rw [Metric.mem_ball, Real.dist_eq] at ht
  have ht1 : |t - x| ≤ 1 := le_trans ht.le (min_le_left _ _)
  have htc : |t - x| ≤ c / (C + 1) := le_trans ht.le (min_le_right _ _)
  have hCmul : C * |t - x| ≤ c := by
    have h1 : |t - x| * (C + 1) ≤ c := (le_div_iff₀ (by linarith)).mp htc
    nlinarith [abs_nonneg (t - x)]
  have hrem := h_rem_bound t ht1
  calc ‖(∑' k, a k * t ^ p k) - (∑' k, a k * x ^ p k) -
          (t - x) • (∑' k, a k * ((p k : ℝ) * x ^ (p k - 1)))‖
      ≤ C * |t - x| ^ 2 := hrem
    _ = (C * |t - x|) * |t - x| := by ring
    _ ≤ c * |t - x| := mul_le_mul_of_nonneg_right hCmul (abs_nonneg (t - x))
    _ = c * ‖t - x‖ := by rw [Real.norm_eq_abs]

private lemma sphericalBesselCoeff_succ_mul (ℓ m : ℕ) :
    sphericalBesselCoeff ℓ (m + 1) * ((2 * (m + 1) : ℕ) : ℝ) =
      -sphericalBesselCoeff (ℓ + 1) m := by
  unfold sphericalBesselCoeff
  have hidx : ℓ + (m + 1) = ℓ + 1 + m := by omega
  rw [hidx, pow_succ (-1 : ℝ) m, pow_succ (2 : ℝ) m, Nat.factorial_succ]
  push_cast
  have hpos2 : (2 : ℝ) ^ m ≠ 0 := by positivity
  have hposf : (m.factorial : ℝ) ≠ 0 := by positivity
  have hposd : (doubleFactOdd (ℓ + 1 + m) : ℝ) ≠ 0 :=
    ne_of_gt (Nat.cast_pos.mpr (doubleFactOdd_pos _))
  have hposm : ((m : ℝ) + 1) ≠ 0 := by positivity
  field_simp <;> ring

lemma sphericalBesselG_hasDerivAt (ℓ : ℕ) (x : ℝ) :
    HasDerivAt (sphericalBesselG ℓ) (-x * sphericalBesselG (ℓ + 1) x) x := by
  let R : ℝ := |x| + 1
  have hR0 : 0 ≤ R := by positivity
  have hbound : Summable (fun k : ℕ =>
      |sphericalBesselCoeff ℓ k| * ((((2 * k : ℕ) : ℝ) ^ 2 + 1) * R ^ (2 * k))) := by
    refine Summable.of_norm_bounded
      ((Real.summable_pow_div_factorial ((4 * R) ^ 2)).mul_left 2) fun k => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have h1 : |sphericalBesselCoeff ℓ k| ≤ 1 / (k.factorial : ℝ) :=
      abs_sphericalBesselCoeff_le ℓ k
    have h2 : (((2 * k : ℕ) : ℝ) ^ 2 + 1) ≤ 2 * (4 : ℝ) ^ (2 * k) :=
      nat_sq_add_one_le_two_mul_four_pow (2 * k)
    calc |sphericalBesselCoeff ℓ k| * ((((2 * k : ℕ) : ℝ) ^ 2 + 1) * R ^ (2 * k))
        ≤ (1 / (k.factorial : ℝ)) * ((2 * (4 : ℝ) ^ (2 * k)) * R ^ (2 * k)) :=
          mul_le_mul h1 (mul_le_mul_of_nonneg_right h2 (by positivity))
            (by positivity) (by positivity)
      _ = 2 * (((4 * R) ^ 2) ^ k / (k.factorial : ℝ)) := by
          rw [← pow_mul, mul_pow]
          ring
  have hd := hasDerivAt_tsum_pow (a := sphericalBesselCoeff ℓ) (p := fun k => 2 * k) (x := x) hbound
  refine hd.congr_deriv ?_
  have hsd : Summable (fun k : ℕ =>
      sphericalBesselCoeff ℓ k * (((2 * k : ℕ) : ℝ) * x ^ (2 * k - 1))) := by
    refine Summable.of_norm_bounded hbound fun k => ?_
    have hk_abs : |((2 * k : ℕ) : ℝ)| = ((2 * k : ℕ) : ℝ) := abs_of_nonneg (Nat.cast_nonneg _)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, hk_abs, abs_pow]
    have hR1 : 1 ≤ R := by dsimp [R]; linarith [abs_nonneg x]
    have hxR : |x| ≤ R := by dsimp [R]; linarith
    have hpow : |x| ^ (2 * k - 1) ≤ R ^ (2 * k) :=
      le_trans (pow_le_pow_left₀ (abs_nonneg x) hxR _) (pow_le_pow_right₀ hR1 (Nat.sub_le _ 1))
    have hlin : ((2 * k : ℕ) : ℝ) ≤ ((2 * k : ℕ) : ℝ) ^ 2 + 1 := by
      nlinarith [sq_nonneg (((2 * k : ℕ) : ℝ) - 1)]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul hlin hpow (by positivity) (by positivity)) (abs_nonneg _)
  rw [hsd.tsum_eq_zero_add]
  have h0 : sphericalBesselCoeff ℓ 0 * (((2 * 0 : ℕ) : ℝ) * x ^ (2 * 0 - 1)) = 0 := by simp
  rw [h0, zero_add]
  have hterm : (fun m : ℕ =>
      sphericalBesselCoeff ℓ (m + 1) * (((2 * (m + 1) : ℕ) : ℝ) * x ^ (2 * (m + 1) - 1))) =
      fun m : ℕ => (-x) * (sphericalBesselCoeff (ℓ + 1) m * x ^ (2 * m)) := by
    ext m
    have hpow : x ^ (2 * (m + 1) - 1) = x * x ^ (2 * m) := by
      have hexp : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
      rw [hexp, pow_succ]
      ring
    rw [hpow, ← mul_assoc, sphericalBesselCoeff_succ_mul]
    ring
  rw [hterm, tsum_mul_left]
  rfl

lemma sphericalBesselG_continuous (ℓ : ℕ) : Continuous (sphericalBesselG ℓ) :=
  continuous_iff_continuousAt.mpr fun x => (sphericalBesselG_hasDerivAt ℓ x).continuousAt

lemma sphericalBesselJ_continuous (ℓ : ℕ) : Continuous (sphericalBesselJ ℓ) :=
  (continuous_pow ℓ).mul (sphericalBesselG_continuous ℓ)

private lemma sphericalBesselCoeff_up_mul (ℓ k : ℕ) :
    sphericalBesselCoeff (ℓ + 1) k * ((2 * ℓ + 2 * k + 3 : ℕ) : ℝ) =
      sphericalBesselCoeff ℓ k := by
  unfold sphericalBesselCoeff
  have hidx : ℓ + 1 + k = (ℓ + k) + 1 := by omega
  rw [hidx, doubleFactOdd_succ]
  push_cast
  have hpos2 : (2 : ℝ) ^ k ≠ 0 := by positivity
  have hposf : (k.factorial : ℝ) ≠ 0 := by positivity
  have hposd : (doubleFactOdd (ℓ + k) : ℝ) ≠ 0 :=
    ne_of_gt (Nat.cast_pos.mpr (doubleFactOdd_pos _))
  have hpos3 : (2 * ((ℓ : ℝ) + (k : ℝ)) + 3) ≠ 0 := by positivity
  field_simp <;> ring

lemma sphericalBesselJ_up_hasDerivAt (ℓ : ℕ) (x : ℝ) :
    HasDerivAt (fun t => t ^ (ℓ + 2) * sphericalBesselJ (ℓ + 1) t)
      (x ^ (ℓ + 2) * sphericalBesselJ ℓ x) x := by
  have hfun : (fun t : ℝ => t ^ (ℓ + 2) * sphericalBesselJ (ℓ + 1) t) =
      fun t : ℝ => ∑' k : ℕ, sphericalBesselCoeff (ℓ + 1) k * t ^ (2 * ℓ + 2 * k + 3) := by
    ext t
    unfold sphericalBesselJ sphericalBesselG
    rw [← mul_assoc, ← pow_add, ← tsum_mul_left]
    congr 1
    ext k
    have hexp : (ℓ + 2) + (ℓ + 1) + 2 * k = 2 * ℓ + 2 * k + 3 := by omega
    rw [← hexp, pow_add]
    ring
  rw [hfun]
  let R : ℝ := |x| + 1
  have hR0 : 0 ≤ R := by positivity
  have hbound : Summable (fun k : ℕ =>
      |sphericalBesselCoeff (ℓ + 1) k| *
        ((((2 * ℓ + 2 * k + 3 : ℕ) : ℝ) ^ 2 + 1) * R ^ (2 * ℓ + 2 * k + 3))) := by
    refine Summable.of_norm_bounded
      ((Real.summable_pow_div_factorial ((4 * R) ^ 2)).mul_left (2 * (4 * R) ^ (2 * ℓ + 3)))
      fun k => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have h1 : |sphericalBesselCoeff (ℓ + 1) k| ≤ 1 / (k.factorial : ℝ) :=
      abs_sphericalBesselCoeff_le (ℓ + 1) k
    have h2 : (((2 * ℓ + 2 * k + 3 : ℕ) : ℝ) ^ 2 + 1) ≤ 2 * (4 : ℝ) ^ (2 * ℓ + 2 * k + 3) :=
      nat_sq_add_one_le_two_mul_four_pow (2 * ℓ + 2 * k + 3)
    have hexp : 2 * ℓ + 2 * k + 3 = (2 * ℓ + 3) + 2 * k := by omega
    calc |sphericalBesselCoeff (ℓ + 1) k| *
          ((((2 * ℓ + 2 * k + 3 : ℕ) : ℝ) ^ 2 + 1) * R ^ (2 * ℓ + 2 * k + 3))
        ≤ (1 / (k.factorial : ℝ)) *
            ((2 * (4 : ℝ) ^ (2 * ℓ + 2 * k + 3)) * R ^ (2 * ℓ + 2 * k + 3)) :=
          mul_le_mul h1 (mul_le_mul_of_nonneg_right h2 (by positivity))
            (by positivity) (by positivity)
      _ = 2 * (4 * R) ^ (2 * ℓ + 3) * (((4 * R) ^ 2) ^ k / (k.factorial : ℝ)) := by
          rw [hexp, pow_add, pow_add, ← pow_mul, mul_pow, mul_pow]
          ring
  have hd := hasDerivAt_tsum_pow (a := sphericalBesselCoeff (ℓ + 1))
    (p := fun k => 2 * ℓ + 2 * k + 3) (x := x) hbound
  refine hd.congr_deriv ?_
  have hterm : (fun k : ℕ =>
      sphericalBesselCoeff (ℓ + 1) k *
        (((2 * ℓ + 2 * k + 3 : ℕ) : ℝ) * x ^ (2 * ℓ + 2 * k + 3 - 1))) =
      fun k : ℕ => x ^ (2 * ℓ + 2) * (sphericalBesselCoeff ℓ k * x ^ (2 * k)) := by
    ext k
    have hexp : 2 * ℓ + 2 * k + 3 - 1 = (2 * ℓ + 2) + 2 * k := by omega
    rw [hexp, pow_add, ← mul_assoc, sphericalBesselCoeff_up_mul]
    ring
  rw [hterm, tsum_mul_left]
  unfold sphericalBesselJ sphericalBesselG
  have hexp : 2 * ℓ + 2 = (ℓ + 2) + ℓ := by omega
  rw [hexp, pow_add]
  ring

lemma sphericalBesselJ_hasDerivAt (ℓ : ℕ) (x : ℝ) :
    HasDerivAt (sphericalBesselJ ℓ)
      ((ℓ : ℝ) * x ^ (ℓ - 1) * sphericalBesselG ℓ x - sphericalBesselJ (ℓ + 1) x) x := by
  refine ((hasDerivAt_pow ℓ x).mul (sphericalBesselG_hasDerivAt ℓ x)).congr_deriv ?_
  unfold sphericalBesselJ
  rw [pow_succ]
  ring

lemma sphericalBesselJ_moment_int (ℓ : ℕ) {α : ℝ} (hα : 0 < α) :
    (∫ ρ in Set.Ioo (0 : ℝ) 1, ρ ^ (ℓ + 2) * sphericalBesselJ ℓ (α * ρ)) =
      sphericalBesselJ (ℓ + 1) α / α := by
  have hα_ne : α ≠ 0 := ne_of_gt hα
  have hpow2_ne : α ^ (ℓ + 2) ≠ 0 := pow_ne_zero (ℓ + 2) hα_ne
  have hpow3_ne : α ^ (ℓ + 3) ≠ 0 := pow_ne_zero (ℓ + 3) hα_ne
  let F : ℝ → ℝ := fun ρ => ρ ^ (ℓ + 2) * sphericalBesselJ (ℓ + 1) (α * ρ) / α
  have hF_eq : F = fun ρ =>
      (α ^ (ℓ + 3))⁻¹ * ((α * ρ) ^ (ℓ + 2) * sphericalBesselJ (ℓ + 1) (α * ρ)) := by
    ext ρ
    dsimp [F]
    rw [mul_pow, pow_succ α (ℓ + 2)]
    field_simp
  have hF_deriv : ∀ ρ : ℝ, HasDerivAt F (ρ ^ (ℓ + 2) * sphericalBesselJ ℓ (α * ρ)) ρ := by
    intro ρ
    rw [hF_eq]
    have hlin : HasDerivAt (fun t : ℝ => α * t) α ρ := by
      simpa using (hasDerivAt_id ρ).const_mul α
    have hcomp := (sphericalBesselJ_up_hasDerivAt ℓ (α * ρ)).comp ρ hlin
    refine (hcomp.const_mul (α ^ (ℓ + 3))⁻¹).congr_deriv ?_
    rw [mul_pow, pow_succ α (ℓ + 2)]
    field_simp
  have hcont : Continuous (fun ρ : ℝ => ρ ^ (ℓ + 2) * sphericalBesselJ ℓ (α * ρ)) :=
    (continuous_pow (ℓ + 2)).mul
      ((sphericalBesselJ_continuous ℓ).comp (continuous_const.mul continuous_id))
  rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun ρ _ => hF_deriv ρ)
        (hcont.intervalIntegrable 0 1)]
  dsimp [F]
  simp [zero_pow (Nat.succ_ne_zero (ℓ + 1))]

private lemma mul_sphericalBesselJ_deriv_eq (ℓ : ℕ) (x : ℝ) :
    x * ((ℓ : ℝ) * x ^ (ℓ - 1) * sphericalBesselG ℓ x - sphericalBesselJ (ℓ + 1) x) =
      (ℓ : ℝ) * sphericalBesselJ ℓ x - x * sphericalBesselJ (ℓ + 1) x := by
  cases ℓ with
  | zero => simp
  | succ k =>
    unfold sphericalBesselJ
    simp only [Nat.add_sub_cancel]
    rw [pow_succ]
    ring

private lemma sphericalBesselJ_hasDerivAt_ne_zero (ℓ : ℕ) {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (sphericalBesselJ ℓ)
      (((ℓ : ℝ) / x) * sphericalBesselJ ℓ x - sphericalBesselJ (ℓ + 1) x) x := by
  refine (sphericalBesselJ_hasDerivAt ℓ x).congr_deriv ?_
  have h := mul_sphericalBesselJ_deriv_eq ℓ x
  apply mul_left_cancel₀ hx
  rw [h]
  field_simp

private lemma sphericalBesselJ_succ_hasDerivAt_ne_zero (ℓ : ℕ) {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (sphericalBesselJ (ℓ + 1))
      (sphericalBesselJ ℓ x - (((ℓ : ℝ) + 2) / x) * sphericalBesselJ (ℓ + 1) x) x := by
  have hd : HasDerivAt (sphericalBesselJ (ℓ + 1)) (deriv (sphericalBesselJ (ℓ + 1)) x) x :=
    (sphericalBesselJ_hasDerivAt (ℓ + 1) x).differentiableAt.hasDerivAt
  have h1 := sphericalBesselJ_up_hasDerivAt ℓ x
  have h2 := (hasDerivAt_pow (ℓ + 2) x).mul hd
  have heq := h2.unique h1
  refine hd.congr_deriv ?_
  have hpow_ne : x ^ (ℓ + 2) ≠ 0 := pow_ne_zero _ hx
  apply mul_left_cancel₀ hpow_ne
  have hsub : ℓ + 2 - 1 = ℓ + 1 := by omega
  rw [hsub] at heq
  have hxd : x ^ (ℓ + 2) * deriv (sphericalBesselJ (ℓ + 1)) x =
      x ^ (ℓ + 2) * sphericalBesselJ ℓ x -
        ((ℓ + 2 : ℕ) : ℝ) * x ^ (ℓ + 1) * sphericalBesselJ (ℓ + 1) x := by
    linarith
  rw [hxd]
  push_cast
  rw [pow_succ x (ℓ + 1)]
  field_simp <;> ring

private def sphericalBesselU (ℓ : ℕ) (x : ℝ) : ℝ :=
  x * sphericalBesselJ ℓ x

private def sphericalBesselU' (ℓ : ℕ) (x : ℝ) : ℝ :=
  ((ℓ : ℝ) + 1) * sphericalBesselJ ℓ x - x * sphericalBesselJ (ℓ + 1) x

private lemma sphericalBesselU_hasDerivAt (ℓ : ℕ) (x : ℝ) :
    HasDerivAt (sphericalBesselU ℓ) (sphericalBesselU' ℓ x) x := by
  unfold sphericalBesselU sphericalBesselU'
  refine ((hasDerivAt_id x).mul (sphericalBesselJ_hasDerivAt ℓ x)).congr_deriv ?_
  simp only [id_eq, one_mul]
  rw [mul_sphericalBesselJ_deriv_eq]
  ring

private lemma sphericalBesselU'_hasDerivAt (ℓ : ℕ) {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (sphericalBesselU' ℓ)
      ((((ℓ : ℝ) * ((ℓ : ℝ) + 1)) / x ^ 2 - 1) * sphericalBesselU ℓ x) x := by
  unfold sphericalBesselU' sphericalBesselU
  have h1 := (sphericalBesselJ_hasDerivAt_ne_zero ℓ hx).const_mul ((ℓ : ℝ) + 1)
  have h2 := (hasDerivAt_id x).mul (sphericalBesselJ_succ_hasDerivAt_ne_zero ℓ hx)
  refine (h1.sub h2).congr_deriv ?_
  simp only [id_eq]
  field_simp <;> ring

private lemma sphericalBesselG_zero_pos (ℓ : ℕ) : 0 < sphericalBesselG ℓ 0 := by
  rw [sphericalBesselG_zero]
  have h : (0 : ℝ) < (doubleFactOdd ℓ : ℝ) := Nat.cast_pos.mpr (doubleFactOdd_pos ℓ)
  positivity

private lemma sphericalBesselG_pos_near_zero (ℓ : ℕ) :
    ∃ δ > 0, ∀ y : ℝ, |y| < δ → 0 < sphericalBesselG ℓ y := by
  have h0 : 0 < sphericalBesselG ℓ 0 := sphericalBesselG_zero_pos ℓ
  have hcont : ContinuousAt (sphericalBesselG ℓ) 0 :=
    (sphericalBesselG_continuous ℓ).continuousAt
  rcases Metric.continuousAt_iff.mp hcont (sphericalBesselG ℓ 0) h0 with ⟨δ, hδ, hball⟩
  refine ⟨δ, hδ, fun y hy => ?_⟩
  have hdist : dist y 0 < δ := by simpa [Real.dist_eq] using hy
  have hgy := hball hdist
  rw [Real.dist_eq] at hgy
  linarith [(abs_lt.mp hgy).1]

private lemma sphericalBesselJ_pos_near_zero (ℓ : ℕ) :
    ∃ δ > 0, ∀ y : ℝ, 0 < y → y < δ → 0 < sphericalBesselJ ℓ y := by
  rcases sphericalBesselG_pos_near_zero ℓ with ⟨δ, hδ, hG⟩
  refine ⟨δ, hδ, fun y hy0 hyδ => ?_⟩
  unfold sphericalBesselJ
  have hGy : 0 < sphericalBesselG ℓ y := hG y (by rwa [abs_of_pos hy0])
  positivity

lemma sphericalBesselJ_no_common_zero (ℓ : ℕ) {α : ℝ} (hα : 0 < α)
    (h0 : sphericalBesselJ ℓ α = 0) :
    sphericalBesselJ (ℓ + 1) α ≠ 0 := by
  intro h1
  have hu_vanish : ∀ a : ℝ, 0 < a → a < α → sphericalBesselG ℓ a = 0 := by
    intro a ha0 haα
    let C : ℝ := (ℓ : ℝ) * ((ℓ : ℝ) + 1) / a ^ 2
    let E : ℝ → ℝ := fun x => (sphericalBesselU ℓ x) ^ 2 + (sphericalBesselU' ℓ x) ^ 2
    let Φ : ℝ → ℝ := fun x => Real.exp (C * x) * E x
    have hE_deriv : ∀ x ∈ Set.Icc a α,
        HasDerivAt E
          (2 * sphericalBesselU ℓ x * sphericalBesselU' ℓ x *
            ((ℓ : ℝ) * ((ℓ : ℝ) + 1) / x ^ 2)) x := by
      intro x hx
      have hx_ne : x ≠ 0 := ne_of_gt (lt_of_lt_of_le ha0 hx.1)
      have hdu := sphericalBesselU_hasDerivAt ℓ x
      have hdu' := sphericalBesselU'_hasDerivAt ℓ hx_ne
      have hE' := (hdu.mul hdu).add (hdu'.mul hdu')
      have hE_eq : sphericalBesselU ℓ * sphericalBesselU ℓ +
          sphericalBesselU' ℓ * sphericalBesselU' ℓ = E := by
        ext t; dsimp [E]; ring
      rw [hE_eq] at hE'
      refine hE'.congr_deriv ?_
      ring
    have hΦ_deriv : ∀ x ∈ Set.Icc a α,
        HasDerivAt Φ
          (Real.exp (C * x) *
            (C * E x + 2 * sphericalBesselU ℓ x * sphericalBesselU' ℓ x *
              ((ℓ : ℝ) * ((ℓ : ℝ) + 1) / x ^ 2))) x := by
      intro x hx
      have hexp : HasDerivAt (fun t : ℝ => Real.exp (C * t)) (Real.exp (C * x) * C) x := by
        have hlin : HasDerivAt (fun t : ℝ => C * t) C x := by
          simpa using (hasDerivAt_id x).const_mul C
        exact (Real.hasDerivAt_exp (C * x)).comp x hlin
      refine (hexp.mul (hE_deriv x hx)).congr_deriv ?_
      ring
    have hΦ_mono : MonotoneOn Φ (Set.Icc a α) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc a α) ?_ ?_ ?_
      · exact fun x hx => (hΦ_deriv x hx).continuousAt.continuousWithinAt
      · exact fun x hx => (hΦ_deriv x (interior_subset hx)).differentiableAt.differentiableWithinAt
      · intro x hx
        have hxIcc : x ∈ Set.Icc a α := interior_subset hx
        rw [(hΦ_deriv x hxIcc).deriv]
        have hx_pos : 0 < x := lt_of_lt_of_le ha0 hxIcc.1
        have hq_nonneg : 0 ≤ (ℓ : ℝ) * ((ℓ : ℝ) + 1) / x ^ 2 := by positivity
        have hq_le : (ℓ : ℝ) * ((ℓ : ℝ) + 1) / x ^ 2 ≤ C := by
          dsimp [C]
          have ha2 : a ^ 2 ≤ x ^ 2 := by nlinarith [hxIcc.1]
          exact div_le_div_of_nonneg_left (by positivity) (by positivity) ha2
        have hquad : 0 ≤ C * E x + 2 * sphericalBesselU ℓ x * sphericalBesselU' ℓ x *
            ((ℓ : ℝ) * ((ℓ : ℝ) + 1) / x ^ 2) := by
          set q := (ℓ : ℝ) * ((ℓ : ℝ) + 1) / x ^ 2
          have hid : C * E x + 2 * sphericalBesselU ℓ x * sphericalBesselU' ℓ x * q =
              (C - q) * ((sphericalBesselU ℓ x) ^ 2 + (sphericalBesselU' ℓ x) ^ 2) +
                q * (sphericalBesselU ℓ x + sphericalBesselU' ℓ x) ^ 2 := by
            dsimp [E]; ring
          rw [hid]
          have hCq : 0 ≤ C - q := sub_nonneg.mpr hq_le
          positivity
        exact mul_nonneg (Real.exp_pos _).le hquad
    have hΦα : Φ α = 0 := by
      dsimp [Φ, E, sphericalBesselU, sphericalBesselU']
      rw [h0, h1]
      ring
    have hΦa_le : Φ a ≤ 0 := by
      rw [← hΦα]
      exact hΦ_mono (left_mem_Icc.mpr haα.le) (right_mem_Icc.mpr haα.le) haα.le
    have hEa_nonneg : 0 ≤ E a := by dsimp [E]; positivity
    have hEa_zero : E a = 0 := by
      have hexp_pos : 0 < Real.exp (C * a) := Real.exp_pos _
      dsimp [Φ] at hΦa_le
      nlinarith
    have hu_sq : (sphericalBesselU ℓ a) ^ 2 = 0 := by
      dsimp [E] at hEa_zero
      nlinarith [sq_nonneg (sphericalBesselU ℓ a), sq_nonneg (sphericalBesselU' ℓ a)]
    have hu_zero : sphericalBesselU ℓ a = 0 := sq_eq_zero_iff.mp hu_sq
    dsimp [sphericalBesselU, sphericalBesselJ] at hu_zero
    rw [← mul_assoc] at hu_zero
    have hpow_ne : a * a ^ ℓ ≠ 0 := mul_ne_zero (ne_of_gt ha0) (pow_ne_zero ℓ (ne_of_gt ha0))
    exact (mul_eq_zero.mp hu_zero).resolve_left hpow_ne
  rcases sphericalBesselG_pos_near_zero ℓ with ⟨δ, hδ, hG⟩
  let a := min (α / 2) (δ / 2)
  have ha0 : 0 < a := lt_min (by linarith) (by linarith)
  have haα : a < α := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have haδ : |a| < δ := by
    rw [abs_of_pos ha0]
    exact lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have hpos := hG a haδ
  have hzero := hu_vanish a ha0 haα
  linarith

lemma sphericalBesselJ_exists_pos_zero (ℓ : ℕ) :
    ∃ x : ℝ, 0 < x ∧ sphericalBesselJ ℓ x = 0 := by
  by_contra hno
  push_neg at hno
  have hj_pos : ∀ x : ℝ, 0 < x → 0 < sphericalBesselJ ℓ x := by
    rcases sphericalBesselJ_pos_near_zero ℓ with ⟨δ, hδ, hJ⟩
    let y₀ : ℝ := δ / 2
    have hy₀_pos : 0 < y₀ := by positivity
    have hy₀_J : 0 < sphericalBesselJ ℓ y₀ := hJ y₀ hy₀_pos (by dsimp [y₀]; linarith)
    intro x hx
    by_contra hle
    push_neg at hle
    have hlt : sphericalBesselJ ℓ x < 0 := lt_of_le_of_ne hle (hno x hx)
    rcases le_total y₀ x with hyx | hxy
    · have hmem : (0 : ℝ) ∈ Set.Icc (sphericalBesselJ ℓ x) (sphericalBesselJ ℓ y₀) :=
        ⟨hlt.le, hy₀_J.le⟩
      rcases intermediate_value_Icc' hyx (sphericalBesselJ_continuous ℓ).continuousOn hmem with
        ⟨c, hc, hcj⟩
      exact hno c (lt_of_lt_of_le hy₀_pos hc.1) hcj
    · have hmem : (0 : ℝ) ∈ Set.Icc (sphericalBesselJ ℓ x) (sphericalBesselJ ℓ y₀) :=
        ⟨hlt.le, hy₀_J.le⟩
      rcases intermediate_value_Icc hxy (sphericalBesselJ_continuous ℓ).continuousOn hmem with
        ⟨c, hc, hcj⟩
      exact hno c (lt_of_lt_of_le hx hc.1) hcj
  let x₀ : ℝ := Real.sqrt (2 * (ℓ : ℝ) * ((ℓ : ℝ) + 1)) + 1
  have hx₀_pos : 0 < x₀ := by
    dsimp [x₀]; linarith [Real.sqrt_nonneg (2 * (ℓ : ℝ) * ((ℓ : ℝ) + 1))]
  let w : ℝ := 1 / Real.sqrt 2
  have hw_pos : 0 < w := by dsimp [w]; positivity
  have hw_ne : w ≠ 0 := ne_of_gt hw_pos
  have hw_sq : w ^ 2 = 1 / 2 := by
    dsimp [w]
    rw [div_pow, one_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  let x₁ : ℝ := x₀ + Real.pi / w
  have hx₀_lt_x₁ : x₀ < x₁ := by
    dsimp [x₁]
    have : 0 < Real.pi / w := div_pos Real.pi_pos hw_pos
    linarith
  let v : ℝ → ℝ := fun x => Real.sin (w * (x - x₀))
  let v' : ℝ → ℝ := fun x => w * Real.cos (w * (x - x₀))
  let W : ℝ → ℝ := fun x => sphericalBesselU ℓ x * v' x - sphericalBesselU' ℓ x * v x
  have hv_deriv : ∀ x : ℝ, HasDerivAt v (v' x) x := by
    intro x
    have hlin : HasDerivAt (fun t : ℝ => w * (t - x₀)) w x := by
      simpa using ((hasDerivAt_id x).sub_const x₀).const_mul w
    refine ((Real.hasDerivAt_sin (w * (x - x₀))).comp x hlin).congr_deriv ?_
    dsimp [v']; ring
  have hv'_deriv : ∀ x : ℝ, HasDerivAt v' (-(1 / 2 : ℝ) * v x) x := by
    intro x
    have hlin : HasDerivAt (fun t : ℝ => w * (t - x₀)) w x := by
      simpa using ((hasDerivAt_id x).sub_const x₀).const_mul w
    have hcos := ((Real.hasDerivAt_cos (w * (x - x₀))).comp x hlin).const_mul w
    refine hcos.congr_deriv ?_
    dsimp [v]
    have : w * (-Real.sin (w * (x - x₀)) * w) = -(w ^ 2) * Real.sin (w * (x - x₀)) := by ring
    rw [this, hw_sq]
  have hW_deriv : ∀ x ∈ Set.Icc x₀ x₁,
      HasDerivAt W
        ((1 / 2 - (ℓ : ℝ) * ((ℓ : ℝ) + 1) / x ^ 2) * sphericalBesselU ℓ x * v x) x := by
    intro x hx
    have hx_ne : x ≠ 0 := ne_of_gt (lt_of_lt_of_le hx₀_pos hx.1)
    have h1 := (sphericalBesselU_hasDerivAt ℓ x).mul (hv'_deriv x)
    have h2 := (sphericalBesselU'_hasDerivAt ℓ hx_ne).mul (hv_deriv x)
    refine (h1.sub h2).congr_deriv ?_
    ring
  have hW_mono : MonotoneOn W (Set.Icc x₀ x₁) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc x₀ x₁) ?_ ?_ ?_
    · exact fun x hx => (hW_deriv x hx).continuousAt.continuousWithinAt
    · exact fun x hx => (hW_deriv x (interior_subset hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      have hxIcc : x ∈ Set.Icc x₀ x₁ := interior_subset hx
      rw [(hW_deriv x hxIcc).deriv]
      have hx_pos : 0 < x := lt_of_lt_of_le hx₀_pos hxIcc.1
      have hu_pos : 0 < sphericalBesselU ℓ x :=
        mul_pos hx_pos (hj_pos x hx_pos)
      have hcoeff_pos : 0 < 1 / 2 - (ℓ : ℝ) * ((ℓ : ℝ) + 1) / x ^ 2 := by
        have hsq_nonneg : 0 ≤ 2 * (ℓ : ℝ) * ((ℓ : ℝ) + 1) := by positivity
        have hx_gt : Real.sqrt (2 * (ℓ : ℝ) * ((ℓ : ℝ) + 1)) < x := by
          have : x₀ ≤ x := hxIcc.1
          dsimp [x₀] at this
          linarith
        have hx2_gt : 2 * (ℓ : ℝ) * ((ℓ : ℝ) + 1) < x ^ 2 := by
          have h1 : (Real.sqrt (2 * (ℓ : ℝ) * ((ℓ : ℝ) + 1))) ^ 2 < x ^ 2 := by
            nlinarith [Real.sqrt_nonneg (2 * (ℓ : ℝ) * ((ℓ : ℝ) + 1))]
          rwa [Real.sq_sqrt hsq_nonneg] at h1
        have hdiv : (ℓ : ℝ) * ((ℓ : ℝ) + 1) / x ^ 2 < 1 / 2 := by
          rw [div_lt_iff₀ (by positivity)]
          linarith
        linarith
      have hv_nonneg : 0 ≤ v x := by
        dsimp [v]
        apply Real.sin_nonneg_of_nonneg_of_le_pi
        · exact mul_nonneg hw_pos.le (sub_nonneg.mpr hxIcc.1)
        · have hsub : x - x₀ ≤ Real.pi / w := by
            have := hxIcc.2; dsimp [x₁] at this; linarith
          calc w * (x - x₀) ≤ w * (Real.pi / w) := mul_le_mul_of_nonneg_left hsub hw_pos.le
            _ = Real.pi := mul_div_cancel₀ Real.pi hw_ne
      positivity
  have hW_le : W x₀ ≤ W x₁ :=
    hW_mono (left_mem_Icc.mpr hx₀_lt_x₁.le) (right_mem_Icc.mpr hx₀_lt_x₁.le) hx₀_lt_x₁.le
  have hW0 : W x₀ = sphericalBesselU ℓ x₀ * w := by
    dsimp [W, v, v']
    simp
  have hW1 : W x₁ = -(sphericalBesselU ℓ x₁ * w) := by
    dsimp [W, v, v']
    have harg : w * (x₁ - x₀) = Real.pi := by
      dsimp [x₁]
      rw [add_sub_cancel_left, mul_div_cancel₀ Real.pi hw_ne]
    rw [harg, Real.sin_pi, Real.cos_pi]
    ring
  have hu0_pos : 0 < sphericalBesselU ℓ x₀ := mul_pos hx₀_pos (hj_pos x₀ hx₀_pos)
  have hx₁_pos : 0 < x₁ := lt_trans hx₀_pos hx₀_lt_x₁
  have hu1_pos : 0 < sphericalBesselU ℓ x₁ := mul_pos hx₁_pos (hj_pos x₁ hx₁_pos)
  have hW0_pos : 0 < W x₀ := by rw [hW0]; positivity
  have hW1_neg : W x₁ < 0 := by rw [hW1]; nlinarith
  linarith

lemma sphericalBesselFirstZero_spec (ℓ : ℕ) :
    0 < sphericalBesselFirstZero ℓ ∧
    sphericalBesselJ ℓ (sphericalBesselFirstZero ℓ) = 0 ∧
    (∀ α : ℝ, 0 < α → α < sphericalBesselFirstZero ℓ → 0 < sphericalBesselJ ℓ α) := by
  let S : Set ℝ := { x : ℝ | 0 < x ∧ sphericalBesselJ ℓ x = 0 }
  have hS_ne : S.Nonempty := sphericalBesselJ_exists_pos_zero ℓ
  rcases sphericalBesselJ_pos_near_zero ℓ with ⟨δ, hδ, hJ⟩
  have hδ_lb : δ ∈ lowerBounds S := by
    intro x hx
    by_contra hlt
    push_neg at hlt
    have hpos := hJ x hx.1 hlt
    linarith [hx.2]
  have hS_bdd : BddBelow S := ⟨δ, hδ_lb⟩
  have hz_ge : δ ≤ sphericalBesselFirstZero ℓ := le_csInf hS_ne hδ_lb
  have hz_pos : 0 < sphericalBesselFirstZero ℓ := lt_of_lt_of_le hδ hz_ge
  have hS_eq : S = Set.Ici δ ∩ (sphericalBesselJ ℓ ⁻¹' ({0} : Set ℝ)) := by
    ext x
    simp only [S, Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_Ici, Set.mem_preimage,
      Set.mem_singleton_iff]
    constructor
    · intro hx
      exact ⟨hδ_lb hx, hx.2⟩
    · intro hx
      exact ⟨lt_of_lt_of_le hδ hx.1, hx.2⟩
  have hS_closed : IsClosed S := by
    rw [hS_eq]
    exact isClosed_Ici.inter (isClosed_singleton.preimage (sphericalBesselJ_continuous ℓ))
  have hz_mem : sphericalBesselFirstZero ℓ ∈ S :=
    hS_closed.csInf_mem hS_ne hS_bdd
  refine ⟨hz_pos, hz_mem.2, ?_⟩
  intro α hα0 hαz
  by_contra hle
  push_neg at hle
  let y₀ : ℝ := min (α / 2) (δ / 2)
  have hy₀_pos : 0 < y₀ := lt_min (by linarith) (by linarith)
  have hy₀_lt_α : y₀ < α := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hy₀_lt_δ : y₀ < δ := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have hy₀_J : 0 < sphericalBesselJ ℓ y₀ := hJ y₀ hy₀_pos hy₀_lt_δ
  have hmem : (0 : ℝ) ∈ Set.Icc (sphericalBesselJ ℓ α) (sphericalBesselJ ℓ y₀) :=
    ⟨hle, hy₀_J.le⟩
  rcases intermediate_value_Icc' hy₀_lt_α.le (sphericalBesselJ_continuous ℓ).continuousOn hmem with
    ⟨c, hc, hcj⟩
  have hcS : c ∈ S := ⟨lt_of_lt_of_le hy₀_pos hc.1, hcj⟩
  have hzc : sphericalBesselFirstZero ℓ ≤ c := csInf_le hS_bdd hcS
  linarith [hc.2]

private lemma sphericalBesselF_eq_G (ℓ : ℕ) {α : ℝ} (hα : α ≠ 0) :
    (2 * (ℓ : ℝ) + 3) * sphericalBesselJ (ℓ + 1) α / (α * sphericalBesselJ ℓ α) =
      (2 * (ℓ : ℝ) + 3) * sphericalBesselG (ℓ + 1) α / sphericalBesselG ℓ α := by
  unfold sphericalBesselJ
  have hpow_ne : α ^ ℓ ≠ 0 := pow_ne_zero ℓ hα
  rw [pow_succ α ℓ]
  have hnum : (2 * (ℓ : ℝ) + 3) * (α ^ ℓ * α * sphericalBesselG (ℓ + 1) α) =
      (α ^ ℓ * α) * ((2 * (ℓ : ℝ) + 3) * sphericalBesselG (ℓ + 1) α) := by ring
  have hden : α * (α ^ ℓ * sphericalBesselG ℓ α) =
      (α ^ ℓ * α) * sphericalBesselG ℓ α := by ring
  rw [hnum, hden, mul_div_mul_left _ _ (mul_ne_zero hpow_ne hα)]

private def sphericalBesselRem (ℓ : ℕ) (x : ℝ) : ℝ :=
  ∑' m : ℕ, sphericalBesselCoeff ℓ (m + 1) * x ^ (2 * m)

private lemma sphericalBesselG_eq_zero_add_sq_mul_rem (ℓ : ℕ) (x : ℝ) :
    sphericalBesselG ℓ x = sphericalBesselG ℓ 0 + x ^ 2 * sphericalBesselRem ℓ x := by
  unfold sphericalBesselG sphericalBesselRem
  rw [(sphericalBesselG_summable ℓ x).tsum_eq_zero_add]
  have h0 : sphericalBesselCoeff ℓ 0 * x ^ (2 * 0) = sphericalBesselG ℓ 0 := by
    rw [sphericalBesselG_zero]
    simp [sphericalBesselCoeff]
  rw [h0]
  congr 1
  rw [← tsum_mul_left]
  congr 1
  ext m
  have hexp : 2 * (m + 1) = 2 + 2 * m := by omega
  rw [hexp, pow_add]
  ring

private lemma sphericalBesselRem_zero (ℓ : ℕ) :
    sphericalBesselRem ℓ 0 = sphericalBesselCoeff ℓ 1 := by
  unfold sphericalBesselRem
  rw [tsum_eq_single 0]
  · simp
  · intro m hm
    have h2m : 2 * m ≠ 0 := by omega
    simp [zero_pow h2m]

private lemma sphericalBesselRem_continuousAt_zero (ℓ : ℕ) :
    ContinuousAt (sphericalBesselRem ℓ) 0 := by
  have hbound : Summable (fun m : ℕ =>
      |sphericalBesselCoeff ℓ (m + 1)| *
        ((((2 * m : ℕ) : ℝ) ^ 2 + 1) * (|(0 : ℝ)| + 1) ^ (2 * m))) := by
    refine Summable.of_norm_bounded
      ((Real.summable_pow_div_factorial (16 : ℝ)).mul_left 2) fun m => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have hfac : (m.factorial : ℝ) ≤ ((m + 1).factorial : ℝ) :=
      Nat.cast_le.mpr (Nat.factorial_le (Nat.le_succ m))
    have h1 : |sphericalBesselCoeff ℓ (m + 1)| ≤ 1 / (m.factorial : ℝ) :=
      le_trans (abs_sphericalBesselCoeff_le ℓ (m + 1))
        (div_le_div_of_nonneg_left (by norm_num) (by positivity) hfac)
    have h2 : (((2 * m : ℕ) : ℝ) ^ 2 + 1) ≤ 2 * (4 : ℝ) ^ (2 * m) :=
      nat_sq_add_one_le_two_mul_four_pow (2 * m)
    have h01 : (|(0 : ℝ)| + 1) ^ (2 * m) = 1 := by simp
    rw [h01, mul_one]
    calc |sphericalBesselCoeff ℓ (m + 1)| * (((2 * m : ℕ) : ℝ) ^ 2 + 1)
        ≤ (1 / (m.factorial : ℝ)) * (2 * (4 : ℝ) ^ (2 * m)) :=
          mul_le_mul h1 h2 (by positivity) (by positivity)
      _ = 2 * ((16 : ℝ) ^ m / (m.factorial : ℝ)) := by
          rw [pow_mul]
          norm_num
          ring
  exact (hasDerivAt_tsum_pow (a := fun m => sphericalBesselCoeff ℓ (m + 1))
    (p := fun m => 2 * m) (x := 0) hbound).continuousAt

lemma sphericalBesselF_asymptotic (ℓ : ℕ) :
    Tendsto (fun α : ℝ =>
        ((2 * (ℓ : ℝ) + 3) * sphericalBesselJ (ℓ + 1) α / (α * sphericalBesselJ ℓ α) - 1) / α ^ 2)
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (1 / ((2 * (ℓ : ℝ) + 3) * (2 * (ℓ : ℝ) + 5)))) := by
  let Q : ℝ → ℝ := fun α =>
    ((2 * (ℓ : ℝ) + 3) * sphericalBesselRem (ℓ + 1) α - sphericalBesselRem ℓ α) /
      sphericalBesselG ℓ α
  have hG0_ne : sphericalBesselG ℓ 0 ≠ 0 := ne_of_gt (sphericalBesselG_zero_pos ℓ)
  have hQ0 : Q 0 = 1 / ((2 * (ℓ : ℝ) + 3) * (2 * (ℓ : ℝ) + 5)) := by
    dsimp [Q]
    rw [sphericalBesselRem_zero, sphericalBesselRem_zero, sphericalBesselG_zero]
    unfold sphericalBesselCoeff
    simp only [pow_one, Nat.factorial_one, Nat.cast_one, mul_one]
    rw [doubleFactOdd_succ (ℓ + 1), doubleFactOdd_succ ℓ]
    push_cast
    have hd : (doubleFactOdd ℓ : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr (doubleFactOdd_pos ℓ))
    have h3 : 2 * (ℓ : ℝ) + 3 ≠ 0 := by positivity
    have h5 : 2 * ((ℓ : ℝ) + 1) + 3 ≠ 0 := by positivity
    have h5' : 2 * (ℓ : ℝ) + 5 ≠ 0 := by positivity
    field_simp
    ring
  have hQ_cont : ContinuousAt Q 0 :=
    ((continuousAt_const.mul (sphericalBesselRem_continuousAt_zero (ℓ + 1))).sub
      (sphericalBesselRem_continuousAt_zero ℓ)).div
      (sphericalBesselG_continuous ℓ).continuousAt hG0_ne
  have hQ_tend : Tendsto Q (nhdsWithin 0 (Set.Ioi 0))
      (nhds (1 / ((2 * (ℓ : ℝ) + 3) * (2 * (ℓ : ℝ) + 5)))) := by
    rw [← hQ0]
    exact hQ_cont.tendsto.mono_left nhdsWithin_le_nhds
  rcases sphericalBesselG_pos_near_zero ℓ with ⟨δ, hδ, hG⟩
  have hIoo_mem : Set.Ioo (0 : ℝ) δ ∈ nhdsWithin (0 : ℝ) (Set.Ioi 0) :=
    mem_nhdsWithin.mpr ⟨Set.Iio δ, isOpen_Iio, hδ, fun x hx => ⟨hx.2, hx.1⟩⟩
  refine hQ_tend.congr' ?_
  filter_upwards [hIoo_mem] with α hα
  have hα_ne : α ≠ 0 := ne_of_gt hα.1
  have hGα_ne : sphericalBesselG ℓ α ≠ 0 :=
    ne_of_gt (hG α (by rw [abs_of_pos hα.1]; exact hα.2))
  rw [sphericalBesselF_eq_G ℓ hα_ne]
  have hG0_rel : (2 * (ℓ : ℝ) + 3) * sphericalBesselG (ℓ + 1) 0 = sphericalBesselG ℓ 0 := by
    rw [sphericalBesselG_zero, sphericalBesselG_zero, doubleFactOdd_succ]
    push_cast
    have hd : (doubleFactOdd ℓ : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr (doubleFactOdd_pos ℓ))
    have h3 : 2 * (ℓ : ℝ) + 3 ≠ 0 := by positivity
    field_simp
  have hnum : (2 * (ℓ : ℝ) + 3) * sphericalBesselG (ℓ + 1) α - sphericalBesselG ℓ α =
      α ^ 2 * ((2 * (ℓ : ℝ) + 3) * sphericalBesselRem (ℓ + 1) α - sphericalBesselRem ℓ α) := by
    rw [sphericalBesselG_eq_zero_add_sq_mul_rem (ℓ + 1) α,
        sphericalBesselG_eq_zero_add_sq_mul_rem ℓ α]
    linarith
  have hsub : (2 * (ℓ : ℝ) + 3) * sphericalBesselG (ℓ + 1) α / sphericalBesselG ℓ α - 1 =
      ((2 * (ℓ : ℝ) + 3) * sphericalBesselG (ℓ + 1) α - sphericalBesselG ℓ α) /
        sphericalBesselG ℓ α := by
    field_simp
  dsimp [Q]
  rw [hsub, hnum]
  field_simp

private lemma sphericalBesselJ_succ_pos_of_le_firstZero (ℓ : ℕ) {α : ℝ}
    (hα0 : 0 < α) (hαz : α ≤ sphericalBesselFirstZero ℓ) :
    0 < sphericalBesselJ (ℓ + 1) α := by
  let G : ℝ → ℝ := fun t => t ^ (ℓ + 2) * sphericalBesselJ (ℓ + 1) t
  have hG_mono : StrictMonoOn G (Set.Icc 0 α) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 α) ?_ ?_
    · exact ((continuous_pow (ℓ + 2)).mul (sphericalBesselJ_continuous (ℓ + 1))).continuousOn
    · intro t ht
      rw [interior_Icc] at ht
      rw [(sphericalBesselJ_up_hasDerivAt ℓ t).deriv]
      have hjt : 0 < sphericalBesselJ ℓ t :=
        (sphericalBesselFirstZero_spec ℓ).2.2 t ht.1 (lt_of_lt_of_le ht.2 hαz)
      have ht_pos : 0 < t := ht.1
      positivity
  have hG0 : G 0 = 0 := by
    dsimp [G]
    rw [zero_pow (Nat.succ_ne_zero (ℓ + 1)), zero_mul]
  have hG_pos : 0 < G α := by
    rw [← hG0]
    exact hG_mono (left_mem_Icc.mpr hα0.le) (right_mem_Icc.mpr hα0.le) hα0
  dsimp [G] at hG_pos
  have hpow_pos : 0 < α ^ (ℓ + 2) := by positivity
  exact pos_of_mul_pos_right hG_pos hpow_pos.le

private def lommelH (ℓ : ℕ) (α : ℝ) : ℝ :=
  (α ^ 3 / 2) * ((sphericalBesselJ ℓ α) ^ 2 + (sphericalBesselJ (ℓ + 1) α) ^ 2) -
    ((2 * (ℓ : ℝ) + 3) / 2) * α ^ 2 * sphericalBesselJ ℓ α * sphericalBesselJ (ℓ + 1) α

private lemma lommelH_hasDerivAt (ℓ : ℕ) {α : ℝ} (hα : α ≠ 0) :
    HasDerivAt (lommelH ℓ) (α ^ 2 * (sphericalBesselJ (ℓ + 1) α) ^ 2) α := by
  have hj0 := sphericalBesselJ_hasDerivAt_ne_zero ℓ hα
  have hj1 := sphericalBesselJ_succ_hasDerivAt_ne_zero ℓ hα
  have hsq0 : HasDerivAt (fun t => (sphericalBesselJ ℓ t) ^ 2)
      (2 * sphericalBesselJ ℓ α *
        (((ℓ : ℝ) / α) * sphericalBesselJ ℓ α - sphericalBesselJ (ℓ + 1) α)) α := by
    have h := hj0.mul hj0
    have heq : sphericalBesselJ ℓ * sphericalBesselJ ℓ =
        fun t => (sphericalBesselJ ℓ t) ^ 2 := by
      ext t; simp only [Pi.mul_apply]; ring
    rw [heq] at h
    exact h.congr_deriv (by ring)
  have hsq1 : HasDerivAt (fun t => (sphericalBesselJ (ℓ + 1) t) ^ 2)
      (2 * sphericalBesselJ (ℓ + 1) α *
        (sphericalBesselJ ℓ α - (((ℓ : ℝ) + 2) / α) * sphericalBesselJ (ℓ + 1) α)) α := by
    have h := hj1.mul hj1
    have heq : sphericalBesselJ (ℓ + 1) * sphericalBesselJ (ℓ + 1) =
        fun t => (sphericalBesselJ (ℓ + 1) t) ^ 2 := by
      ext t; simp only [Pi.mul_apply]; ring
    rw [heq] at h
    exact h.congr_deriv (by ring)
  have ha3 : HasDerivAt (fun t : ℝ => t ^ 3 / 2) (3 * α ^ 2 / 2) α := by
    refine ((hasDerivAt_pow 3 α).div_const 2).congr_deriv ?_
    norm_num
  have ha2 : HasDerivAt (fun t : ℝ => ((2 * (ℓ : ℝ) + 3) / 2) * t ^ 2)
      (((2 * (ℓ : ℝ) + 3) / 2) * (2 * α)) α := by
    refine ((hasDerivAt_pow 2 α).const_mul ((2 * (ℓ : ℝ) + 3) / 2)).congr_deriv ?_
    norm_num
  have hterm1 := ha3.mul (hsq0.add hsq1)
  have hterm2 := (ha2.mul hj0).mul hj1
  have hsub := hterm1.sub hterm2
  have hfun : (fun t : ℝ => t ^ 3 / 2) *
      ((fun t => (sphericalBesselJ ℓ t) ^ 2) + fun t => (sphericalBesselJ (ℓ + 1) t) ^ 2) -
      (fun t : ℝ => ((2 * (ℓ : ℝ) + 3) / 2) * t ^ 2) * sphericalBesselJ ℓ *
        sphericalBesselJ (ℓ + 1) = lommelH ℓ := by
    ext t
    simp only [lommelH, Pi.sub_apply, Pi.mul_apply, Pi.add_apply]
  rw [hfun] at hsub
  refine hsub.congr_deriv ?_
  simp only [Pi.add_apply, Pi.mul_apply]
  field_simp <;> ring

private lemma lommelH_pos (ℓ : ℕ) {α : ℝ}
    (hα0 : 0 < α) (hαz : α < sphericalBesselFirstZero ℓ) :
    0 < lommelH ℓ α := by
  have hH_cont : Continuous (lommelH ℓ) := by
    unfold lommelH
    have hj0 := sphericalBesselJ_continuous ℓ
    have hj1 := sphericalBesselJ_continuous (ℓ + 1)
    exact (((continuous_pow 3).div_const 2).mul ((hj0.pow 2).add (hj1.pow 2))).sub
      (((continuous_const.mul (continuous_pow 2)).mul hj0).mul hj1)
  have hH_mono : StrictMonoOn (lommelH ℓ) (Set.Icc 0 α) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 α) hH_cont.continuousOn ?_
    intro t ht
    rw [interior_Icc] at ht
    rw [(lommelH_hasDerivAt ℓ (ne_of_gt ht.1)).deriv]
    have hj1_pos : 0 < sphericalBesselJ (ℓ + 1) t :=
      sphericalBesselJ_succ_pos_of_le_firstZero ℓ ht.1 (lt_trans ht.2 hαz).le
    have ht_pos : 0 < t := ht.1
    positivity
  have hH0 : lommelH ℓ 0 = 0 := by
    unfold lommelH
    simp
  rw [← hH0]
  exact hH_mono (left_mem_Icc.mpr hα0.le) (right_mem_Icc.mpr hα0.le) hα0

lemma sphericalBesselF_strictMono (ℓ : ℕ) :
    StrictMonoOn
      (fun α : ℝ => (2 * (ℓ : ℝ) + 3) * sphericalBesselJ (ℓ + 1) α / (α * sphericalBesselJ ℓ α))
      (Set.Ioo 0 (sphericalBesselFirstZero ℓ)) := by
  let F : ℝ → ℝ := fun α =>
    (2 * (ℓ : ℝ) + 3) * sphericalBesselJ (ℓ + 1) α / (α * sphericalBesselJ ℓ α)
  have hF_deriv : ∀ α ∈ Set.Ioo 0 (sphericalBesselFirstZero ℓ),
      HasDerivAt F
        ((2 * (ℓ : ℝ) + 3) * (2 * lommelH ℓ α) / (α ^ 4 * (sphericalBesselJ ℓ α) ^ 2)) α := by
    intro α hα
    have hα_ne : α ≠ 0 := ne_of_gt hα.1
    have hj0_pos : 0 < sphericalBesselJ ℓ α :=
      (sphericalBesselFirstZero_spec ℓ).2.2 α hα.1 hα.2
    have hj0_ne : sphericalBesselJ ℓ α ≠ 0 := ne_of_gt hj0_pos
    have hden_ne : α * sphericalBesselJ ℓ α ≠ 0 := mul_ne_zero hα_ne hj0_ne
    have hnum := (sphericalBesselJ_succ_hasDerivAt_ne_zero ℓ hα_ne).const_mul (2 * (ℓ : ℝ) + 3)
    have hden := (hasDerivAt_id α).mul (sphericalBesselJ_hasDerivAt_ne_zero ℓ hα_ne)
    refine (hnum.div hden hden_ne).congr_deriv ?_
    simp only [Pi.mul_apply, id_eq, lommelH]
    field_simp <;> ring
  change StrictMonoOn F (Set.Ioo 0 (sphericalBesselFirstZero ℓ))
  refine strictMonoOn_of_deriv_pos (convex_Ioo 0 (sphericalBesselFirstZero ℓ)) ?_ ?_
  · exact fun α hα => (hF_deriv α hα).continuousAt.continuousWithinAt
  · intro α hα
    rw [isOpen_Ioo.interior_eq] at hα
    rw [(hF_deriv α hα).deriv]
    have hH_pos : 0 < lommelH ℓ α := lommelH_pos ℓ hα.1 hα.2
    have hj0_pos : 0 < sphericalBesselJ ℓ α :=
      (sphericalBesselFirstZero_spec ℓ).2.2 α hα.1 hα.2
    have hα_pos : 0 < α := hα.1
    positivity

lemma sphericalBesselF_tendsto_zero (ℓ : ℕ) :
    Tendsto
      (fun α : ℝ => (2 * (ℓ : ℝ) + 3) * sphericalBesselJ (ℓ + 1) α / (α * sphericalBesselJ ℓ α))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
  let H : ℝ → ℝ := fun α =>
    (2 * (ℓ : ℝ) + 3) * sphericalBesselG (ℓ + 1) α / sphericalBesselG ℓ α
  have hG0_ne : sphericalBesselG ℓ 0 ≠ 0 := ne_of_gt (sphericalBesselG_zero_pos ℓ)
  have hH0 : H 0 = 1 := by
    dsimp [H]
    rw [sphericalBesselG_zero, sphericalBesselG_zero, doubleFactOdd_succ]
    push_cast
    have hd : (doubleFactOdd ℓ : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr (doubleFactOdd_pos ℓ))
    have h3 : 2 * (ℓ : ℝ) + 3 ≠ 0 := by positivity
    field_simp <;> ring
  have hH_cont : ContinuousAt H 0 :=
    (continuousAt_const.mul (sphericalBesselG_continuous (ℓ + 1)).continuousAt).div
      (sphericalBesselG_continuous ℓ).continuousAt hG0_ne
  have hH_tend : Tendsto H (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
    rw [← hH0]
    exact hH_cont.tendsto.mono_left nhdsWithin_le_nhds
  refine hH_tend.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with α hα
  exact (sphericalBesselF_eq_G ℓ (ne_of_gt hα)).symm

lemma sphericalBesselF_tendsto_top (ℓ : ℕ) :
    Tendsto
      (fun α : ℝ => (2 * (ℓ : ℝ) + 3) * sphericalBesselJ (ℓ + 1) α / (α * sphericalBesselJ ℓ α))
      (nhdsWithin (sphericalBesselFirstZero ℓ) (Set.Iio (sphericalBesselFirstZero ℓ))) atTop := by
  let z : ℝ := sphericalBesselFirstZero ℓ
  have hz_pos : 0 < z := (sphericalBesselFirstZero_spec ℓ).1
  have hj0_z : sphericalBesselJ ℓ z = 0 := (sphericalBesselFirstZero_spec ℓ).2.1
  have hj1_z_pos : 0 < sphericalBesselJ (ℓ + 1) z :=
    sphericalBesselJ_succ_pos_of_le_firstZero ℓ hz_pos le_rfl
  let num : ℝ → ℝ := fun α => (2 * (ℓ : ℝ) + 3) * sphericalBesselJ (ℓ + 1) α
  let den : ℝ → ℝ := fun α => α * sphericalBesselJ ℓ α
  have hnum_cont : Continuous num := continuous_const.mul (sphericalBesselJ_continuous (ℓ + 1))
  have hden_cont : Continuous den := continuous_id.mul (sphericalBesselJ_continuous ℓ)
  have hnum_z_pos : 0 < num z := by dsimp [num]; positivity
  have hden_z : den z = 0 := by dsimp [den]; rw [hj0_z, mul_zero]
  have hIoo_mem : Set.Ioo (0 : ℝ) z ∈ nhdsWithin z (Set.Iio z) :=
    mem_nhdsWithin.mpr ⟨Set.Ioi 0, isOpen_Ioi, hz_pos, fun x hx => ⟨hx.1, hx.2⟩⟩
  rw [Filter.tendsto_atTop]
  intro M
  let K : ℝ := max M 1
  have hK_pos : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
  have hMK : M ≤ K := le_max_left M 1
  have hnum_ev : ∀ᶠ α in nhdsWithin z (Set.Iio z), num z / 2 < num α := by
    have hlt : num z / 2 < num z := by linarith
    exact (hnum_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).eventually
      (lt_mem_nhds hlt)
  have hden_ev : ∀ᶠ α in nhdsWithin z (Set.Iio z), den α < num z / (2 * K) := by
    have hlt : den z < num z / (2 * K) := by rw [hden_z]; positivity
    exact (hden_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).eventually
      (gt_mem_nhds hlt)
  filter_upwards [hIoo_mem, hnum_ev, hden_ev] with α hα hnum_lt hden_lt
  have hden_pos : 0 < den α :=
    mul_pos hα.1 ((sphericalBesselFirstZero_spec ℓ).2.2 α hα.1 hα.2)
  change M ≤ num α / den α
  rw [le_div_iff₀ hden_pos]
  have h1 : M * den α ≤ K * den α := mul_le_mul_of_nonneg_right hMK hden_pos.le
  have h2 : K * den α ≤ K * (num z / (2 * K)) :=
    mul_le_mul_of_nonneg_left hden_lt.le hK_pos.le
  have h3 : K * (num z / (2 * K)) = num z / 2 := by
    have hK_ne : K ≠ 0 := ne_of_gt hK_pos
    field_simp <;> ring
  linarith

/-- Internal interface bundling the verified spherical Bessel properties proved in this file. -/
structure SphericalBesselDLMF where
  j : ℕ → ℝ → ℝ
  firstZero : ℕ → ℝ
  hfirstZero_pos : ∀ ℓ : ℕ, 0 < firstZero ℓ
  hj_cont : ∀ ℓ : ℕ, Continuous (j ℓ)
  hj_pos_below : ∀ (ℓ : ℕ) (α : ℝ), 0 < α → α < firstZero ℓ → 0 < j ℓ α
  hj_at_zero : ∀ ℓ : ℕ, j ℓ (firstZero ℓ) = 0
  hno_common_zero : ∀ (ℓ : ℕ) (α : ℝ), 0 < α → j ℓ α = 0 → j (ℓ + 1) α ≠ 0
  hmoment_int : ∀ (ℓ : ℕ) (α : ℝ), 0 < α →
    (∫ ρ in Set.Ioo (0 : ℝ) 1, ρ ^ (ℓ + 2) * j ℓ (α * ρ)) = j (ℓ + 1) α / α
  hF_asymptotic : ∀ ℓ : ℕ,
    Tendsto (fun α : ℝ => ((2 * (ℓ : ℝ) + 3) * j (ℓ + 1) α / (α * j ℓ α) - 1) / α ^ 2)
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (1 / ((2 * (ℓ : ℝ) + 3) * (2 * (ℓ : ℝ) + 5))))
  hF_strictMono : ∀ ℓ : ℕ,
    StrictMonoOn (fun α : ℝ => (2 * (ℓ : ℝ) + 3) * j (ℓ + 1) α / (α * j ℓ α))
      (Set.Ioo 0 (firstZero ℓ))
  hF_tendsto_zero : ∀ ℓ : ℕ,
    Tendsto (fun α : ℝ => (2 * (ℓ : ℝ) + 3) * j (ℓ + 1) α / (α * j ℓ α))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 1)
  hF_tendsto_top : ∀ ℓ : ℕ,
    Tendsto (fun α : ℝ => (2 * (ℓ : ℝ) + 3) * j (ℓ + 1) α / (α * j ℓ α))
      (nhdsWithin (firstZero ℓ) (Set.Iio (firstZero ℓ))) atTop

/-- Concrete zero-assumption witness of `SphericalBesselDLMF` constructed purely from the
power series of `sphericalBesselJ`. -/
def concreteSphericalBessel : SphericalBesselDLMF where
  j := sphericalBesselJ
  firstZero := sphericalBesselFirstZero
  hfirstZero_pos := fun ℓ => (sphericalBesselFirstZero_spec ℓ).1
  hj_cont := sphericalBesselJ_continuous
  hj_pos_below := fun ℓ _ h0 h1 => (sphericalBesselFirstZero_spec ℓ).2.2 _ h0 h1
  hj_at_zero := fun ℓ => (sphericalBesselFirstZero_spec ℓ).2.1
  hno_common_zero := fun ℓ _ hα h0 => sphericalBesselJ_no_common_zero ℓ hα h0
  hmoment_int := fun ℓ _ hα => sphericalBesselJ_moment_int ℓ hα
  hF_asymptotic := sphericalBesselF_asymptotic
  hF_strictMono := sphericalBesselF_strictMono
  hF_tendsto_zero := sphericalBesselF_tendsto_zero
  hF_tendsto_top := sphericalBesselF_tendsto_top

end PolymerGelSwelling

end
