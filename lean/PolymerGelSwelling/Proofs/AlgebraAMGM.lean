-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PolymerGelSwelling.Defs
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic

/-!
# Algebraic, Matrix AM–GM, Möbius, and Conformal-Killing Identities

Core self-contained finite-dimensional and smooth calculus identities used across
Theorems 1, 2, 4, Corollary 1, and Theorem 5:
1. 3×3 matrix AM–GM: `D_iso F = |F|_F² - 3 (det F)^{2/3} ≥ 0` for `det F > 0`,
   with equality iff `F = (det F)^{1/3} R` for some `R ∈ SO(3)`.
2. Exact Flory–Rehner split: `W_FR(F) - (μ/v_s)(det F - 1) = (G/2) D_iso(F) + Ψ_iso(det F)`.
3. Exact Jacobian matrix and determinant of the 3D sphere-inversion Möbius map:
   `det ∇(y₀ + c O (X - X₀)/|X - X₀|²) = c³ / |X - X₀|⁶` and `D_iso = 0`.
4. Exact differentiation of the Conformal-Killing trial field `ckTrialField K c₀ c`:
   `ε_D(v₁) = 0` and `∇·v₁ = (c₀ + c · x) / K`.
5. Exact Conformal-Killing quadratic norm identity `|2(b·x)x - |x|² b|² = |x|⁴ |b|²`
   and algebraic unique continuation of 10-parameter Conformal-Killing fields on `ℝ³`.
-/

@[expose] public section

noncomputable section

namespace PolymerGelSwelling

open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal RealInnerProductSpace BigOperators

/-- Pointwise Flory–Rehner structural decomposition (Eq. `eq:WFR_split`):
`W_FR(F) - (μ / v_s) (det F - 1) = (G / 2) D_iso(F) + Ψ_iso(det F; μ, G, χ)`. -/
theorem W_FR_eq_dist_add_Psi_iso (kBT v_s G χ α f_ion μ : ℝ) (F : M3) :
    W_FR kBT v_s G χ α f_ion F - (μ / v_s) * (F.det - 1) =
      (G / 2) * D_iso F + Psi_iso kBT v_s G χ α f_ion μ F.det := by
  unfold W_FR D_iso Psi_iso
  ring

/-- Pointwise Flory–Rehner split into trace and non-trace volumetric potential `Φ` (Step 4.3):
`W_FR(F) = (G / 2) (|F|_F² - 3) + Φ(det F)` when `kBT > 0` and `v_s > 0`. -/
theorem W_FR_eq_trace_add_Phi {kBT v_s G χ α f_ion : ℝ} (hkBT : kBT ≠ 0) (hvs : v_s ≠ 0) (F : M3) :
    W_FR kBT v_s G χ α f_ion F =
      (G / 2) * (frobNormSq F - 3) + Phi kBT v_s (a_eff kBT v_s G α f_ion) χ F.det := by
  unfold W_FR Phi a_eff
  field_simp [hkBT, hvs]
  ring

/-- Frobenius norm squared of `c • R` for any orthogonal matrix `Rᵀ R = 1` equals `3 c²`. -/
theorem frobNormSq_smul_orthogonal {R : M3} (hR : R.transpose * R = 1) (c : ℝ) :
    frobNormSq (c • R) = 3 * c ^ 2 := by
  have htr : (R.transpose * R).trace = 3 := by
    rw [hR]
    simp [Matrix.trace]
  have hfrob : frobNormSq R = (R.transpose * R).trace := by
    unfold frobNormSq
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  have hscale : frobNormSq (c • R) = c ^ 2 * frobNormSq R := by
    unfold frobNormSq
    simp only [Matrix.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]
  rw [hscale, hfrob, htr]
  ring

/-- `D_iso (c • R) = 0` for any `c > 0` and `R ∈ SO(3)`. -/
theorem D_iso_smul_SO3 {R : M3} (hR : IsSO3 R) {c : ℝ} (hc : 0 < c) :
    D_iso (c • R) = 0 := by
  unfold D_iso
  rw [frobNormSq_smul_orthogonal hR.1 c]
  have hdet : (c • R).det = c ^ 3 := by
    rw [Matrix.det_smul, Fintype.card_fin, hR.2, mul_one]
  rw [hdet]
  have hrpow : (c ^ (3 : ℕ)) ^ ((2 : ℝ) / 3) = c ^ 2 := by
    rw [← Real.rpow_natCast c 3, ← Real.rpow_mul hc.le]
    norm_num
  rw [hrpow]
  ring

/-- Algebraic 3-variable AM–GM identity (Step 2.1):
for `u₁, u₂, u₃ ≥ 0`, `u₁⁶ + u₂⁶ + u₃⁶ - 3 u₁² u₂² u₃² =
½ (u₁² + u₂² + u₃²) ((u₁² - u₂²)² + (u₂² - u₃²)² + (u₃² - u₁²)²)`. -/
theorem three_var_amgm_identity (u₁ u₂ u₃ : ℝ) :
    u₁ ^ 6 + u₂ ^ 6 + u₃ ^ 6 - 3 * (u₁ * u₂ * u₃) ^ 2 =
      (1 / 2 : ℝ) * (u₁ ^ 2 + u₂ ^ 2 + u₃ ^ 2) *
        ((u₁ ^ 2 - u₂ ^ 2) ^ 2 + (u₂ ^ 2 - u₃ ^ 2) ^ 2 + (u₃ ^ 2 - u₁ ^ 2) ^ 2) := by
  ring

private lemma dot3 (x y : E3) :
    inner ℝ x y = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  change y 0 * x 0 + y 1 * x 1 + y 2 * x 2 = _
  ring

private lemma cross3_lagrange (x y : E3) :
    ‖x‖ ^ 2 * ‖y‖ ^ 2 = (inner ℝ x y) ^ 2 + ‖cross3 x y‖ ^ 2 := by
  simp only [← real_inner_self_eq_norm_sq, dot3]
  simp [cross3] <;> ring

private lemma cross3_cyclic (x y z : E3) :
    inner ℝ x (cross3 y z) = inner ℝ y (cross3 z x) := by
  simp [dot3, cross3] <;> ring

private lemma triple_bound (x y z : E3) :
    (inner ℝ x (cross3 y z)) ^ 2 + ‖x‖ ^ 2 * (inner ℝ y z) ^ 2 ≤
      ‖x‖ ^ 2 * ‖y‖ ^ 2 * ‖z‖ ^ 2 := by
  rw [mul_assoc (‖x‖ ^ 2), cross3_lagrange y z, mul_add,
    cross3_lagrange x (cross3 y z)]
  linarith [sq_nonneg ‖cross3 x (cross3 y z)‖]

private lemma triple_eq_orthogonal {x y z : E3} {t : ℝ} (ht : 0 < t)
    (hx : ‖x‖ ^ 2 = t) (hy : ‖y‖ ^ 2 = t) (hz : ‖z‖ ^ 2 = t)
    (hv : (inner ℝ x (cross3 y z)) ^ 2 = t ^ 3) :
    inner ℝ y z = 0 := by
  have h := triple_bound x y z
  rw [hx, hy, hz, hv] at h
  have hle : t * (inner ℝ y z) ^ 2 ≤ 0 := by
    nlinarith only [h]
  by_contra hn
  exact (not_lt_of_ge hle) (mul_pos ht (sq_pos_of_ne_zero hn))

private lemma scalar_amgm_rigidity {a b c t : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (ht : 0 < t)
    (hp : t ^ 3 ≤ a * b * c) (hs : a + b + c ≤ 3 * t) :
    a = t := by
  have h₁ : 0 ≤ (3 * t - a - (b + c)) * (3 * t - a + (b + c)) :=
    mul_nonneg (by linarith) (by linarith)
  have h₂ := mul_nonneg ha (add_nonneg h₁ (sq_nonneg (b - c)))
  by_contra hn
  have h₃ := mul_pos (show 0 < 4 * t - a by linarith)
    (sq_pos_of_ne_zero (sub_ne_zero.mpr hn))
  nlinarith only [hp, h₂, h₃]

private def column3 (F : M3) (j : Fin 3) : E3 :=
  WithLp.toLp 2 (fun i => F i j)

private lemma column3_det (F : M3) :
    inner ℝ (column3 F 0) (cross3 (column3 F 1) (column3 F 2)) = F.det := by
  rw [Matrix.det_fin_three]
  simp [dot3, column3, cross3] <;> ring

private lemma column3_frob (F : M3) :
    frobNormSq F =
      ‖column3 F 0‖ ^ 2 + ‖column3 F 1‖ ^ 2 + ‖column3 F 2‖ ^ 2 := by
  simp only [← real_inner_self_eq_norm_sq, dot3]
  simp [frobNormSq, column3, Fin.sum_univ_three] <;> ring

private lemma column3_gram (F : M3) (i j : Fin 3) :
    (F.transpose * F) i j = inner ℝ (column3 F i) (column3 F j) := by
  simp [Matrix.mul_apply, Fin.sum_univ_three, dot3, column3]

private lemma gram_of_columns (F : M3) (t : ℝ)
    (h₀ : ‖column3 F 0‖ ^ 2 = t)
    (h₁ : ‖column3 F 1‖ ^ 2 = t)
    (h₂ : ‖column3 F 2‖ ^ 2 = t)
    (h₀₁ : inner ℝ (column3 F 0) (column3 F 1) = 0)
    (h₁₂ : inner ℝ (column3 F 1) (column3 F 2) = 0)
    (h₂₀ : inner ℝ (column3 F 2) (column3 F 0) = 0) :
    F.transpose * F = t • (1 : M3) := by
  have h₁₀ : inner ℝ (column3 F 1) (column3 F 0) = 0 := by
    rw [real_inner_comm]
    exact h₀₁
  have h₂₁ : inner ℝ (column3 F 2) (column3 F 1) = 0 := by
    rw [real_inner_comm]
    exact h₁₂
  have h₀₂ : inner ℝ (column3 F 0) (column3 F 2) = 0 := by
    rw [real_inner_comm]
    exact h₂₀
  ext i j
  rw [column3_gram]
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.one_apply, real_inner_self_eq_norm_sq,
      h₀, h₁, h₂, h₀₁, h₁₂, h₂₀, h₁₀, h₂₁, h₀₂]

private lemma gram_of_small_frob {F : M3} {t : ℝ} (ht : 0 < t)
    (hvol : F.det ^ 2 = t ^ 3) (hs : frobNormSq F ≤ 3 * t) :
    F.transpose * F = t • (1 : M3) := by
  let x := column3 F 0
  let y := column3 F 1
  let z := column3 F 2
  have hv : (inner ℝ x (cross3 y z)) ^ 2 = t ^ 3 := by
    rw [show inner ℝ x (cross3 y z) = F.det from column3_det F, hvol]
  have hs' : ‖x‖ ^ 2 + ‖y‖ ^ 2 + ‖z‖ ^ 2 ≤ 3 * t := by
    rw [column3_frob] at hs
    exact hs
  have hp : t ^ 3 ≤ ‖x‖ ^ 2 * ‖y‖ ^ 2 * ‖z‖ ^ 2 := by
    have h := triple_bound x y z
    rw [hv] at h
    exact le_trans (le_add_of_nonneg_right
      (mul_nonneg (sq_nonneg ‖x‖) (sq_nonneg (inner ℝ y z)))) h
  have hx : ‖x‖ ^ 2 = t :=
    scalar_amgm_rigidity (sq_nonneg _) (sq_nonneg _) (sq_nonneg _) ht hp hs'
  have hy : ‖y‖ ^ 2 = t :=
    scalar_amgm_rigidity (a := ‖y‖ ^ 2) (b := ‖z‖ ^ 2) (c := ‖x‖ ^ 2)
      (sq_nonneg _) (sq_nonneg _) (sq_nonneg _) ht
      (by nlinarith only [hp]) (by linarith only [hs'])
  have hz : ‖z‖ ^ 2 = t :=
    scalar_amgm_rigidity (a := ‖z‖ ^ 2) (b := ‖x‖ ^ 2) (c := ‖y‖ ^ 2)
      (sq_nonneg _) (sq_nonneg _) (sq_nonneg _) ht
      (by nlinarith only [hp]) (by linarith only [hs'])
  have hv' : (inner ℝ y (cross3 z x)) ^ 2 = t ^ 3 := by
    rw [← cross3_cyclic x y z, hv]
  have hv'' : (inner ℝ z (cross3 x y)) ^ 2 = t ^ 3 := by
    rw [← cross3_cyclic y z x, hv']
  exact gram_of_columns F t hx hy hz
    (triple_eq_orthogonal ht hz hx hy hv'')
    (triple_eq_orthogonal ht hx hy hz hv)
    (triple_eq_orthogonal ht hy hz hx hv')

private lemma D_iso_rigidity {F : M3} (hdet : 0 < F.det) (h : D_iso F ≤ 0) :
    ∃ R : M3, IsSO3 R ∧ F = (F.det) ^ ((1 : ℝ) / 3) • R := by
  let s : ℝ := F.det ^ ((1 : ℝ) / 3)
  have hs : 0 < s := Real.rpow_pos_of_pos hdet _
  have hs₃ : s ^ 3 = F.det := by
    dsimp [s]
    rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul hdet.le]
    norm_num
  have hs₂ : F.det ^ ((2 : ℝ) / 3) = s ^ 2 := by
    dsimp [s]
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hdet.le]
    norm_num
  have hv : F.det ^ 2 = (s ^ 2) ^ 3 := by
    calc
      F.det ^ 2 = (s ^ 3) ^ 2 := by rw [hs₃]
      _ = (s ^ 2) ^ 3 := by ring
  have hf : frobNormSq F ≤ 3 * s ^ 2 := by
    unfold D_iso at h
    rw [hs₂] at h
    linarith
  have hg := gram_of_small_frob (sq_pos_of_pos hs) hv hf
  refine ⟨s⁻¹ • F, ⟨?_, ?_⟩, ?_⟩
  · have he : (s⁻¹ • F).transpose = s⁻¹ • F.transpose := rfl
    have hc : s⁻¹ * s⁻¹ * s ^ 2 = 1 := by
      field_simp
    rw [he, smul_mul_assoc, mul_smul_comm, hg, smul_smul, smul_smul,
      hc, one_smul]
  · rw [Matrix.det_smul, Fintype.card_fin, inv_pow, hs₃,
      inv_mul_cancel₀ hdet.ne']
  · change F = s • (s⁻¹ • F)
    rw [smul_smul, mul_inv_cancel₀ hs.ne', one_smul]

/-- Pointwise 3×3 matrix AM–GM (Step 2.1):
for any `F : M3` with `det F > 0`, `D_iso F = |F|_F² - 3 (det F)^{2/3} ≥ 0`. -/
theorem D_iso_nonneg {F : M3} (hdet : 0 < F.det) :
    0 ≤ D_iso F := by
  by_contra! h
  obtain ⟨R, hR, he⟩ := D_iso_rigidity hdet h.le
  have hz := (congrArg D_iso he).trans
    (D_iso_smul_SO3 hR (Real.rpow_pos_of_pos hdet _))
  exact h.ne hz

/-- Exact equality characterization for 3×3 matrix AM–GM (Step 2.1):
for `F : M3` with `det F > 0`, `D_iso F = 0` iff `∃ R ∈ SO(3), F = (det F)^{1/3} • R`. -/
theorem D_iso_eq_zero_iff {F : M3} (hdet : 0 < F.det) :
    D_iso F = 0 ↔ ∃ R : M3, IsSO3 R ∧ F = (F.det) ^ ((1 : ℝ) / 3) • R := by
  constructor
  · intro h
    exact D_iso_rigidity hdet h.le
  · rintro ⟨R, hR, he⟩
    exact (congrArg D_iso he).trans
      (D_iso_smul_SO3 hR (Real.rpow_pos_of_pos hdet _))

private lemma matVecMul_entry (A : M3) (v : E3) (i : Fin 3) :
    matVecMul A v i = ∑ j : Fin 3, A i j * v j := by
  rfl

private lemma matVecMul_basis (A : M3) (i j : Fin 3) :
    matVecMul A (EuclideanSpace.single j 1) i = A i j := by
  simp [matVecMul_entry, mul_ite]

private lemma basis_entry (i j : Fin 3) :
    (EuclideanSpace.single j (1 : ℝ) : E3) i = (1 : M3) i j := by
  simp [Matrix.one_apply, eq_comm]

private lemma dot_basis (x : E3) (j : Fin 3) :
    inner ℝ x (EuclideanSpace.single j 1) = x j := by
  fin_cases j <;> simp [dot3]

private lemma matVecMul_mul (A B : M3) (v : E3) :
    matVecMul A (matVecMul B v) = matVecMul (A * B) v := by
  ext i
  simp [matVecMul_entry, Matrix.mul_apply, Fin.sum_univ_three] <;> ring

private def matVecMulCLM (A : M3) : E3 →L[ℝ] E3 :=
  LinearMap.toContinuousLinearMap
    ({ toFun := matVecMul A
       map_add' := by
         intro x y
         ext i
         simp [matVecMul_entry, Fin.sum_univ_three] <;> ring
       map_smul' := by
         intro r x
         ext i
         simp [matVecMul_entry, Fin.sum_univ_three] <;> ring } : E3 →ₗ[ℝ] E3)

private lemma matVecMul_smul (A : M3) (r : ℝ) (v : E3) :
    matVecMul A (r • v) = r • matVecMul A v := by
  exact (matVecMulCLM A).map_smul r v

private def cross3CLM (w : E3) : E3 →L[ℝ] E3 :=
  LinearMap.toContinuousLinearMap
    ({ toFun := cross3 w
       map_add' := by
         intro x y
         ext i
         fin_cases i <;> simp [cross3] <;> ring
       map_smul' := by
         intro r x
         ext i
         fin_cases i <;> simp [cross3] <;> ring } : E3 →ₗ[ℝ] E3)

private def Jet3 {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (x : E3) (f d : E3 → V) : Prop :=
  ∃ L : E3 →L[ℝ] V, HasFDerivAt f L x ∧ ∀ v : E3, L v = d v

section JetRules

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
variable {x : E3} {f g df dg : E3 → V}

private lemma Jet3.eval (hf : Jet3 x f df) (v : E3) :
    fderiv ℝ f x v = df v := by
  obtain ⟨L, hL, he⟩ := hf
  rw [hL.fderiv]
  exact he v

private lemma jet3_const (x : E3) (a : V) :
    Jet3 x (fun _ => a) (fun _ => 0) := by
  refine ⟨0, ?_, fun _ => rfl⟩
  apply hasFDerivAt_const

private lemma Jet3.add (hf : Jet3 x f df) (hg : Jet3 x g dg) :
    Jet3 x (fun y => f y + g y) (fun v => df v + dg v) := by
  obtain ⟨L, hL, eL⟩ := hf
  obtain ⟨M, hM, eM⟩ := hg
  refine ⟨_, hL.add hM, fun v => ?_⟩
  simp [eL, eM]

private lemma Jet3.sub (hf : Jet3 x f df) (hg : Jet3 x g dg) :
    Jet3 x (fun y => f y - g y) (fun v => df v - dg v) := by
  obtain ⟨L, hL, eL⟩ := hf
  obtain ⟨M, hM, eM⟩ := hg
  refine ⟨_, hL.sub hM, fun v => ?_⟩
  simp [eL, eM]

private lemma Jet3.scale (hf : Jet3 x f df) (r : ℝ) :
    Jet3 x (fun y => r • f y) (fun v => r • df v) := by
  obtain ⟨L, hL, eL⟩ := hf
  refine ⟨_, hL.const_smul r, fun v => ?_⟩
  simp [eL]

private lemma Jet3.prod {a da : E3 → ℝ} (ha : Jet3 x a da)
    (hf : Jet3 x f df) :
    Jet3 x (fun y => a y • f y)
      (fun v => a x • df v + da v • f x) := by
  obtain ⟨L, hL, eL⟩ := ha
  obtain ⟨M, hM, eM⟩ := hf
  refine ⟨_, hL.smul hM, fun v => ?_⟩
  simp [eL, eM, add_comm]

end JetRules

private lemma jet3_id (x : E3) :
    Jet3 x (fun y => y) (fun v => v) := by
  exact ⟨ContinuousLinearMap.id ℝ E3,
    (ContinuousLinearMap.id ℝ E3).hasFDerivAt, fun _ => rfl⟩

private lemma jet3_dot (x c : E3) :
    Jet3 x (fun y => inner ℝ c y) (fun v => inner ℝ c v) := by
  exact ⟨innerSL ℝ c, (innerSL ℝ c).hasFDerivAt, fun _ => rfl⟩

private lemma jet3_cross (x w : E3) :
    Jet3 x (fun y => cross3 w y) (fun v => cross3 w v) := by
  exact ⟨cross3CLM w, (cross3CLM w).hasFDerivAt, fun _ => rfl⟩

private lemma Jet3.mat {x : E3} {f df : E3 → E3}
    (hf : Jet3 x f df) (A : M3) :
    Jet3 x (fun y => matVecMul A (f y)) (fun v => matVecMul A (df v)) := by
  obtain ⟨L, hL, eL⟩ := hf
  refine ⟨(matVecMulCLM A).comp L, ?_, fun v => ?_⟩
  · exact (matVecMulCLM A).hasFDerivAt.comp x hL
  · change matVecMul A (L v) = matVecMul A (df v)
    rw [eL]

private lemma Jet3.normSq {x : E3} {f df : E3 → E3}
    (hf : Jet3 x f df) :
    Jet3 x (fun y => ‖f y‖ ^ 2)
      (fun v => 2 * inner ℝ (f x) (df v)) := by
  obtain ⟨L, hL, eL⟩ := hf
  refine ⟨_, hL.norm_sq, fun v => ?_⟩
  simp [eL, real_inner_comm, two_mul, two_smul]

private lemma Jet3.inv {x : E3} {f df : E3 → ℝ}
    (hf : Jet3 x f df) (hne : f x ≠ 0) :
    Jet3 x (fun y => (f y)⁻¹)
      (fun v => -((f x) ^ 2)⁻¹ * df v) := by
  obtain ⟨L, hL, eL⟩ := hf
  refine ⟨_, (hasDerivAt_inv hne).comp_hasFDerivAt x hL, fun v => ?_⟩
  simp [eL, div_eq_mul_inv, pow_two, mul_comm, mul_left_comm, mul_assoc] <;> ring

/-- Exact derivative and Jacobian determinant of the 3D similarity map `y₀ + c R X` (`c > 0`, `R ∈ SO(3)`). -/
theorem similarityMap_fderiv_det (y₀ : E3) {c : ℝ} (hc : 0 < c) {R : M3} (hR : IsSO3 R) (X : E3) :
    fderivMatrix (similarityMap y₀ c R) X = c • R ∧
      (fderivMatrix (similarityMap y₀ c R) X).det = c ^ 3 ∧
      D_iso (fderivMatrix (similarityMap y₀ c R) X) = 0 := by
  have hd := (jet3_const X y₀).add (((jet3_id X).mat R).scale c)
  have he : fderivMatrix (similarityMap y₀ c R) X = c • R := by
    ext i j
    unfold fderivMatrix similarityMap
    rw [Matrix.of_apply, hd.eval]
    simp [matVecMul_basis]
  refine ⟨he, ?_, ?_⟩
  · rw [he, Matrix.det_smul, Fintype.card_fin, hR.2, mul_one]
  · rw [he]
    exact D_iso_smul_SO3 hR hc

private def reflection3 (u : E3) : M3 :=
  Matrix.of fun i j => (1 : M3) i j - 2 * u i * u j

set_option maxHeartbeats 800000 in
private lemma reflection3_orthogonal (u : E3) (hu : ‖u‖ = 1) :
    IsO3Neg (reflection3 u) := by
  have hs : u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 = 1 := by
    have h := real_inner_self_eq_norm_sq u
    rw [dot3, hu] at h
    nlinarith only [h]
  constructor
  · have hcol (j : Fin 3) : column3 (reflection3 u) j =
        EuclideanSpace.single j 1 - (2 * u j) • u := by
      ext i
      change (1 : M3) i j - 2 * u i * u j =
        (EuclideanSpace.single j (1 : ℝ) : E3) i - (2 * u j) * u i
      rw [basis_entry]
      ring
    have hsu (k : Fin 3) :
        inner ℝ (EuclideanSpace.single k 1 : E3) u = u k := by
      rw [real_inner_comm, dot_basis]
    ext i j
    have hss : inner ℝ (EuclideanSpace.single i 1 : E3)
        (EuclideanSpace.single j 1) = (1 : M3) i j := by
      rw [real_inner_comm, dot_basis, basis_entry]
    rw [column3_gram, hcol, hcol, inner_sub_left, inner_sub_right,
      inner_sub_right, hss]
    simp only [inner_smul_left, inner_smul_right, RCLike.conj_to_real,
      hsu, dot_basis, real_inner_self_eq_norm_sq, hu]
    ring
  · have he : (reflection3 u).det =
        1 - 2 * (u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2) := by
      rw [Matrix.det_fin_three]
      simp [reflection3, Matrix.one_apply] <;> ring
    rw [he, hs]
    norm_num

private lemma orthogonal_neg_mul {A B : M3} (hA : IsO3Neg A) (hB : IsO3Neg B) :
    IsSO3 (A * B) := by
  constructor
  · rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc A.transpose,
      hA.1, Matrix.one_mul, hB.1]
  · rw [Matrix.det_mul, hA.2, hB.2]
    norm_num

private lemma inversion_column (u : E3) (hu : 0 < ‖u‖) (j : Fin 3) :
    (‖u‖ ^ 2)⁻¹ • (EuclideanSpace.single j 1 : E3) +
      (-((‖u‖ ^ 2) ^ 2)⁻¹ * (2 * inner ℝ u (EuclideanSpace.single j 1))) • u =
    (‖u‖ ^ 2)⁻¹ •
      matVecMul (reflection3 (‖u‖⁻¹ • u)) (EuclideanSpace.single j 1) := by
  ext i
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, matVecMul_basis,
    dot_basis, basis_entry, reflection3, Matrix.of_apply]
  field_simp [hu.ne'] <;> ring

private lemma sphereInversionMap_matrix (y₀ X₀ : E3) (c : ℝ) (O : M3)
    {X : E3} (hX : X ≠ X₀) :
    fderivMatrix (sphereInversionMap y₀ X₀ c O) X =
      (c / ‖X - X₀‖ ^ 2) •
        (O * reflection3 (‖X - X₀‖⁻¹ • (X - X₀))) := by
  have hr : 0 < ‖X - X₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hX)
  have hu := (jet3_id X).sub (jet3_const X X₀)
  have hn : ‖X - X₀‖ ^ 2 ≠ 0 := (sq_pos_of_pos hr).ne'
  have hi := (hu.normSq.inv hn).prod hu
  have hd := (jet3_const X y₀).add ((hi.mat O).scale c)
  ext i j
  unfold fderivMatrix sphereInversionMap
  rw [Matrix.of_apply, hd.eval]
  simp only [zero_add, sub_zero]
  rw [inversion_column (X - X₀) hr j, matVecMul_smul, matVecMul_mul]
  simp [matVecMul_basis, div_eq_mul_inv, mul_assoc]

/-- Exact derivative, Jacobian determinant, and zero distortion of the 3D sphere-inversion
Möbius map `χ(X) = y₀ + c O ((X - X₀)/|X - X₀|²)` for `X ≠ X₀` (`c > 0`, `O ∈ O(3)`, `det O = -1`).
Matches Step 5.3: `∇((X - X₀)/|X - X₀|²) = |X - X₀|⁻² (I - 2 r̂ r̂ᵀ)` with determinant `-|X - X₀|⁻⁶`,
giving `det ∇χ(X) = c³ / |X - X₀|⁶` and `D_iso(∇χ(X)) = 0`. -/
theorem sphereInversionMap_fderiv_det (y₀ X₀ : E3) {c : ℝ} (hc : 0 < c) {O : M3} (hO : IsO3Neg O)
    {X : E3} (hX : X ≠ X₀) :
    (fderivMatrix (sphereInversionMap y₀ X₀ c O) X).det = c ^ 3 / ‖X - X₀‖ ^ 6 ∧
      D_iso (fderivMatrix (sphereInversionMap y₀ X₀ c O) X) = 0 := by
  have hr : 0 < ‖X - X₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hX)
  have hu : ‖‖X - X₀‖⁻¹ • (X - X₀)‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr),
      inv_mul_cancel₀ hr.ne']
  have hR := orthogonal_neg_mul hO (reflection3_orthogonal _ hu)
  rw [sphereInversionMap_matrix y₀ X₀ c O hX]
  constructor
  · rw [Matrix.det_smul, Fintype.card_fin, hR.2, mul_one, div_pow,
      ← pow_mul]
  · exact D_iso_smul_SO3 hR (div_pos hc (sq_pos_of_pos hr))

private lemma affine_orthogonal_injective (y₀ : E3) {c : ℝ} (hc : 0 < c)
    {R : M3} (hR : R.transpose * R = 1) :
    Function.Injective (similarityMap y₀ c R) := by
  intro x y h
  unfold similarityMap at h
  have h₁ := add_left_cancel h
  have h₂ := congrArg (fun v : E3 => c⁻¹ • v) h₁
  simp only [smul_smul, inv_mul_cancel₀ hc.ne', one_smul] at h₂
  have h₃ := congrArg (matVecMul R.transpose) h₂
  rw [matVecMul_mul, matVecMul_mul, hR] at h₃
  simpa [matVecMul] using h₃

/-- Global injectivity of `similarityMap y₀ c R` on `E3` for `c > 0` and `R ∈ SO(3)`. -/
theorem similarityMap_injective (y₀ : E3) {c : ℝ} (hc : 0 < c) {R : M3} (hR : IsSO3 R) :
    Function.Injective (similarityMap y₀ c R) := by
  exact affine_orthogonal_injective y₀ hc hR.1

private lemma inversion_twice (u : E3) (hu : u ≠ 0) :
    (‖(‖u‖ ^ 2)⁻¹ • u‖ ^ 2)⁻¹ • ((‖u‖ ^ 2)⁻¹ • u) = u := by
  have hr := norm_pos_iff.mpr hu
  have hp : 0 < (‖u‖ ^ 2)⁻¹ := inv_pos.mpr (sq_pos_of_pos hr)
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hp, smul_smul]
  have he : (((‖u‖ ^ 2)⁻¹ * ‖u‖) ^ 2)⁻¹ * (‖u‖ ^ 2)⁻¹ = 1 := by
    field_simp [hr.ne'] <;> ring
  rw [he, one_smul]

/-- Global injectivity of `sphereInversionMap y₀ X₀ c O` on `E3 \ {X₀}` for `c > 0` and `O ∈ O(3)`. -/
theorem sphereInversionMap_injOn (y₀ X₀ : E3) {c : ℝ} (hc : 0 < c) {O : M3} (hO : IsO3Neg O) :
    Set.InjOn (sphereInversionMap y₀ X₀ c O) ({X₀}ᶜ) := by
  intro x hx y hy h
  have hx' : x ≠ X₀ := hx
  have hy' : y ≠ X₀ := hy
  have he : (‖x - X₀‖ ^ 2)⁻¹ • (x - X₀) =
      (‖y - X₀‖ ^ 2)⁻¹ • (y - X₀) :=
    affine_orthogonal_injective y₀ hc hO.1 h
  have hi := congrArg (fun u : E3 => (‖u‖ ^ 2)⁻¹ • u) he
  change (‖(‖x - X₀‖ ^ 2)⁻¹ • (x - X₀)‖ ^ 2)⁻¹ •
      ((‖x - X₀‖ ^ 2)⁻¹ • (x - X₀)) =
    (‖(‖y - X₀‖ ^ 2)⁻¹ • (y - X₀)‖ ^ 2)⁻¹ •
      ((‖y - X₀‖ ^ 2)⁻¹ • (y - X₀)) at hi
  rw [inversion_twice _ (sub_ne_zero.mpr hx'),
    inversion_twice _ (sub_ne_zero.mpr hy')] at hi
  exact sub_left_injective hi

private lemma ckTrialField_entry (K c₀ : ℝ) (c x : E3) (i j : Fin 3) :
    fderivMatrix (ckTrialField K c₀ c) x i j =
      ((c₀ + inner ℝ c x) / (3 * K)) * (1 : M3) i j +
        (x i * c j - c i * x j) / (3 * K) := by
  have hid := jet3_id x
  have hd := (hid.scale (c₀ / (3 * K))).add
    ((((jet3_dot x c).prod hid).sub
      ((hid.normSq.scale (1 / 2 : ℝ)).prod (jet3_const x c))).scale
        (1 / (3 * K)))
  simp only [smul_eq_mul] at hd
  unfold fderivMatrix ckTrialField
  rw [Matrix.of_apply, hd.eval]
  by_cases hij : i = j
  · subst j
    simp [dot_basis, Matrix.one_apply, div_eq_mul_inv] <;> ring
  · simp [dot_basis, Matrix.one_apply, hij, Ne.symm hij, div_eq_mul_inv] <;> ring

/-- Exact differentiation of the Conformal-Killing trial field `v₁ = ckTrialField K c₀ c` (Step 1.3):
for `K ≠ 0` and every `x : E3`, `ε_D(∇v₁(x)) = 0` and `∇·v₁(x) = (c₀ + c · x) / K`. -/
theorem ckTrialField_devStrain_and_div {K : ℝ} (hK : K ≠ 0) (c₀ : ℝ) (c x : E3) :
    devStrain (fderivMatrix (ckTrialField K c₀ c) x) = 0 ∧
      divE3 (ckTrialField K c₀ c) x = (1 / K) * (c₀ + inner ℝ c x) := by
  have htr : (fderivMatrix (ckTrialField K c₀ c) x).trace =
      (1 / K) * (c₀ + inner ℝ c x) := by
    simp [Matrix.trace, Matrix.diag, Fin.sum_univ_three, ckTrialField_entry]
    field_simp [hK] <;> ring
  refine ⟨?_, htr⟩
  unfold devStrain symStrain
  rw [htr]
  ext i j
  simp [ckTrialField_entry, Matrix.one_apply, eq_comm]
  field_simp [hK] <;> ring

/-- Exact quadratic Conformal-Killing norm identity (Step 1.6):
`|2 (b · x) x - |x|² b|² = |x|⁴ |b|²` for all `b, x ∈ ℝ³`. -/
theorem ck_quadratic_norm_sq (b x : E3) :
    ‖(2 * inner ℝ b x) • x - (‖x‖ ^ 2) • b‖ ^ 2 = ‖x‖ ^ 4 * ‖b‖ ^ 2 := by
  have hxb : inner ℝ x b = inner ℝ b x := by rw [real_inner_comm]
  rw [← real_inner_self_eq_norm_sq]
  simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
    RCLike.conj_to_real, real_inner_self_eq_norm_sq, hxb]
  ring

private lemma cross3_zero_left (v : E3) : cross3 0 v = 0 := by
  ext i
  fin_cases i <;> simp [cross3]

private lemma cross3_perp (w v : E3) :
    inner ℝ v (cross3 w v) = 0 := by
  simp [dot3, cross3] <;> ring

private lemma cross3_double (w v : E3) :
    cross3 (cross3 w v) w =
      (‖w‖ ^ 2) • v - (inner ℝ w v) • w := by
  rw [← real_inner_self_eq_norm_sq, dot3 w w]
  ext i
  fin_cases i <;> simp [dot3, cross3] <;> ring

private lemma cross3_parallel {w v : E3} (h : cross3 w v = 0) :
    (‖w‖ ^ 2) • v = (inner ℝ w v) • w := by
  have he := cross3_double w v
  rw [h, cross3_zero_left] at he
  exact sub_eq_zero.mp he.symm

private lemma cross3_rigidity (w u v : E3) (hlin : LinearIndependent ℝ ![u, v])
    (hu : cross3 w u = 0) (hv : cross3 w v = 0) :
    w = 0 := by
  by_contra hw
  have hn : ‖w‖ ^ 2 ≠ 0 :=
    (sq_pos_of_pos (norm_pos_iff.mpr hw)).ne'
  have hu' := cross3_parallel hu
  have hv' := cross3_parallel hv
  have hrel :
      (inner ℝ w v * ‖w‖ ^ 2) • u +
        (-(inner ℝ w u * ‖w‖ ^ 2)) • v = 0 := by
    rw [neg_smul, ← sub_eq_add_neg, sub_eq_zero, mul_smul, mul_smul,
      hu', hv', smul_comm]
  let r : Fin 2 → ℝ :=
    ![inner ℝ w v * ‖w‖ ^ 2, -(inner ℝ w u * ‖w‖ ^ 2)]
  have hr : ∑ i : Fin 2, r i • (![u, v] : Fin 2 → E3) i = 0 := by
    simpa [r, Fin.sum_univ_two] using hrel
  have hcoeff := Fintype.linearIndependent_iff.mp hlin r hr
  have hr₀ : r 0 = 0 := by
    first
    | exact hcoeff 0
    | exact congrFun hcoeff 0
  change inner ℝ w v * ‖w‖ ^ 2 = 0 at hr₀
  have hdot := (mul_eq_zero.mp hr₀).resolve_right hn
  rw [hdot, zero_smul] at hv'
  have hvne : v ≠ 0 := hlin.ne_zero (1 : Fin 2)
  exact (smul_ne_zero hn hvne) hv'

private lemma ck_linear_rigidity (w u v : E3) (l : ℝ)
    (hlin : LinearIndependent ℝ ![u, v])
    (hu : cross3 w u + l • u = 0)
    (hv : cross3 w v + l • v = 0) :
    w = 0 ∧ l = 0 := by
  have hune : u ≠ 0 := hlin.ne_zero (0 : Fin 2)
  have he := congrArg (fun z : E3 => inner ℝ u z) hu
  change inner ℝ u (cross3 w u + l • u) = inner ℝ u 0 at he
  rw [inner_add_right, cross3_perp, inner_smul_right,
    real_inner_self_eq_norm_sq, inner_zero_right, zero_add] at he
  have hl : l = 0 :=
    (mul_eq_zero.mp he).resolve_right
      (sq_pos_of_pos (norm_pos_iff.mpr hune)).ne'
  rw [hl, zero_smul, add_zero] at hu hv
  exact ⟨cross3_rigidity w u v hlin hu hv, hl⟩

set_option maxHeartbeats 800000 in
private lemma ck_fderiv_apply (a rot b : E3) (lam : ℝ) (x v : E3) :
    fderiv ℝ (conformalKillingField a rot b lam) x v =
      cross3 (rot + (2 : ℝ) • cross3 b x) v +
        (lam + 2 * inner ℝ b x) • v := by
  have hid := jet3_id x
  have hd := ((((jet3_const x a).add (jet3_cross x rot)).add
    (hid.scale lam)).add (((jet3_dot x b).scale (2 : ℝ)).prod hid)).sub
      (hid.normSq.prod (jet3_const x b))
  simp only [smul_eq_mul] at hd
  unfold conformalKillingField
  rw [hd.eval]
  ext i
  fin_cases i <;> simp [cross3, dot3] <;> ring

set_option maxHeartbeats 1200000 in
private lemma ck_translate (a rot b : E3) (lam : ℝ) (x y : E3) :
    conformalKillingField a rot b lam y =
      conformalKillingField a rot b lam x +
        (cross3 (rot + (2 : ℝ) • cross3 b x) (y - x) +
          (lam + 2 * inner ℝ b x) • (y - x)) +
        ((2 * inner ℝ b (y - x)) • (y - x) - (‖y - x‖ ^ 2) • b) := by
  unfold conformalKillingField
  simp only [← real_inner_self_eq_norm_sq, dot3]
  ext i
  fin_cases i <;> simp [cross3] <;> ring

private lemma ck_quadratic_zero {b x : E3} (hx : x ≠ 0)
    (h : (2 * inner ℝ b x) • x - (‖x‖ ^ 2) • b = 0) :
    b = 0 := by
  have he := ck_quadratic_norm_sq b x
  rw [h, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)] at he
  by_contra hb
  have hx' := norm_pos_iff.mpr hx
  have hb' := norm_pos_iff.mpr hb
  have hp : 0 < ‖x‖ ^ 4 * ‖b‖ ^ 2 := by positivity
  exact hp.ne he

/-- Algebraic unique continuation of 3D Conformal-Killing fields (Step 1.6):
if `v(x) = a + ω × x + λ x + 2(b·x)x - |x|² b` vanishes at `x₀`, has directional derivative `0`
along two linearly independent vectors `τ₁, τ₂` at `x₀`, and vanishes at one distinct point
`x₁ ≠ x₀`, then `a = 0`, `ω = 0`, `b = 0`, and `λ = 0` (so `v ≡ 0`). -/
theorem ck_unique_continuation (a rot b : E3) (lam : ℝ) (x₀ x₁ τ₁ τ₂ : E3)
    (hx_ne : x₁ ≠ x₀)
    (hlin : LinearIndependent ℝ ![τ₁, τ₂])
    (hv0 : conformalKillingField a rot b lam x₀ = 0)
    (hv1 : conformalKillingField a rot b lam x₁ = 0)
    (hd1 : fderiv ℝ (conformalKillingField a rot b lam) x₀ τ₁ = 0)
    (hd2 : fderiv ℝ (conformalKillingField a rot b lam) x₀ τ₂ = 0) :
    a = 0 ∧ rot = 0 ∧ b = 0 ∧ lam = 0 := by
  rw [ck_fderiv_apply] at hd1 hd2
  obtain ⟨hw, hl⟩ := ck_linear_rigidity _ τ₁ τ₂ _ hlin hd1 hd2
  have hq :
      (2 * inner ℝ b (x₁ - x₀)) • (x₁ - x₀) -
        (‖x₁ - x₀‖ ^ 2) • b = 0 := by
    simpa only [hv0, hv1, hw, hl, cross3_zero_left, zero_smul,
      zero_add, add_zero] using (ck_translate a rot b lam x₀ x₁).symm
  have hb := ck_quadratic_zero (sub_ne_zero.mpr hx_ne) hq
  subst b
  simp only [cross3_zero_left, smul_zero, add_zero] at hw
  simp only [inner_zero_left, mul_zero, add_zero] at hl
  subst rot
  subst lam
  have ha : a = 0 := by
    simpa [conformalKillingField, cross3_zero_left] using hv0
  exact ⟨ha, rfl, rfl, rfl⟩

end PolymerGelSwelling

end
