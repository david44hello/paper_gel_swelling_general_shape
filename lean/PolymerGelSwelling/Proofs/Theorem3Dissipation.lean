-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PolymerGelSwelling.Defs
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic

/-!
# Theorem 3: Finite-Strain Space-Time Darcy Dissipation Floor and
# Inverted Isoperimetric Actuator Power Limit

Formalizes Section 5 (Theorem 3):
- **Piola pullback identity (Step 3.1):** `(η_s / κ) |q|² J = Q · M_ref⁻¹ Q` where `Q = J F⁻¹ q`
  and `M_ref⁻¹ = (η_s / (J κ)) (Fᵀ F)`.
- **Part (1):** Exact space-time Cauchy–Schwarz dissipation floor
  `(∫_{Ω₀} w₀ (J₁ - J₀))² ≤ D_ref[0, T] * ∫_0^T ∫_{Ω₀} ∇w₀ · M_ref ∇w₀`,
  and `D_ref[0, T] = 0` forces `Q = 0` a.e.
- **Part (2):** Torsional-rigidity `1/T` speed limit
  `D_ref[0, T] ≥ (ΔJ)² T(Ω₀, Γ_perm) / (M_max T) = (ΔV_s)² / (V₀² M_max T) * T(Ω₀, Γ_perm)`
  with complete iff equality characterization for both `ΔJ = 0` and `ΔJ ≠ 0`.
- **Part (3):** Finite-time power–efficiency envelope `η(T) ≤ η_qs - τ_geom / T`,
  `W_out / T ≤ P_max(Ω₀) = E_mix η_qs² / (4 τ_geom)` maximized at `T* = 2 τ_geom / η_qs`
  with `η(T*) ≤ (1/2) η_qs` and strictness conditions, plus Pólya inverted isoperimetric
  hierarchy showing spheres minimize `P_max(Ω₀)` and `P_max(Ω₀) / V₀` among all-permeable bodies.
-/

@[expose] public section

noncomputable section

namespace PolymerGelSwelling

open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal RealInnerProductSpace BigOperators

/-! ## Private Algebraic and Measure-Theoretic Helpers -/

private lemma inner_E3_eq_dotProduct (u v : E3) :
    inner ℝ u v = dotProduct u.ofLp v.ofLp := by
  rw [PiLp.inner_apply, dotProduct]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact Real.inner_apply (u i) (v i)

private lemma matVecMul_mul (A B : M3) (v : E3) :
    matVecMul A (matVecMul B v) = matVecMul (A * B) v := by
  simp only [matVecMul, WithLp.ofLp_toLp, Matrix.mulVec_mulVec]

private lemma matVecMul_one (v : E3) :
    matVecMul (1 : M3) v = v := by
  simp only [matVecMul, Matrix.one_mulVec, WithLp.toLp_ofLp]

private lemma matVecMul_zero (A : M3) :
    matVecMul A 0 = 0 := by
  simp only [matVecMul, WithLp.ofLp_zero, Matrix.mulVec_zero, WithLp.toLp_zero]

private lemma matVecMul_sub (A : M3) (u v : E3) :
    matVecMul A (u - v) = matVecMul A u - matVecMul A v := by
  simp only [matVecMul, WithLp.ofLp_sub, Matrix.mulVec_sub, WithLp.toLp_sub]

private lemma matVecMul_smul (A : M3) (c : ℝ) (v : E3) :
    matVecMul A (c • v) = c • matVecMul A v := by
  simp only [matVecMul, WithLp.ofLp_smul, Matrix.mulVec_smul, WithLp.toLp_smul]

private lemma smul_matVecMul (c : ℝ) (A : M3) (v : E3) :
    matVecMul (c • A) v = c • matVecMul A v := by
  simp only [matVecMul, Matrix.smul_mulVec, WithLp.toLp_smul]

private lemma inner_matVecMul_right (A : M3) (u v : E3) :
    inner ℝ u (matVecMul A v) = inner ℝ (matVecMul A.transpose u) v := by
  rw [inner_E3_eq_dotProduct, inner_E3_eq_dotProduct]
  change dotProduct u.ofLp (A.mulVec v.ofLp) = dotProduct (A.transpose.mulVec u.ofLp) v.ofLp
  rw [Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]

private lemma inner_matVecMul_symm' {A : M3} (hA : A.IsSymm) (u v : E3) :
    inner ℝ u (matVecMul A v) = inner ℝ v (matVecMul A u) := by
  rw [inner_matVecMul_right, hA.eq, real_inner_comm]

private lemma quadForm3_zero (A : M3) : quadForm3 A 0 = 0 := by
  unfold quadForm3
  rw [inner_zero_left]

private lemma quadForm3_smul (c : ℝ) (A : M3) (v : E3) :
    quadForm3 (c • A) v = c * quadForm3 A v := by
  unfold quadForm3
  rw [smul_matVecMul, real_inner_smul_right]

private lemma quadForm3_vec_smul (A : M3) (s : ℝ) (v : E3) :
    quadForm3 A (s • v) = s ^ 2 * quadForm3 A v := by
  unfold quadForm3
  rw [matVecMul_smul, real_inner_smul_left, real_inner_smul_right]
  ring

private lemma quadForm3_transpose_mul_self (F : M3) (v : E3) :
    quadForm3 (F.transpose * F) v = ‖matVecMul F v‖ ^ 2 := by
  unfold quadForm3
  rw [← matVecMul_mul, inner_matVecMul_right, Matrix.transpose_transpose,
    real_inner_self_eq_norm_sq]

private lemma quadForm3_sub {A : M3} (hSym : A.IsSymm) (x y : E3) :
    quadForm3 A (x - y) = quadForm3 A x - 2 * inner ℝ x (matVecMul A y) + quadForm3 A y := by
  unfold quadForm3
  rw [matVecMul_sub]
  simp only [inner_sub_left, inner_sub_right]
  rw [inner_matVecMul_symm' hSym y x]
  ring

private lemma quadForm3_nonneg_of_pd {A : M3}
    (hPD : ∀ v : E3, v ≠ 0 → 0 < quadForm3 A v) (v : E3) :
    0 ≤ quadForm3 A v := by
  by_cases hv : v = 0
  · rw [hv, quadForm3_zero]
  · exact le_of_lt (hPD v hv)

private lemma quadForm3_eq_zero_iff_of_pd {A : M3}
    (hPD : ∀ v : E3, v ≠ 0 → 0 < quadForm3 A v) (v : E3) :
    quadForm3 A v = 0 ↔ v = 0 := by
  constructor
  · intro h0
    by_contra hv
    exact ne_of_gt (hPD v hv) h0
  · rintro rfl
    exact quadForm3_zero A

private lemma left_inv_of_right_inv {A B : M3} (hInv : A * B = 1) : B * A = 1 := by
  have hdet1 : A.det * B.det = 1 := by
    rw [← Matrix.det_mul, hInv, Matrix.det_one]
  have hA_ne : A.det ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hdet1
    exact zero_ne_one hdet1
  have hA_unit : IsUnit A.det := isUnit_iff_ne_zero.mpr hA_ne
  have hB_eq : B = A⁻¹ := by
    calc
      B = (A⁻¹ * A) * B := by rw [Matrix.nonsing_inv_mul A hA_unit, Matrix.one_mul]
      _ = A⁻¹ * (A * B) := by rw [Matrix.mul_assoc]
      _ = A⁻¹ := by rw [hInv, Matrix.mul_one]
  rw [hB_eq, Matrix.nonsing_inv_mul A hA_unit]

private lemma inv_quadForm3_eq {A B : M3} (hInv : A * B = 1) (u : E3) :
    quadForm3 A (matVecMul B u) = quadForm3 B u := by
  unfold quadForm3
  rw [matVecMul_mul, hInv, matVecMul_one, real_inner_comm]

private lemma inv_quadForm3_nonneg {A B : M3}
    (hPD : ∀ v : E3, v ≠ 0 → 0 < quadForm3 A v) (hInv : A * B = 1) (u : E3) :
    0 ≤ quadForm3 B u := by
  rw [← inv_quadForm3_eq hInv]
  exact quadForm3_nonneg_of_pd hPD (matVecMul B u)

private lemma inv_quadForm3_eq_zero_iff {A B : M3}
    (hPD : ∀ v : E3, v ≠ 0 → 0 < quadForm3 A v) (hInv : A * B = 1) (u : E3) :
    quadForm3 B u = 0 ↔ u = 0 := by
  rw [← inv_quadForm3_eq hInv, quadForm3_eq_zero_iff_of_pd hPD]
  constructor
  · intro hBu
    calc
      u = matVecMul (1 : M3) u := (matVecMul_one u).symm
      _ = matVecMul (A * B) u := by rw [hInv]
      _ = matVecMul A (matVecMul B u) := (matVecMul_mul A B u).symm
      _ = matVecMul A 0 := by rw [hBu]
      _ = 0 := matVecMul_zero A
  · rintro rfl
    exact matVecMul_zero B

private lemma spd_quad_identity {A B : M3}
    (hSym : A.IsSymm) (hInv : A * B = 1) (s : ℝ) (v u : E3) :
    quadForm3 A (s • v - matVecMul B u) =
      s ^ 2 * quadForm3 A v - 2 * s * inner ℝ v u + quadForm3 B u := by
  rw [quadForm3_sub hSym, quadForm3_vec_smul, inv_quadForm3_eq hInv,
    matVecMul_mul, hInv, matVecMul_one, real_inner_smul_left]
  ring

private lemma sq_le_mul_of_quad_nonneg {a b c : ℝ}
    (ha : 0 ≤ a) (h : ∀ s : ℝ, 0 ≤ a * s ^ 2 - 2 * b * s + c) :
    b ^ 2 ≤ a * c := by
  by_cases ha0 : a = 0
  · have hb0 : b = 0 := by
      by_contra hb
      have h1 := h ((c + 1) / (2 * b))
      have h2b : 2 * b ≠ 0 := mul_ne_zero (by norm_num : (2 : ℝ) ≠ 0) hb
      have h2 : a * ((c + 1) / (2 * b)) ^ 2 - 2 * b * ((c + 1) / (2 * b)) + c = -1 := by
        rw [ha0]
        field [h2b]
      linarith
    rw [ha0, hb0, sq, zero_mul, zero_mul]
  · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
    have h1 : 0 ≤ a * (a * (b / a) ^ 2 - 2 * b * (b / a) + c) :=
      mul_nonneg (le_of_lt ha_pos) (h (b / a))
    have h2 : a * (a * (b / a) ^ 2 - 2 * b * (b / a) + c) = a * c - b ^ 2 := by
      field [ha0]
    linarith

private lemma matVecMul_eq_smul_of_quadForm3_le_and_eq
    {A : M3} (hSym : A.IsSymm) {M_max : ℝ}
    (hbound : ∀ w : E3, quadForm3 A w ≤ M_max * ‖w‖ ^ 2)
    {v : E3} (heq : quadForm3 A v = M_max * ‖v‖ ^ 2) :
    matVecMul A v = M_max • v := by
  let u : E3 := M_max • v - matVecMul A v
  have ha : 0 ≤ M_max * ‖u‖ ^ 2 - quadForm3 A u := sub_nonneg.mpr (hbound u)
  have hu_inner : M_max * inner ℝ v u - inner ℝ u (matVecMul A v) = ‖u‖ ^ 2 := by
    calc
      M_max * inner ℝ v u - inner ℝ u (matVecMul A v)
          = M_max * inner ℝ u v - inner ℝ u (matVecMul A v) :=
            congrArg (fun t => M_max * t - inner ℝ u (matVecMul A v)) (real_inner_comm u v)
      _ = inner ℝ u (M_max • v) - inner ℝ u (matVecMul A v) :=
            congrArg (fun t => t - inner ℝ u (matVecMul A v))
              ((real_inner_smul_right u v M_max).symm)
      _ = inner ℝ u (M_max • v - matVecMul A v) :=
            (inner_sub_right (𝕜 := ℝ) u (M_max • v) (matVecMul A v)).symm
      _ = inner ℝ u u := rfl
      _ = ‖u‖ ^ 2 := real_inner_self_eq_norm_sq u
  have hu_inner' : inner ℝ u (matVecMul A v) = M_max * inner ℝ v u - ‖u‖ ^ 2 := by
    linarith
  have hquad : ∀ s : ℝ,
      0 ≤ (M_max * ‖u‖ ^ 2 - quadForm3 A u) * s ^ 2 - 2 * ‖u‖ ^ 2 * s + 0 := by
    intro s
    have hb : 0 ≤ M_max * ‖v - s • u‖ ^ 2 - quadForm3 A (v - s • u) :=
      sub_nonneg.mpr (hbound (v - s • u))
    have hnorm_sub : ‖v - s • u‖ ^ 2 = ‖v‖ ^ 2 - 2 * inner ℝ v u * s + ‖u‖ ^ 2 * s ^ 2 := by
      calc
        ‖v - s • u‖ ^ 2 = inner ℝ (v - s • u) (v - s • u) :=
          (real_inner_self_eq_norm_sq _).symm
        _ = ‖v‖ ^ 2 - 2 * inner ℝ v u * s + ‖u‖ ^ 2 * s ^ 2 := by
          simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right]
          rw [real_inner_comm u v, real_inner_self_eq_norm_sq v, real_inner_self_eq_norm_sq u]
          ring
    have hqf_sub : quadForm3 A (v - s • u) =
        quadForm3 A v - 2 * inner ℝ u (matVecMul A v) * s + s ^ 2 * quadForm3 A u := by
      rw [quadForm3_sub hSym, quadForm3_vec_smul, matVecMul_smul, real_inner_smul_right,
        inner_matVecMul_symm' hSym v u]
      ring
    have hrew : M_max * ‖v - s • u‖ ^ 2 - quadForm3 A (v - s • u) =
        (M_max * ‖u‖ ^ 2 - quadForm3 A u) * s ^ 2 - 2 * ‖u‖ ^ 2 * s + 0 := by
      rw [hnorm_sub, hqf_sub, heq, hu_inner']
      ring
    rwa [hrew] at hb
  have hdisc : (‖u‖ ^ 2) ^ 2 ≤ (M_max * ‖u‖ ^ 2 - quadForm3 A u) * 0 :=
    sq_le_mul_of_quad_nonneg ha hquad
  rw [mul_zero] at hdisc
  have hsq0 : (‖u‖ ^ 2) ^ 2 = 0 := le_antisymm hdisc (sq_nonneg (‖u‖ ^ 2))
  have hnorm0 : ‖u‖ = 0 := sq_eq_zero_iff.mp (sq_eq_zero_iff.mp hsq0)
  have hu0 : M_max • v - matVecMul A v = 0 := norm_eq_zero.mp hnorm0
  exact (sub_eq_zero.mp hu0).symm

private lemma setIntegral_prod_symm {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [SFinite μ] [SFinite ν]
    (f : α × β → ℝ) {s : Set α} {t : Set β}
    (hf : IntegrableOn f (s ×ˢ t) (μ.prod ν)) :
    (∫ z in s ×ˢ t, f z ∂(μ.prod ν)) = ∫ y in t, ∫ x in s, f (x, y) ∂μ ∂ν := by
  simp only [← Measure.prod_restrict s t, IntegrableOn] at hf ⊢
  exact integral_prod_symm f hf

/-! ## Main Results -/

/-- Step 3.1 (Exact pointwise Piola pullback of Eulerian Darcy dissipation density):
for any invertible `F : M3` (`det F > 0`), `κ > 0`, `η_s > 0`, and Eulerian flux `q : E3`,
setting `Q = piolaFlux F q = J F⁻¹ q` gives
`(η_s / κ) ‖q‖² * det F = quadForm3 (M_ref_inv_tensor F κ η_s) Q`
and `M_ref_tensor F κ η_s * M_ref_inv_tensor F κ η_s = 1`. -/
theorem piola_pullback_dissipation_pointwise
    {F : M3} (hdet : 0 < F.det) {κ η_s : ℝ} (hκ : 0 < κ) (hη : 0 < η_s) (q : E3) :
    (η_s / κ) * ‖q‖ ^ 2 * F.det = quadForm3 (M_ref_inv_tensor F κ η_s) (piolaFlux F q) ∧
    M_ref_tensor F κ η_s * M_ref_inv_tensor F κ η_s = 1 := by
  have hdet_ne : F.det ≠ 0 := ne_of_gt hdet
  have hκ_ne : κ ≠ 0 := ne_of_gt hκ
  have hη_ne : η_s ≠ 0 := ne_of_gt hη
  have hF_unit : IsUnit F.det := isUnit_iff_ne_zero.mpr hdet_ne
  constructor
  · have hFQ : matVecMul F (piolaFlux F q) = F.det • q := by
      unfold piolaFlux
      rw [matVecMul_smul, matVecMul_mul, Matrix.mul_nonsing_inv F hF_unit, matVecMul_one]
    unfold M_ref_inv_tensor
    rw [quadForm3_smul, quadForm3_transpose_mul_self, hFQ, norm_smul, Real.norm_eq_abs,
      abs_of_pos hdet]
    field [hdet_ne, hκ_ne]
  · have hC_det : (F.transpose * F).det ≠ 0 := by
      rw [Matrix.det_mul, Matrix.det_transpose]
      exact mul_ne_zero hdet_ne hdet_ne
    have hC_unit : IsUnit (F.transpose * F).det := isUnit_iff_ne_zero.mpr hC_det
    unfold M_ref_tensor M_ref_inv_tensor
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      Matrix.nonsing_inv_mul (F.transpose * F) hC_unit]
    have hscalar : ((F.det * κ) / η_s) * (η_s / (F.det * κ)) = 1 := by
      field [hdet_ne, hκ_ne, hη_ne]
    rw [hscalar, one_smul]

/-- Theorem 3(1) (`thm:dissipation`, Part 1, Eq. `eq:thm3_general`):
Exact space-time Cauchy–Schwarz dissipation floor.
For any symmetric positive-definite mobility tensor field `Mref` with inverse `Minv`,
flux field `Q`, and weak mass-conservation test identity
`∫_{Ω₀} w₀ (J₁ - J₀) = ∫_0^T ∫_{Ω₀} ⟨∇w₀, Q⟩`:
1. If `D_ref[0, T] = 0`, then `Q = 0` a.e. on `Ω₀ × (0, T)` and `∫_{Ω₀} w₀ (J₁ - J₀) = 0`.
2. `(∫_{Ω₀} w₀ (J₁ - J₀))² ≤ D_ref[0, T] * weightedMobilityEnergy Ω₀ T gradW Mref`. -/
theorem theorem_3_part1
    {Ω₀ : Set E3} (hΩ_meas : MeasurableSet Ω₀)
    {T : ℝ} (hT : 0 < T)
    {Q : E3 → ℝ → E3} {Mref Minv : E3 → ℝ → M3}
    (hSym : ∀ X t, (Mref X t).IsSymm)
    (hPD : ∀ X t, ∀ v : E3, v ≠ 0 → 0 < quadForm3 (Mref X t) v)
    (hInv : ∀ X t, Mref X t * Minv X t = 1)
    {w₀ J₀ J₁ : E3 → ℝ} {gradW : E3 → E3}
    (hQ_int : IntegrableOn (fun p : E3 × ℝ => quadForm3 (Minv p.1 p.2) (Q p.1 p.2))
      (Ω₀ ×ˢ Set.Ioo (0 : ℝ) T) (volume.prod volume))
    (hW_int : IntegrableOn (fun p : E3 × ℝ => quadForm3 (Mref p.1 p.2) (gradW p.1))
      (Ω₀ ×ˢ Set.Ioo (0 : ℝ) T) (volume.prod volume))
    (hCross_int : IntegrableOn (fun p : E3 × ℝ => inner ℝ (gradW p.1) (Q p.1 p.2))
      (Ω₀ ×ˢ Set.Ioo (0 : ℝ) T) (volume.prod volume))
    (hJdiff_int : IntegrableOn (fun X => w₀ X * (J₁ X - J₀ X)) Ω₀ volume)
    (hweak : (∫ X in Ω₀, w₀ X * (J₁ X - J₀ X)) =
      ∫ t in Set.Ioo (0 : ℝ) T, (∫ X in Ω₀, inner ℝ (gradW X) (Q X t))) :
    (D_ref_total Ω₀ T Q Minv = 0 →
      (∀ᵐ p ∂((volume.prod volume).restrict (Ω₀ ×ˢ Set.Ioo (0 : ℝ) T)), Q p.1 p.2 = 0) ∧
      (∫ X in Ω₀, w₀ X * (J₁ X - J₀ X)) = 0) ∧
    (∫ X in Ω₀, w₀ X * (J₁ X - J₀ X)) ^ 2 ≤
      D_ref_total Ω₀ T Q Minv * weightedMobilityEnergy Ω₀ T gradW Mref := by
  let _ := hJdiff_int
  let S : Set (E3 × ℝ) := Ω₀ ×ˢ Set.Ioo (0 : ℝ) T
  have hD_prod :
      (∫ p in S, quadForm3 (Minv p.1 p.2) (Q p.1 p.2) ∂(volume.prod volume)) =
        D_ref_total Ω₀ T Q Minv := by
    rw [D_ref_total]
    exact setIntegral_prod_symm
      (fun p : E3 × ℝ => quadForm3 (Minv p.1 p.2) (Q p.1 p.2)) hQ_int
  have hW_prod :
      (∫ p in S, quadForm3 (Mref p.1 p.2) (gradW p.1) ∂(volume.prod volume)) =
        weightedMobilityEnergy Ω₀ T gradW Mref := by
    rw [weightedMobilityEnergy]
    exact setIntegral_prod_symm
      (fun p : E3 × ℝ => quadForm3 (Mref p.1 p.2) (gradW p.1)) hW_int
  have hC_prod :
      (∫ p in S, inner ℝ (gradW p.1) (Q p.1 p.2) ∂(volume.prod volume)) =
        ∫ X in Ω₀, w₀ X * (J₁ X - J₀ X) := by
    rw [hweak]
    exact setIntegral_prod_symm
      (fun p : E3 × ℝ => inner ℝ (gradW p.1) (Q p.1 p.2)) hCross_int
  constructor
  · intro hD0
    have hQ_nonneg :
        0 ≤ᵐ[(volume.prod volume).restrict S]
          fun p : E3 × ℝ => quadForm3 (Minv p.1 p.2) (Q p.1 p.2) :=
      Eventually.of_forall fun p => inv_quadForm3_nonneg (hPD p.1 p.2) (hInv p.1 p.2) (Q p.1 p.2)
    have hQ_ae0 :
        (fun p : E3 × ℝ => quadForm3 (Minv p.1 p.2) (Q p.1 p.2)) =ᵐ[(volume.prod volume).restrict S]
          0 :=
      (setIntegral_eq_zero_iff_of_nonneg_ae hQ_nonneg hQ_int).mp (hD_prod.trans hD0)
    have hQ_zero :
        ∀ᵐ p ∂((volume.prod volume).restrict S), Q p.1 p.2 = 0 := by
      filter_upwards [hQ_ae0] with p hp
      exact (inv_quadForm3_eq_zero_iff (hPD p.1 p.2) (hInv p.1 p.2) (Q p.1 p.2)).mp hp
    refine ⟨hQ_zero, ?_⟩
    rw [← hC_prod]
    have hC_ae0 :
        ∀ᵐ p ∂((volume.prod volume).restrict S), inner ℝ (gradW p.1) (Q p.1 p.2) = 0 := by
      filter_upwards [hQ_zero] with p hp
      rw [hp, inner_zero_right]
    rw [integral_congr_ae hC_ae0, integral_zero]
  · have hW_nonneg : 0 ≤ weightedMobilityEnergy Ω₀ T gradW Mref := by
      rw [← hW_prod]
      exact setIntegral_nonneg_of_ae_restrict
        (Eventually.of_forall fun p => quadForm3_nonneg_of_pd (hPD p.1 p.2) (gradW p.1))
    have hquad : ∀ s : ℝ,
        0 ≤ weightedMobilityEnergy Ω₀ T gradW Mref * s ^ 2 -
          2 * (∫ X in Ω₀, w₀ X * (J₁ X - J₀ X)) * s + D_ref_total Ω₀ T Q Minv := by
      intro s
      have h_int_nonneg :
          0 ≤ ∫ p in S,
            quadForm3 (Mref p.1 p.2) (s • gradW p.1 - matVecMul (Minv p.1 p.2) (Q p.1 p.2))
            ∂(volume.prod volume) :=
        setIntegral_nonneg_of_ae_restrict (Eventually.of_forall fun p =>
          quadForm3_nonneg_of_pd (hPD p.1 p.2)
            (s • gradW p.1 - matVecMul (Minv p.1 p.2) (Q p.1 p.2)))
      have h_pt : ∀ p : E3 × ℝ,
          quadForm3 (Mref p.1 p.2) (s • gradW p.1 - matVecMul (Minv p.1 p.2) (Q p.1 p.2)) =
            (s ^ 2 * quadForm3 (Mref p.1 p.2) (gradW p.1) -
              (2 * s) * inner ℝ (gradW p.1) (Q p.1 p.2)) +
            quadForm3 (Minv p.1 p.2) (Q p.1 p.2) :=
        fun p => spd_quad_identity (hSym p.1 p.2) (hInv p.1 p.2) s (gradW p.1) (Q p.1 p.2)
      have h1 : Integrable (fun p : E3 × ℝ => s ^ 2 * quadForm3 (Mref p.1 p.2) (gradW p.1))
          ((volume.prod volume).restrict S) := Integrable.const_mul hW_int (s ^ 2)
      have h2 : Integrable (fun p : E3 × ℝ => (2 * s) * inner ℝ (gradW p.1) (Q p.1 p.2))
          ((volume.prod volume).restrict S) := Integrable.const_mul hCross_int (2 * s)
      have h12 : Integrable
          (fun p : E3 × ℝ =>
            s ^ 2 * quadForm3 (Mref p.1 p.2) (gradW p.1) -
              (2 * s) * inner ℝ (gradW p.1) (Q p.1 p.2))
          ((volume.prod volume).restrict S) := Integrable.sub h1 h2
      have h3 : Integrable (fun p : E3 × ℝ => quadForm3 (Minv p.1 p.2) (Q p.1 p.2))
          ((volume.prod volume).restrict S) := hQ_int
      have hc1 :
          (∫ p in S, s ^ 2 * quadForm3 (Mref p.1 p.2) (gradW p.1) ∂(volume.prod volume)) =
            s ^ 2 * (∫ p in S, quadForm3 (Mref p.1 p.2) (gradW p.1) ∂(volume.prod volume)) :=
        integral_const_mul (s ^ 2) (fun p : E3 × ℝ => quadForm3 (Mref p.1 p.2) (gradW p.1))
      have hc2 :
          (∫ p in S, (2 * s) * inner ℝ (gradW p.1) (Q p.1 p.2) ∂(volume.prod volume)) =
            (2 * s) * (∫ p in S, inner ℝ (gradW p.1) (Q p.1 p.2) ∂(volume.prod volume)) :=
        integral_const_mul (2 * s) (fun p : E3 × ℝ => inner ℝ (gradW p.1) (Q p.1 p.2))
      have h_int_eq :
          (∫ p in S,
            quadForm3 (Mref p.1 p.2) (s • gradW p.1 - matVecMul (Minv p.1 p.2) (Q p.1 p.2))
            ∂(volume.prod volume)) =
          weightedMobilityEnergy Ω₀ T gradW Mref * s ^ 2 -
            2 * (∫ X in Ω₀, w₀ X * (J₁ X - J₀ X)) * s + D_ref_total Ω₀ T Q Minv := by
        calc
          (∫ p in S,
              quadForm3 (Mref p.1 p.2) (s • gradW p.1 - matVecMul (Minv p.1 p.2) (Q p.1 p.2))
              ∂(volume.prod volume))
              = ∫ p in S,
                  ((s ^ 2 * quadForm3 (Mref p.1 p.2) (gradW p.1) -
                    (2 * s) * inner ℝ (gradW p.1) (Q p.1 p.2)) +
                  quadForm3 (Minv p.1 p.2) (Q p.1 p.2)) ∂(volume.prod volume) := by
                simp_rw [h_pt]
          _ = (∫ p in S,
                (s ^ 2 * quadForm3 (Mref p.1 p.2) (gradW p.1) -
                  (2 * s) * inner ℝ (gradW p.1) (Q p.1 p.2)) ∂(volume.prod volume)) +
              (∫ p in S, quadForm3 (Minv p.1 p.2) (Q p.1 p.2) ∂(volume.prod volume)) :=
                integral_add h12 h3
          _ = ((∫ p in S, s ^ 2 * quadForm3 (Mref p.1 p.2) (gradW p.1) ∂(volume.prod volume)) -
                (∫ p in S, (2 * s) * inner ℝ (gradW p.1) (Q p.1 p.2) ∂(volume.prod volume))) +
              (∫ p in S, quadForm3 (Minv p.1 p.2) (Q p.1 p.2) ∂(volume.prod volume)) :=
                congrArg
                  (fun t => t + (∫ p in S, quadForm3 (Minv p.1 p.2) (Q p.1 p.2) ∂(volume.prod volume)))
                  (integral_sub h1 h2)
          _ = (s ^ 2 * weightedMobilityEnergy Ω₀ T gradW Mref -
                (2 * s) * (∫ X in Ω₀, w₀ X * (J₁ X - J₀ X))) +
              D_ref_total Ω₀ T Q Minv := by
                rw [hc1, hc2, hW_prod, hC_prod, hD_prod]
          _ = weightedMobilityEnergy Ω₀ T gradW Mref * s ^ 2 -
                2 * (∫ X in Ω₀, w₀ X * (J₁ X - J₀ X)) * s + D_ref_total Ω₀ T Q Minv := by
                ring
      rwa [h_int_eq] at h_int_nonneg
    rw [mul_comm]
    exact sq_le_mul_of_quad_nonneg hW_nonneg hquad

/-- Theorem 3(2) (`thm:dissipation`, Part 2, Eq. `eq:thm3_torsion`):
Torsional-rigidity `1/T` speed limit and complete iff equality characterization.
Given uniform swelling increment `ΔJ`, peak mobility bound `v · Mref v ≤ M_max ‖v‖²` a.e.,
and torsion potential `w_tor` with `∫_{Ω₀} w_tor = ∫_{Ω₀} ‖∇w_tor‖² = T_Ω > 0`:
1. `D_ref[0, T] ≥ ΔJ² * T_Ω / (M_max * T) = (V₀ * ΔJ)² / (V₀² * M_max * T) * T_Ω`.
2. When `ΔJ = 0`: equality holds iff `Q = 0` a.e. on `Ω₀ × (0, T)`.
3. When `ΔJ ≠ 0`: equality holds iff `Q(X, t) = (ΔJ / T) • ∇w_tor(X)` and
   `Mref(X, t) ∇w_tor(X) = M_max • ∇w_tor(X)` a.e. on `Ω₀ × (0, T)`. -/
theorem theorem_3_part2
    {Ω₀ : Set E3} (hΩ_meas : MeasurableSet Ω₀) (hΩ_pos : 0 < volReal Ω₀)
    {T M_max T_Ω ΔJ : ℝ} (hT : 0 < T) (hM : 0 < M_max) (hTΩ : 0 < T_Ω)
    {Q : E3 → ℝ → E3} {Mref Minv : E3 → ℝ → M3}
    (hSym : ∀ X t, (Mref X t).IsSymm)
    (hPD : ∀ X t, ∀ v : E3, v ≠ 0 → 0 < quadForm3 (Mref X t) v)
    (hInv : ∀ X t, Mref X t * Minv X t = 1)
    (hMmax : ∀ᵐ p ∂((volume.prod volume).restrict (Ω₀ ×ˢ Set.Ioo (0 : ℝ) T)),
      ∀ v : E3, quadForm3 (Mref p.1 p.2) v ≤ M_max * ‖v‖ ^ 2)
    {w_tor : E3 → ℝ} {gradW_tor : E3 → E3}
    (htor_int : (∫ X in Ω₀, w_tor X) = T_Ω)
    (htor_dir : (∫ X in Ω₀, ‖gradW_tor X‖ ^ 2) = T_Ω)
    (hQ_int : IntegrableOn (fun p : E3 × ℝ => quadForm3 (Minv p.1 p.2) (Q p.1 p.2))
      (Ω₀ ×ˢ Set.Ioo (0 : ℝ) T) (volume.prod volume))
    (hW_meas : AEStronglyMeasurable (fun p : E3 × ℝ => quadForm3 (Mref p.1 p.2) (gradW_tor p.1))
      ((volume.prod volume).restrict (Ω₀ ×ˢ Set.Ioo (0 : ℝ) T)))
    (hG2_int : IntegrableOn (fun X => ‖gradW_tor X‖ ^ 2) Ω₀ volume)
    (hCross_int : IntegrableOn (fun p : E3 × ℝ => inner ℝ (gradW_tor p.1) (Q p.1 p.2))
      (Ω₀ ×ˢ Set.Ioo (0 : ℝ) T) (volume.prod volume))
    (hweak_tor : ΔJ * (∫ X in Ω₀, w_tor X) =
      ∫ t in Set.Ioo (0 : ℝ) T, (∫ X in Ω₀, inner ℝ (gradW_tor X) (Q X t))) :
    (ΔJ ^ 2 * T_Ω) / (M_max * T) ≤ D_ref_total Ω₀ T Q Minv ∧
    (ΔJ ^ 2 * T_Ω) / (M_max * T) =
      ((volReal Ω₀ * ΔJ) ^ 2 / (volReal Ω₀ ^ 2 * M_max * T)) * T_Ω ∧
    (ΔJ = 0 →
      (D_ref_total Ω₀ T Q Minv = (ΔJ ^ 2 * T_Ω) / (M_max * T) ↔
        ∀ᵐ p ∂((volume.prod volume).restrict (Ω₀ ×ˢ Set.Ioo (0 : ℝ) T)), Q p.1 p.2 = 0)) ∧
    (ΔJ ≠ 0 →
      (D_ref_total Ω₀ T Q Minv = (ΔJ ^ 2 * T_Ω) / (M_max * T) ↔
        (∀ᵐ p ∂((volume.prod volume).restrict (Ω₀ ×ˢ Set.Ioo (0 : ℝ) T)),
          Q p.1 p.2 = (ΔJ / T) • gradW_tor p.1 ∧
          matVecMul (Mref p.1 p.2) (gradW_tor p.1) = M_max • gradW_tor p.1))) := by
  have hT_ne : T ≠ 0 := ne_of_gt hT
  have hM_ne : M_max ≠ 0 := ne_of_gt hM
  have hΩ_ne : volReal Ω₀ ≠ 0 := ne_of_gt hΩ_pos
  let S : Set (E3 × ℝ) := Ω₀ ×ˢ Set.Ioo (0 : ℝ) T
  let s : ℝ := ΔJ / (M_max * T)
  have hD_prod :
      (∫ p in S, quadForm3 (Minv p.1 p.2) (Q p.1 p.2) ∂(volume.prod volume)) =
        D_ref_total Ω₀ T Q Minv := by
    rw [D_ref_total]
    exact setIntegral_prod_symm
      (fun p : E3 × ℝ => quadForm3 (Minv p.1 p.2) (Q p.1 p.2)) hQ_int
  have hC_prod :
      (∫ p in S, inner ℝ (gradW_tor p.1) (Q p.1 p.2) ∂(volume.prod volume)) =
        ΔJ * T_Ω := by
    rw [← htor_int, hweak_tor]
    exact setIntegral_prod_symm
      (fun p : E3 × ℝ => inner ℝ (gradW_tor p.1) (Q p.1 p.2)) hCross_int
  have hG2_prod_int :
      IntegrableOn (fun p : E3 × ℝ => ‖gradW_tor p.1‖ ^ 2) S (volume.prod volume) := by
    dsimp only [S]
    rw [IntegrableOn, ← Measure.prod_restrict]
    exact Integrable.comp_fst hG2_int (volume.restrict (Set.Ioo (0 : ℝ) T))
  have hW_int : IntegrableOn (fun p : E3 × ℝ => quadForm3 (Mref p.1 p.2) (gradW_tor p.1))
      S (volume.prod volume) := by
    refine Integrable.mono' (hG2_prod_int.const_mul M_max) hW_meas ?_
    filter_upwards [hMmax] with p hp
    rw [Real.norm_of_nonneg (quadForm3_nonneg_of_pd (hPD p.1 p.2) (gradW_tor p.1))]
    exact hp (gradW_tor p.1)
  have hG2_prod :
      (∫ p in S, ‖gradW_tor p.1‖ ^ 2 ∂(volume.prod volume)) = T_Ω * T := by
    dsimp only [S]
    have hmul1 :
        (∫ p in Ω₀ ×ˢ Set.Ioo (0 : ℝ) T, ‖gradW_tor p.1‖ ^ 2 ∂(volume.prod volume)) =
          ∫ p in Ω₀ ×ˢ Set.Ioo (0 : ℝ) T, ‖gradW_tor p.1‖ ^ 2 * (1 : ℝ) ∂(volume.prod volume) := by
      simp only [mul_one]
    rw [hmul1, setIntegral_prod_mul (fun X : E3 => ‖gradW_tor X‖ ^ 2) (fun _ : ℝ => (1 : ℝ)) Ω₀
      (Set.Ioo (0 : ℝ) T), htor_dir, setIntegral_const, Real.volume_real_Ioo_of_le (le_of_lt hT),
      sub_zero, smul_eq_mul, mul_one]
  let E₁ : E3 × ℝ → ℝ := fun p =>
    quadForm3 (Mref p.1 p.2) (s • gradW_tor p.1 - matVecMul (Minv p.1 p.2) (Q p.1 p.2))
  let E₂ : E3 × ℝ → ℝ := fun p =>
    s ^ 2 * (M_max * ‖gradW_tor p.1‖ ^ 2 - quadForm3 (Mref p.1 p.2) (gradW_tor p.1))
  have hE₁_eq : ∀ p : E3 × ℝ,
      E₁ p = (s ^ 2 * quadForm3 (Mref p.1 p.2) (gradW_tor p.1) -
        (2 * s) * inner ℝ (gradW_tor p.1) (Q p.1 p.2)) +
        quadForm3 (Minv p.1 p.2) (Q p.1 p.2) :=
    fun p => spd_quad_identity (hSym p.1 p.2) (hInv p.1 p.2) s (gradW_tor p.1) (Q p.1 p.2)
  have hE₂_eq : ∀ p : E3 × ℝ,
      E₂ p = (s ^ 2 * M_max) * ‖gradW_tor p.1‖ ^ 2 -
        s ^ 2 * quadForm3 (Mref p.1 p.2) (gradW_tor p.1) := by
    intro p
    dsimp only [E₂]
    ring
  have hE₁_int : IntegrableOn E₁ S (volume.prod volume) := by
    have h_int : IntegrableOn
        (fun p : E3 × ℝ =>
          (s ^ 2 * quadForm3 (Mref p.1 p.2) (gradW_tor p.1) -
            (2 * s) * inner ℝ (gradW_tor p.1) (Q p.1 p.2)) +
            quadForm3 (Minv p.1 p.2) (Q p.1 p.2))
        S (volume.prod volume) :=
      Integrable.add
        (Integrable.sub (Integrable.const_mul hW_int (s ^ 2))
          (Integrable.const_mul hCross_int (2 * s)))
        hQ_int
    exact Integrable.congr h_int (Eventually.of_forall fun p => (hE₁_eq p).symm)
  have hE₂_int : IntegrableOn E₂ S (volume.prod volume) := by
    have h_int : IntegrableOn
        (fun p : E3 × ℝ =>
          (s ^ 2 * M_max) * ‖gradW_tor p.1‖ ^ 2 -
            s ^ 2 * quadForm3 (Mref p.1 p.2) (gradW_tor p.1))
        S (volume.prod volume) :=
      Integrable.sub (Integrable.const_mul hG2_prod_int (s ^ 2 * M_max))
        (Integrable.const_mul hW_int (s ^ 2))
    exact Integrable.congr h_int (Eventually.of_forall fun p => (hE₂_eq p).symm)
  have hE₁_nonneg : ∀ p : E3 × ℝ, 0 ≤ E₁ p := fun p =>
    quadForm3_nonneg_of_pd (hPD p.1 p.2)
      (s • gradW_tor p.1 - matVecMul (Minv p.1 p.2) (Q p.1 p.2))
  have hE₂_nonneg_ae : 0 ≤ᵐ[(volume.prod volume).restrict S] E₂ := by
    filter_upwards [hMmax] with p hp
    dsimp only [E₂]
    exact mul_nonneg (sq_nonneg s) (sub_nonneg.mpr (hp (gradW_tor p.1)))
  have hSum_nonneg_ae :
      0 ≤ᵐ[(volume.prod volume).restrict S] fun p : E3 × ℝ => E₁ p + E₂ p := by
    filter_upwards [hE₂_nonneg_ae] with p hp2
    exact add_nonneg (hE₁_nonneg p) hp2
  have hSum_pt : ∀ p : E3 × ℝ,
      E₁ p + E₂ p =
        (quadForm3 (Minv p.1 p.2) (Q p.1 p.2) -
          (2 * s) * inner ℝ (gradW_tor p.1) (Q p.1 p.2)) +
        (s ^ 2 * M_max) * ‖gradW_tor p.1‖ ^ 2 := by
    intro p
    rw [hE₁_eq p, hE₂_eq p]
    ring
  have hSum_int_val :
      (∫ p in S, (E₁ p + E₂ p) ∂(volume.prod volume)) =
        D_ref_total Ω₀ T Q Minv - (ΔJ ^ 2 * T_Ω) / (M_max * T) := by
    calc
      (∫ p in S, (E₁ p + E₂ p) ∂(volume.prod volume))
          = ∫ p in S,
              ((quadForm3 (Minv p.1 p.2) (Q p.1 p.2) -
                (2 * s) * inner ℝ (gradW_tor p.1) (Q p.1 p.2)) +
              (s ^ 2 * M_max) * ‖gradW_tor p.1‖ ^ 2) ∂(volume.prod volume) := by
            simp_rw [hSum_pt]
      _ = (D_ref_total Ω₀ T Q Minv - (2 * s) * (ΔJ * T_Ω)) +
            (s ^ 2 * M_max) * (T_Ω * T) := by
            have h0 : Integrable
                (fun p : E3 × ℝ => quadForm3 (Minv p.1 p.2) (Q p.1 p.2))
                ((volume.prod volume).restrict S) :=
              hQ_int
            have h1 : Integrable
                (fun p : E3 × ℝ => (2 * s) * inner ℝ (gradW_tor p.1) (Q p.1 p.2))
                ((volume.prod volume).restrict S) :=
              Integrable.const_mul hCross_int (2 * s)
            have h01 : Integrable
                (fun p : E3 × ℝ =>
                  quadForm3 (Minv p.1 p.2) (Q p.1 p.2) -
                    (2 * s) * inner ℝ (gradW_tor p.1) (Q p.1 p.2))
                ((volume.prod volume).restrict S) :=
              Integrable.sub h0 h1
            have h2 : Integrable
                (fun p : E3 × ℝ => (s ^ 2 * M_max) * ‖gradW_tor p.1‖ ^ 2)
                ((volume.prod volume).restrict S) :=
              Integrable.const_mul hG2_prod_int (s ^ 2 * M_max)
            have hc1 :
                (∫ p in S, (2 * s) * inner ℝ (gradW_tor p.1) (Q p.1 p.2) ∂(volume.prod volume)) =
                  (2 * s) * (∫ p in S, inner ℝ (gradW_tor p.1) (Q p.1 p.2) ∂(volume.prod volume)) :=
              integral_const_mul (2 * s) (fun p : E3 × ℝ => inner ℝ (gradW_tor p.1) (Q p.1 p.2))
            have hc2 :
                (∫ p in S, (s ^ 2 * M_max) * ‖gradW_tor p.1‖ ^ 2 ∂(volume.prod volume)) =
                  (s ^ 2 * M_max) * (∫ p in S, ‖gradW_tor p.1‖ ^ 2 ∂(volume.prod volume)) :=
              integral_const_mul (s ^ 2 * M_max) (fun p : E3 × ℝ => ‖gradW_tor p.1‖ ^ 2)
            calc
              (∫ p in S,
                  ((quadForm3 (Minv p.1 p.2) (Q p.1 p.2) -
                    (2 * s) * inner ℝ (gradW_tor p.1) (Q p.1 p.2)) +
                  (s ^ 2 * M_max) * ‖gradW_tor p.1‖ ^ 2) ∂(volume.prod volume))
                  = (∫ p in S,
                      (quadForm3 (Minv p.1 p.2) (Q p.1 p.2) -
                        (2 * s) * inner ℝ (gradW_tor p.1) (Q p.1 p.2)) ∂(volume.prod volume)) +
                    (∫ p in S, (s ^ 2 * M_max) * ‖gradW_tor p.1‖ ^ 2 ∂(volume.prod volume)) :=
                    integral_add h01 h2
              _ = ((∫ p in S, quadForm3 (Minv p.1 p.2) (Q p.1 p.2) ∂(volume.prod volume)) -
                    (∫ p in S, (2 * s) * inner ℝ (gradW_tor p.1) (Q p.1 p.2) ∂(volume.prod volume))) +
                  (∫ p in S, (s ^ 2 * M_max) * ‖gradW_tor p.1‖ ^ 2 ∂(volume.prod volume)) :=
                    congrArg
                      (fun t => t + (∫ p in S, (s ^ 2 * M_max) * ‖gradW_tor p.1‖ ^ 2 ∂(volume.prod volume)))
                      (integral_sub h0 h1)
              _ = (D_ref_total Ω₀ T Q Minv - (2 * s) * (ΔJ * T_Ω)) +
                    (s ^ 2 * M_max) * (T_Ω * T) := by
                    rw [hc1, hc2, hD_prod, hC_prod, hG2_prod]
      _ = D_ref_total Ω₀ T Q Minv - (ΔJ ^ 2 * T_Ω) / (M_max * T) := by
            dsimp only [s]
            field [hM_ne, hT_ne]
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h0 : 0 ≤ ∫ p in S, (E₁ p + E₂ p) ∂(volume.prod volume) :=
      setIntegral_nonneg_of_ae_restrict hSum_nonneg_ae
    rw [hSum_int_val] at h0
    exact sub_nonneg.mp h0
  · field [hΩ_ne, hM_ne, hT_ne]
  · intro hΔJ0
    have hrhs0 : (ΔJ ^ 2 * T_Ω) / (M_max * T) = 0 := by
      rw [hΔJ0, sq, zero_mul, zero_mul, zero_div]
    rw [hrhs0, ← hD_prod]
    have hQ_nonneg :
        0 ≤ᵐ[(volume.prod volume).restrict S]
          fun p : E3 × ℝ => quadForm3 (Minv p.1 p.2) (Q p.1 p.2) :=
      Eventually.of_forall fun p => inv_quadForm3_nonneg (hPD p.1 p.2) (hInv p.1 p.2) (Q p.1 p.2)
    rw [setIntegral_eq_zero_iff_of_nonneg_ae hQ_nonneg hQ_int]
    constructor
    · intro h_ae
      filter_upwards [h_ae] with p hp
      exact (inv_quadForm3_eq_zero_iff (hPD p.1 p.2) (hInv p.1 p.2) (Q p.1 p.2)).mp hp
    · intro h_ae
      filter_upwards [h_ae] with p hp
      exact (inv_quadForm3_eq_zero_iff (hPD p.1 p.2) (hInv p.1 p.2) (Q p.1 p.2)).mpr hp
  · intro hΔJ
    have hs_ne : s ≠ 0 := div_ne_zero hΔJ (mul_ne_zero hM_ne hT_ne)
    have hs2_ne : s ^ 2 ≠ 0 := ne_of_gt (sq_pos_of_ne_zero hs_ne)
    have hsM_eq : s * M_max = ΔJ / T := by
      dsimp only [s]
      field [hM_ne, hT_ne]
    have hEq_iff :
        D_ref_total Ω₀ T Q Minv = (ΔJ ^ 2 * T_Ω) / (M_max * T) ↔
          (fun p : E3 × ℝ => E₁ p + E₂ p) =ᵐ[(volume.prod volume).restrict S] 0 := by
      rw [← sub_eq_zero, ← hSum_int_val]
      exact setIntegral_eq_zero_iff_of_nonneg_ae hSum_nonneg_ae (Integrable.add hE₁_int hE₂_int)
    rw [hEq_iff]
    constructor
    · intro hSum_ae0
      filter_upwards [hSum_ae0, hMmax] with p hp0 hp_bound
      change E₁ p + E₂ p = 0 at hp0
      have hpE₁_nonneg : 0 ≤ E₁ p := hE₁_nonneg p
      have hpE₂_nonneg : 0 ≤ E₂ p :=
        mul_nonneg (sq_nonneg s) (sub_nonneg.mpr (hp_bound (gradW_tor p.1)))
      have hpE₁_zero : E₁ p = 0 := by linarith
      have hpE₂_zero : E₂ p = 0 := by linarith
      dsimp only [E₂] at hpE₂_zero
      have hdiff_zero :
          M_max * ‖gradW_tor p.1‖ ^ 2 - quadForm3 (Mref p.1 p.2) (gradW_tor p.1) = 0 :=
        (mul_eq_zero.mp hpE₂_zero).resolve_left hs2_ne
      have hqf_eq :
          quadForm3 (Mref p.1 p.2) (gradW_tor p.1) = M_max * ‖gradW_tor p.1‖ ^ 2 :=
        (sub_eq_zero.mp hdiff_zero).symm
      have hM_eig :
          matVecMul (Mref p.1 p.2) (gradW_tor p.1) = M_max • gradW_tor p.1 :=
        matVecMul_eq_smul_of_quadForm3_le_and_eq (hSym p.1 p.2) hp_bound hqf_eq
      dsimp only [E₁] at hpE₁_zero
      have hvec_zero :
          s • gradW_tor p.1 - matVecMul (Minv p.1 p.2) (Q p.1 p.2) = 0 :=
        (quadForm3_eq_zero_iff_of_pd (hPD p.1 p.2) _).mp hpE₁_zero
      have hMinvQ :
          matVecMul (Minv p.1 p.2) (Q p.1 p.2) = s • gradW_tor p.1 :=
        (sub_eq_zero.mp hvec_zero).symm
      have hQ_eq : Q p.1 p.2 = (ΔJ / T) • gradW_tor p.1 := by
        calc
          Q p.1 p.2 = matVecMul (1 : M3) (Q p.1 p.2) := (matVecMul_one _).symm
          _ = matVecMul (Mref p.1 p.2 * Minv p.1 p.2) (Q p.1 p.2) := by rw [hInv p.1 p.2]
          _ = matVecMul (Mref p.1 p.2) (matVecMul (Minv p.1 p.2) (Q p.1 p.2)) :=
            (matVecMul_mul _ _ _).symm
          _ = matVecMul (Mref p.1 p.2) (s • gradW_tor p.1) := by rw [hMinvQ]
          _ = s • matVecMul (Mref p.1 p.2) (gradW_tor p.1) := matVecMul_smul _ _ _
          _ = s • (M_max • gradW_tor p.1) := by rw [hM_eig]
          _ = (s * M_max) • gradW_tor p.1 := smul_smul s M_max (gradW_tor p.1)
          _ = (ΔJ / T) • gradW_tor p.1 := by rw [hsM_eq]
      exact ⟨hQ_eq, hM_eig⟩
    · intro h_cond
      filter_upwards [h_cond] with p hp
      rcases hp with ⟨hQ_eq, hM_eig⟩
      change E₁ p + E₂ p = 0
      have hE₂_zero : E₂ p = 0 := by
        dsimp only [E₂]
        unfold quadForm3
        rw [hM_eig, real_inner_smul_right, real_inner_self_eq_norm_sq, sub_self, mul_zero]
      have hMinvQ : matVecMul (Minv p.1 p.2) (Q p.1 p.2) = s • gradW_tor p.1 := by
        have hBA : Minv p.1 p.2 * Mref p.1 p.2 = 1 := left_inv_of_right_inv (hInv p.1 p.2)
        calc
          matVecMul (Minv p.1 p.2) (Q p.1 p.2)
              = matVecMul (Minv p.1 p.2) ((ΔJ / T) • gradW_tor p.1) := by rw [hQ_eq]
          _ = matVecMul (Minv p.1 p.2) ((s * M_max) • gradW_tor p.1) := by rw [← hsM_eq]
          _ = matVecMul (Minv p.1 p.2) (s • (M_max • gradW_tor p.1)) := by
            rw [← smul_smul]
          _ = matVecMul (Minv p.1 p.2) (s • matVecMul (Mref p.1 p.2) (gradW_tor p.1)) := by
            rw [← hM_eig]
          _ = s • matVecMul (Minv p.1 p.2) (matVecMul (Mref p.1 p.2) (gradW_tor p.1)) :=
            matVecMul_smul _ _ _
          _ = s • matVecMul (Minv p.1 p.2 * Mref p.1 p.2) (gradW_tor p.1) := by
            rw [matVecMul_mul]
          _ = s • matVecMul (1 : M3) (gradW_tor p.1) := by rw [hBA]
          _ = s • gradW_tor p.1 := by rw [matVecMul_one]
      have hE₁_zero : E₁ p = 0 := by
        dsimp only [E₁]
        rw [hMinvQ, sub_self, quadForm3_zero]
      rw [hE₁_zero, hE₂_zero, add_zero]

/-- Theorem 3(3) (`thm:dissipation`, Part 3, Eq. `eq:thm3_power`):
Finite-time actuator power–efficiency ceiling and inverted Pólya isoperimetric hierarchy.
From the isothermal energy balance `E_dist₁ + F_el_iso₁ + F_chem₁ + W_out + D_ref = F_el_iso₀ + F_chem₀`
(with `E_dist₀ = 0`, `E_mix = F_chem₀ - F_chem₁ > 0`, and `η_qs = (E_mix - (F_el_iso₁ - F_el_iso₀)) / E_mix ∈ (0, 1)`):
1. `η(T) := W_out / E_mix ≤ η_qs - τ_geom / T`.
2. `W_out / T ≤ P_max(Ω₀) = E_mix η_qs² / (4 τ_geom) = M_max E_mix² η_qs² / (4 ΔJ² T_Ω)`.
3. At `T* = 2 τ_geom / η_qs`, `η(T*) ≤ (1/2) η_qs`, with strict inequality whenever
   `D_ref > (ΔJ)² T_Ω / (M_max T*)` or `E_dist₁ > 0`.
4. For all-permeable boundaries satisfying Pólya's isoperimetric inequality
   `PolyaIsoperimetricProp Ω₀ T_Ω` (`T_Ω ≤ T(B_{R_eq})`), spheres minimize both `P_max(Ω₀)`
   and `P_max(Ω₀) / V₀` at fixed volume and stroke parameters. (Partly permeable bodies
   still obey Parts 1–3 unconditionally.) -/
theorem theorem_3_part3
    {Ω₀ : Set E3} (hΩ_meas : MeasurableSet Ω₀) (hΩ_pos : 0 < volReal Ω₀)
    {T M_max T_Ω ΔJ E_mix η_qs W_out E_dist₁ D_ref F_el_iso₀ F_el_iso₁ F_chem₀ F_chem₁ : ℝ}
    (hT : 0 < T) (hM : 0 < M_max) (hTΩ : 0 < T_Ω) (hΔJ : ΔJ ≠ 0)
    (hEmix : 0 < E_mix) (hη0 : 0 < η_qs) (hη1 : η_qs < 1)
    (hEdist : 0 ≤ E_dist₁)
    (hD_floor : (ΔJ ^ 2 * T_Ω) / (M_max * T) ≤ D_ref)
    (hEmix_def : E_mix = F_chem₀ - F_chem₁)
    (hηqs_def : η_qs = (E_mix - (F_el_iso₁ - F_el_iso₀)) / E_mix)
    (hbal : E_dist₁ + F_el_iso₁ + F_chem₁ + W_out + D_ref = F_el_iso₀ + F_chem₀) :
    let τ_g := tauGeom ΔJ T_Ω M_max E_mix
    let P_max := P_max_ceiling E_mix η_qs τ_g
    let T_ball := ballTorsionalRigidity (equivBallRadius Ω₀)
    let P_max_ball := P_max_ceiling E_mix η_qs (tauGeom ΔJ T_ball M_max E_mix)
    W_out / E_mix ≤ η_qs - τ_g / T ∧
    W_out / T ≤ P_max ∧
    P_max = M_max * E_mix ^ 2 * η_qs ^ 2 / (4 * ΔJ ^ 2 * T_Ω) ∧
    (T = 2 * τ_g / η_qs →
      W_out / E_mix ≤ (1 / 2 : ℝ) * η_qs ∧
      (((ΔJ ^ 2 * T_Ω) / (M_max * T) < D_ref ∨ 0 < E_dist₁) →
        W_out / E_mix < (1 / 2 : ℝ) * η_qs)) ∧
    (PolyaIsoperimetricProp Ω₀ T_Ω →
      P_max_ball ≤ P_max ∧
      P_max_ball / volReal Ω₀ ≤ P_max / volReal Ω₀) := by
  intro τ_g P_max T_ball P_max_ball
  let _ := hΩ_meas
  have hT_ne : T ≠ 0 := ne_of_gt hT
  have hM_ne : M_max ≠ 0 := ne_of_gt hM
  have hTΩ_ne : T_Ω ≠ 0 := ne_of_gt hTΩ
  have hEmix_ne : E_mix ≠ 0 := ne_of_gt hEmix
  have hη0_ne : η_qs ≠ 0 := ne_of_gt hη0
  have hbudget : W_out ≤ E_mix * η_qs - E_dist₁ - D_ref := by
    have h1 : E_mix * η_qs = E_mix - (F_el_iso₁ - F_el_iso₀) := by
      rw [hηqs_def, mul_div_cancel₀ _ hEmix_ne]
    linarith
  have hΔJ2_pos : 0 < ΔJ ^ 2 := sq_pos_of_ne_zero hΔJ
  have hτ_pos : 0 < τ_g := by
    dsimp only [τ_g, tauGeom]
    exact div_pos (mul_pos hΔJ2_pos hTΩ) (mul_pos hM hEmix)
  have hτ_ne : τ_g ≠ 0 := ne_of_gt hτ_pos
  have hfloor_eq : (ΔJ ^ 2 * T_Ω) / (M_max * T) = E_mix * (τ_g / T) := by
    dsimp only [τ_g, tauGeom]
    field [hM_ne, hT_ne, hEmix_ne]
  have hmul_sub : E_mix * (η_qs - τ_g / T) = E_mix * η_qs - E_mix * (τ_g / T) :=
    mul_sub E_mix η_qs (τ_g / T)
  have hW_le : W_out ≤ E_mix * (η_qs - τ_g / T) := by
    linarith
  have h1 : W_out / E_mix ≤ η_qs - τ_g / T :=
    (div_le_iff₀' hEmix).mpr hW_le
  have h2 : W_out / T ≤ P_max := by
    have hWT : W_out / T ≤ (E_mix * (η_qs - τ_g / T)) / T :=
      div_le_div_of_nonneg_right hW_le (le_of_lt hT)
    have hdiff :
        P_max - (E_mix * (η_qs - τ_g / T)) / T =
          (E_mix / (4 * τ_g * T ^ 2)) * (2 * τ_g - η_qs * T) ^ 2 := by
      dsimp only [P_max, P_max_ceiling]
      field [hτ_ne, hT_ne]
    have hdiff_nonneg : 0 ≤ P_max - (E_mix * (η_qs - τ_g / T)) / T := by
      rw [hdiff]
      have hden_pos : 0 < 4 * τ_g * T ^ 2 :=
        mul_pos (mul_pos (by norm_num : (0 : ℝ) < 4) hτ_pos) (sq_pos_of_ne_zero hT_ne)
      exact mul_nonneg (div_nonneg (le_of_lt hEmix) (le_of_lt hden_pos)) (sq_nonneg _)
    exact hWT.trans (sub_nonneg.mp hdiff_nonneg)
  have h3 : P_max = M_max * E_mix ^ 2 * η_qs ^ 2 / (4 * ΔJ ^ 2 * T_Ω) := by
    dsimp only [P_max, τ_g, P_max_ceiling, tauGeom]
    field [hM_ne, hEmix_ne, hTΩ_ne, hΔJ]
  have h4 : T = 2 * τ_g / η_qs →
      W_out / E_mix ≤ (1 / 2 : ℝ) * η_qs ∧
      (((ΔJ ^ 2 * T_Ω) / (M_max * T) < D_ref ∨ 0 < E_dist₁) →
        W_out / E_mix < (1 / 2 : ℝ) * η_qs) := by
    intro hT_star
    have hη_half : η_qs - τ_g / T = (1 / 2 : ℝ) * η_qs := by
      rw [hT_star]
      field [hτ_ne, hη0_ne]
    refine ⟨h1.trans_eq hη_half, ?_⟩
    intro hstrict
    have hW_lt : W_out < E_mix * (η_qs - τ_g / T) := by
      rcases hstrict with hD_lt | hE_lt
      · linarith
      · linarith
    exact ((div_lt_iff₀' hEmix).mpr hW_lt).trans_eq hη_half
  refine ⟨h1, h2, h3, h4, ?_⟩
  intro hPolya
  have hT_le_ball : T_Ω ≤ T_ball := hPolya
  have hTball_pos : 0 < T_ball := lt_of_lt_of_le hTΩ hT_le_ball
  have hTball_ne : T_ball ≠ 0 := ne_of_gt hTball_pos
  have hP_ball_eq : P_max_ball = M_max * E_mix ^ 2 * η_qs ^ 2 / (4 * ΔJ ^ 2 * T_ball) := by
    dsimp only [P_max_ball, P_max_ceiling, tauGeom]
    field [hM_ne, hEmix_ne, hTball_ne, hΔJ]
  have h5 : P_max_ball ≤ P_max := by
    rw [hP_ball_eq, h3]
    have hnum_nonneg : 0 ≤ M_max * E_mix ^ 2 * η_qs ^ 2 :=
      mul_nonneg (mul_nonneg (le_of_lt hM) (sq_nonneg E_mix)) (sq_nonneg η_qs)
    have hc_pos : 0 < 4 * ΔJ ^ 2 :=
      mul_pos (by norm_num : (0 : ℝ) < 4) hΔJ2_pos
    have hden_pos : 0 < 4 * ΔJ ^ 2 * T_Ω := mul_pos hc_pos hTΩ
    have hden_le : 4 * ΔJ ^ 2 * T_Ω ≤ 4 * ΔJ ^ 2 * T_ball :=
      mul_le_mul_of_nonneg_left hT_le_ball (le_of_lt hc_pos)
    exact div_le_div_of_nonneg_left hnum_nonneg hden_pos hden_le
  have h6 : P_max_ball / volReal Ω₀ ≤ P_max / volReal Ω₀ :=
    div_le_div_of_nonneg_right h5 (le_of_lt hΩ_pos)
  exact ⟨h5, h6⟩

end PolymerGelSwelling

end
