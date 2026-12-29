-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PolymerGelSwelling.Defs
public import PolymerGelSwelling.Proofs.AlgebraAMGM
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic

/-!
# Theorem 4 and Corollary 1: Null-Lagrangian Coexistence Floor, 3D Elastic Suppression
# of Phase Separation, and Strict 3D Relaxation Gap

Formalizes Section 6 (Theorem 4 and Corollary 1):
- **Part (1):** Exact bulk null-Lagrangian coexistence distortion floor
  `E_dist[F] / V₀ ≥ (3G/2) (Jbar^{2/3} - ⟨J^{2/3}⟩) ≥ 0`, strict whenever `J` is non-constant a.e.
- **Part (2):** Exact convexity window `χ ≤ χ_supp = ½ (1 + √a_eff)²` yielding strict
  `W^{1,3}`-quasiconvexity `V₀⁻¹ ∫ W_FR(F) ≥ W_FR(Fbar) ≥ Ψ_iso(Jbar; μ = 0) = W_FR(Jbar^{1/3} R)`
  with complete equality characterizations (and invariance under constant `μ`).
- **Part (3):** Finiteness of `Φ**(Jbar)` and global coexistence floor
  `V₀⁻¹ ∫ W_FR(F) ≥ (3G/2) (Jbar^{2/3} - 1) + Φ**(Jbar) > -∞` for all `χ ∈ ℝ`.
- **Corollary 1:** Infimum attainment of `(G/2)(|Fbar|_F² - 3) + Φ**(Jbar)` iff `Φ(Jbar) = Φ**(Jbar)`,
  and strictly positive 3D relaxation gap whenever `Φ**(Jbar) < Φ(Jbar)`.
-/

@[expose] public section

noncomputable section

namespace PolymerGelSwelling

open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal RealInnerProductSpace BigOperators

private lemma volAvg_const {Ω₀ : Set E3} (hΩ_pos : 0 < volReal Ω₀) (c : ℝ) :
    volAvg Ω₀ (fun _ => c) = c := by
  unfold volAvg
  rw [setIntegral_const, measureReal_def, smul_eq_mul]
  exact inv_mul_cancel_left₀ hΩ_pos.ne' c

private lemma frobNormSq_nonneg (A : M3) : 0 ≤ frobNormSq A :=
  Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg (A i j)

private lemma entry_sq_le_frobNormSq (A : M3) (i j : Fin 3) : (A i j) ^ 2 ≤ frobNormSq A := by
  unfold frobNormSq
  calc (A i j) ^ 2 ≤ ∑ k : Fin 3, (A i k) ^ 2 :=
        Finset.single_le_sum (f := fun k : Fin 3 => (A i k) ^ 2)
          (fun k _ => sq_nonneg (A i k)) (Finset.mem_univ j)
    _ ≤ ∑ l : Fin 3, ∑ k : Fin 3, (A l k) ^ 2 :=
        Finset.single_le_sum (f := fun l : Fin 3 => ∑ k : Fin 3, (A l k) ^ 2)
          (fun l _ => Finset.sum_nonneg fun k _ => sq_nonneg (A l k)) (Finset.mem_univ i)

private lemma frobNormSq_eq_zero_iff (A : M3) : frobNormSq A = 0 ↔ A = 0 := by
  constructor
  · intro h
    ext i j
    rw [Matrix.zero_apply]
    have hle : (A i j) ^ 2 ≤ 0 := h ▸ entry_sq_le_frobNormSq A i j
    exact sq_eq_zero_iff.mp (le_antisymm hle (sq_nonneg (A i j)))
  · rintro rfl
    simp [frobNormSq]

private lemma frobNormSq_add (A B : M3) :
    frobNormSq (A + B) = frobNormSq A + 2 * frobInner A B + frobNormSq B := by
  unfold frobNormSq frobInner
  simp only [Fin.sum_univ_three, Matrix.add_apply]
  ring

private lemma integrableOn_frobInner_gradU {Ω₀ : Set E3} {Fbar : M3}
    (D : NullLagrangianDeformation Ω₀ Fbar) :
    IntegrableOn (fun x => frobInner Fbar (D.gradU x)) Ω₀ volume := by
  unfold IntegrableOn frobInner
  refine integrable_finsetSum Finset.univ fun i _ => ?_
  refine integrable_finsetSum Finset.univ fun j _ => ?_
  exact (D.hgradU_int i j).integrable.const_mul (Fbar i j)

private lemma integral_frobInner_gradU {Ω₀ : Set E3} {Fbar : M3}
    (D : NullLagrangianDeformation Ω₀ Fbar) :
    (∫ x in Ω₀, frobInner Fbar (D.gradU x)) = 0 := by
  unfold frobInner
  rw [integral_finsetSum Finset.univ (fun i _ =>
    integrable_finsetSum Finset.univ fun j _ =>
      (D.hgradU_int i j).integrable.const_mul (Fbar i j))]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [integral_finsetSum Finset.univ (fun j _ =>
    (D.hgradU_int i j).integrable.const_mul (Fbar i j))]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [integral_const_mul, D.hmean_gradU i j, mul_zero]

private lemma integrableOn_frobNormSq_F {Ω₀ : Set E3} (hΩ_fin : volume Ω₀ ≠ ⊤) {Fbar : M3}
    (D : NullLagrangianDeformation Ω₀ Fbar) :
    IntegrableOn (fun x => frobNormSq (D.F x)) Ω₀ volume := by
  have hrew : (fun x => frobNormSq (D.F x)) =
      fun x => (frobNormSq Fbar + 2 * frobInner Fbar (D.gradU x)) + frobNormSq (D.gradU x) := by
    ext x
    exact frobNormSq_add Fbar (D.gradU x)
  rw [hrew]
  have h1 : Integrable (fun _ : E3 => frobNormSq Fbar) (volume.restrict Ω₀) :=
    (integrableOn_const (hs := hΩ_fin)).integrable
  have h2 : Integrable (fun x : E3 => 2 * frobInner Fbar (D.gradU x)) (volume.restrict Ω₀) :=
    (integrableOn_frobInner_gradU D).integrable.const_mul 2
  exact (h1.add h2).add D.hgradU_sq_int.integrable

private lemma integral_frobNormSq_F {Ω₀ : Set E3} (hΩ_fin : volume Ω₀ ≠ ⊤) {Fbar : M3}
    (D : NullLagrangianDeformation Ω₀ Fbar) :
    (∫ x in Ω₀, frobNormSq (D.F x)) =
      volReal Ω₀ * frobNormSq Fbar + ∫ x in Ω₀, frobNormSq (D.gradU x) := by
  have hrew : (fun x => frobNormSq (D.F x)) =
      fun x => (frobNormSq Fbar + 2 * frobInner Fbar (D.gradU x)) + frobNormSq (D.gradU x) := by
    ext x
    exact frobNormSq_add Fbar (D.gradU x)
  have h1 : Integrable (fun _ : E3 => frobNormSq Fbar) (volume.restrict Ω₀) :=
    (integrableOn_const (hs := hΩ_fin)).integrable
  have h2 : Integrable (fun x : E3 => 2 * frobInner Fbar (D.gradU x)) (volume.restrict Ω₀) :=
    (integrableOn_frobInner_gradU D).integrable.const_mul 2
  rw [hrew, integral_add (h1.fun_add h2) D.hgradU_sq_int.integrable, integral_add h1 h2,
    setIntegral_const, measureReal_def, smul_eq_mul,
    integral_const_mul, integral_frobInner_gradU D, mul_zero, add_zero]
  rfl

private lemma rpow_one_third_sq {s : ℝ} (hs : 0 < s) :
    (s ^ ((1 : ℝ) / 3)) ^ 2 = s ^ ((2 : ℝ) / 3) := by
  calc (s ^ ((1 : ℝ) / 3)) ^ 2 = (s ^ ((1 : ℝ) / 3)) ^ ((2 : ℕ) : ℝ) :=
        (Real.rpow_natCast _ 2).symm
    _ = s ^ (((1 : ℝ) / 3) * ((2 : ℕ) : ℝ)) := (Real.rpow_mul hs.le _ _).symm
    _ = s ^ ((2 : ℝ) / 3) := by congr 1; norm_num

private lemma rpow_one_third_cubed {s : ℝ} (hs : 0 < s) :
    (s ^ ((1 : ℝ) / 3)) ^ 3 = s := by
  calc (s ^ ((1 : ℝ) / 3)) ^ 3 = (s ^ ((1 : ℝ) / 3)) ^ ((3 : ℕ) : ℝ) :=
        (Real.rpow_natCast _ 3).symm
    _ = s ^ (((1 : ℝ) / 3) * ((3 : ℕ) : ℝ)) := (Real.rpow_mul hs.le _ _).symm
    _ = s ^ (1 : ℝ) := by congr 1; norm_num
    _ = s := Real.rpow_one s

private lemma rpow_two_thirds_tangent {b s : ℝ} (hb : 0 < b) (hs : 0 < s) :
    0 ≤ (b ^ ((2 : ℝ) / 3) + (2 / (3 * b ^ ((1 : ℝ) / 3))) * (s - b)) - s ^ ((2 : ℝ) / 3) ∧
    ((b ^ ((2 : ℝ) / 3) + (2 / (3 * b ^ ((1 : ℝ) / 3))) * (s - b)) - s ^ ((2 : ℝ) / 3) = 0 ↔
      s = b) := by
  set u := s ^ ((1 : ℝ) / 3)
  set v := b ^ ((1 : ℝ) / 3)
  have hu_pos : 0 < u := Real.rpow_pos_of_pos hs _
  have hv_pos : 0 < v := Real.rpow_pos_of_pos hb _
  have h3v : (3 * v) ≠ 0 := by positivity
  have hid : (b ^ ((2 : ℝ) / 3) + (2 / (3 * v)) * (s - b)) - s ^ ((2 : ℝ) / 3) =
      (u - v) ^ 2 * (2 * u + v) / (3 * v) := by
    have hv2 : v ^ 2 = b ^ ((2 : ℝ) / 3) := rpow_one_third_sq hb
    have hu2 : u ^ 2 = s ^ ((2 : ℝ) / 3) := rpow_one_third_sq hs
    have hv3 : v ^ 3 = b := rpow_one_third_cubed hb
    have hu3 : u ^ 3 = s := rpow_one_third_cubed hs
    rw [← hv2, ← hu2, ← hv3, ← hu3]
    rw [eq_div_iff h3v]
    calc ((v ^ 2 + (2 / (3 * v)) * (u ^ 3 - v ^ 3)) - u ^ 2) * (3 * v)
        = (v ^ 2 - u ^ 2) * (3 * v) + ((2 / (3 * v)) * (3 * v)) * (u ^ 3 - v ^ 3) := by ring
      _ = (v ^ 2 - u ^ 2) * (3 * v) + 2 * (u ^ 3 - v ^ 3) := by
          rw [div_mul_cancel₀ 2 h3v]
      _ = (u - v) ^ 2 * (2 * u + v) := by ring
  rw [hid]
  refine ⟨by positivity, ?_⟩
  constructor
  · intro h0
    have hnum : (u - v) ^ 2 * (2 * u + v) = 0 := by
      rcases div_eq_zero_iff.mp h0 with h | h
      · exact h
      · exact absurd h h3v
    have huv : (u - v) ^ 2 = 0 := by
      rcases mul_eq_zero.mp hnum with h | h
      · exact h
      · exfalso; linarith
    have heq : u = v := sub_eq_zero.mp (sq_eq_zero_iff.mp huv)
    calc s = u ^ 3 := (rpow_one_third_cubed hs).symm
      _ = v ^ 3 := by rw [heq]
      _ = b := rpow_one_third_cubed hb
  · rintro rfl
    have heq : u = v := rfl
    rw [heq, sub_self]
    norm_num

/-- Theorem 4(1) (`thm:phase`, Part 1, Eq. `eq:thm4_dist_floor`):
Exact bulk null-Lagrangian coexistence distortion floor.
For any homogeneous gel (`G > 0`) on a measurable domain `Ω₀` of positive finite volume and
any admissible periodic or affine-Dirichlet `W^{1,3}` deformation `D : NullLagrangianDeformation Ω₀ Fbar`
with `Jbar = det Fbar > 1`, one has `⟨J⟩ = Jbar` and
`E_dist / V₀ ≥ (3G/2) (Jbar^{2/3} - ⟨J^{2/3}⟩) ≥ 0`,
with strict inequality `> 0` whenever `J` is not a.e. constant on `Ω₀`. -/
theorem theorem_4_part1
    {Ω₀ : Set E3} (hΩ_meas : MeasurableSet Ω₀) (hΩ_pos : 0 < volReal Ω₀) (hΩ_fin : volume Ω₀ ≠ ⊤)
    {G : ℝ} (hG : 0 < G) {Fbar : M3} (hJbar : 1 < Fbar.det)
    (D : NullLagrangianDeformation Ω₀ Fbar) :
    volAvg Ω₀ (fun x => (D.F x).det) = Fbar.det ∧
    (3 * G / 2) * (Fbar.det ^ ((2 : ℝ) / 3) - volAvg Ω₀ (fun x => ((D.F x).det) ^ ((2 : ℝ) / 3))) ≤
      E_dist Ω₀ (fun _ => G) D.F / volReal Ω₀ ∧
    0 ≤ (3 * G / 2) * (Fbar.det ^ ((2 : ℝ) / 3) - volAvg Ω₀ (fun x => ((D.F x).det) ^ ((2 : ℝ) / 3))) ∧
    ((¬ ∃ c : ℝ, ∀ᵐ x ∂(volume.restrict Ω₀), (D.F x).det = c) →
      0 < (3 * G / 2) * (Fbar.det ^ ((2 : ℝ) / 3) - volAvg Ω₀ (fun x => ((D.F x).det) ^ ((2 : ℝ) / 3)))) := by
  let _ := hΩ_meas
  let b := Fbar.det
  have hb : 0 < b := by unfold b; linarith
  let m := 2 / (3 * b ^ ((1 : ℝ) / 3))
  let μ_Ω := volume.restrict Ω₀
  let g : E3 → ℝ :=
    fun x => (b ^ ((2 : ℝ) / 3) + m * ((D.F x).det - b)) - ((D.F x).det) ^ ((2 : ℝ) / 3)
  have hg_nn : 0 ≤ᵐ[μ_Ω] g := by
    filter_upwards [D.hJ_gt_one] with x hx
    have hx' : 1 < (D.F x).det := hx
    have hJx : 0 < (D.F x).det := by linarith
    exact (rpow_two_thirds_tangent hb hJx).1
  have hconst_b23 : Integrable (fun _ : E3 => b ^ ((2 : ℝ) / 3)) μ_Ω :=
    (integrableOn_const (hs := hΩ_fin)).integrable
  have hconst_b : Integrable (fun _ : E3 => b) μ_Ω :=
    (integrableOn_const (hs := hΩ_fin)).integrable
  have hJ_int : Integrable (fun x : E3 => (D.F x).det) μ_Ω := D.hJ_int.integrable
  have hJ23_int : Integrable (fun x : E3 => ((D.F x).det) ^ ((2 : ℝ) / 3)) μ_Ω :=
    D.hJ23_int.integrable
  have hlin_int : Integrable (fun x : E3 => m * ((D.F x).det - b)) μ_Ω :=
    (hJ_int.sub hconst_b).const_mul m
  have hg_int : Integrable g μ_Ω :=
    (hconst_b23.fun_add hlin_int).sub hJ23_int
  have hg_avg : (volReal Ω₀)⁻¹ * (∫ x, g x ∂μ_Ω) =
      Fbar.det ^ ((2 : ℝ) / 3) - volAvg Ω₀ (fun x => ((D.F x).det) ^ ((2 : ℝ) / 3)) := by
    have hint : (∫ x, g x ∂μ_Ω) =
        volReal Ω₀ * b ^ ((2 : ℝ) / 3) +
        m * ((∫ x in Ω₀, (D.F x).det) - volReal Ω₀ * b) -
        ∫ x in Ω₀, ((D.F x).det) ^ ((2 : ℝ) / 3) := by
      dsimp only [g]
      rw [integral_sub (hconst_b23.fun_add hlin_int) hJ23_int,
        integral_add hconst_b23 hlin_int,
        integral_const_mul,
        integral_sub hJ_int hconst_b]
      simp only [μ_Ω, setIntegral_const, measureReal_def, smul_eq_mul]
      rfl
    have hdet : volAvg Ω₀ (fun x => (D.F x).det) = b := D.hball_det
    have hdet_int : (∫ x in Ω₀, (D.F x).det) = volReal Ω₀ * b := by
      unfold volAvg at hdet
      calc (∫ x in Ω₀, (D.F x).det)
          = volReal Ω₀ * ((volReal Ω₀)⁻¹ * ∫ x in Ω₀, (D.F x).det) := by
            rw [← mul_assoc, mul_inv_cancel₀ hΩ_pos.ne', one_mul]
        _ = volReal Ω₀ * b := by rw [hdet]
    unfold volAvg
    rw [hint, hdet_int, sub_self, mul_zero, add_zero, mul_sub,
      inv_mul_cancel_left₀ hΩ_pos.ne']
  refine ⟨D.hball_det, ?_, ?_, ?_⟩
  · have hFsq_int := (integrableOn_frobNormSq_F hΩ_fin D).integrable
    have h3J23_int := hJ23_int.const_mul 3
    have hEdist : E_dist Ω₀ (fun _ => G) D.F / volReal Ω₀ =
        (G / 2) * frobNormSq Fbar +
        (G / 2) * volAvg Ω₀ (fun x => frobNormSq (D.gradU x)) -
        (3 * G / 2) * volAvg Ω₀ (fun x => ((D.F x).det) ^ ((2 : ℝ) / 3)) := by
      unfold E_dist D_iso volAvg
      rw [integral_const_mul, integral_sub hFsq_int h3J23_int, integral_const_mul,
        integral_frobNormSq_F hΩ_fin D, div_eq_mul_inv]
      have hv : (volReal Ω₀)⁻¹ * volReal Ω₀ = 1 := inv_mul_cancel₀ hΩ_pos.ne'
      calc ((1 / 2 : ℝ) * (G * (volReal Ω₀ * frobNormSq Fbar +
              (∫ x in Ω₀, frobNormSq (D.gradU x)) -
              3 * ∫ x in Ω₀, ((D.F x).det) ^ ((2 : ℝ) / 3)))) * (volReal Ω₀)⁻¹
          = ((volReal Ω₀)⁻¹ * volReal Ω₀) * ((G / 2) * frobNormSq Fbar) +
            (G / 2) * ((volReal Ω₀)⁻¹ * ∫ x in Ω₀, frobNormSq (D.gradU x)) -
            (3 * G / 2) * ((volReal Ω₀)⁻¹ * ∫ x in Ω₀, ((D.F x).det) ^ ((2 : ℝ) / 3)) := by
            ring
        _ = (G / 2) * frobNormSq Fbar +
            (G / 2) * ((volReal Ω₀)⁻¹ * ∫ x in Ω₀, frobNormSq (D.gradU x)) -
            (3 * G / 2) * ((volReal Ω₀)⁻¹ * ∫ x in Ω₀, ((D.F x).det) ^ ((2 : ℝ) / 3)) := by
            rw [hv, one_mul]
    have hdiff : ((G / 2) * frobNormSq Fbar +
          (G / 2) * volAvg Ω₀ (fun x => frobNormSq (D.gradU x)) -
          (3 * G / 2) * volAvg Ω₀ (fun x => ((D.F x).det) ^ ((2 : ℝ) / 3))) -
        (3 * G / 2) * (Fbar.det ^ ((2 : ℝ) / 3) -
          volAvg Ω₀ (fun x => ((D.F x).det) ^ ((2 : ℝ) / 3))) =
        (G / 2) * D_iso Fbar +
        (G / 2) * volAvg Ω₀ (fun x => frobNormSq (D.gradU x)) := by
      unfold D_iso
      ring
    have hDiso_nn : 0 ≤ (G / 2) * D_iso Fbar :=
      mul_nonneg (by positivity) (D_iso_nonneg hb)
    have hgrad_nn : 0 ≤ (G / 2) * volAvg Ω₀ (fun x => frobNormSq (D.gradU x)) :=
      mul_nonneg (by positivity)
        (mul_nonneg (inv_nonneg.mpr hΩ_pos.le)
          (integral_nonneg fun x => frobNormSq_nonneg (D.gradU x)))
    rw [hEdist]
    linarith
  · have hg_int_nn : 0 ≤ ∫ x, g x ∂μ_Ω := integral_nonneg_of_ae hg_nn
    rw [← hg_avg]
    positivity
  · intro hnot_const
    rw [← hg_avg]
    have hg_int_pos : 0 < ∫ x, g x ∂μ_Ω := by
      rcases lt_or_eq_of_le (integral_nonneg_of_ae hg_nn) with hpos | hzero
      · exact hpos
      · exfalso
        have hae0 : g =ᵐ[μ_Ω] 0 :=
          (integral_eq_zero_iff_of_nonneg_ae hg_nn hg_int).mp hzero.symm
        apply hnot_const
        refine ⟨b, ?_⟩
        filter_upwards [D.hJ_gt_one, hae0] with x hx hgx
        have hx' : 1 < (D.F x).det := hx
        have hJx : 0 < (D.F x).det := by linarith
        exact (rpow_two_thirds_tangent hb hJx).2.mp hgx
    positivity

private def phi1 (kBT v_s a_val χ J : ℝ) : ℝ :=
  (kBT / v_s) * (-a_val / J + Real.log (1 - 1 / J) + 1 / J + χ / J ^ 2)

private def phi2 (kBT v_s a_val χ J : ℝ) : ℝ :=
  (kBT / v_s) * (a_val / J ^ 2 + 1 / (J ^ 2 * (J - 1)) - 2 * χ / J ^ 3)

private lemma hasDerivAt_Phi (kBT v_s a_val χ : ℝ) {J : ℝ} (hJ : 1 < J) :
    HasDerivAt (Phi kBT v_s a_val χ) (phi1 kBT v_s a_val χ J) J := by
  have hJ0 : J ≠ 0 := by linarith
  have hJ1 : J - 1 ≠ 0 := by linarith
  have hu_eq : 1 - 1 / J = (J - 1) / J := by
    rw [sub_div, div_self hJ0]
  have hu_ne : 1 - 1 / J ≠ 0 := by
    rw [hu_eq]
    exact div_ne_zero hJ1 hJ0
  have h_inv : HasDerivAt (fun y : ℝ => 1 / y) (-(J ^ 2)⁻¹) J := by
    simpa only [one_div] using hasDerivAt_inv hJ0
  have hu : HasDerivAt (fun y : ℝ => 1 - 1 / y) ((J ^ 2)⁻¹) J := by
    simpa only [zero_sub, neg_neg] using (hasDerivAt_const J (1 : ℝ)).fun_sub h_inv
  have hlog_u : HasDerivAt (fun y : ℝ => Real.log (1 - 1 / y))
      ((J ^ 2)⁻¹ / (1 - 1 / J)) J := hu.log hu_ne
  have hsub1 : HasDerivAt (fun y : ℝ => y - 1) 1 J := by
    simpa only [sub_zero] using (hasDerivAt_id' J).fun_sub (hasDerivAt_const J (1 : ℝ))
  have hprod : HasDerivAt (fun y : ℝ => (y - 1) * Real.log (1 - 1 / y))
      (1 * Real.log (1 - 1 / J) + (J - 1) * ((J ^ 2)⁻¹ / (1 - 1 / J))) J :=
    hsub1.fun_mul hlog_u
  have hchi_u : HasDerivAt (fun y : ℝ => χ * (1 - 1 / y)) (χ * (J ^ 2)⁻¹) J :=
    hu.const_mul χ
  have hWmix : HasDerivAt (W_mix kBT v_s χ)
      ((kBT / v_s) * ((1 * Real.log (1 - 1 / J) + (J - 1) * ((J ^ 2)⁻¹ / (1 - 1 / J))) +
        χ * (J ^ 2)⁻¹)) J :=
    (hprod.fun_add hchi_u).const_mul (kBT / v_s)
  have hterm1 : HasDerivAt (fun y : ℝ => -(kBT / v_s) * a_val * Real.log y)
      (-(kBT / v_s) * a_val * J⁻¹) J :=
    (Real.hasDerivAt_log hJ0).const_mul (-(kBT / v_s) * a_val)
  have h_rat : (J - 1) * ((J ^ 2)⁻¹ / (1 - 1 / J)) = 1 / J := by
    rw [hu_eq]
    field_simp [hJ0, hJ1]
  have hcomb := hterm1.fun_add hWmix
  have hder : -(kBT / v_s) * a_val * J⁻¹ +
      (kBT / v_s) * ((1 * Real.log (1 - 1 / J) + (J - 1) * ((J ^ 2)⁻¹ / (1 - 1 / J))) +
        χ * (J ^ 2)⁻¹) = phi1 kBT v_s a_val χ J := by
    unfold phi1
    rw [h_rat]
    simp only [div_eq_mul_inv]
    ring
  rw [hder] at hcomb
  exact hcomb

private lemma hasDerivAt_phi1 (kBT v_s a_val χ : ℝ) {J : ℝ} (hJ : 1 < J) :
    HasDerivAt (phi1 kBT v_s a_val χ) (phi2 kBT v_s a_val χ J) J := by
  have hJ0 : J ≠ 0 := by linarith
  have hJ1 : J - 1 ≠ 0 := by linarith
  have hu_eq : 1 - 1 / J = (J - 1) / J := by
    rw [sub_div, div_self hJ0]
  have hu_ne : 1 - 1 / J ≠ 0 := by
    rw [hu_eq]
    exact div_ne_zero hJ1 hJ0
  have h_inv : HasDerivAt (fun y : ℝ => 1 / y) (-(J ^ 2)⁻¹) J := by
    simpa only [one_div] using hasDerivAt_inv hJ0
  have hu : HasDerivAt (fun y : ℝ => 1 - 1 / y) ((J ^ 2)⁻¹) J := by
    simpa only [zero_sub, neg_neg] using (hasDerivAt_const J (1 : ℝ)).fun_sub h_inv
  have hlog_u : HasDerivAt (fun y : ℝ => Real.log (1 - 1 / y))
      ((J ^ 2)⁻¹ / (1 - 1 / J)) J := hu.log hu_ne
  have h_lin : HasDerivAt (fun y : ℝ => (1 - a_val) * (1 / y))
      ((1 - a_val) * (-(J ^ 2)⁻¹)) J := h_inv.const_mul (1 - a_val)
  have h_sq : HasDerivAt (fun y : ℝ => χ * (y ^ 2)⁻¹)
      (χ * (-(((2 : ℕ) : ℝ) * J ^ (2 - 1)) / (J ^ 2) ^ 2)) J :=
    ((hasDerivAt_pow 2 J).fun_inv (pow_ne_zero 2 hJ0)).const_mul χ
  have hcomb := ((h_lin.fun_add hlog_u).fun_add h_sq).const_mul (kBT / v_s)
  have hfun : phi1 kBT v_s a_val χ =
      fun y : ℝ => (kBT / v_s) *
        (((1 - a_val) * (1 / y) + Real.log (1 - 1 / y)) + χ * (y ^ 2)⁻¹) := by
    ext y
    unfold phi1
    simp only [div_eq_mul_inv]
    ring
  rw [hfun]
  convert hcomb using 1
  unfold phi2
  congr 1
  rw [hu_eq]
  norm_num only
  field_simp [hJ0, hJ1] <;> ring

private lemma phi2_factor (kBT v_s : ℝ) {a_val : ℝ} (ha : 0 ≤ a_val) (χ : ℝ)
    {J : ℝ} (hJ : 1 < J) :
    phi2 kBT v_s a_val χ J =
      (kBT / v_s) * ((1 / J ^ 3) *
        ((Real.sqrt a_val * (J - 1) - 1) ^ 2 / (J - 1) +
          ((1 + Real.sqrt a_val) ^ 2 - 2 * χ))) := by
  have hJ0 : J ≠ 0 := by linarith
  have hJ1 : J - 1 ≠ 0 := by linarith
  unfold phi2
  congr 1
  set s := Real.sqrt a_val
  have hs2 : a_val = s ^ 2 := (Real.sq_sqrt ha).symm
  rw [hs2]
  field_simp [hJ0, hJ1] <;> ring

/-- Exact second-derivative factorization of `Φ` (Step 4.3):
for `kBT, v_s > 0`, `a_eff ≥ 0`, `J > 1`, `t = J - 1 > 0`,
`(v_s / kBT) Φ''(J) = (1 / J³) ( (√a_eff t - 1)² / t + (1 + √a_eff)² - 2χ )`.
Hence for `χ ≤ ½ (1 + √a_eff)²`, `Φ` is strictly convex on `(1, ∞)`. -/
theorem phi_strictConvexOn_Ioi
    {kBT v_s G χ α f_ion : ℝ} (hkBT : 0 < kBT) (hvs : 0 < v_s) (hG : 0 < G)
    (hα : 0 ≤ α) (hfion : 0 ≤ f_ion) (hχ : χ ≤ chi_supp kBT v_s G α f_ion) :
    StrictConvexOn ℝ (Set.Ioi (1 : ℝ)) (Phi kBT v_s (a_eff kBT v_s G α f_ion) χ) := by
  set a_val := a_eff kBT v_s G α f_ion
  have ha : 0 ≤ a_val := by
    unfold a_val a_eff
    positivity
  set s := Real.sqrt a_val
  have hc_pos : 0 < kBT / v_s := div_pos hkBT hvs
  have hχ_gap : 0 ≤ (1 + s) ^ 2 - 2 * χ := by
    have hcs : chi_supp kBT v_s G α f_ion = (1 / 2 : ℝ) * (1 + s) ^ 2 := rfl
    linarith
  have hphi2_nn : ∀ J ∈ Set.Ioi (1 : ℝ), 0 ≤ phi2 kBT v_s a_val χ J := by
    intro J hJ
    rw [mem_Ioi] at hJ
    rw [phi2_factor kBT v_s ha χ hJ]
    have hJ0 : 0 < J := by linarith
    have hJ1 : 0 < J - 1 := sub_pos.mpr hJ
    change 0 ≤ (kBT / v_s) * ((1 / J ^ 3) *
      ((s * (J - 1) - 1) ^ 2 / (J - 1) + ((1 + s) ^ 2 - 2 * χ)))
    positivity
  have hphi2_pos_of_ne : ∀ J : ℝ, 1 < J → s * (J - 1) ≠ 1 →
      0 < phi2 kBT v_s a_val χ J := by
    intro J hJ hne
    rw [phi2_factor kBT v_s ha χ hJ]
    have hJ0 : 0 < J := by linarith
    have hJ1 : 0 < J - 1 := sub_pos.mpr hJ
    have hsq_pos : 0 < (s * (J - 1) - 1) ^ 2 :=
      sq_pos_iff.mpr (sub_ne_zero.mpr hne)
    have hdiv_pos : 0 < (s * (J - 1) - 1) ^ 2 / (J - 1) := div_pos hsq_pos hJ1
    have hsum_pos : 0 < (s * (J - 1) - 1) ^ 2 / (J - 1) + ((1 + s) ^ 2 - 2 * χ) := by
      linarith
    change 0 < (kBT / v_s) * ((1 / J ^ 3) *
      ((s * (J - 1) - 1) ^ 2 / (J - 1) + ((1 + s) ^ 2 - 2 * χ)))
    positivity
  have hphi1_cont : ContinuousOn (phi1 kBT v_s a_val χ) (Set.Ioi (1 : ℝ)) :=
    fun J hJ => (hasDerivAt_phi1 kBT v_s a_val χ hJ).continuousAt.continuousWithinAt
  have hphi1_diff : DifferentiableOn ℝ (phi1 kBT v_s a_val χ)
      (interior (Set.Ioi (1 : ℝ))) := by
    rw [interior_Ioi]
    exact fun J hJ => (hasDerivAt_phi1 kBT v_s a_val χ hJ).differentiableAt.differentiableWithinAt
  have hphi1_mono : MonotoneOn (phi1 kBT v_s a_val χ) (Set.Ioi (1 : ℝ)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ioi (1 : ℝ)) hphi1_cont hphi1_diff ?_
    rw [interior_Ioi]
    intro J hJ
    rw [(hasDerivAt_phi1 kBT v_s a_val χ hJ).deriv]
    exact hphi2_nn J hJ
  have hstrict_sub : ∀ u v : ℝ, 1 < u → u < v →
      (∀ J ∈ Set.Ioo u v, s * (J - 1) ≠ 1) →
      phi1 kBT v_s a_val χ u < phi1 kBT v_s a_val χ v := by
    intro u v hu huv hno_zero
    have hsub : Set.Icc u v ⊆ Set.Ioi (1 : ℝ) :=
      fun J hJ => lt_of_lt_of_le hu hJ.1
    have hsm : StrictMonoOn (phi1 kBT v_s a_val χ) (Set.Icc u v) := by
      refine strictMonoOn_of_deriv_pos (convex_Icc u v) (hphi1_cont.mono hsub) ?_
      rw [interior_Icc]
      intro J hJ
      have hJ1 : 1 < J := lt_trans hu hJ.1
      rw [(hasDerivAt_phi1 kBT v_s a_val χ hJ1).deriv]
      exact hphi2_pos_of_ne J hJ1 (hno_zero J hJ)
    exact hsm (left_mem_Icc.mpr huv.le) (right_mem_Icc.mpr huv.le) huv
  have hphi1_strict : StrictMonoOn (phi1 kBT v_s a_val χ) (Set.Ioi (1 : ℝ)) := by
    intro x hx y hy hxy
    rw [mem_Ioi] at hx hy
    by_cases hs0 : s = 0
    · refine hstrict_sub x y hx hxy fun J _ => ?_
      rw [hs0, zero_mul]
      norm_num
    · set m := (x + y) / 2
      have hxm : x < m := by unfold m; linarith
      have hmy : m < y := by unfold m; linarith
      have hm1 : 1 < m := lt_trans hx hxm
      set J₀ := 1 + 1 / s
      by_cases hmJ : J₀ ≤ m
      · have hle : phi1 kBT v_s a_val χ x ≤ phi1 kBT v_s a_val χ m :=
          hphi1_mono hx hm1 hxm.le
        have hlt : phi1 kBT v_s a_val χ m < phi1 kBT v_s a_val χ y := by
          refine hstrict_sub m y hm1 hmy fun J hJ h_eq => ?_
          have hJJ0 : J = J₀ := by
            have : J - 1 = 1 / s := (eq_div_iff hs0).mpr (by linarith)
            unfold J₀
            linarith
          linarith [hJ.1, hJJ0, hmJ]
        exact lt_of_le_of_lt hle hlt
      · push_neg at hmJ
        have hlt : phi1 kBT v_s a_val χ x < phi1 kBT v_s a_val χ m := by
          refine hstrict_sub x m hx hxm fun J hJ h_eq => ?_
          have hJJ0 : J = J₀ := by
            have : J - 1 = 1 / s := (eq_div_iff hs0).mpr (by linarith)
            unfold J₀
            linarith
          linarith [hJ.2, hJJ0, hmJ]
        have hle : phi1 kBT v_s a_val χ m ≤ phi1 kBT v_s a_val χ y :=
          hphi1_mono hm1 hy hmy.le
        exact lt_of_lt_of_le hlt hle
  have hPhi_cont : ContinuousOn (Phi kBT v_s a_val χ) (Set.Ioi (1 : ℝ)) :=
    fun J hJ => (hasDerivAt_Phi kBT v_s a_val χ hJ).continuousAt.continuousWithinAt
  refine StrictMonoOn.strictConvexOn_of_deriv (convex_Ioi (1 : ℝ)) hPhi_cont ?_
  rw [interior_Ioi]
  intro x hx y hy hxy
  rw [(hasDerivAt_Phi kBT v_s a_val χ hx).deriv, (hasDerivAt_Phi kBT v_s a_val χ hy).deriv]
  exact hphi1_strict hx hy hxy

private lemma integrableOn_trace_term {Ω₀ : Set E3} (hΩ_fin : volume Ω₀ ≠ ⊤)
    (G : ℝ) {Fbar : M3} (D : NullLagrangianDeformation Ω₀ Fbar) :
    IntegrableOn (fun x => (G / 2) * (frobNormSq (D.F x) - 3)) Ω₀ volume :=
  (((integrableOn_frobNormSq_F hΩ_fin D).integrable.sub'
    (integrableOn_const (hs := hΩ_fin)).integrable).const_mul (G / 2))

private lemma integrableOn_Phi_det {Ω₀ : Set E3} (hΩ_fin : volume Ω₀ ≠ ⊤)
    {kBT v_s G χ α f_ion : ℝ} (hkBT : 0 < kBT) (hvs : 0 < v_s)
    {Fbar : M3} (D : NullLagrangianDeformation Ω₀ Fbar)
    (hW_int : IntegrableOn (fun x => W_FR kBT v_s G χ α f_ion (D.F x)) Ω₀ volume) :
    IntegrableOn (fun x => Phi kBT v_s (a_eff kBT v_s G α f_ion) χ (D.F x).det) Ω₀ volume := by
  have hrew : (fun x => Phi kBT v_s (a_eff kBT v_s G α f_ion) χ (D.F x).det) =
      fun x => W_FR kBT v_s G χ α f_ion (D.F x) - (G / 2) * (frobNormSq (D.F x) - 3) := by
    ext x
    have h := W_FR_eq_trace_add_Phi (G := G) (χ := χ) (α := α) (f_ion := f_ion)
      hkBT.ne' hvs.ne' (D.F x)
    linarith
  rw [hrew]
  exact hW_int.fun_sub (integrableOn_trace_term hΩ_fin G D)

private lemma volAvg_W_FR_split {Ω₀ : Set E3} (hΩ_pos : 0 < volReal Ω₀)
    (hΩ_fin : volume Ω₀ ≠ ⊤) {kBT v_s G χ α f_ion : ℝ} (hkBT : 0 < kBT) (hvs : 0 < v_s)
    {Fbar : M3} (D : NullLagrangianDeformation Ω₀ Fbar)
    (hW_int : IntegrableOn (fun x => W_FR kBT v_s G χ α f_ion (D.F x)) Ω₀ volume) :
    volAvg Ω₀ (fun x => W_FR kBT v_s G χ α f_ion (D.F x)) =
      (G / 2) * (frobNormSq Fbar - 3) +
      (G / 2) * volAvg Ω₀ (fun x => frobNormSq (D.gradU x)) +
      volAvg Ω₀ (fun x => Phi kBT v_s (a_eff kBT v_s G α f_ion) χ (D.F x).det) := by
  have hPhi := integrableOn_Phi_det hΩ_fin hkBT hvs D hW_int
  have htr := integrableOn_trace_term hΩ_fin G D
  have hFsq := integrableOn_frobNormSq_F hΩ_fin D
  have h3 : IntegrableOn (fun _ : E3 => (3 : ℝ)) Ω₀ volume := integrableOn_const (hs := hΩ_fin)
  have hrew : (fun x => W_FR kBT v_s G χ α f_ion (D.F x)) =
      fun x => (G / 2) * (frobNormSq (D.F x) - 3) +
        Phi kBT v_s (a_eff kBT v_s G α f_ion) χ (D.F x).det := by
    ext x
    exact W_FR_eq_trace_add_Phi hkBT.ne' hvs.ne' (D.F x)
  have hint_split : (∫ x in Ω₀, W_FR kBT v_s G χ α f_ion (D.F x)) =
      (G / 2) * ((∫ x in Ω₀, frobNormSq (D.F x)) - volReal Ω₀ * 3) +
        ∫ x in Ω₀, Phi kBT v_s (a_eff kBT v_s G α f_ion) χ (D.F x).det := by
    rw [hrew, integral_add htr.integrable hPhi.integrable, integral_const_mul,
      integral_sub hFsq.integrable h3.integrable, setIntegral_const, measureReal_def, smul_eq_mul]
    rfl
  unfold volAvg
  rw [hint_split, integral_frobNormSq_F hΩ_fin D]
  have hv : (volReal Ω₀)⁻¹ * volReal Ω₀ = 1 := inv_mul_cancel₀ hΩ_pos.ne'
  calc (volReal Ω₀)⁻¹ *
        ((G / 2) * (volReal Ω₀ * frobNormSq Fbar + (∫ x in Ω₀, frobNormSq (D.gradU x)) -
          volReal Ω₀ * 3) +
        ∫ x in Ω₀, Phi kBT v_s (a_eff kBT v_s G α f_ion) χ (D.F x).det)
      = ((volReal Ω₀)⁻¹ * volReal Ω₀) * ((G / 2) * (frobNormSq Fbar - 3)) +
        (G / 2) * ((volReal Ω₀)⁻¹ * ∫ x in Ω₀, frobNormSq (D.gradU x)) +
        (volReal Ω₀)⁻¹ * ∫ x in Ω₀, Phi kBT v_s (a_eff kBT v_s G α f_ion) χ (D.F x).det := by
        ring
    _ = (G / 2) * (frobNormSq Fbar - 3) +
        (G / 2) * ((volReal Ω₀)⁻¹ * ∫ x in Ω₀, frobNormSq (D.gradU x)) +
        (volReal Ω₀)⁻¹ * ∫ x in Ω₀, Phi kBT v_s (a_eff kBT v_s G α f_ion) χ (D.F x).det := by
        rw [hv, one_mul]

/-- Theorem 4(2) (`thm:phase`, Part 2, Eq. `eq:thm4_quasiconvex`):
Global 3D nonlinear stability window beyond 1D non-convexity.
For `χ ≤ χ_supp = ½ (1 + √a_eff)²` and any admissible deformation `D` with `det Fbar = Jbar > 1`:
1. `V₀⁻¹ ∫_{Ω₀} W_FR(∇χ) ≥ W_FR(Fbar) ≥ Ψ_iso(Jbar; 0) = W_FR(Jbar^{1/3} R)` for all `R ∈ SO(3)`.
2. First equality holds iff `∇χ = Fbar` a.e. on `Ω₀`.
3. Second equality holds iff `∃ R ∈ SO(3), Fbar = Jbar^{1/3} • R`.
4. At any constant chemical potential `μ : ℝ`, the grand potential satisfies the same inequality
   `V₀⁻¹ Ω_FR[∇χ; μ] ≥ W_FR(Fbar) - (μ / v_s) (Jbar - 1) ≥ Ψ_iso(Jbar; μ)`. -/
theorem theorem_4_part2
    {Ω₀ : Set E3} (hΩ_meas : MeasurableSet Ω₀) (hΩ_pos : 0 < volReal Ω₀) (hΩ_fin : volume Ω₀ ≠ ⊤)
    {kBT v_s G χ α f_ion μ : ℝ} (hkBT : 0 < kBT) (hvs : 0 < v_s) (hG : 0 < G)
    (hα : 0 ≤ α) (hfion : 0 ≤ f_ion) (hχ : χ ≤ chi_supp kBT v_s G α f_ion)
    {Fbar : M3} (hJbar : 1 < Fbar.det)
    (D : NullLagrangianDeformation Ω₀ Fbar)
    (hW_int : IntegrableOn (fun x => W_FR kBT v_s G χ α f_ion (D.F x)) Ω₀ volume) :
    W_FR kBT v_s G χ α f_ion Fbar ≤ volAvg Ω₀ (fun x => W_FR kBT v_s G χ α f_ion (D.F x)) ∧
    Psi_iso kBT v_s G χ α f_ion 0 Fbar.det ≤ W_FR kBT v_s G χ α f_ion Fbar ∧
    (∀ R : M3, IsSO3 R →
      W_FR kBT v_s G χ α f_ion (Fbar.det ^ ((1 : ℝ) / 3) • R) =
        Psi_iso kBT v_s G χ α f_ion 0 Fbar.det) ∧
    (volAvg Ω₀ (fun x => W_FR kBT v_s G χ α f_ion (D.F x)) = W_FR kBT v_s G χ α f_ion Fbar ↔
      ∀ᵐ x ∂(volume.restrict Ω₀), D.F x = Fbar) ∧
    (W_FR kBT v_s G χ α f_ion Fbar = Psi_iso kBT v_s G χ α f_ion 0 Fbar.det ↔
      ∃ R : M3, IsSO3 R ∧ Fbar = Fbar.det ^ ((1 : ℝ) / 3) • R) ∧
    Psi_iso kBT v_s G χ α f_ion μ Fbar.det ≤
      W_FR kBT v_s G χ α f_ion Fbar - (μ / v_s) * (Fbar.det - 1) ∧
    W_FR kBT v_s G χ α f_ion Fbar - (μ / v_s) * (Fbar.det - 1) ≤
      Omega_FR Ω₀ kBT v_s α f_ion μ (fun _ => G) (fun _ => χ) D.F / volReal Ω₀ := by
  let _ := hΩ_meas
  let a_val := a_eff kBT v_s G α f_ion
  let Jbar := Fbar.det
  have hJbar_pos : 0 < Fbar.det := by linarith
  have hstrict : StrictConvexOn ℝ (Set.Ioi (1 : ℝ)) (Phi kBT v_s a_val χ) :=
    phi_strictConvexOn_Ioi hkBT hvs hG hα hfion hχ
  let m := phi1 kBT v_s a_val χ Jbar
  have hderiv : HasDerivAt (Phi kBT v_s a_val χ) m Jbar :=
    hasDerivAt_Phi kBT v_s a_val χ hJbar
  have htan : ∀ s : ℝ, 1 < s →
      Phi kBT v_s a_val χ Jbar + m * (s - Jbar) ≤ Phi kBT v_s a_val χ s := by
    intro s hs
    rcases lt_trichotomy Jbar s with hlt | rfl | hgt
    · have hsl := hstrict.lt_slope_of_hasDerivAt hJbar hs hlt hderiv
      rw [slope_def_field] at hsl
      have hmul : m * (s - Jbar) < Phi kBT v_s a_val χ s - Phi kBT v_s a_val χ Jbar :=
        (lt_div_iff₀ (sub_pos.mpr hlt)).mp hsl
      linarith
    · linarith
    · have hsl := hstrict.slope_lt_of_hasDerivAt hs hJbar hgt hderiv
      rw [slope_def_field] at hsl
      have hmul : Phi kBT v_s a_val χ Jbar - Phi kBT v_s a_val χ s < m * (Jbar - s) :=
        (div_lt_iff₀ (sub_pos.mpr hgt)).mp hsl
      linarith
  let μ_Ω := volume.restrict Ω₀
  have hPhi_int := integrableOn_Phi_det hΩ_fin hkBT hvs D hW_int
  have hc1 : Integrable (fun _ : E3 => Phi kBT v_s a_val χ Jbar) μ_Ω :=
    (integrableOn_const (hs := hΩ_fin)).integrable
  have hc2 : Integrable (fun _ : E3 => Jbar) μ_Ω :=
    (integrableOn_const (hs := hΩ_fin)).integrable
  have hJ_int : Integrable (fun x : E3 => (D.F x).det) μ_Ω := D.hJ_int.integrable
  have hlin_int : Integrable (fun x : E3 => m * ((D.F x).det - Jbar)) μ_Ω :=
    (hJ_int.sub hc2).const_mul m
  have htan_ae : (fun x : E3 => Phi kBT v_s a_val χ Jbar + m * ((D.F x).det - Jbar)) ≤ᵐ[μ_Ω]
      (fun x : E3 => Phi kBT v_s a_val χ (D.F x).det) := by
    filter_upwards [D.hJ_gt_one] with x hx
    have hx' : 1 < (D.F x).det := hx
    exact htan (D.F x).det hx'
  have htan_int_le := integral_mono_ae (hc1.fun_add hlin_int) hPhi_int.integrable htan_ae
  have hdet : volAvg Ω₀ (fun x => (D.F x).det) = Jbar := D.hball_det
  have hdet_int : (∫ x in Ω₀, (D.F x).det) = volReal Ω₀ * Jbar := by
    unfold volAvg at hdet
    calc (∫ x in Ω₀, (D.F x).det)
        = volReal Ω₀ * ((volReal Ω₀)⁻¹ * ∫ x in Ω₀, (D.F x).det) := by
          rw [← mul_assoc, mul_inv_cancel₀ hΩ_pos.ne', one_mul]
      _ = volReal Ω₀ * Jbar := by rw [hdet]
  have htan_lhs : (∫ x, (Phi kBT v_s a_val χ Jbar + m * ((D.F x).det - Jbar)) ∂μ_Ω) =
      volReal Ω₀ * Phi kBT v_s a_val χ Jbar := by
    rw [integral_add hc1 hlin_int, integral_const_mul, integral_sub hJ_int hc2]
    simp only [μ_Ω, setIntegral_const, measureReal_def, smul_eq_mul]
    change volReal Ω₀ * Phi kBT v_s a_val χ Jbar +
      m * ((∫ x in Ω₀, (D.F x).det) - volReal Ω₀ * Jbar) =
      volReal Ω₀ * Phi kBT v_s a_val χ Jbar
    rw [hdet_int, sub_self, mul_zero, add_zero]
  have hPhi_le : Phi kBT v_s a_val χ Jbar ≤
      volAvg Ω₀ (fun x => Phi kBT v_s a_val χ (D.F x).det) := by
    unfold volAvg
    have hmul := mul_le_mul_of_nonneg_left htan_int_le (inv_nonneg.mpr hΩ_pos.le)
    rw [htan_lhs, inv_mul_cancel_left₀ hΩ_pos.ne'] at hmul
    exact hmul
  have hsplit : volAvg Ω₀ (fun x => W_FR kBT v_s G χ α f_ion (D.F x)) =
      (G / 2) * (frobNormSq Fbar - 3) +
      (G / 2) * volAvg Ω₀ (fun x => frobNormSq (D.gradU x)) +
      volAvg Ω₀ (fun x => Phi kBT v_s a_val χ (D.F x).det) :=
    volAvg_W_FR_split hΩ_pos hΩ_fin hkBT hvs D hW_int
  have hFbar_split : W_FR kBT v_s G χ α f_ion Fbar =
      (G / 2) * (frobNormSq Fbar - 3) + Phi kBT v_s a_val χ Jbar :=
    W_FR_eq_trace_add_Phi (G := G) (χ := χ) (α := α) (f_ion := f_ion) hkBT.ne' hvs.ne' Fbar
  have hgrad_avg_nn : 0 ≤ volAvg Ω₀ (fun x => frobNormSq (D.gradU x)) :=
    mul_nonneg (inv_nonneg.mpr hΩ_pos.le)
      (integral_nonneg fun x => frobNormSq_nonneg (D.gradU x))
  have hGgrad : 0 ≤ (G / 2) * volAvg Ω₀ (fun x => frobNormSq (D.gradU x)) :=
    mul_nonneg (by positivity) hgrad_avg_nn
  have h1 : W_FR kBT v_s G χ α f_ion Fbar ≤
      volAvg Ω₀ (fun x => W_FR kBT v_s G χ α f_ion (D.F x)) := by
    linarith [hsplit, hFbar_split, hPhi_le, hGgrad]
  refine ⟨h1, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hdist0 := W_FR_eq_dist_add_Psi_iso kBT v_s G χ α f_ion 0 Fbar
    simp only [zero_div, zero_mul, sub_zero] at hdist0
    have hDiso_nn : 0 ≤ (G / 2) * D_iso Fbar :=
      mul_nonneg (by positivity) (D_iso_nonneg hJbar_pos)
    linarith
  · intro R hR
    set c := Fbar.det ^ ((1 : ℝ) / 3)
    have hc_pos : 0 < c := Real.rpow_pos_of_pos hJbar_pos _
    have hdet_cR : (c • R).det = Fbar.det := by
      rw [Matrix.det_smul, Fintype.card_fin, hR.2, mul_one]
      exact rpow_one_third_cubed hJbar_pos
    have hdistR := W_FR_eq_dist_add_Psi_iso kBT v_s G χ α f_ion 0 (c • R)
    simp only [zero_div, zero_mul, sub_zero] at hdistR
    rw [hdistR, D_iso_smul_SO3 hR hc_pos, mul_zero, zero_add, hdet_cR]
  · constructor
    · intro heq
      have hgrad_avg_zero : volAvg Ω₀ (fun x => frobNormSq (D.gradU x)) = 0 := by
        have hG2_pos : 0 < G / 2 := by positivity
        have hGgrad_zero : (G / 2) * volAvg Ω₀ (fun x => frobNormSq (D.gradU x)) = 0 := by
          linarith [hsplit, hFbar_split, hPhi_le, hGgrad, heq]
        exact (mul_eq_zero.mp hGgrad_zero).resolve_left hG2_pos.ne'
      have hint_zero : (∫ x, frobNormSq (D.gradU x) ∂μ_Ω) = 0 := by
        unfold volAvg at hgrad_avg_zero
        exact (mul_eq_zero.mp hgrad_avg_zero).resolve_left (inv_ne_zero hΩ_pos.ne')
      have hae_sq : (fun x => frobNormSq (D.gradU x)) =ᵐ[μ_Ω] 0 :=
        (integral_eq_zero_iff_of_nonneg (fun x => frobNormSq_nonneg (D.gradU x))
          D.hgradU_sq_int.integrable).mp hint_zero
      filter_upwards [hae_sq] with x hx
      have hU0 : D.gradU x = 0 := (frobNormSq_eq_zero_iff (D.gradU x)).mp hx
      simp [NullLagrangianDeformation.F, hU0]
    · intro hae_F
      have hae_W : (fun x => W_FR kBT v_s G χ α f_ion (D.F x)) =ᵐ[μ_Ω]
          (fun _ => W_FR kBT v_s G χ α f_ion Fbar) := by
        filter_upwards [hae_F] with x hx
        rw [hx]
      have hint_eq : (∫ x in Ω₀, W_FR kBT v_s G χ α f_ion (D.F x)) =
          ∫ x in Ω₀, W_FR kBT v_s G χ α f_ion Fbar :=
        integral_congr_ae hae_W
      calc volAvg Ω₀ (fun x => W_FR kBT v_s G χ α f_ion (D.F x))
          = volAvg Ω₀ (fun _ => W_FR kBT v_s G χ α f_ion Fbar) := by
            unfold volAvg
            rw [hint_eq]
        _ = W_FR kBT v_s G χ α f_ion Fbar :=
            volAvg_const hΩ_pos (W_FR kBT v_s G χ α f_ion Fbar)
  · rw [← D_iso_eq_zero_iff hJbar_pos]
    have hdist0 := W_FR_eq_dist_add_Psi_iso kBT v_s G χ α f_ion 0 Fbar
    simp only [zero_div, zero_mul, sub_zero] at hdist0
    have hG2_ne : G / 2 ≠ 0 := by positivity
    constructor
    · intro heq
      have hmul0 : (G / 2) * D_iso Fbar = 0 := by linarith
      exact (mul_eq_zero.mp hmul0).resolve_left hG2_ne
    · intro hD0
      rw [hdist0, hD0, mul_zero, zero_add]
  · have hdist_mu := W_FR_eq_dist_add_Psi_iso kBT v_s G χ α f_ion μ Fbar
    have hDiso_nn : 0 ≤ (G / 2) * D_iso Fbar :=
      mul_nonneg (by positivity) (D_iso_nonneg hJbar_pos)
    linarith
  · have hc_one : Integrable (fun _ : E3 => (1 : ℝ)) μ_Ω :=
      (integrableOn_const (hs := hΩ_fin)).integrable
    have hmu_int : Integrable (fun x : E3 => (μ / v_s) * ((D.F x).det - 1)) μ_Ω :=
      (hJ_int.sub' hc_one).const_mul (μ / v_s)
    have hOmega : Omega_FR Ω₀ kBT v_s α f_ion μ (fun _ => G) (fun _ => χ) D.F / volReal Ω₀ =
        volAvg Ω₀ (fun x => W_FR kBT v_s G χ α f_ion (D.F x)) -
          (μ / v_s) * (Fbar.det - 1) := by
      unfold Omega_FR
      rw [integral_sub hW_int.integrable hmu_int, integral_const_mul,
        integral_sub hJ_int hc_one, setIntegral_const, measureReal_def, smul_eq_mul, hdet_int]
      unfold volAvg
      have hv : volReal Ω₀ * (volReal Ω₀)⁻¹ = 1 := mul_inv_cancel₀ hΩ_pos.ne'
      calc ((∫ x in Ω₀, W_FR kBT v_s G χ α f_ion (D.F x)) -
            (μ / v_s) * (volReal Ω₀ * Jbar - (volume Ω₀).toReal * 1)) / volReal Ω₀
          = (volReal Ω₀)⁻¹ * (∫ x in Ω₀, W_FR kBT v_s G χ α f_ion (D.F x)) -
            (volReal Ω₀ * (volReal Ω₀)⁻¹) * ((μ / v_s) * (Fbar.det - 1)) := by
            change ((∫ x in Ω₀, W_FR kBT v_s G χ α f_ion (D.F x)) -
              (μ / v_s) * (volReal Ω₀ * Fbar.det - volReal Ω₀ * 1)) / volReal Ω₀ = _
            rw [div_eq_mul_inv]
            ring
        _ = (volReal Ω₀)⁻¹ * (∫ x in Ω₀, W_FR kBT v_s G χ α f_ion (D.F x)) -
            (μ / v_s) * (Fbar.det - 1) := by
            rw [hv, one_mul]
    rw [hOmega]
    linarith [h1]

/-- Finiteness (existence of a global affine minorant and upper bound `Φ(J)`) of `Φ**` on `(1, ∞)`
for arbitrary `χ ∈ ℝ` (Step 4.3). -/
theorem phi_biconjugate_finite
    {kBT v_s a_eff_val χ : ℝ} (hkBT : 0 < kBT) (hvs : 0 < v_s) (ha : 0 ≤ a_eff_val) :
    (∃ a b : ℝ, ∀ s : ℝ, 1 < s → a * s + b ≤ Phi kBT v_s a_eff_val χ s) ∧
    (∀ J : ℝ, 1 < J → Phi_biconjugate kBT v_s a_eff_val χ J ≤ Phi kBT v_s a_eff_val χ J) ∧
    ConvexOn ℝ (Set.Ioi (1 : ℝ)) (Phi_biconjugate kBT v_s a_eff_val χ) := by
  have hc_pos : 0 < kBT / v_s := div_pos hkBT hvs
  let a₀ : ℝ := -(kBT / v_s) * a_eff_val
  let b₀ : ℝ := (kBT / v_s) * (a_eff_val + min 0 χ - 1)
  have hmin₀ : ∀ s : ℝ, 1 < s → a₀ * s + b₀ ≤ Phi kBT v_s a_eff_val χ s := by
    intro s hs
    have hs0 : 0 < s := by linarith
    have hs1 : 0 < s - 1 := sub_pos.mpr hs
    have hlog_s : Real.log s ≤ s - 1 := Real.log_le_sub_one_of_pos hs0
    have hca_nn : 0 ≤ (kBT / v_s) * a_eff_val := mul_nonneg hc_pos.le ha
    have h1 : -((kBT / v_s) * a_eff_val) * (s - 1) ≤
        -(kBT / v_s) * a_eff_val * Real.log s := by
      have hmul := mul_le_mul_of_nonneg_left hlog_s hca_nn
      have hneg_eq : -(kBT / v_s) * a_eff_val * Real.log s =
          -((kBT / v_s) * a_eff_val * Real.log s) := by ring
      have hneg_eq2 : -((kBT / v_s) * a_eff_val) * (s - 1) =
          -((kBT / v_s) * a_eff_val * (s - 1)) := by ring
      rw [hneg_eq, hneg_eq2]
      exact neg_le_neg hmul
    have hu_inv : 1 - 1 / s = (s / (s - 1))⁻¹ := by
      rw [inv_div, sub_div, div_self hs0.ne']
    have hlog_u : -1 ≤ (s - 1) * Real.log (1 - 1 / s) := by
      rw [hu_inv, Real.log_inv, mul_neg]
      have hq := Real.log_le_sub_one_of_pos (div_pos hs0 hs1)
      have hmul := mul_le_mul_of_nonneg_left hq hs1.le
      have hrhs : (s - 1) * (s / (s - 1) - 1) = 1 := by
        calc (s - 1) * (s / (s - 1) - 1)
            = (s / (s - 1)) * (s - 1) - (s - 1) := by ring
          _ = s - (s - 1) := by rw [div_mul_cancel₀ s hs1.ne']
          _ = 1 := by ring
      rw [hrhs] at hmul
      exact neg_le_neg hmul
    have hu_pos : 0 < 1 - 1 / s := by
      have heq : 1 - 1 / s = (s - 1) / s := by rw [sub_div, div_self hs0.ne']
      rw [heq]
      exact div_pos hs1 hs0
    have hu_le_one : 1 - 1 / s ≤ 1 := by
      have hdiv_nn : 0 ≤ 1 / s := by positivity
      linarith
    have hchi_u : min 0 χ ≤ χ * (1 - 1 / s) := by
      by_cases hχ0 : 0 ≤ χ
      · rw [min_eq_left hχ0]
        exact mul_nonneg hχ0 hu_pos.le
      · push_neg at hχ0
        rw [min_eq_right hχ0.le]
        have hmul := mul_le_mul_of_nonpos_left hu_le_one hχ0.le
        simpa only [mul_one] using hmul
    have h2 : (kBT / v_s) * (min 0 χ - 1) ≤ W_mix kBT v_s χ s := by
      unfold W_mix
      have hsum : min 0 χ - 1 ≤ (s - 1) * Real.log (1 - 1 / s) + χ * (1 - 1 / s) := by
        linarith
      exact mul_le_mul_of_nonneg_left hsum hc_pos.le
    have hsplit_lin : a₀ * s + b₀ =
        -((kBT / v_s) * a_eff_val) * (s - 1) + (kBT / v_s) * (min 0 χ - 1) := by
      dsimp only [a₀, b₀]
      ring
    unfold Phi
    rw [hsplit_lin]
    exact add_le_add h1 h2
  let S (J : ℝ) : Set ℝ :=
    { y : ℝ | ∃ a b : ℝ,
      (∀ s : ℝ, 1 < s → a * s + b ≤ Phi kBT v_s a_eff_val χ s) ∧ y = a * J + b }
  have hS_ne : ∀ J : ℝ, (S J).Nonempty :=
    fun J => ⟨a₀ * J + b₀, a₀, b₀, hmin₀, rfl⟩
  have hS_ub : ∀ {J : ℝ}, 1 < J → ∀ y ∈ S J, y ≤ Phi kBT v_s a_eff_val χ J := by
    rintro J hJ y ⟨a, b, hmin, rfl⟩
    exact hmin J hJ
  have hS_bdd : ∀ {J : ℝ}, 1 < J → BddAbove (S J) :=
    fun hJ => ⟨Phi kBT v_s a_eff_val χ _, hS_ub hJ⟩
  refine ⟨⟨a₀, b₀, hmin₀⟩, ?_, ?_⟩
  · intro J hJ
    exact csSup_le (hS_ne J) (hS_ub hJ)
  · refine ⟨convex_Ioi (1 : ℝ), ?_⟩
    intro x hx y hy c₁ c₂ hc₁ hc₂ hc₁₂
    simp only [smul_eq_mul]
    change sSup (S (c₁ * x + c₂ * y)) ≤
      c₁ * Phi_biconjugate kBT v_s a_eff_val χ x +
        c₂ * Phi_biconjugate kBT v_s a_eff_val χ y
    refine csSup_le (hS_ne (c₁ * x + c₂ * y)) ?_
    rintro w ⟨a, b, hmin, rfl⟩
    have hwx : a * x + b ≤ Phi_biconjugate kBT v_s a_eff_val χ x :=
      le_csSup (hS_bdd hx) ⟨a, b, hmin, rfl⟩
    have hwy : a * y + b ≤ Phi_biconjugate kBT v_s a_eff_val χ y :=
      le_csSup (hS_bdd hy) ⟨a, b, hmin, rfl⟩
    have hcomb : a * (c₁ * x + c₂ * y) + b =
        c₁ * (a * x + b) + c₂ * (a * y + b) := by
      calc a * (c₁ * x + c₂ * y) + b
          = a * (c₁ * x + c₂ * y) + (c₁ + c₂) * b := by rw [hc₁₂, one_mul]
        _ = c₁ * (a * x + b) + c₂ * (a * y + b) := by ring
    rw [hcomb]
    exact add_le_add (mul_le_mul_of_nonneg_left hwx hc₁)
      (mul_le_mul_of_nonneg_left hwy hc₂)

private lemma phi_biconjugate_le_volAvg_Phi
    {Ω₀ : Set E3} (hΩ_pos : 0 < volReal Ω₀) (hΩ_fin : volume Ω₀ ≠ ⊤)
    {kBT v_s G χ α f_ion : ℝ} (hkBT : 0 < kBT) (hvs : 0 < v_s) (hG : 0 < G)
    (hα : 0 ≤ α) (hfion : 0 ≤ f_ion)
    {Fbar : M3} (D : NullLagrangianDeformation Ω₀ Fbar)
    (hW_int : IntegrableOn (fun x => W_FR kBT v_s G χ α f_ion (D.F x)) Ω₀ volume) :
    Phi_biconjugate kBT v_s (a_eff kBT v_s G α f_ion) χ Fbar.det ≤
      volAvg Ω₀ (fun x => Phi kBT v_s (a_eff kBT v_s G α f_ion) χ (D.F x).det) := by
  let a_val := a_eff kBT v_s G α f_ion
  have ha : 0 ≤ a_val := by unfold a_val a_eff; positivity
  obtain ⟨⟨a₀, b₀, hmin₀⟩, -, -⟩ := phi_biconjugate_finite (χ := χ) hkBT hvs ha
  have hne : { y : ℝ | ∃ a b : ℝ,
      (∀ s : ℝ, 1 < s → a * s + b ≤ Phi kBT v_s a_val χ s) ∧ y = a * Fbar.det + b }.Nonempty :=
    ⟨a₀ * Fbar.det + b₀, a₀, b₀, hmin₀, rfl⟩
  refine csSup_le hne ?_
  rintro y ⟨a, b, hmin, rfl⟩
  let μ_Ω := volume.restrict Ω₀
  have hPhi_int := integrableOn_Phi_det hΩ_fin hkBT hvs D hW_int
  have hJ_int : Integrable (fun x : E3 => (D.F x).det) μ_Ω := D.hJ_int.integrable
  have hb_int : Integrable (fun _ : E3 => b) μ_Ω :=
    (integrableOn_const (hs := hΩ_fin)).integrable
  have haff_int : Integrable (fun x : E3 => a * (D.F x).det + b) μ_Ω :=
    (hJ_int.const_mul a).add hb_int
  have haff_le : (fun x : E3 => a * (D.F x).det + b) ≤ᵐ[μ_Ω]
      (fun x : E3 => Phi kBT v_s a_val χ (D.F x).det) := by
    filter_upwards [D.hJ_gt_one] with x hx
    have hx' : 1 < (D.F x).det := hx
    exact hmin (D.F x).det hx'
  have hint_le := integral_mono_ae haff_int hPhi_int.integrable haff_le
  have hdet : volAvg Ω₀ (fun x => (D.F x).det) = Fbar.det := D.hball_det
  have hdet_int : (∫ x in Ω₀, (D.F x).det) = volReal Ω₀ * Fbar.det := by
    unfold volAvg at hdet
    calc (∫ x in Ω₀, (D.F x).det)
        = volReal Ω₀ * ((volReal Ω₀)⁻¹ * ∫ x in Ω₀, (D.F x).det) := by
          rw [← mul_assoc, mul_inv_cancel₀ hΩ_pos.ne', one_mul]
      _ = volReal Ω₀ * Fbar.det := by rw [hdet]
  have hlhs : (∫ x, (a * (D.F x).det + b) ∂μ_Ω) = volReal Ω₀ * (a * Fbar.det + b) := by
    rw [integral_add (hJ_int.const_mul a) hb_int, integral_const_mul]
    simp only [μ_Ω, setIntegral_const, measureReal_def, smul_eq_mul]
    change a * (∫ x in Ω₀, (D.F x).det) + volReal Ω₀ * b = volReal Ω₀ * (a * Fbar.det + b)
    rw [hdet_int]
    ring
  unfold volAvg
  have hmul := mul_le_mul_of_nonneg_left hint_le (inv_nonneg.mpr hΩ_pos.le)
  rw [hlhs, inv_mul_cancel_left₀ hΩ_pos.ne'] at hmul
  exact hmul

/-- Theorem 4(3) (`thm:phase`, Part 3, Eq. `eq:thm4_envelope`):
Exact finite coexistence energy floor above (and for all) `χ ∈ ℝ`.
For every `χ ∈ ℝ` and every admissible deformation `D` with `det Fbar = Jbar > 1`,
`V₀⁻¹ ∫_{Ω₀} W_FR(∇χ) ≥ (G/2) (|Fbar|_F² - 3) + Φ**(Jbar) ≥ (3G/2) (Jbar^{2/3} - 1) + Φ**(Jbar)`. -/
theorem theorem_4_part3
    {Ω₀ : Set E3} (hΩ_meas : MeasurableSet Ω₀) (hΩ_pos : 0 < volReal Ω₀) (hΩ_fin : volume Ω₀ ≠ ⊤)
    {kBT v_s G χ α f_ion : ℝ} (hkBT : 0 < kBT) (hvs : 0 < v_s) (hG : 0 < G)
    (hα : 0 ≤ α) (hfion : 0 ≤ f_ion)
    {Fbar : M3} (hJbar : 1 < Fbar.det)
    (D : NullLagrangianDeformation Ω₀ Fbar)
    (hW_int : IntegrableOn (fun x => W_FR kBT v_s G χ α f_ion (D.F x)) Ω₀ volume) :
    (3 * G / 2) * (Fbar.det ^ ((2 : ℝ) / 3) - 1) +
        Phi_biconjugate kBT v_s (a_eff kBT v_s G α f_ion) χ Fbar.det ≤
      (G / 2) * (frobNormSq Fbar - 3) +
        Phi_biconjugate kBT v_s (a_eff kBT v_s G α f_ion) χ Fbar.det ∧
    (G / 2) * (frobNormSq Fbar - 3) +
        Phi_biconjugate kBT v_s (a_eff kBT v_s G α f_ion) χ Fbar.det ≤
      volAvg Ω₀ (fun x => W_FR kBT v_s G χ α f_ion (D.F x)) := by
  let _ := hΩ_meas
  constructor
  · have hdiff : ((G / 2) * (frobNormSq Fbar - 3) +
          Phi_biconjugate kBT v_s (a_eff kBT v_s G α f_ion) χ Fbar.det) -
        ((3 * G / 2) * (Fbar.det ^ ((2 : ℝ) / 3) - 1) +
          Phi_biconjugate kBT v_s (a_eff kBT v_s G α f_ion) χ Fbar.det) =
        (G / 2) * D_iso Fbar := by
      unfold D_iso
      ring
    have hDiso : 0 ≤ (G / 2) * D_iso Fbar :=
      mul_nonneg (by positivity) (D_iso_nonneg (by linarith : 0 < Fbar.det))
    linarith
  · have hsplit := volAvg_W_FR_split hΩ_pos hΩ_fin hkBT hvs D hW_int
    have hPhi_le := phi_biconjugate_le_volAvg_Phi hΩ_pos hΩ_fin hkBT hvs hG hα hfion D hW_int
    have hgrad_nn : 0 ≤ (G / 2) * volAvg Ω₀ (fun x => frobNormSq (D.gradU x)) :=
      mul_nonneg (by positivity)
        (mul_nonneg (inv_nonneg.mpr hΩ_pos.le)
          (integral_nonneg fun x => frobNormSq_nonneg (D.gradU x)))
    linarith

private def zeroFluctDeformation {Ω₀ : Set E3} (hΩ_pos : 0 < volReal Ω₀)
    (hΩ_fin : volume Ω₀ ≠ ⊤) {Fbar : M3} (hJbar : 1 < Fbar.det) :
    NullLagrangianDeformation Ω₀ Fbar where
  gradU := fun _ => 0
  hgradU_int := fun _ _ => by
    change IntegrableOn (fun _ : E3 => (0 : ℝ)) Ω₀ volume
    exact integrableOn_zero
  hgradU_sq_int := by
    have h0 : (fun _ : E3 => frobNormSq (0 : M3)) = fun _ => (0 : ℝ) := by
      ext _
      simp [frobNormSq]
    rw [h0]
    exact integrableOn_zero
  hJ_int := by
    simpa only [add_zero] using (integrableOn_const (hs := hΩ_fin) (C := Fbar.det))
  hJ23_int := by
    simpa only [add_zero] using
      (integrableOn_const (hs := hΩ_fin) (C := Fbar.det ^ ((2 : ℝ) / 3)))
  hJ_gt_one := Filter.Eventually.of_forall fun _ => by
    simpa only [add_zero] using hJbar
  hmean_gradU := fun _ _ => by
    simp only [Matrix.zero_apply, integral_zero]
  hball_det := by
    simpa only [add_zero] using volAvg_const hΩ_pos Fbar.det

private lemma tendsto_det_of_tendsto_frobNormSq_zero (Fbar : M3) (U : ℕ → M3)
    (hU : Tendsto (fun k => frobNormSq (U k)) atTop (𝓝 0)) :
    Tendsto (fun k => (Fbar + U k).det) atTop (𝓝 Fbar.det) := by
  have hentry : ∀ i j : Fin 3, Tendsto (fun k => U k i j) atTop (𝓝 0) := by
    intro i j
    have hsq : Tendsto (fun k => (U k i j) ^ 2) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hU
        (fun k => sq_nonneg (U k i j)) (fun k => entry_sq_le_frobNormSq (U k) i j)
    have habs : Tendsto (fun k => |U k i j|) atTop (𝓝 0) := by
      have hsqrt : Tendsto (fun k => Real.sqrt ((U k i j) ^ 2)) atTop (𝓝 (Real.sqrt 0)) :=
        (Real.continuous_sqrt.tendsto 0).comp hsq
      simpa only [Real.sqrt_sq_eq_abs, Real.sqrt_zero] using hsqrt
    have hneg_abs : Tendsto (fun k => -|U k i j|) atTop (𝓝 0) := by
      simpa only [neg_zero] using habs.neg
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le hneg_abs habs
      (fun k => neg_abs_le (U k i j)) (fun k => le_abs_self (U k i j))
  have hU0 : Tendsto U atTop (𝓝 (0 : M3)) :=
    tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => hentry i j
  have hF : Tendsto (fun k => Fbar + U k) atTop (𝓝 Fbar) := by
    simpa only [add_zero] using (tendsto_const_nhds (x := Fbar)).add hU0
  exact ((continuous_id.matrix_det).tendsto Fbar).comp hF

private lemma exists_ae_subseq_of_integral_frobNormSq_tendsto_zero
    {Ω₀ : Set E3} {Fbar : M3} (D : ℕ → NullLagrangianDeformation Ω₀ Fbar)
    (hI : Tendsto (fun n => ∫ x in Ω₀, frobNormSq ((D n).gradU x)) atTop (𝓝 0)) :
    ∃ ns : ℕ → ℕ, StrictMono ns ∧
      ∀ᵐ x ∂(volume.restrict Ω₀),
        Tendsto (fun k => ((D (ns k)).F x).det) atTop (𝓝 Fbar.det) := by
  let μ_Ω := volume.restrict Ω₀
  let g : ℕ → E3 → ℝ := fun n x => frobNormSq ((D n).gradU x)
  have heLp : ∀ n : ℕ,
      eLpNorm (g n - (0 : E3 → ℝ)) 1 μ_Ω =
        ENNReal.ofReal (∫ x in Ω₀, frobNormSq ((D n).gradU x)) := by
    intro n
    rw [sub_zero]
    have hg_int : Integrable (g n) μ_Ω := (D n).hgradU_sq_int.integrable
    rw [eLpNorm_one_eq_lintegral_enorm hg_int.aestronglyMeasurable,
      ← ofReal_integral_norm_eq_lintegral_enorm hg_int]
    have hnorm : (fun x : E3 => ‖g n x‖) = g n := by
      ext x
      exact Real.norm_of_nonneg (frobNormSq_nonneg ((D n).gradU x))
    rw [hnorm]
  have heLp_zero : Tendsto (fun n => eLpNorm (g n - (0 : E3 → ℝ)) 1 μ_Ω) atTop (𝓝 0) := by
    simp_rw [heLp]
    simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal hI
  have hinm : TendstoInMeasure μ_Ω g atTop (0 : E3 → ℝ) :=
    tendstoInMeasure_of_tendsto_eLpNorm (p := (1 : ℝ≥0∞)) one_ne_zero heLp_zero
  obtain ⟨ns, hns_mono, hns_ae⟩ := hinm.exists_seq_tendsto_ae
  refine ⟨ns, hns_mono, ?_⟩
  filter_upwards [hns_ae] with x hx
  have hx' : Tendsto (fun k => frobNormSq ((D (ns k)).gradU x)) atTop (𝓝 0) := hx
  exact tendsto_det_of_tendsto_frobNormSq_zero Fbar (fun k => (D (ns k)).gradU x) hx'

private lemma exists_biconjugate_support_line
    {kBT v_s a_val χ Jbar : ℝ} (hkBT : 0 < kBT) (hvs : 0 < v_s)
    (ha : 0 ≤ a_val) (hJbar : 1 < Jbar) :
    ∃ m : ℝ, ∀ s : ℝ, 1 < s →
      Phi_biconjugate kBT v_s a_val χ Jbar + m * (s - Jbar) ≤
        Phi_biconjugate kBT v_s a_val χ s := by
  have hconv : ConvexOn ℝ (Set.Ioi (1 : ℝ)) (Phi_biconjugate kBT v_s a_val χ) :=
    (phi_biconjugate_finite (χ := χ) hkBT hvs ha).2.2
  have hJbar_int : Jbar ∈ interior (Set.Ioi (1 : ℝ)) := by
    rw [interior_Ioi]
    exact hJbar
  refine ⟨derivWithin (Phi_biconjugate kBT v_s a_val χ) (Set.Ioi Jbar) Jbar, ?_⟩
  intro s hs
  rcases lt_trichotomy Jbar s with hlt | rfl | hgt
  · have hsl := hconv.rightDeriv_le_slope_of_mem_interior hJbar_int hs hlt
    rw [slope_def_field] at hsl
    have hmul := (le_div_iff₀ (sub_pos.mpr hlt)).mp hsl
    linarith
  · linarith
  · have hsl := (hconv.slope_le_leftDeriv_of_mem_interior hs hJbar_int hgt).trans
      (hconv.leftDeriv_le_rightDeriv_of_mem_interior hJbar_int)
    rw [slope_def_field] at hsl
    have hmul := (div_le_iff₀ (sub_pos.mpr hgt)).mp hsl
    linarith

/-- Corollary 1 (`cor:relax_gap`, Eq. `eq:cor_relax_gap`):
Strict 3D elastic relaxation gap above the `Φ**` floor.
Let `E_inf` be the infimum of `V₀⁻¹ ∫_{Ω₀} W_FR(∇χ)` over admissible deformations
`D : NullLagrangianDeformation Ω₀ Fbar` (with integrable `W_FR(D.F)`). Then:
1. `E_inf = (G/2)(|Fbar|_F² - 3) + Φ**(Jbar)` iff `Φ(Jbar) = Φ**(Jbar)`.
2. Whenever `Φ**(Jbar) < Φ(Jbar)`, one has the strict 3D relaxation gap
   `E_inf > (G/2)(|Fbar|_F² - 3) + Φ**(Jbar) ≥ (3G/2)(Jbar^{2/3} - 1) + Φ**(Jbar)`. -/
theorem corollary_1_relax_gap
    {Ω₀ : Set E3} (hΩ_meas : MeasurableSet Ω₀) (hΩ_pos : 0 < volReal Ω₀) (hΩ_fin : volume Ω₀ ≠ ⊤)
    {kBT v_s G χ α f_ion : ℝ} (hkBT : 0 < kBT) (hvs : 0 < v_s) (hG : 0 < G)
    (hα : 0 ≤ α) (hfion : 0 ≤ f_ion)
    {Fbar : M3} (hJbar : 1 < Fbar.det) :
    let E_set : Set ℝ :=
      { y : ℝ | ∃ D : NullLagrangianDeformation Ω₀ Fbar,
          IntegrableOn (fun x => W_FR kBT v_s G χ α f_ion (D.F x)) Ω₀ volume ∧
          y = volAvg Ω₀ (fun x => W_FR kBT v_s G χ α f_ion (D.F x)) }
    let floor : ℝ :=
      (G / 2) * (frobNormSq Fbar - 3) +
        Phi_biconjugate kBT v_s (a_eff kBT v_s G α f_ion) χ Fbar.det
    (sInf E_set = floor ↔
      Phi kBT v_s (a_eff kBT v_s G α f_ion) χ Fbar.det =
        Phi_biconjugate kBT v_s (a_eff kBT v_s G α f_ion) χ Fbar.det) ∧
    (Phi_biconjugate kBT v_s (a_eff kBT v_s G α f_ion) χ Fbar.det <
        Phi kBT v_s (a_eff kBT v_s G α f_ion) χ Fbar.det →
      (3 * G / 2) * (Fbar.det ^ ((2 : ℝ) / 3) - 1) +
          Phi_biconjugate kBT v_s (a_eff kBT v_s G α f_ion) χ Fbar.det ≤ floor ∧
      floor < sInf E_set) := by
  intro E_set floor
  let a_val := a_eff kBT v_s G α f_ion
  have ha : 0 ≤ a_val := by unfold a_val a_eff; positivity
  let D₀ := zeroFluctDeformation hΩ_pos hΩ_fin hJbar
  have hD₀_F : ∀ x : E3, D₀.F x = Fbar := fun _ => add_zero Fbar
  have hD₀_int : IntegrableOn (fun x => W_FR kBT v_s G χ α f_ion (D₀.F x)) Ω₀ volume := by
    simp_rw [hD₀_F]
    exact integrableOn_const (hs := hΩ_fin)
  have hD₀_avg : volAvg Ω₀ (fun x => W_FR kBT v_s G χ α f_ion (D₀.F x)) =
      (G / 2) * (frobNormSq Fbar - 3) + Phi kBT v_s a_val χ Fbar.det := by
    simp_rw [hD₀_F]
    rw [volAvg_const hΩ_pos]
    exact W_FR_eq_trace_add_Phi hkBT.ne' hvs.ne' Fbar
  have hE_ne : E_set.Nonempty := ⟨_, D₀, hD₀_int, rfl⟩
  have hE_lb : ∀ y ∈ E_set, floor ≤ y := by
    rintro y ⟨D, hW_int, rfl⟩
    exact (theorem_4_part3 hΩ_meas hΩ_pos hΩ_fin hkBT hvs hG hα hfion hJbar D hW_int).2
  have hE_bdd : BddBelow E_set := ⟨floor, hE_lb⟩
  have hfloor_le : floor ≤ sInf E_set := le_csInf hE_ne hE_lb
  have hiff : sInf E_set = floor ↔
      Phi kBT v_s a_val χ Fbar.det = Phi_biconjugate kBT v_s a_val χ Fbar.det := by
    constructor
    · intro hinf_eq
      obtain ⟨m, hm⟩ := exists_biconjugate_support_line (χ := χ) hkBT hvs ha hJbar
      let fbar_biconj := Phi_biconjugate kBT v_s a_val χ Fbar.det
      let ℓ : ℝ → ℝ := fun s => fbar_biconj + m * (s - Fbar.det)
      have hPhi_ge_ℓ : ∀ s : ℝ, 1 < s → 0 ≤ Phi kBT v_s a_val χ s - ℓ s := by
        intro s hs
        have h1 : ℓ s ≤ Phi_biconjugate kBT v_s a_val χ s := hm s hs
        have h2 : Phi_biconjugate kBT v_s a_val χ s ≤ Phi kBT v_s a_val χ s :=
          (phi_biconjugate_finite (χ := χ) hkBT hvs ha).2.1 s hs
        linarith
      have hex_seq : ∀ n : ℕ, ∃ D : NullLagrangianDeformation Ω₀ Fbar,
          IntegrableOn (fun x => W_FR kBT v_s G χ α f_ion (D.F x)) Ω₀ volume ∧
          volAvg Ω₀ (fun x => W_FR kBT v_s G χ α f_ion (D.F x)) <
            floor + 1 / ((n : ℝ) + 1) := by
        intro n
        have hlt : sInf E_set < floor + 1 / ((n : ℝ) + 1) := by
          rw [hinf_eq]
          have : 0 < 1 / ((n : ℝ) + 1) := by positivity
          linarith
        obtain ⟨y, ⟨D, hW_int, rfl⟩, hy_lt⟩ := exists_lt_of_csInf_lt hE_ne hlt
        exact ⟨D, hW_int, hy_lt⟩
      choose D hW_int hD_lt using hex_seq
      let μ_Ω := volume.restrict Ω₀
      let I₁ : ℕ → ℝ := fun n => ∫ x in Ω₀, frobNormSq ((D n).gradU x)
      let g₂ : ℕ → E3 → ℝ :=
        fun n x => Phi kBT v_s a_val χ ((D n).F x).det - ℓ (((D n).F x).det)
      let I₂ : ℕ → ℝ := fun n => ∫ x in Ω₀, g₂ n x
      have hg₂_nn : ∀ n : ℕ, 0 ≤ᵐ[μ_Ω] g₂ n := by
        intro n
        filter_upwards [(D n).hJ_gt_one] with x hx
        have hx' : 1 < ((D n).F x).det := hx
        exact hPhi_ge_ℓ ((D n).F x).det hx'
      have hℓ_int : ∀ n : ℕ, Integrable (fun x : E3 => ℓ (((D n).F x).det)) μ_Ω := by
        intro n
        have hc1 : Integrable (fun _ : E3 => fbar_biconj) μ_Ω :=
          (integrableOn_const (hs := hΩ_fin)).integrable
        have hc2 : Integrable (fun _ : E3 => Fbar.det) μ_Ω :=
          (integrableOn_const (hs := hΩ_fin)).integrable
        have hJn : Integrable (fun x : E3 => ((D n).F x).det) μ_Ω := (D n).hJ_int.integrable
        exact hc1.add ((hJn.sub' hc2).const_mul m)
      have hg₂_int : ∀ n : ℕ, Integrable (g₂ n) μ_Ω := by
        intro n
        exact (integrableOn_Phi_det hΩ_fin hkBT hvs (D n) (hW_int n)).integrable.sub' (hℓ_int n)
      have hI₁_nn : ∀ n : ℕ, 0 ≤ I₁ n :=
        fun n => integral_nonneg fun x => frobNormSq_nonneg ((D n).gradU x)
      have hI₂_nn : ∀ n : ℕ, 0 ≤ I₂ n :=
        fun n => integral_nonneg_of_ae (hg₂_nn n)
      have hI₂_avg : ∀ n : ℕ,
          (volReal Ω₀)⁻¹ * I₂ n =
            volAvg Ω₀ (fun x => Phi kBT v_s a_val χ ((D n).F x).det) - fbar_biconj := by
        intro n
        have hPhi_n := (integrableOn_Phi_det hΩ_fin hkBT hvs (D n) (hW_int n)).integrable
        have hc1 : Integrable (fun _ : E3 => fbar_biconj) μ_Ω :=
          (integrableOn_const (hs := hΩ_fin)).integrable
        have hc2 : Integrable (fun _ : E3 => Fbar.det) μ_Ω :=
          (integrableOn_const (hs := hΩ_fin)).integrable
        have hJn : Integrable (fun x : E3 => ((D n).F x).det) μ_Ω := (D n).hJ_int.integrable
        have hdet : volAvg Ω₀ (fun x => ((D n).F x).det) = Fbar.det := (D n).hball_det
        have hdet_int : (∫ x in Ω₀, ((D n).F x).det) = volReal Ω₀ * Fbar.det := by
          unfold volAvg at hdet
          calc (∫ x in Ω₀, ((D n).F x).det)
              = volReal Ω₀ * ((volReal Ω₀)⁻¹ * ∫ x in Ω₀, ((D n).F x).det) := by
                rw [← mul_assoc, mul_inv_cancel₀ hΩ_pos.ne', one_mul]
            _ = volReal Ω₀ * Fbar.det := by rw [hdet]
        have hℓ_eval : (∫ x in Ω₀, ℓ (((D n).F x).det)) = volReal Ω₀ * fbar_biconj := by
          dsimp only [ℓ]
          have hsub : Integrable (fun x : E3 => ((D n).F x).det - Fbar.det) μ_Ω := hJn.sub hc2
          rw [integral_add hc1 (hsub.const_mul m), integral_const_mul,
            integral_sub hJn hc2]
          have hset1 : (∫ _ in Ω₀, fbar_biconj) = volReal Ω₀ * fbar_biconj := by
            rw [setIntegral_const, measureReal_def, smul_eq_mul]; rfl
          have hset2 : (∫ _ in Ω₀, Fbar.det) = volReal Ω₀ * Fbar.det := by
            rw [setIntegral_const, measureReal_def, smul_eq_mul]; rfl
          change (∫ _ in Ω₀, fbar_biconj) +
            m * ((∫ x in Ω₀, ((D n).F x).det) - ∫ _ in Ω₀, Fbar.det) =
            volReal Ω₀ * fbar_biconj
          rw [hset1, hset2, hdet_int, sub_self, mul_zero, add_zero]
        dsimp only [I₂, g₂]
        rw [integral_sub hPhi_n (hℓ_int n), hℓ_eval, mul_sub,
          inv_mul_cancel_left₀ hΩ_pos.ne']
        rfl
      have hsum_bound : ∀ n : ℕ,
          (G / 2) * ((volReal Ω₀)⁻¹ * I₁ n) + (volReal Ω₀)⁻¹ * I₂ n <
            1 / ((n : ℝ) + 1) := by
        intro n
        have hsplit : volAvg Ω₀ (fun x => W_FR kBT v_s G χ α f_ion ((D n).F x)) =
            (G / 2) * (frobNormSq Fbar - 3) +
            (G / 2) * volAvg Ω₀ (fun x => frobNormSq ((D n).gradU x)) +
            volAvg Ω₀ (fun x => Phi kBT v_s a_val χ ((D n).F x).det) :=
          volAvg_W_FR_split hΩ_pos hΩ_fin hkBT hvs (D n) (hW_int n)
        have hI1_def : volAvg Ω₀ (fun x => frobNormSq ((D n).gradU x)) =
            (volReal Ω₀)⁻¹ * I₁ n := rfl
        rw [hI1_def] at hsplit
        have hlt := hD_lt n
        have h2 := hI₂_avg n
        have hfloor_def : floor = (G / 2) * (frobNormSq Fbar - 3) + fbar_biconj := rfl
        linarith
      have hI₁_le : ∀ n : ℕ, I₁ n ≤ (2 * volReal Ω₀ / G) * (1 / ((n : ℝ) + 1)) := by
        intro n
        have h1 : (G / 2) * ((volReal Ω₀)⁻¹ * I₁ n) ≤ 1 / ((n : ℝ) + 1) := by
          have h2nn : 0 ≤ (volReal Ω₀)⁻¹ * I₂ n :=
            mul_nonneg (inv_nonneg.mpr hΩ_pos.le) (hI₂_nn n)
          linarith [hsum_bound n]
        have hmul := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 * volReal Ω₀ / G)
        have hcancel : (2 * volReal Ω₀ / G) * ((G / 2) * ((volReal Ω₀)⁻¹ * I₁ n)) = I₁ n := by
          have hG0 : G ≠ 0 := hG.ne'
          have hV0 : volReal Ω₀ ≠ 0 := hΩ_pos.ne'
          field_simp [hG0, hV0] <;> ring
        rwa [hcancel] at hmul
      have hI₂_le : ∀ n : ℕ, I₂ n ≤ volReal Ω₀ * (1 / ((n : ℝ) + 1)) := by
        intro n
        have h2 : (volReal Ω₀)⁻¹ * I₂ n ≤ 1 / ((n : ℝ) + 1) := by
          have h1nn : 0 ≤ (G / 2) * ((volReal Ω₀)⁻¹ * I₁ n) :=
            mul_nonneg (by positivity) (mul_nonneg (inv_nonneg.mpr hΩ_pos.le) (hI₁_nn n))
          linarith [hsum_bound n]
        have hmul := mul_le_mul_of_nonneg_left h2 hΩ_pos.le
        rwa [mul_inv_cancel_left₀ hΩ_pos.ne'] at hmul
      have h_inv_nat : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 (0 : ℝ)) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      have hI₁_zero : Tendsto I₁ atTop (𝓝 0) := by
        have hub : Tendsto (fun n : ℕ => (2 * volReal Ω₀ / G) * (1 / ((n : ℝ) + 1)))
            atTop (𝓝 0) := by
          simpa only [mul_zero] using h_inv_nat.const_mul (2 * volReal Ω₀ / G)
        exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hub hI₁_nn hI₁_le
      have hI₂_zero : Tendsto I₂ atTop (𝓝 0) := by
        have hub : Tendsto (fun n : ℕ => volReal Ω₀ * (1 / ((n : ℝ) + 1)))
            atTop (𝓝 0) := by
          simpa only [mul_zero] using h_inv_nat.const_mul (volReal Ω₀)
        exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hub hI₂_nn hI₂_le
      obtain ⟨ns, hns_mono, hns_det_ae⟩ :=
        exists_ae_subseq_of_integral_frobNormSq_tendsto_zero D hI₁_zero
      let F_enn : ℕ → E3 → ℝ≥0∞ := fun k x => ENNReal.ofReal (g₂ (ns k) x)
      have hF_meas : ∀ k : ℕ, AEMeasurable (F_enn k) μ_Ω := fun k =>
        ENNReal.measurable_ofReal.comp_aemeasurable
          (hg₂_int (ns k)).aestronglyMeasurable.aemeasurable
      have hF_lint : ∀ k : ℕ, (∫⁻ x, F_enn k x ∂μ_Ω) = ENNReal.ofReal (I₂ (ns k)) :=
        fun k => (ofReal_integral_eq_lintegral_ofReal (hg₂_int (ns k)) (hg₂_nn (ns k))).symm
      have hlint_zero : Tendsto (fun k => ∫⁻ x, F_enn k x ∂μ_Ω) atTop (𝓝 (0 : ℝ≥0∞)) := by
        simp_rw [hF_lint]
        have hcomp : Tendsto (fun k => I₂ (ns k)) atTop (𝓝 0) :=
          hI₂_zero.comp hns_mono.tendsto_atTop
        simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal hcomp
      have hPhi_ℓ_cont : ContinuousAt (fun s : ℝ => Phi kBT v_s a_val χ s - ℓ s) Fbar.det := by
        have hc1 : ContinuousAt (Phi kBT v_s a_val χ) Fbar.det :=
          (hasDerivAt_Phi kBT v_s a_val χ hJbar).continuousAt
        have hc2 : Continuous ℓ :=
          continuous_const.add (continuous_const.mul (continuous_id.sub continuous_const))
        exact hc1.sub hc2.continuousAt
      have hliminf_ae : ∀ᵐ x ∂μ_Ω,
          liminf (fun k => F_enn k x) atTop =
            ENNReal.ofReal (Phi kBT v_s a_val χ Fbar.det - fbar_biconj) := by
        filter_upwards [hns_det_ae] with x hx
        have hlim_real : Tendsto (fun k => g₂ (ns k) x) atTop
            (𝓝 (Phi kBT v_s a_val χ Fbar.det - ℓ Fbar.det)) :=
          hPhi_ℓ_cont.tendsto.comp hx
        have hℓ_at : ℓ Fbar.det = fbar_biconj := by
          dsimp only [ℓ]
          ring
        rw [hℓ_at] at hlim_real
        exact (ENNReal.tendsto_ofReal hlim_real).liminf_eq
      have hfatou :
          ENNReal.ofReal (Phi kBT v_s a_val χ Fbar.det - fbar_biconj) * volume Ω₀ ≤ 0 := by
        calc ENNReal.ofReal (Phi kBT v_s a_val χ Fbar.det - fbar_biconj) * volume Ω₀
            = ENNReal.ofReal (Phi kBT v_s a_val χ Fbar.det - fbar_biconj) * μ_Ω Set.univ := by
              rw [Measure.restrict_apply_univ]
          _ = ∫⁻ _, ENNReal.ofReal (Phi kBT v_s a_val χ Fbar.det - fbar_biconj) ∂μ_Ω :=
              (lintegral_const _).symm
          _ = ∫⁻ x, liminf (fun k => F_enn k x) atTop ∂μ_Ω :=
              lintegral_congr_ae (hliminf_ae.mono fun _ hx => hx.symm)
          _ ≤ liminf (fun k => ∫⁻ x, F_enn k x ∂μ_Ω) atTop :=
              lintegral_liminf_le' hF_meas
          _ = 0 := hlint_zero.liminf_eq
      have hvol_ne_zero : volume Ω₀ ≠ 0 := by
        intro h0
        have : volReal Ω₀ = 0 := by simp [volReal, h0]
        linarith
      have hmul_zero :
          ENNReal.ofReal (Phi kBT v_s a_val χ Fbar.det - fbar_biconj) * volume Ω₀ = 0 :=
        le_antisymm hfatou (bot_le)
      have hofReal_zero :
          ENNReal.ofReal (Phi kBT v_s a_val χ Fbar.det - fbar_biconj) = 0 :=
        (mul_eq_zero.mp hmul_zero).resolve_right hvol_ne_zero
      have hle_biconj : Phi kBT v_s a_val χ Fbar.det ≤ fbar_biconj := by
        have := ENNReal.ofReal_eq_zero.mp hofReal_zero
        linarith
      have hge_biconj : fbar_biconj ≤ Phi kBT v_s a_val χ Fbar.det :=
        (phi_biconjugate_finite (χ := χ) hkBT hvs ha).2.1 Fbar.det hJbar
      exact le_antisymm hle_biconj hge_biconj
    · intro hPhi_eq
      have hmem : floor ∈ E_set := by
        refine ⟨D₀, hD₀_int, ?_⟩
        rw [hD₀_avg, hPhi_eq]
      exact le_antisymm (csInf_le hE_bdd hmem) hfloor_le
  refine ⟨hiff, ?_⟩
  intro hlt_Phi
  refine ⟨?_, ?_⟩
  · have hdiff : floor -
        ((3 * G / 2) * (Fbar.det ^ ((2 : ℝ) / 3) - 1) +
          Phi_biconjugate kBT v_s a_val χ Fbar.det) =
        (G / 2) * D_iso Fbar := by
      dsimp only [floor, a_val]
      unfold D_iso
      ring
    have hDiso : 0 ≤ (G / 2) * D_iso Fbar :=
      mul_nonneg (by positivity) (D_iso_nonneg (by linarith : 0 < Fbar.det))
    linarith
  · refine lt_of_le_of_ne hfloor_le ?_
    intro heq
    have hPhi_eq : Phi kBT v_s a_val χ Fbar.det =
        Phi_biconjugate kBT v_s a_val χ Fbar.det :=
      hiff.mp heq.symm
    exact hlt_Phi.ne' hPhi_eq

end PolymerGelSwelling

end
