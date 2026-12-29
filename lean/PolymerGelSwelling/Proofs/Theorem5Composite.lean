-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PolymerGelSwelling.Defs
public import PolymerGelSwelling.IntegrabilityAndProjection
public import PolymerGelSwelling.Strengthening
public import PolymerGelSwelling.Proofs.AlgebraAMGM
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic

/-!
# Theorem 5: Heterogeneous Composite Swelling Envelopes and Three-Dimensional
# Conformal Frustration Dichotomy

Formalizes Section 7 (Theorem 5):
- **Part (1):** Exact nonlinear Reuss–Voigt grand-potential sandwich
  `⟨Ψ_iso*(μ; G, χ)⟩ ≤ V₀⁻¹ inf_{F ∈ A} Ω_FR[F; μ] ≤ min_{J > 1} Ψ_iso(J; μ, ⟨G⟩, ⟨χ⟩)`.
- **Part (2):** Exact combined null-Lagrangian composite elastic floors for any measurable weight
  `0 < w ≤ G` a.e. with `w⁻¹ ∈ L¹`:
  `V₀⁻¹ ∫ (G/2) |∇χ|_F² ≥ (3/2) ⟨(G - w) J^{2/3}⟩ + (3/2) w_H ⟨J⟩^{2/3}`,
  including (a) `w ≡ G_min` strict tightening and (b) `w ≡ G` exact Pythagorean harmonic-mean identity.
- **Part (3):** Exact 3D Reshetnyak–Liouville conformal frustration dichotomy:
  an admissible deformation attains the Reuss lower bound iff a measurable pointwise minimizer
  selection `J_free` takes one of the two flat 3D Möbius forms `c³` or `c³ |X - X₀|⁻⁶` a.e.
  (`X₀ ∉ closure Ω₀`), and otherwise every admissible deformation incurs strictly positive
  total Reuss frustration.
-/

@[expose] public section

noncomputable section

namespace PolymerGelSwelling

open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal RealInnerProductSpace BigOperators

/-! ## Private Helper Lemmas: Derivatives and Coercivity of `Ψ_iso` -/

private theorem hasDerivAt_W_mix {kBT v_s χ J : ℝ} (hJ : 1 < J) :
    HasDerivAt (fun y => W_mix kBT v_s χ y) (W_mix_deriv kBT v_s χ J) J := by
  have hJ0 : 0 < J := by linarith
  have hJne : J ≠ 0 := hJ0.ne'
  have hJ1_ne : J - 1 ≠ 0 := by linarith
  have h1J_eq : 1 - 1 / J = (J - 1) / J := by field [hJne]
  have h1J_pos : 0 < 1 - 1 / J := by
    rw [h1J_eq]
    exact div_pos (by linarith) hJ0
  have h1J_ne : 1 - 1 / J ≠ 0 := h1J_pos.ne'
  have h_1sub : HasDerivAt (fun y : ℝ => 1 - 1 / y) (1 / J ^ 2) J := by
    have hfun : (fun y : ℝ => 1 - 1 / y) = fun y : ℝ => 1 - y⁻¹ := by
      ext y; rw [one_div]
    rw [hfun]
    have h0 := (hasDerivAt_const J (1 : ℝ)).fun_sub (hasDerivAt_inv hJne)
    have hd : (0 : ℝ) - -(J ^ 2)⁻¹ = 1 / J ^ 2 := by ring
    rwa [hd] at h0
  have h_log1sub : HasDerivAt (fun y : ℝ => Real.log (1 - 1 / y))
      ((1 / J ^ 2) / (1 - 1 / J)) J := h_1sub.log h1J_ne
  have h_Jsub1 : HasDerivAt (fun y : ℝ => y - 1) 1 J :=
    (hasDerivAt_id' J).sub_const (1 : ℝ)
  have h_prod : HasDerivAt (fun y : ℝ => (y - 1) * Real.log (1 - 1 / y))
      (1 * Real.log (1 - 1 / J) + (J - 1) * ((1 / J ^ 2) / (1 - 1 / J))) J :=
    h_Jsub1.fun_mul h_log1sub
  have h_chi : HasDerivAt (fun y : ℝ => χ * (1 - 1 / y)) (χ * (1 / J ^ 2)) J :=
    h_1sub.const_mul χ
  have h_sum := (h_prod.fun_add h_chi).const_mul (kBT / v_s)
  have h_cancel : (J - 1) * ((1 / J ^ 2) / (1 - 1 / J)) = 1 / J := by
    rw [h1J_eq]
    field [hJne, hJ1_ne]
  have hd : (kBT / v_s) *
      ((1 * Real.log (1 - 1 / J) + (J - 1) * ((1 / J ^ 2) / (1 - 1 / J))) +
        χ * (1 / J ^ 2)) = W_mix_deriv kBT v_s χ J := by
    rw [h_cancel]
    unfold W_mix_deriv
    simp only [div_eq_mul_inv _ (J ^ 2)]
    ring
  rw [hd] at h_sum
  exact h_sum

private theorem hasDerivAt_Psi_iso {kBT v_s G χ α f_ion μ J : ℝ} (hJ : 1 < J) :
    HasDerivAt (fun y => Psi_iso kBT v_s G χ α f_ion μ y)
      (Psi_iso_deriv kBT v_s G χ α f_ion μ J) J := by
  have hJ0 : 0 < J := by linarith
  have hJne : J ≠ 0 := hJ0.ne'
  have h_rpow : HasDerivAt (fun y : ℝ => y ^ ((2 : ℝ) / 3))
      (((2 : ℝ) / 3) * J ^ (-(1 : ℝ) / 3)) J := by
    have hsub : (2 : ℝ) / 3 - 1 = -(1 : ℝ) / 3 := by norm_num
    simpa only [hsub] using
      Real.hasDerivAt_rpow_const (x := J) (p := (2 : ℝ) / 3) (Or.inl hJne)
  have h_log : HasDerivAt Real.log J⁻¹ J := Real.hasDerivAt_log hJne
  have h_el_inner : HasDerivAt
      (fun y : ℝ => 3 * y ^ ((2 : ℝ) / 3) - 3 - 2 * α * Real.log y)
      (3 * (((2 : ℝ) / 3) * J ^ (-(1 : ℝ) / 3)) - 2 * α * J⁻¹) J :=
    ((h_rpow.const_mul 3).sub_const 3).fun_sub (h_log.const_mul (2 * α))
  have h_el := h_el_inner.const_mul (G / 2)
  have h_mix := hasDerivAt_W_mix (kBT := kBT) (v_s := v_s) (χ := χ) hJ
  have h_ion : HasDerivAt (fun y : ℝ => (kBT / v_s) * f_ion * Real.log y)
      (((kBT / v_s) * f_ion) * J⁻¹) J :=
    h_log.const_mul ((kBT / v_s) * f_ion)
  have h_mu : HasDerivAt (fun y : ℝ => (μ / v_s) * (y - 1))
      ((μ / v_s) * 1) J :=
    ((hasDerivAt_id' J).sub_const (1 : ℝ)).const_mul (μ / v_s)
  have h_tot := ((h_el.fun_add h_mix).fun_sub h_ion).fun_sub h_mu
  have hd : (G / 2) * (3 * (((2 : ℝ) / 3) * J ^ (-(1 : ℝ) / 3)) - 2 * α * J⁻¹)
      + W_mix_deriv kBT v_s χ J
      - ((kBT / v_s) * f_ion) * J⁻¹
      - (μ / v_s) * 1 = Psi_iso_deriv kBT v_s G χ α f_ion μ J := by
    unfold Psi_iso_deriv
    simp only [div_eq_mul_inv _ J]
    ring
  rw [hd] at h_tot
  exact h_tot

private theorem continuousOn_Psi_iso (kBT v_s G χ α f_ion μ : ℝ) :
    ContinuousOn (Psi_iso kBT v_s G χ α f_ion μ) (Set.Ioi 1) := by
  intro J hJ
  exact (hasDerivAt_Psi_iso hJ).continuousAt.continuousWithinAt

private theorem psi_iso_uniform_coercivity
    {kBT v_s G_min G_max χ_bound α f_ion μ : ℝ}
    (hkBT : 0 < kBT) (hvs : 0 < v_s) (hGmin : 0 < G_min) (hGmax : G_min ≤ G_max)
    (hχb : 0 ≤ χ_bound) (hα : 0 ≤ α) (hfion : 0 ≤ f_ion) (hμ : μ ≤ 0) :
    ∃ J_min J_max : ℝ, 1 < J_min ∧ J_min ≤ J_max ∧
      ∀ G χ : ℝ, G_min ≤ G → G ≤ G_max → |χ| ≤ χ_bound →
        (∃ Jstar : ℝ, J_min ≤ Jstar ∧ Jstar ≤ J_max ∧
          Psi_iso kBT v_s G χ α f_ion μ Jstar = Psi_iso_min kBT v_s G χ α f_ion μ) ∧
        (∀ J : ℝ, 1 < J →
          Psi_iso_min kBT v_s G χ α f_ion μ ≤ Psi_iso kBT v_s G χ α f_ion μ J) ∧
        (∀ J : ℝ, 1 < J →
          Psi_iso kBT v_s G χ α f_ion μ J = Psi_iso_min kBT v_s G χ α f_ion μ →
          J_min ≤ J ∧ J ≤ J_max) := by
  have hGmax_pos : 0 < G_max := lt_of_lt_of_le hGmin hGmax
  have hkBT_vs_pos : 0 < kBT / v_s := div_pos hkBT hvs
  have hμ_vs_nonpos : μ / v_s ≤ 0 := div_nonpos_of_nonpos_of_nonneg hμ hvs.le
  let M₁ : ℝ := G_max + (kBT / v_s) * (1 + χ_bound) - μ / v_s + 1
  have hM₁_pos : 0 < M₁ := by
    have h1 : 0 < (kBT / v_s) * (1 + χ_bound) := mul_pos hkBT_vs_pos (by linarith)
    dsimp only [M₁]
    linarith
  let ε : ℝ := Real.exp (-(M₁ * v_s / kBT))
  have hε_pos : 0 < ε := Real.exp_pos _
  have hε_lt_one : ε < 1 := by
    dsimp only [ε]
    rw [Real.exp_lt_one_iff]
    have hpos : 0 < M₁ * v_s / kBT := div_pos (mul_pos hM₁_pos hvs) hkBT
    linarith
  have h1ε_pos : 0 < 1 - ε := by linarith
  let J_min : ℝ := 1 / (1 - ε)
  have hJmin_gt_one : 1 < J_min := by
    dsimp only [J_min]
    rw [one_lt_div h1ε_pos]
    linarith
  let C₂ : ℝ := G_max * α + (kBT / v_s) * (2 + χ_bound + f_ion) + 1
  have hC₂_pos : 0 < C₂ := by
    have h1 : 0 ≤ G_max * α := mul_nonneg hGmax_pos.le hα
    have h2 : 0 ≤ (kBT / v_s) * (2 + χ_bound + f_ion) :=
      mul_nonneg hkBT_vs_pos.le (by linarith)
    dsimp only [C₂]
    linarith
  let B : ℝ := C₂ / G_min + 1
  have hB_pos : 0 < B := by
    have h1 : 0 < C₂ / G_min := div_pos hC₂_pos hGmin
    dsimp only [B]
    linarith
  let J_max : ℝ := max 2 (max J_min (B ^ ((3 : ℝ) / 2)))
  have hJmax_ge_two : 2 ≤ J_max := le_max_left _ _
  have hJmin_le_Jmax : J_min ≤ J_max := (le_max_left _ _).trans (le_max_right _ _)
  have hJmax_ge_B : B ^ ((3 : ℝ) / 2) ≤ J_max := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨J_min, J_max, hJmin_gt_one, hJmin_le_Jmax, ?_⟩
  intro G χ hG1 hG2 hχ
  have hG_pos : 0 < G := lt_of_lt_of_le hGmin hG1
  let f : ℝ → ℝ := Psi_iso kBT v_s G χ α f_ion μ
  have hf_cont : ContinuousOn f (Set.Ioi 1) :=
    continuousOn_Psi_iso kBT v_s G χ α f_ion μ
  have hderiv_neg : ∀ J ∈ Set.Ioc 1 J_min, deriv f J < 0 := by
    intro J hJ
    have hJ0 : 0 < J := by linarith [hJ.1]
    rw [show deriv f J = Psi_iso_deriv kBT v_s G χ α f_ion μ J from
      (hasDerivAt_Psi_iso hJ.1).deriv]
    have h_rpow_le : J ^ (-(1 : ℝ) / 3) ≤ 1 :=
      calc J ^ (-(1 : ℝ) / 3) ≤ J ^ (0 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hJ.1.le (by norm_num)
        _ = 1 := Real.rpow_zero J
    have hα_nn : 0 ≤ α / J := div_nonneg hα hJ0.le
    have h_el_le : G * (J ^ (-(1 : ℝ) / 3) - α / J) ≤ G_max := by
      have h1 : G * (J ^ (-(1 : ℝ) / 3) - α / J) ≤ G * 1 :=
        mul_le_mul_of_nonneg_left (by linarith) hG_pos.le
      linarith
    have h_inv_le : 1 / J ≤ 1 := (div_le_one hJ0).mpr hJ.1.le
    have h_chi_le : χ / J ^ 2 ≤ χ_bound := by
      have h1 : χ / J ^ 2 ≤ χ_bound / J ^ 2 :=
        div_le_div_of_nonneg_right ((le_abs_self χ).trans hχ) (sq_nonneg J)
      have h2 : χ_bound / J ^ 2 ≤ χ_bound :=
        div_le_self hχb (by nlinarith [hJ.1])
      linarith
    have h1J_pos : 0 < 1 - 1 / J := by
      have hlt : 1 / J < 1 := (div_lt_one hJ0).mpr hJ.1
      linarith
    have h1J_le_ε : 1 - 1 / J ≤ ε := by
      have h_inv_ge : 1 / J_min ≤ 1 / J := one_div_le_one_div_of_le hJ0 hJ.2
      have h_Jmin_inv : 1 / J_min = 1 - ε := by
        dsimp only [J_min]
        field [h1ε_pos.ne']
      linarith
    have h_log_le : Real.log (1 - 1 / J) ≤ -(M₁ * v_s / kBT) := by
      have h1 : Real.log (1 - 1 / J) ≤ Real.log ε := Real.log_le_log h1J_pos h1J_le_ε
      have h2 : Real.log ε = -(M₁ * v_s / kBT) := Real.log_exp _
      linarith
    have h_mix_le : W_mix_deriv kBT v_s χ J ≤
        -M₁ + (kBT / v_s) * (1 + χ_bound) := by
      unfold W_mix_deriv
      have h1 : (kBT / v_s) * (Real.log (1 - 1 / J) + 1 / J + χ / J ^ 2) ≤
          (kBT / v_s) * (-(M₁ * v_s / kBT) + 1 + χ_bound) :=
        mul_le_mul_of_nonneg_left (by linarith) hkBT_vs_pos.le
      have h2 : (kBT / v_s) * (-(M₁ * v_s / kBT) + 1 + χ_bound) =
          -M₁ + (kBT / v_s) * (1 + χ_bound) := by
        field [hkBT.ne', hvs.ne']
      linarith
    have h_ion_nn : 0 ≤ (kBT / v_s) * f_ion / J :=
      div_nonneg (mul_nonneg hkBT_vs_pos.le hfion) hJ0.le
    unfold Psi_iso_deriv
    dsimp only [M₁] at h_mix_le
    linarith
  have hAnti : StrictAntiOn f (Set.Ioc 1 J_min) := by
    refine strictAntiOn_of_deriv_neg (convex_Ioc 1 J_min)
      (hf_cont.mono fun x hx => hx.1) ?_
    intro x hx
    exact hderiv_neg x (interior_subset hx)
  have hderiv_pos : ∀ J ∈ Set.Ici J_max, 0 < deriv f J := by
    intro J hJ
    have hJ_ge_two : 2 ≤ J := hJmax_ge_two.trans hJ
    have hJ_gt_one : 1 < J := by linarith
    have hJ0 : 0 < J := by linarith
    have hJne : J ≠ 0 := hJ0.ne'
    have hJ1_pos : 0 < J - 1 := by linarith
    rw [show deriv f J = Psi_iso_deriv kBT v_s G χ α f_ion μ J from
      (hasDerivAt_Psi_iso hJ_gt_one).deriv]
    have h_el1 : G_min * J ^ (-(1 : ℝ) / 3) ≤ G * J ^ (-(1 : ℝ) / 3) :=
      mul_le_mul_of_nonneg_right hG1 (Real.rpow_nonneg hJ0.le _)
    have h_el2 : G * (α / J) ≤ (G_max * α) / J := by
      have h1 : G * (α / J) ≤ G_max * (α / J) :=
        mul_le_mul_of_nonneg_right hG2 (div_nonneg hα hJ0.le)
      have h2 : G_max * (α / J) = (G_max * α) / J := by ring
      linarith
    have h1J_eq : 1 - 1 / J = (J - 1) / J := by field [hJne]
    have h1J_pos : 0 < 1 - 1 / J := by
      rw [h1J_eq]
      exact div_pos hJ1_pos hJ0
    have h_log_ge : -(2 / J) ≤ Real.log (1 - 1 / J) := by
      have h1 := Real.one_sub_inv_le_log_of_pos h1J_pos
      have h2 : 1 - (1 - 1 / J)⁻¹ = -(1 / (J - 1)) := by
        rw [h1J_eq]
        field [hJne, hJ1_pos.ne']
      have h3 : 1 / (J - 1) ≤ 1 / (J / 2) :=
        one_div_le_one_div_of_le (by linarith) (by linarith)
      have h4 : 1 / (J / 2) = 2 / J := by field [hJne]
      linarith
    have h_inv_nn : 0 ≤ 1 / J := div_nonneg zero_le_one hJ0.le
    have h_chi_ge : -(χ_bound / J) ≤ χ / J ^ 2 := by
      have h1 : (-χ_bound) / J ^ 2 ≤ χ / J ^ 2 :=
        div_le_div_of_nonneg_right (neg_le_of_abs_le hχ) (sq_nonneg J)
      have h2 : χ_bound / J ^ 2 = (χ_bound / J) / J := by field [hJne]
      have h3 : (χ_bound / J) / J ≤ χ_bound / J :=
        div_le_self (div_nonneg hχb hJ0.le) hJ_gt_one.le
      have h4 : (-χ_bound) / J ^ 2 = -(χ_bound / J ^ 2) := by ring
      linarith
    have h_mix_ge : -((kBT / v_s) * (2 + χ_bound)) / J ≤ W_mix_deriv kBT v_s χ J := by
      unfold W_mix_deriv
      have h1 : (kBT / v_s) * (-(2 / J) + 0 - (χ_bound / J)) ≤
          (kBT / v_s) * (Real.log (1 - 1 / J) + 1 / J + χ / J ^ 2) :=
        mul_le_mul_of_nonneg_left (by linarith) hkBT_vs_pos.le
      have h2 : (kBT / v_s) * (-(2 / J) + 0 - (χ_bound / J)) =
          -((kBT / v_s) * (2 + χ_bound)) / J := by ring
      linarith
    have h_deriv_ge : G_min * J ^ (-(1 : ℝ) / 3) - C₂ / J ≤
        Psi_iso_deriv kBT v_s G χ α f_ion μ J := by
      unfold Psi_iso_deriv
      have h_el_split : G * (J ^ (-(1 : ℝ) / 3) - α / J) =
          G * J ^ (-(1 : ℝ) / 3) - G * (α / J) := by ring
      have h_c2_eq : (C₂ - 1) / J =
          (G_max * α) / J + ((kBT / v_s) * (2 + χ_bound)) / J +
            (kBT / v_s) * f_ion / J := by
        dsimp only [C₂]
        ring
      have h_one_div_pos : 0 ≤ 1 / J := h_inv_nn
      have h_c2_step : C₂ / J - 1 / J = (C₂ - 1) / J := by ring
      have h_mu_nonpos : μ / v_s ≤ 0 := div_nonpos_of_nonpos_of_nonneg hμ hvs.le
      rw [neg_div] at h_mix_ge
      linarith
    have hB_le_J23 : B ≤ J ^ ((2 : ℝ) / 3) := by
      have h32_23 : ((3 : ℝ) / 2) * ((2 : ℝ) / 3) = 1 := by norm_num
      have h1 : (B ^ ((3 : ℝ) / 2)) ^ ((2 : ℝ) / 3) ≤ J ^ ((2 : ℝ) / 3) :=
        Real.rpow_le_rpow (Real.rpow_nonneg hB_pos.le _)
          (hJmax_ge_B.trans hJ) (by norm_num)
      rw [← Real.rpow_mul hB_pos.le ((3 : ℝ) / 2) ((2 : ℝ) / 3),
        h32_23, Real.rpow_one] at h1
      exact h1
    have hC2_lt : C₂ < G_min * J ^ ((2 : ℝ) / 3) := by
      have hlt : C₂ / G_min < J ^ ((2 : ℝ) / 3) := by
        dsimp only [B] at hB_le_J23
        linarith
      have hmul := (div_lt_iff₀ hGmin).mp hlt
      linarith
    have h_rpow_split : J ^ ((2 : ℝ) / 3) = J ^ (-(1 : ℝ) / 3) * J := by
      have hexp : (2 : ℝ) / 3 = -(1 : ℝ) / 3 + 1 := by norm_num
      rw [hexp, Real.rpow_add_one hJne (-(1 : ℝ) / 3)]
    have h_pos_lb : 0 < G_min * J ^ (-(1 : ℝ) / 3) - C₂ / J := by
      rw [h_rpow_split] at hC2_lt
      have hdiv : C₂ / J < G_min * J ^ (-(1 : ℝ) / 3) :=
        (div_lt_iff₀ hJ0).mpr (by linarith)
      linarith
    linarith
  have hMono : StrictMonoOn f (Set.Ici J_max) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici J_max)
      (hf_cont.mono fun x hx => lt_of_lt_of_le hJmin_gt_one (hJmin_le_Jmax.trans hx)) ?_
    intro x hx
    exact hderiv_pos x (interior_subset hx)
  have hIcc_ne : (Set.Icc J_min J_max).Nonempty := Set.nonempty_Icc.mpr hJmin_le_Jmax
  have hf_cont_Icc : ContinuousOn f (Set.Icc J_min J_max) :=
    hf_cont.mono fun x hx => lt_of_lt_of_le hJmin_gt_one hx.1
  obtain ⟨Jstar, hJstar_mem, hJstar_min⟩ :=
    isCompact_Icc.exists_isMinOn hIcc_ne hf_cont_Icc
  have hJstar_le_Icc : ∀ x ∈ Set.Icc J_min J_max, f Jstar ≤ f x :=
    isMinOn_iff.mp hJstar_min
  have hlt_below : ∀ J : ℝ, 1 < J → J < J_min → f Jstar < f J := by
    intro J hJ1 hJlt
    have h1 : f Jstar ≤ f J_min := hJstar_le_Icc J_min ⟨le_rfl, hJmin_le_Jmax⟩
    have h2 : f J_min < f J := hAnti ⟨hJ1, hJlt.le⟩ ⟨hJmin_gt_one, le_rfl⟩ hJlt
    exact lt_of_le_of_lt h1 h2
  have hlt_above : ∀ J : ℝ, J_max < J → f Jstar < f J := by
    intro J hJgt
    have h1 : f Jstar ≤ f J_max := hJstar_le_Icc J_max ⟨hJmin_le_Jmax, le_rfl⟩
    have h2 : f J_max < f J := hMono le_rfl hJgt.le hJgt
    exact lt_of_le_of_lt h1 h2
  have h_global : ∀ J : ℝ, 1 < J → f Jstar ≤ f J := by
    intro J hJ1
    by_cases h1 : J < J_min
    · exact (hlt_below J hJ1 h1).le
    · by_cases h2 : J_max < J
      · exact (hlt_above J h2).le
      · exact hJstar_le_Icc J ⟨not_lt.mp h1, not_lt.mp h2⟩
  have hJstar_gt_one : 1 < Jstar := lt_of_lt_of_le hJmin_gt_one hJstar_mem.1
  have h_bdd : BddBelow (f '' Set.Ioi (1 : ℝ)) := by
    refine ⟨f Jstar, ?_⟩
    rintro _ ⟨J, hJ, rfl⟩
    exact h_global J hJ
  have h_mem_img : f Jstar ∈ f '' Set.Ioi (1 : ℝ) := ⟨Jstar, hJstar_gt_one, rfl⟩
  have h_eq_min : f Jstar = Psi_iso_min kBT v_s G χ α f_ion μ := by
    unfold Psi_iso_min
    apply le_antisymm
    · refine le_csInf ⟨f Jstar, h_mem_img⟩ ?_
      rintro _ ⟨J, hJ, rfl⟩
      exact h_global J hJ
    · exact csInf_le h_bdd h_mem_img
  refine ⟨⟨Jstar, hJstar_mem.1, hJstar_mem.2, h_eq_min⟩, ?_, ?_⟩
  · intro J hJ1
    rw [← h_eq_min]
    exact h_global J hJ1
  · intro J hJ1 hJ_eq
    change f J = Psi_iso_min kBT v_s G χ α f_ion μ at hJ_eq
    rw [← h_eq_min] at hJ_eq
    refine ⟨?_, ?_⟩
    · by_contra hlt
      rw [not_le] at hlt
      exact absurd hJ_eq (ne_of_gt (hlt_below J hJ1 hlt))
    · by_contra hgt
      rw [not_le] at hgt
      exact absurd hJ_eq (ne_of_gt (hlt_above J hgt))

/-! ## Private Helper Lemmas: Volume Averages, Matrices, and Weighted Floors -/

private theorem not_ae_false_of_volReal_pos {Ω₀ : Set E3} (hΩ_pos : 0 < volReal Ω₀)
    (h : ∀ᵐ _ ∂(volume.restrict Ω₀), False) : False := by
  rw [ae_iff] at h
  have huniv : { x : E3 | ¬False } = Set.univ := by ext x; simp
  rw [huniv, Measure.restrict_apply_univ] at h
  have h0 : volReal Ω₀ = 0 := by simp [volReal, h]
  linarith

private theorem integrableOn_of_ae_abs_le {Ω₀ : Set E3} (hΩ_fin : volume Ω₀ ≠ ⊤)
    {f : E3 → ℝ} (hf_meas : AEStronglyMeasurable f (volume.restrict Ω₀))
    {M : ℝ} (h_bd : ∀ᵐ x ∂(volume.restrict Ω₀), |f x| ≤ M) :
    IntegrableOn f Ω₀ volume := by
  refine (integrableOn_const (C := M) hΩ_fin).mono' hf_meas ?_
  filter_upwards [h_bd] with x hx
  rwa [Real.norm_eq_abs]

private theorem integrableOn_mul_of_ae_abs_le {Ω₀ : Set E3}
    {b f : E3 → ℝ} (hb_meas : AEStronglyMeasurable b (volume.restrict Ω₀))
    {M : ℝ} (hb_bd : ∀ᵐ x ∂(volume.restrict Ω₀), |b x| ≤ M)
    (hf_int : IntegrableOn f Ω₀ volume) :
    IntegrableOn (fun x => b x * f x) Ω₀ volume := by
  refine (hf_int.norm.const_mul M).mono' (hb_meas.mul hf_int.aestronglyMeasurable) ?_
  filter_upwards [hb_bd] with x hx
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
  exact mul_le_mul_of_nonneg_right hx (abs_nonneg _)

private theorem volAvg_const {Ω₀ : Set E3} (hΩ_pos : 0 < volReal Ω₀) (c : ℝ) :
    volAvg Ω₀ (fun _ => c) = c := by
  unfold volAvg
  rw [setIntegral_const, measureReal_def, smul_eq_mul]
  change (volReal Ω₀)⁻¹ * (volReal Ω₀ * c) = c
  rw [← mul_assoc, inv_mul_cancel₀ hΩ_pos.ne', one_mul]

private theorem volAvg_congr_ae {Ω₀ : Set E3} {f g : E3 → ℝ}
    (h : ∀ᵐ x ∂(volume.restrict Ω₀), f x = g x) :
    volAvg Ω₀ f = volAvg Ω₀ g := by
  unfold volAvg
  rw [integral_congr_ae h]

private theorem volAvg_add {Ω₀ : Set E3} {f g : E3 → ℝ}
    (hf : IntegrableOn f Ω₀ volume) (hg : IntegrableOn g Ω₀ volume) :
    volAvg Ω₀ (fun x => f x + g x) = volAvg Ω₀ f + volAvg Ω₀ g := by
  unfold volAvg
  rw [integral_add hf hg, mul_add]

private theorem volAvg_sub {Ω₀ : Set E3} {f g : E3 → ℝ}
    (hf : IntegrableOn f Ω₀ volume) (hg : IntegrableOn g Ω₀ volume) :
    volAvg Ω₀ (fun x => f x - g x) = volAvg Ω₀ f - volAvg Ω₀ g := by
  unfold volAvg
  rw [integral_sub hf hg, mul_sub]

private theorem volAvg_const_mul {Ω₀ : Set E3} (c : ℝ) (f : E3 → ℝ) :
    volAvg Ω₀ (fun x => c * f x) = c * volAvg Ω₀ f := by
  unfold volAvg
  rw [integral_const_mul]
  ring

private theorem volAvg_mul_const {Ω₀ : Set E3} (f : E3 → ℝ) (c : ℝ) :
    volAvg Ω₀ (fun x => f x * c) = volAvg Ω₀ f * c := by
  unfold volAvg
  rw [integral_mul_const]
  ring

private theorem volAvg_nonneg_ae {Ω₀ : Set E3} (hΩ_pos : 0 < volReal Ω₀)
    {f : E3 → ℝ} (h : ∀ᵐ x ∂(volume.restrict Ω₀), 0 ≤ f x) :
    0 ≤ volAvg Ω₀ f := by
  unfold volAvg
  exact mul_nonneg (inv_nonneg.mpr hΩ_pos.le) (integral_nonneg_of_ae h)

private theorem volAvg_mono_ae {Ω₀ : Set E3} (hΩ_pos : 0 < volReal Ω₀)
    {f g : E3 → ℝ} (hf : IntegrableOn f Ω₀ volume) (hg : IntegrableOn g Ω₀ volume)
    (h : ∀ᵐ x ∂(volume.restrict Ω₀), f x ≤ g x) :
    volAvg Ω₀ f ≤ volAvg Ω₀ g := by
  unfold volAvg
  exact mul_le_mul_of_nonneg_left (integral_mono_ae hf hg h) (inv_nonneg.mpr hΩ_pos.le)

private theorem volAvg_pos_of_ae_pos {Ω₀ : Set E3} (hΩ_pos : 0 < volReal Ω₀)
    {f : E3 → ℝ} (hf : IntegrableOn f Ω₀ volume)
    (h : ∀ᵐ x ∂(volume.restrict Ω₀), 0 < f x) :
    0 < volAvg Ω₀ f := by
  have hnn : ∀ᵐ x ∂(volume.restrict Ω₀), 0 ≤ f x := by
    filter_upwards [h] with x hx using hx.le
  have h_ge : 0 ≤ volAvg Ω₀ f := volAvg_nonneg_ae hΩ_pos hnn
  refine lt_of_le_of_ne h_ge ?_
  intro h_eq
  have hint_zero : (∫ x in Ω₀, f x) = 0 := by
    unfold volAvg at h_eq
    have hinv_ne : (volReal Ω₀)⁻¹ ≠ 0 := inv_ne_zero hΩ_pos.ne'
    exact (mul_eq_zero.mp h_eq.symm).resolve_left hinv_ne
  have hae_zero : f =ᵐ[volume.restrict Ω₀] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae hnn hf).mp hint_zero
  refine not_ae_false_of_volReal_pos hΩ_pos ?_
  filter_upwards [h, hae_zero] with x hx hx0
  simp only [Pi.zero_apply] at hx0
  linarith

private theorem isSO3_one : IsSO3 (1 : M3) :=
  ⟨by rw [Matrix.transpose_one, mul_one], Matrix.det_one⟩

private theorem isO3Neg_neg_one : IsO3Neg (-(1 : M3)) := by
  refine ⟨?_, ?_⟩
  · rw [Matrix.transpose_neg, Matrix.transpose_one, neg_mul_neg, mul_one]
  · rw [← neg_one_smul ℝ (1 : M3), Matrix.det_smul, Fintype.card_fin, Matrix.det_one]
    norm_num

private theorem det_smul_one (c : ℝ) : (c • (1 : M3)).det = c ^ 3 := by
  rw [Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one]

private theorem Omega_FR_div_volReal_eq {Ω₀ : Set E3} (hΩ_pos : 0 < volReal Ω₀)
    {kBT v_s α f_ion μ : ℝ} {G χ : E3 → ℝ} {F : E3 → M3}
    (hDist_int : IntegrableOn (fun x => G x * D_iso (F x)) Ω₀ volume)
    (hPsi_int : IntegrableOn (fun x => Psi_iso kBT v_s (G x) (χ x) α f_ion μ (F x).det) Ω₀ volume) :
    Omega_FR Ω₀ kBT v_s α f_ion μ G χ F / volReal Ω₀ =
      E_dist Ω₀ G F / volReal Ω₀ +
        volAvg Ω₀ (fun x => Psi_iso kBT v_s (G x) (χ x) α f_ion μ (F x).det) := by
  have hsplit : (fun x => W_FR kBT v_s (G x) (χ x) α f_ion (F x) - (μ / v_s) * ((F x).det - 1)) =
      fun x => (1 / 2 : ℝ) * (G x * D_iso (F x)) +
        Psi_iso kBT v_s (G x) (χ x) α f_ion μ (F x).det := by
    ext x
    rw [W_FR_eq_dist_add_Psi_iso]
    ring
  unfold Omega_FR E_dist volAvg
  rw [hsplit, integral_add (hDist_int.const_mul (1 / 2 : ℝ)) hPsi_int, integral_const_mul]
  field [hΩ_pos.ne']

private theorem psi_iso_const_int_and_avg {Ω₀ : Set E3}
    (hΩ_pos : 0 < volReal Ω₀) (hΩ_fin : volume Ω₀ ≠ ⊤)
    (kBT v_s α f_ion μ J : ℝ) {G χ : E3 → ℝ}
    (hG_int : IntegrableOn G Ω₀ volume) (hχ_int : IntegrableOn χ Ω₀ volume) :
    IntegrableOn (fun x => Psi_iso kBT v_s (G x) (χ x) α f_ion μ J) Ω₀ volume ∧
      volAvg Ω₀ (fun x => Psi_iso kBT v_s (G x) (χ x) α f_ion μ J) =
        Psi_iso kBT v_s (volAvg Ω₀ G) (volAvg Ω₀ χ) α f_ion μ J := by
  let cG : ℝ := (1 / 2 : ℝ) * (3 * J ^ ((2 : ℝ) / 3) - 3 - 2 * α * Real.log J)
  let cχ : ℝ := (kBT / v_s) * (1 - 1 / J)
  let c0 : ℝ := (kBT / v_s) * ((J - 1) * Real.log (1 - 1 / J))
    - (kBT / v_s) * f_ion * Real.log J - (μ / v_s) * (J - 1)
  have h_aff : ∀ g c : ℝ, Psi_iso kBT v_s g c α f_ion μ J = (g * cG + c * cχ) + c0 := by
    intro g c
    dsimp only [cG, cχ, c0]
    unfold Psi_iso W_mix
    ring
  have hfun : (fun x => Psi_iso kBT v_s (G x) (χ x) α f_ion μ J) =
      fun x => (G x * cG + χ x * cχ) + c0 := by
    ext x
    exact h_aff (G x) (χ x)
  have hint1 : IntegrableOn (fun x => G x * cG) Ω₀ volume := hG_int.mul_const cG
  have hint2 : IntegrableOn (fun x => χ x * cχ) Ω₀ volume := hχ_int.mul_const cχ
  have hint3 : IntegrableOn (fun _ => c0) Ω₀ volume := integrableOn_const (C := c0) hΩ_fin
  have hint12 : IntegrableOn (fun x => G x * cG + χ x * cχ) Ω₀ volume := hint1.add hint2
  have hint : IntegrableOn (fun x => Psi_iso kBT v_s (G x) (χ x) α f_ion μ J) Ω₀ volume := by
    rw [hfun]
    exact hint12.add hint3
  refine ⟨hint, ?_⟩
  rw [hfun, volAvg_add hint12 hint3, volAvg_add hint1 hint2,
    volAvg_mul_const, volAvg_mul_const, volAvg_const hΩ_pos, ← h_aff]

private theorem frobNormSq_nonneg (A : M3) : 0 ≤ frobNormSq A := by
  unfold frobNormSq
  exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg (A i j)

private theorem frobNormSq_add (A B : M3) :
    frobNormSq (A + B) = frobNormSq A + 2 * frobInner A B + frobNormSq B := by
  simp only [frobNormSq, frobInner, Fin.sum_univ_three, Matrix.add_apply]
  ring

private theorem frobNormSq_sub_smul (A B : M3) (c : ℝ) :
    frobNormSq (A - c • B) = frobNormSq A - 2 * c * frobInner A B + c ^ 2 * frobNormSq B := by
  simp only [frobNormSq, frobInner, Fin.sum_univ_three, Matrix.sub_apply, Matrix.smul_apply,
    smul_eq_mul]
  ring

private theorem frobInner_add_right (A B C : M3) :
    frobInner A (B + C) = frobInner A B + frobInner A C := by
  simp only [frobInner, Fin.sum_univ_three, Matrix.add_apply]
  ring

private theorem frobInner_self (A : M3) : frobInner A A = frobNormSq A := by
  simp only [frobInner, frobNormSq, Fin.sum_univ_three]
  ring

private theorem frobInner_comm (A B : M3) : frobInner A B = frobInner B A := by
  simp only [frobInner, Fin.sum_univ_three]
  ring

private theorem nullLagrangian_frob_props {Ω₀ : Set E3}
    (hΩ_pos : 0 < volReal Ω₀) (hΩ_fin : volume Ω₀ ≠ ⊤)
    {Fbar : M3} (D : NullLagrangianDeformation Ω₀ Fbar) :
    IntegrableOn (fun x => frobNormSq (D.F x)) Ω₀ volume ∧
      IntegrableOn (fun x => frobInner (D.F x) Fbar) Ω₀ volume ∧
      volAvg Ω₀ (fun x => frobInner (D.F x) Fbar) = frobNormSq Fbar := by
  have h_inner_gradU_int : IntegrableOn (fun x => frobInner Fbar (D.gradU x)) Ω₀ volume := by
    unfold frobInner
    refine integrable_finsetSum Finset.univ fun i _ => ?_
    refine integrable_finsetSum Finset.univ fun j _ => ?_
    exact (D.hgradU_int i j).const_mul (Fbar i j)
  have h_inner_gradU_zero : (∫ x in Ω₀, frobInner Fbar (D.gradU x)) = 0 := by
    unfold frobInner
    rw [integral_finsetSum Finset.univ fun i _ =>
      integrable_finsetSum Finset.univ fun j _ => (D.hgradU_int i j).const_mul (Fbar i j)]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [integral_finsetSum Finset.univ fun j _ => (D.hgradU_int i j).const_mul (Fbar i j)]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [integral_const_mul, D.hmean_gradU i j, mul_zero]
  have h_sq_eq : (fun x => frobNormSq (D.F x)) =
      fun x => (frobNormSq Fbar + 2 * frobInner Fbar (D.gradU x)) + frobNormSq (D.gradU x) := by
    ext x
    dsimp only [NullLagrangianDeformation.F]
    rw [frobNormSq_add]
  have h_sq_int : IntegrableOn (fun x => frobNormSq (D.F x)) Ω₀ volume := by
    rw [h_sq_eq]
    exact ((integrableOn_const hΩ_fin).add (h_inner_gradU_int.const_mul 2)).add D.hgradU_sq_int
  have h_in_eq : (fun x => frobInner (D.F x) Fbar) =
      fun x => frobNormSq Fbar + frobInner Fbar (D.gradU x) := by
    ext x
    dsimp only [NullLagrangianDeformation.F]
    rw [frobInner_comm, frobInner_add_right, frobInner_self]
  have h_in_int : IntegrableOn (fun x => frobInner (D.F x) Fbar) Ω₀ volume := by
    rw [h_in_eq]
    exact (integrableOn_const hΩ_fin).add h_inner_gradU_int
  have h_in_avg : volAvg Ω₀ (fun x => frobInner (D.F x) Fbar) = frobNormSq Fbar := by
    rw [h_in_eq, volAvg_add (integrableOn_const hΩ_fin) h_inner_gradU_int,
      volAvg_const hΩ_pos]
    unfold volAvg
    rw [h_inner_gradU_zero, mul_zero, add_zero]
  exact ⟨h_sq_int, h_in_int, h_in_avg⟩

private theorem weighted_pythagorean_and_floor {Ω₀ : Set E3}
    (hΩ_pos : 0 < volReal Ω₀) (hΩ_fin : volume Ω₀ ≠ ⊤)
    {G_min G_max : ℝ} {G : E3 → ℝ}
    (hG_bd : ∀ᵐ x ∂(volume.restrict Ω₀), G_min ≤ G x ∧ G x ≤ G_max)
    {Fbar : M3} (hJbar : 1 < Fbar.det)
    (D : NullLagrangianDeformation Ω₀ Fbar)
    {w : E3 → ℝ}
    (hw_meas : AEStronglyMeasurable w (volume.restrict Ω₀))
    (hw_bd : ∀ᵐ x ∂(volume.restrict Ω₀), 0 < w x ∧ w x ≤ G x)
    (hw_inv_int : IntegrableOn (fun x => (w x)⁻¹) Ω₀ volume) :
    let w_H := (volAvg Ω₀ (fun x => (w x)⁻¹))⁻¹
    volAvg Ω₀ (fun x => (w x / 2) * frobNormSq (D.F x)) =
      (w_H / 2) * frobNormSq Fbar +
        (1 / 2 : ℝ) * volAvg Ω₀ (fun x => w x * frobNormSq (D.F x - (w_H / w x) • Fbar)) ∧
    (3 / 2 : ℝ) * w_H * (volAvg Ω₀ (fun x => (D.F x).det)) ^ ((2 : ℝ) / 3) ≤
      volAvg Ω₀ (fun x => (w x / 2) * frobNormSq (D.F x)) := by
  intro w_H
  obtain ⟨hF_sq_int, hF_in_int, hF_in_avg⟩ := nullLagrangian_frob_props hΩ_pos hΩ_fin D
  have hw_abs : ∀ᵐ x ∂(volume.restrict Ω₀), |w x| ≤ G_max := by
    filter_upwards [hw_bd, hG_bd] with x hwx hGx
    rw [abs_of_pos hwx.1]
    exact hwx.2.trans hGx.2
  have hwF_int : IntegrableOn (fun x => w x * frobNormSq (D.F x)) Ω₀ volume :=
    integrableOn_mul_of_ae_abs_le hw_meas hw_abs hF_sq_int
  have h_winv_pos_ae : ∀ᵐ x ∂(volume.restrict Ω₀), 0 < (w x)⁻¹ := by
    filter_upwards [hw_bd] with x hwx using inv_pos.mpr hwx.1
  have h_avg_winv_pos : 0 < volAvg Ω₀ (fun x => (w x)⁻¹) :=
    volAvg_pos_of_ae_pos hΩ_pos hw_inv_int h_winv_pos_ae
  have hwH_pos : 0 < w_H := inv_pos.mpr h_avg_winv_pos
  have hwH_mul : w_H * volAvg Ω₀ (fun x => (w x)⁻¹) = 1 :=
    inv_mul_cancel₀ h_avg_winv_pos.ne'
  have h_fluct_ae :
      (fun x => (w x * frobNormSq (D.F x) - (2 * w_H) * frobInner (D.F x) Fbar) +
        (w_H ^ 2 * frobNormSq Fbar) * (w x)⁻¹) =ᵐ[volume.restrict Ω₀]
      (fun x => w x * frobNormSq (D.F x - (w_H / w x) • Fbar)) := by
    filter_upwards [hw_bd] with x hwx
    rw [frobNormSq_sub_smul]
    have hw_ne : w x ≠ 0 := hwx.1.ne'
    field [hw_ne]
  have h_fluct_avg :
      volAvg Ω₀ (fun x => w x * frobNormSq (D.F x - (w_H / w x) • Fbar)) =
        volAvg Ω₀ (fun x => w x * frobNormSq (D.F x)) - w_H * frobNormSq Fbar := by
    rw [← volAvg_congr_ae h_fluct_ae]
    have h_sub_int : IntegrableOn
        (fun x => w x * frobNormSq (D.F x) - (2 * w_H) * frobInner (D.F x) Fbar) Ω₀ volume :=
      hwF_int.sub (hF_in_int.const_mul (2 * w_H))
    rw [volAvg_add h_sub_int
      (hw_inv_int.const_mul (w_H ^ 2 * frobNormSq Fbar))]
    rw [volAvg_sub hwF_int (hF_in_int.const_mul (2 * w_H))]
    rw [volAvg_const_mul, volAvg_const_mul, hF_in_avg]
    calc (volAvg Ω₀ (fun x => w x * frobNormSq (D.F x)) - (2 * w_H) * frobNormSq Fbar) +
            (w_H ^ 2 * frobNormSq Fbar) * volAvg Ω₀ (fun x => (w x)⁻¹)
        = volAvg Ω₀ (fun x => w x * frobNormSq (D.F x)) - (2 * w_H) * frobNormSq Fbar +
            w_H * (w_H * volAvg Ω₀ (fun x => (w x)⁻¹)) * frobNormSq Fbar := by ring
      _ = volAvg Ω₀ (fun x => w x * frobNormSq (D.F x)) - w_H * frobNormSq Fbar := by
            rw [hwH_mul]; ring
  have h_half_eq : volAvg Ω₀ (fun x => (w x / 2) * frobNormSq (D.F x)) =
      (1 / 2 : ℝ) * volAvg Ω₀ (fun x => w x * frobNormSq (D.F x)) := by
    have hfun : (fun x => (w x / 2) * frobNormSq (D.F x)) =
        fun x => (1 / 2 : ℝ) * (w x * frobNormSq (D.F x)) := by
      ext x; ring
    rw [hfun, volAvg_const_mul]
  have h_pyth : volAvg Ω₀ (fun x => (w x / 2) * frobNormSq (D.F x)) =
      (w_H / 2) * frobNormSq Fbar +
        (1 / 2 : ℝ) * volAvg Ω₀ (fun x => w x * frobNormSq (D.F x - (w_H / w x) • Fbar)) := by
    rw [h_half_eq, h_fluct_avg]
    ring
  refine ⟨h_pyth, ?_⟩
  have h_fluct_nn : 0 ≤ volAvg Ω₀ (fun x => w x * frobNormSq (D.F x - (w_H / w x) • Fbar)) := by
    refine volAvg_nonneg_ae hΩ_pos ?_
    filter_upwards [hw_bd] with x hwx
    exact mul_nonneg hwx.1.le (frobNormSq_nonneg _)
  have hFbar_diso : 3 * (Fbar.det) ^ ((2 : ℝ) / 3) ≤ frobNormSq Fbar := by
    have h := D_iso_nonneg (show 0 < Fbar.det by linarith)
    unfold D_iso at h
    linarith
  have hball : volAvg Ω₀ (fun x => (D.F x).det) = Fbar.det := D.hball_det
  rw [hball, h_pyth]
  have h_mul : (3 / 2 : ℝ) * w_H * (Fbar.det) ^ ((2 : ℝ) / 3) ≤ (w_H / 2) * frobNormSq Fbar :=
    calc (3 / 2 : ℝ) * w_H * (Fbar.det) ^ ((2 : ℝ) / 3)
        = (w_H / 2) * (3 * (Fbar.det) ^ ((2 : ℝ) / 3)) := by ring
      _ ≤ (w_H / 2) * frobNormSq Fbar :=
          mul_le_mul_of_nonneg_left hFbar_diso (by linarith)
  linarith

private theorem strict_jensen_rpow_two_thirds {Ω₀ : Set E3}
    (hΩ_pos : 0 < volReal Ω₀) (hΩ_fin : volume Ω₀ ≠ ⊤)
    {J : E3 → ℝ}
    (hJ_int : IntegrableOn J Ω₀ volume)
    (hJ23_int : IntegrableOn (fun x => (J x) ^ ((2 : ℝ) / 3)) Ω₀ volume)
    (hJ_gt1 : ∀ᵐ x ∂(volume.restrict Ω₀), 1 < J x)
    (hJbar_pos : 0 < volAvg Ω₀ J)
    (h_nonconst : ¬ ∃ c : ℝ, ∀ᵐ x ∂(volume.restrict Ω₀), J x = c) :
    volAvg Ω₀ (fun x => (J x) ^ ((2 : ℝ) / 3)) < (volAvg Ω₀ J) ^ ((2 : ℝ) / 3) := by
  let Jbar : ℝ := volAvg Ω₀ J
  let ubar : ℝ := Jbar ^ ((1 : ℝ) / 3)
  have hubar_pos : 0 < ubar := Real.rpow_pos_of_pos hJbar_pos _
  have h13_2 : ((1 : ℝ) / 3) * (2 : ℕ) = (2 : ℝ) / 3 := by norm_num
  have h13_3 : ((1 : ℝ) / 3) * (3 : ℕ) = 1 := by norm_num
  have hubar_sq : ubar ^ 2 = Jbar ^ ((2 : ℝ) / 3) := by
    dsimp only [ubar]
    rw [← Real.rpow_mul_natCast hJbar_pos.le ((1 : ℝ) / 3) 2, h13_2]
  have hubar_cube : ubar ^ 3 = Jbar := by
    dsimp only [ubar]
    rw [← Real.rpow_mul_natCast hJbar_pos.le ((1 : ℝ) / 3) 3, h13_3, Real.rpow_one]
  let R : E3 → ℝ := fun x =>
    (3 * ubar) * (ubar ^ 2 - (J x) ^ ((2 : ℝ) / 3)) + 2 * (J x - Jbar)
  have hR_int : IntegrableOn R Ω₀ volume := by
    dsimp only [R]
    exact (((integrableOn_const hΩ_fin).sub hJ23_int).const_mul (3 * ubar)).add
      ((hJ_int.sub (integrableOn_const hΩ_fin)).const_mul 2)
  have hR_fact : ∀ᵐ x ∂(volume.restrict Ω₀),
      R x = ((J x) ^ ((1 : ℝ) / 3) - ubar) ^ 2 * (2 * (J x) ^ ((1 : ℝ) / 3) + ubar) := by
    filter_upwards [hJ_gt1] with x hx
    have hx_pos : 0 < J x := by linarith
    set u : ℝ := (J x) ^ ((1 : ℝ) / 3)
    have hu_sq : u ^ 2 = (J x) ^ ((2 : ℝ) / 3) := by
      dsimp only [u]
      rw [← Real.rpow_mul_natCast hx_pos.le ((1 : ℝ) / 3) 2, h13_2]
    have hu_cube : u ^ 3 = J x := by
      dsimp only [u]
      rw [← Real.rpow_mul_natCast hx_pos.le ((1 : ℝ) / 3) 3, h13_3, Real.rpow_one]
    dsimp only [R]
    rw [← hu_sq, ← hu_cube, ← hubar_cube]
    ring
  have hR_nn : ∀ᵐ x ∂(volume.restrict Ω₀), 0 ≤ R x := by
    filter_upwards [hR_fact, hJ_gt1] with x hfx hx
    rw [hfx]
    have hu_pos : 0 < (J x) ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos (by linarith) _
    exact mul_nonneg (sq_nonneg _) (by linarith)
  have hR_avg : volAvg Ω₀ R =
      (3 * ubar) * (Jbar ^ ((2 : ℝ) / 3) - volAvg Ω₀ (fun x => (J x) ^ ((2 : ℝ) / 3))) := by
    dsimp only [R]
    have hA_int : IntegrableOn (fun x => (3 * ubar) * (ubar ^ 2 - (J x) ^ ((2 : ℝ) / 3))) Ω₀ volume :=
      ((integrableOn_const hΩ_fin).sub hJ23_int).const_mul (3 * ubar)
    have hB_int : IntegrableOn (fun x => 2 * (J x - Jbar)) Ω₀ volume :=
      (hJ_int.sub (integrableOn_const hΩ_fin)).const_mul 2
    rw [volAvg_add hA_int hB_int]
    rw [volAvg_const_mul, volAvg_const_mul,
      volAvg_sub (integrableOn_const hΩ_fin) hJ23_int,
      volAvg_sub hJ_int (integrableOn_const hΩ_fin),
      volAvg_const hΩ_pos, volAvg_const hΩ_pos, hubar_sq]
    dsimp only [Jbar]
    ring
  have h_le : volAvg Ω₀ (fun x => (J x) ^ ((2 : ℝ) / 3)) ≤ Jbar ^ ((2 : ℝ) / 3) := by
    have h0 : 0 ≤ volAvg Ω₀ R := volAvg_nonneg_ae hΩ_pos hR_nn
    rw [hR_avg] at h0
    have h3u : 0 < 3 * ubar := by linarith
    have hdiff : 0 ≤ Jbar ^ ((2 : ℝ) / 3) - volAvg Ω₀ (fun x => (J x) ^ ((2 : ℝ) / 3)) :=
      nonneg_of_mul_nonneg_right h0 h3u
    linarith
  refine lt_of_le_of_ne h_le ?_
  intro h_eq
  have hR_avg_zero : volAvg Ω₀ R = 0 := by
    rw [hR_avg, h_eq, sub_self, mul_zero]
  have hR_int_zero : (∫ x in Ω₀, R x) = 0 := by
    unfold volAvg at hR_avg_zero
    exact (mul_eq_zero.mp hR_avg_zero).resolve_left (inv_ne_zero hΩ_pos.ne')
  have hR_ae_zero : R =ᵐ[volume.restrict Ω₀] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae hR_nn hR_int).mp hR_int_zero
  refine h_nonconst ⟨Jbar, ?_⟩
  filter_upwards [hR_ae_zero, hR_fact, hJ_gt1] with x h0 hfx hx
  simp only [Pi.zero_apply] at h0
  rw [h0] at hfx
  have hx_pos : 0 < J x := by linarith
  have hu_pos : 0 < (J x) ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos hx_pos _
  have h2u_ne : 2 * (J x) ^ ((1 : ℝ) / 3) + ubar ≠ 0 := by linarith
  have hsq_zero : ((J x) ^ ((1 : ℝ) / 3) - ubar) ^ 2 = 0 :=
    (mul_eq_zero.mp hfx.symm).resolve_right h2u_ne
  have hu_eq : (J x) ^ ((1 : ℝ) / 3) = ubar := sub_eq_zero.mp (sq_eq_zero_iff.mp hsq_zero)
  have hu_cube : ((J x) ^ ((1 : ℝ) / 3)) ^ 3 = J x := by
    rw [← Real.rpow_mul_natCast hx_pos.le ((1 : ℝ) / 3) 3, h13_3, Real.rpow_one]
  rw [← hu_cube, hu_eq, hubar_cube]

private theorem le_on_open_of_ae_le {Ω₀ : Set E3} (hΩ_open : IsOpen Ω₀)
    {f g : E3 → ℝ} (hf : Continuous f) (hg : Continuous g)
    (h_ae : ∀ᵐ x ∂(volume.restrict Ω₀), f x ≤ g x) :
    ∀ x ∈ Ω₀, f x ≤ g x := by
  have h1 : ∀ᵐ x ∂(volume : Measure E3), x ∈ Ω₀ → f x ≤ g x := ae_imp_of_ae_restrict h_ae
  rw [ae_iff] at h1
  have hU_open : IsOpen (Ω₀ ∩ { x : E3 | g x < f x }) :=
    hΩ_open.inter (isOpen_lt hg hf)
  have hU_eq : Ω₀ ∩ { x : E3 | g x < f x } = { x : E3 | ¬(x ∈ Ω₀ → f x ≤ g x) } := by
    ext x
    simp [not_le]
  have hU_zero : (volume : Measure E3) (Ω₀ ∩ { x : E3 | g x < f x }) = 0 := by
    rwa [hU_eq]
  have hU_empty : Ω₀ ∩ { x : E3 | g x < f x } = ∅ :=
    hU_open.eq_empty_of_measure_zero hU_zero
  intro x hx
  by_contra hlt
  rw [not_le] at hlt
  have hmem : x ∈ Ω₀ ∩ { y : E3 | g y < f y } := ⟨hx, hlt⟩
  rw [hU_empty] at hmem
  exact Set.notMem_empty x hmem

/-! ## Main Theorems -/

/-- Uniform coercivity of `Ψ_iso` (Step 5.3):
for `0 < G_min ≤ G ≤ G_max`, `|χ| ≤ χ_bound`, `μ ≤ 0`, `α ≥ 0`, `f_ion ≥ 0`, there exist
uniform bounds `1 < J_min ≤ J_max` such that every pointwise global minimizer `J > 1` of
`Ψ_iso(·; μ, G, χ)` lies in `[J_min, J_max]`, and `Ψ_iso` attains its global minimum on `(1, ∞)`. -/
theorem psi_iso_uniform_minimizer_bounds
    {kBT v_s G_min G_max χ_bound α f_ion μ : ℝ}
    (hkBT : 0 < kBT) (hvs : 0 < v_s) (hGmin : 0 < G_min) (hGmax : G_min ≤ G_max)
    (hχb : 0 ≤ χ_bound) (hα : 0 ≤ α) (hfion : 0 ≤ f_ion) (hμ : μ ≤ 0) :
    ∃ J_min J_max : ℝ, 1 < J_min ∧ J_min ≤ J_max ∧
      ∀ G χ : ℝ, G_min ≤ G → G ≤ G_max → |χ| ≤ χ_bound →
        (∃ Jstar : ℝ, J_min ≤ Jstar ∧ Jstar ≤ J_max ∧
          Psi_iso kBT v_s G χ α f_ion μ Jstar = Psi_iso_min kBT v_s G χ α f_ion μ) ∧
        (∀ J : ℝ, 1 < J →
          Psi_iso kBT v_s G χ α f_ion μ J = Psi_iso_min kBT v_s G χ α f_ion μ →
          J_min ≤ J ∧ J ≤ J_max) := by
  obtain ⟨J_min, J_max, h1, h2, h⟩ :=
    psi_iso_uniform_coercivity hkBT hvs hGmin hGmax hχb hα hfion hμ
  refine ⟨J_min, J_max, h1, h2, ?_⟩
  intro G χ hG1 hG2 hχ
  exact ⟨(h G χ hG1 hG2 hχ).1, (h G χ hG1 hG2 hχ).2.2⟩

/-- Theorem 5(1) (`thm:composite`, Part 1, Eq. `eq:thm5_RV`):
Exact nonlinear Reuss–Voigt grand-potential sandwich over actual 3D deformations `χ_map : E3 → E3`
(`F = fderivMatrix χ_map`) on a bounded measurable set `Ω₀` of positive finite volume with
`0 < G_min ≤ G ≤ G_max` and `|χ| ≤ χ_bound` a.e. -/
theorem theorem_5_part1
    {Ω₀ : Set E3} (hΩ_meas : MeasurableSet Ω₀) (hΩ_pos : 0 < volReal Ω₀) (hΩ_fin : volume Ω₀ ≠ ⊤)
    {kBT v_s G_min G_max χ_bound α f_ion μ : ℝ}
    (hkBT : 0 < kBT) (hvs : 0 < v_s) (hGmin : 0 < G_min) (hGmax : G_min ≤ G_max)
    (hχb : 0 ≤ χ_bound) (hα : 0 ≤ α) (hfion : 0 ≤ f_ion) (hμ : μ ≤ 0)
    {G χ : E3 → ℝ}
    (hG_meas : AEStronglyMeasurable G (volume.restrict Ω₀))
    (hχ_meas : AEStronglyMeasurable χ (volume.restrict Ω₀))
    (hG_bd : ∀ᵐ x ∂(volume.restrict Ω₀), G_min ≤ G x ∧ G x ≤ G_max)
    (hχ_bd : ∀ᵐ x ∂(volume.restrict Ω₀), |χ x| ≤ χ_bound)
    (IsW13 : (E3 → E3) → Prop)
    (hW13_sim : ∀ (y₀ : E3) (c : ℝ) (R : M3), 0 < c → IsSO3 R → IsW13 (similarityMap y₀ c R)) :
    let A_val : Set ℝ :=
      { y : ℝ | ∃ χ_map : E3 → E3,
          IsW13 χ_map ∧
          let F := fderivMatrix χ_map
          (∀ᵐ x ∂(volume.restrict Ω₀), 1 < (F x).det) ∧
          IntegrableOn (fun x => G x * D_iso (F x)) Ω₀ volume ∧
          IntegrableOn (fun x => Psi_iso kBT v_s (G x) (χ x) α f_ion μ (F x).det) Ω₀ volume ∧
          y = Omega_FR Ω₀ kBT v_s α f_ion μ G χ F / volReal Ω₀ }
    volAvg Ω₀ (fun x => Psi_iso_min kBT v_s (G x) (χ x) α f_ion μ) ≤ sInf A_val ∧
    sInf A_val ≤ Psi_iso_min kBT v_s (volAvg Ω₀ G) (volAvg Ω₀ χ) α f_ion μ := by
  let _ := hΩ_meas
  have hPsiMin_int : IntegrableOn (fun x => Psi_iso_min kBT v_s (G x) (χ x) α f_ion μ) Ω₀ volume :=
    Psi_iso_min_integrableOn hΩ_fin hkBT hvs hGmin hGmax hχb hα hfion hμ hG_meas hχ_meas hG_bd hχ_bd
  intro A_val
  obtain ⟨J_min, _, hJmin1, _, hCoerc⟩ :=
    psi_iso_uniform_coercivity hkBT hvs hGmin hGmax hχb hα hfion hμ
  have hG_abs : ∀ᵐ x ∂(volume.restrict Ω₀), |G x| ≤ G_max := by
    filter_upwards [hG_bd] with x hx
    rw [abs_of_pos (lt_of_lt_of_le hGmin hx.1)]
    exact hx.2
  have hG_int : IntegrableOn G Ω₀ volume := integrableOn_of_ae_abs_le hΩ_fin hG_meas hG_abs
  have hχ_int : IntegrableOn χ Ω₀ volume := integrableOn_of_ae_abs_le hΩ_fin hχ_meas hχ_bd
  have hGbar_lo : G_min ≤ volAvg Ω₀ G := by
    rw [← volAvg_const hΩ_pos G_min]
    refine volAvg_mono_ae hΩ_pos (integrableOn_const hΩ_fin) hG_int ?_
    filter_upwards [hG_bd] with x hx using hx.1
  have hGbar_hi : volAvg Ω₀ G ≤ G_max := by
    rw [← volAvg_const hΩ_pos G_max]
    refine volAvg_mono_ae hΩ_pos hG_int (integrableOn_const hΩ_fin) ?_
    filter_upwards [hG_bd] with x hx using hx.2
  have hχbar_bd : |volAvg Ω₀ χ| ≤ χ_bound := by
    rw [abs_le]
    refine ⟨?_, ?_⟩
    · rw [← volAvg_const hΩ_pos (-χ_bound)]
      refine volAvg_mono_ae hΩ_pos (integrableOn_const hΩ_fin) hχ_int ?_
      filter_upwards [hχ_bd] with x hx using (abs_le.mp hx).1
    · rw [← volAvg_const hΩ_pos χ_bound]
      refine volAvg_mono_ae hΩ_pos hχ_int (integrableOn_const hΩ_fin) ?_
      filter_upwards [hχ_bd] with x hx using (abs_le.mp hx).2
  obtain ⟨⟨Jstar, hJstar_lo, _, hJstar_eq⟩, _, _⟩ :=
    hCoerc (volAvg Ω₀ G) (volAvg Ω₀ χ) hGbar_lo hGbar_hi hχbar_bd
  have hJstar_gt1 : 1 < Jstar := lt_of_lt_of_le hJmin1 hJstar_lo
  have hJstar_pos : 0 < Jstar := by linarith
  let c_star : ℝ := Jstar ^ ((1 : ℝ) / 3)
  have hc_star_pos : 0 < c_star := Real.rpow_pos_of_pos hJstar_pos _
  have hc_star_cubed : c_star ^ 3 = Jstar := by
    have h13_3 : ((1 : ℝ) / 3) * (3 : ℕ) = 1 := by norm_num
    dsimp only [c_star]
    rw [← Real.rpow_mul_natCast hJstar_pos.le ((1 : ℝ) / 3) 3, h13_3, Real.rpow_one]
  let χ_J : E3 → E3 := similarityMap 0 c_star 1
  have hχ_J_fun : χ_J = fun X : E3 => c_star • X := by
    ext X i
    simp [χ_J, similarityMap, matVecMul]
  have hFJ_eq : fderivMatrix χ_J = fun _ => c_star • (1 : M3) := by
    rw [hχ_J_fun]
    ext X i j; exact congrFun (congrFun (fderivMatrix_smul_id c_star X) i) j
  let F_J : E3 → M3 := fderivMatrix χ_J
  have hFJ_det : ∀ x : E3, (F_J x).det = Jstar := by
    intro x
    change (fderivMatrix χ_J x).det = Jstar
    rw [hFJ_eq, det_smul_one, hc_star_cubed]
  have hFJ_diso : ∀ x : E3, D_iso (F_J x) = 0 := by
    intro x
    change D_iso (fderivMatrix χ_J x) = 0
    rw [hFJ_eq]
    exact D_iso_smul_SO3 isSO3_one hc_star_pos
  have hPsi_Jstar :=
    psi_iso_const_int_and_avg hΩ_pos hΩ_fin kBT v_s α f_ion μ Jstar hG_int hχ_int
  have hDist_FJ_ae0 : ∀ᵐ x ∂(volume.restrict Ω₀), G x * D_iso (F_J x) = 0 :=
    Filter.Eventually.of_forall fun x => by rw [hFJ_diso x, mul_zero]
  have hDist_FJ_int : IntegrableOn (fun x => G x * D_iso (F_J x)) Ω₀ volume :=
    integrableOn_zero.congr (hDist_FJ_ae0.mono fun _ hx => hx.symm)
  have hPsi_FJ_int :
      IntegrableOn (fun x => Psi_iso kBT v_s (G x) (χ x) α f_ion μ (F_J x).det) Ω₀ volume := by
    simpa only [hFJ_det] using hPsi_Jstar.1
  have hVoigt_mem : Psi_iso_min kBT v_s (volAvg Ω₀ G) (volAvg Ω₀ χ) α f_ion μ ∈ A_val := by
    refine ⟨χ_J, hW13_sim 0 c_star 1 hc_star_pos isSO3_one, ?_, hDist_FJ_int, hPsi_FJ_int, ?_⟩
    · exact Filter.Eventually.of_forall fun x => by rw [hFJ_det x]; exact hJstar_gt1
    · rw [Omega_FR_div_volReal_eq hΩ_pos hDist_FJ_int hPsi_FJ_int]
      have hEdist0 : E_dist Ω₀ G F_J = 0 := by
        unfold E_dist
        rw [integral_congr_ae hDist_FJ_ae0, integral_zero, mul_zero]
      rw [hEdist0, zero_div, zero_add]
      have hAvg : volAvg Ω₀ (fun x => Psi_iso kBT v_s (G x) (χ x) α f_ion μ (F_J x).det) =
          Psi_iso kBT v_s (volAvg Ω₀ G) (volAvg Ω₀ χ) α f_ion μ Jstar := by
        simpa only [hFJ_det] using hPsi_Jstar.2
      rw [hAvg, hJstar_eq]
  have hReuss_le : ∀ y ∈ A_val,
      volAvg Ω₀ (fun x => Psi_iso_min kBT v_s (G x) (χ x) α f_ion μ) ≤ y := by
    rintro y ⟨χ_map, _, hF_det1, hDist_int, hPsi_int, rfl⟩
    let F := fderivMatrix χ_map
    rw [Omega_FR_div_volReal_eq hΩ_pos hDist_int hPsi_int]
    have hEdist_nonneg : 0 ≤ E_dist Ω₀ G F / volReal Ω₀ := by
      unfold E_dist
      refine div_nonneg (mul_nonneg (by norm_num) (integral_nonneg_of_ae ?_)) hΩ_pos.le
      filter_upwards [hG_bd, hF_det1] with x hGx hdet
      exact mul_nonneg (lt_of_lt_of_le hGmin hGx.1).le (D_iso_nonneg (by linarith))
    have hPsi_le : volAvg Ω₀ (fun x => Psi_iso_min kBT v_s (G x) (χ x) α f_ion μ) ≤
        volAvg Ω₀ (fun x => Psi_iso kBT v_s (G x) (χ x) α f_ion μ (F x).det) := by
      refine volAvg_mono_ae hΩ_pos hPsiMin_int hPsi_int ?_
      filter_upwards [hG_bd, hχ_bd, hF_det1] with x hGx hχx hdet
      exact (hCoerc (G x) (χ x) hGx.1 hGx.2 hχx).2.1 (F x).det hdet
    linarith
  exact ⟨le_csInf ⟨_, hVoigt_mem⟩ hReuss_le, csInf_le ⟨_, hReuss_le⟩ hVoigt_mem⟩

/-- Theorem 5(2) (`thm:composite`, Part 2, Eqs. `eq:thm5_weight`, `eq:thm5_Gmin`, `eq:thm5_GH`):
Exact combined null-Lagrangian composite elastic floors under periodic or affine Dirichlet BCs:
1. General measurable weight `0 < w ≤ G` a.e., `w ∈ L^∞`, `w⁻¹ ∈ L¹` with harmonic mean `w_H = ⟨w⁻¹⟩⁻¹`:
   `V₀⁻¹ ∫ (G/2) |F|_F² ≥ (3/2) ⟨(G - w) J^{2/3}⟩ + (3/2) w_H ⟨J⟩^{2/3}`.
2. Part (2a) (`w ≡ G_min`):
   `V₀⁻¹ ∫ (G/2) |F|_F² ≥ (3/2) ⟨G J^{2/3}⟩ + (3/2) G_min (⟨J⟩^{2/3} - ⟨J^{2/3}⟩)`,
   strictly greater than `(3/2) ⟨G J^{2/3}⟩` whenever `J` is non-constant a.e.
3. Part (2b) (`w ≡ G`, `G_H = ⟨G⁻¹⟩⁻¹`): exact Pythagorean harmonic-mean identity
   `V₀⁻¹ ∫ (G/2) |F|_F² = (G_H / 2) |Fbar|_F² + (1 / (2 V₀)) ∫ G |F - (G_H / G) Fbar|_F² ≥ (3/2) G_H ⟨J⟩^{2/3}`. -/
theorem theorem_5_part2
    {Ω₀ : Set E3} (hΩ_meas : MeasurableSet Ω₀) (hΩ_pos : 0 < volReal Ω₀) (hΩ_fin : volume Ω₀ ≠ ⊤)
    {G_min G_max : ℝ} (hGmin : 0 < G_min) (hGmax : G_min ≤ G_max)
    {G : E3 → ℝ}
    (hG_meas : AEStronglyMeasurable G (volume.restrict Ω₀))
    (hG_bd : ∀ᵐ x ∂(volume.restrict Ω₀), G_min ≤ G x ∧ G x ≤ G_max)
    {Fbar : M3} (hJbar : 1 < Fbar.det)
    (D : NullLagrangianDeformation Ω₀ Fbar) :
    (∀ (w : E3 → ℝ),
      AEStronglyMeasurable w (volume.restrict Ω₀) →
      (∀ᵐ x ∂(volume.restrict Ω₀), 0 < w x ∧ w x ≤ G x) →
      IntegrableOn (fun x => (w x)⁻¹) Ω₀ volume →
      let w_H := (volAvg Ω₀ (fun x => (w x)⁻¹))⁻¹
      (3 / 2 : ℝ) * volAvg Ω₀ (fun x => (G x - w x) * ((D.F x).det) ^ ((2 : ℝ) / 3))
          + (3 / 2 : ℝ) * w_H * (volAvg Ω₀ (fun x => (D.F x).det)) ^ ((2 : ℝ) / 3) ≤
        volAvg Ω₀ (fun x => (G x / 2) * frobNormSq (D.F x))) ∧
    ((3 / 2 : ℝ) * volAvg Ω₀ (fun x => G x * ((D.F x).det) ^ ((2 : ℝ) / 3))
        + (3 / 2 : ℝ) * G_min *
            ((volAvg Ω₀ (fun x => (D.F x).det)) ^ ((2 : ℝ) / 3) -
              volAvg Ω₀ (fun x => ((D.F x).det) ^ ((2 : ℝ) / 3))) ≤
      volAvg Ω₀ (fun x => (G x / 2) * frobNormSq (D.F x))) ∧
    ((¬ ∃ c : ℝ, ∀ᵐ x ∂(volume.restrict Ω₀), (D.F x).det = c) →
      (3 / 2 : ℝ) * volAvg Ω₀ (fun x => G x * ((D.F x).det) ^ ((2 : ℝ) / 3)) <
        volAvg Ω₀ (fun x => (G x / 2) * frobNormSq (D.F x))) ∧
    (let G_H := (volAvg Ω₀ (fun x => (G x)⁻¹))⁻¹
     volAvg Ω₀ (fun x => (G x / 2) * frobNormSq (D.F x)) =
       (G_H / 2) * frobNormSq Fbar +
         (1 / 2 : ℝ) * volAvg Ω₀ (fun x => G x * frobNormSq (D.F x - (G_H / G x) • Fbar)) ∧
     (3 / 2 : ℝ) * G_H * (volAvg Ω₀ (fun x => (D.F x).det)) ^ ((2 : ℝ) / 3) ≤
       volAvg Ω₀ (fun x => (G x / 2) * frobNormSq (D.F x))) := by
  let _ := hΩ_meas
  let _ := hGmax
  obtain ⟨hF_sq_int, _, _⟩ := nullLagrangian_frob_props hΩ_pos hΩ_fin D
  have hJ_int : IntegrableOn (fun x => (D.F x).det) Ω₀ volume := D.hJ_int
  have hJ23_int : IntegrableOn (fun x => ((D.F x).det) ^ ((2 : ℝ) / 3)) Ω₀ volume := D.hJ23_int
  have hJ_gt_one : ∀ᵐ x ∂(volume.restrict Ω₀), 1 < (D.F x).det := D.hJ_gt_one
  have hball : volAvg Ω₀ (fun x => (D.F x).det) = Fbar.det := D.hball_det
  have hG_abs : ∀ᵐ x ∂(volume.restrict Ω₀), |G x| ≤ G_max := by
    filter_upwards [hG_bd] with x hx
    rw [abs_of_pos (lt_of_lt_of_le hGmin hx.1)]
    exact hx.2
  have hGJ23_int : IntegrableOn
      (fun x => G x * ((D.F x).det) ^ ((2 : ℝ) / 3)) Ω₀ volume :=
    integrableOn_mul_of_ae_abs_le hG_meas hG_abs hJ23_int
  have h_part_w : ∀ (w : E3 → ℝ),
      AEStronglyMeasurable w (volume.restrict Ω₀) →
      (∀ᵐ x ∂(volume.restrict Ω₀), 0 < w x ∧ w x ≤ G x) →
      IntegrableOn (fun x => (w x)⁻¹) Ω₀ volume →
      let w_H := (volAvg Ω₀ (fun x => (w x)⁻¹))⁻¹
      (3 / 2 : ℝ) * volAvg Ω₀ (fun x => (G x - w x) * ((D.F x).det) ^ ((2 : ℝ) / 3))
          + (3 / 2 : ℝ) * w_H * (volAvg Ω₀ (fun x => (D.F x).det)) ^ ((2 : ℝ) / 3) ≤
        volAvg Ω₀ (fun x => (G x / 2) * frobNormSq (D.F x)) := by
    intro w hw_meas hw_bd hw_inv_int w_H
    have hw_floor :=
      (weighted_pythagorean_and_floor hΩ_pos hΩ_fin hG_bd hJbar D hw_meas hw_bd hw_inv_int).2
    have hw_abs : ∀ᵐ x ∂(volume.restrict Ω₀), |w x| ≤ G_max := by
      filter_upwards [hw_bd, hG_bd] with x hwx hGx
      rw [abs_of_pos hwx.1]
      exact hwx.2.trans hGx.2
    have hGw_abs : ∀ᵐ x ∂(volume.restrict Ω₀), |G x - w x| ≤ G_max := by
      filter_upwards [hw_bd, hG_bd] with x hwx hGx
      rw [abs_of_nonneg (sub_nonneg.mpr hwx.2)]
      linarith [hwx.1, hGx.2]
    have hGwJ23_int : IntegrableOn
        (fun x => (G x - w x) * ((D.F x).det) ^ ((2 : ℝ) / 3)) Ω₀ volume :=
      integrableOn_mul_of_ae_abs_le (hG_meas.sub hw_meas) hGw_abs hJ23_int
    have hGwF_int : IntegrableOn
        (fun x => ((G x - w x) / 2) * frobNormSq (D.F x)) Ω₀ volume := by
      have hfun : (fun x => ((G x - w x) / 2) * frobNormSq (D.F x)) =
          fun x => (1 / 2 : ℝ) * ((G x - w x) * frobNormSq (D.F x)) := by
        ext x; ring
      rw [hfun]
      exact (integrableOn_mul_of_ae_abs_le (hG_meas.sub hw_meas) hGw_abs hF_sq_int).const_mul _
    have hwF_half_int : IntegrableOn
        (fun x => (w x / 2) * frobNormSq (D.F x)) Ω₀ volume := by
      have hfun : (fun x => (w x / 2) * frobNormSq (D.F x)) =
          fun x => (1 / 2 : ℝ) * (w x * frobNormSq (D.F x)) := by
        ext x; ring
      rw [hfun]
      exact (integrableOn_mul_of_ae_abs_le hw_meas hw_abs hF_sq_int).const_mul _
    have h_split : (fun x => (G x / 2) * frobNormSq (D.F x)) =
        fun x => ((G x - w x) / 2) * frobNormSq (D.F x) + (w x / 2) * frobNormSq (D.F x) := by
      ext x; ring
    rw [h_split, volAvg_add hGwF_int hwF_half_int]
    have h_rem_le : (3 / 2 : ℝ) *
        volAvg Ω₀ (fun x => (G x - w x) * ((D.F x).det) ^ ((2 : ℝ) / 3)) ≤
        volAvg Ω₀ (fun x => ((G x - w x) / 2) * frobNormSq (D.F x)) := by
      rw [← volAvg_const_mul]
      refine volAvg_mono_ae hΩ_pos (hGwJ23_int.const_mul (3 / 2 : ℝ)) hGwF_int ?_
      filter_upwards [hw_bd, hJ_gt_one] with x hwx hJx
      have hdiso := D_iso_nonneg (show 0 < (D.F x).det by linarith)
      unfold D_iso at hdiso
      have h3 : 3 * ((D.F x).det) ^ ((2 : ℝ) / 3) ≤ frobNormSq (D.F x) := by linarith
      calc (3 / 2 : ℝ) * ((G x - w x) * ((D.F x).det) ^ ((2 : ℝ) / 3))
          = ((G x - w x) / 2) * (3 * ((D.F x).det) ^ ((2 : ℝ) / 3)) := by ring
        _ ≤ ((G x - w x) / 2) * frobNormSq (D.F x) :=
            mul_le_mul_of_nonneg_left h3 (by linarith [hwx.2])
    dsimp only [w_H]
    linarith [hw_floor, h_rem_le]
  have h_part_2a :
      (3 / 2 : ℝ) * volAvg Ω₀ (fun x => G x * ((D.F x).det) ^ ((2 : ℝ) / 3))
          + (3 / 2 : ℝ) * G_min *
              ((volAvg Ω₀ (fun x => (D.F x).det)) ^ ((2 : ℝ) / 3) -
                volAvg Ω₀ (fun x => ((D.F x).det) ^ ((2 : ℝ) / 3))) ≤
        volAvg Ω₀ (fun x => (G x / 2) * frobNormSq (D.F x)) := by
    have hw_bd_min : ∀ᵐ x ∂(volume.restrict Ω₀), 0 < G_min ∧ G_min ≤ G x := by
      filter_upwards [hG_bd] with x hx using ⟨hGmin, hx.1⟩
    have h1 := h_part_w (fun _ => G_min) aestronglyMeasurable_const hw_bd_min
      (integrableOn_const (C := G_min⁻¹) hΩ_fin)
    dsimp only at h1
    rw [volAvg_const hΩ_pos G_min⁻¹, inv_inv] at h1
    have h_sub_eq : (fun x => (G x - G_min) * ((D.F x).det) ^ ((2 : ℝ) / 3)) =
        fun x => G x * ((D.F x).det) ^ ((2 : ℝ) / 3) -
          G_min * ((D.F x).det) ^ ((2 : ℝ) / 3) := by
      ext x; ring
    rw [h_sub_eq, volAvg_sub hGJ23_int (hJ23_int.const_mul G_min), volAvg_const_mul] at h1
    have h_alg : (3 / 2 : ℝ) *
          (volAvg Ω₀ (fun x => G x * ((D.F x).det) ^ ((2 : ℝ) / 3)) -
            G_min * volAvg Ω₀ (fun x => ((D.F x).det) ^ ((2 : ℝ) / 3))) +
        (3 / 2 : ℝ) * G_min * (volAvg Ω₀ (fun x => (D.F x).det)) ^ ((2 : ℝ) / 3) =
      (3 / 2 : ℝ) * volAvg Ω₀ (fun x => G x * ((D.F x).det) ^ ((2 : ℝ) / 3)) +
        (3 / 2 : ℝ) * G_min *
          ((volAvg Ω₀ (fun x => (D.F x).det)) ^ ((2 : ℝ) / 3) -
            volAvg Ω₀ (fun x => ((D.F x).det) ^ ((2 : ℝ) / 3))) := by
      ring
    rwa [h_alg] at h1
  have h_part_2a_strict :
      (¬ ∃ c : ℝ, ∀ᵐ x ∂(volume.restrict Ω₀), (D.F x).det = c) →
        (3 / 2 : ℝ) * volAvg Ω₀ (fun x => G x * ((D.F x).det) ^ ((2 : ℝ) / 3)) <
          volAvg Ω₀ (fun x => (G x / 2) * frobNormSq (D.F x)) := by
    intro h_nonconst
    have hJbar_pos : 0 < volAvg Ω₀ (fun x => (D.F x).det) := by
      rw [hball]; linarith
    have h_strict := strict_jensen_rpow_two_thirds hΩ_pos hΩ_fin hJ_int hJ23_int
      hJ_gt_one hJbar_pos h_nonconst
    have h_diff_pos : 0 < (volAvg Ω₀ (fun x => (D.F x).det)) ^ ((2 : ℝ) / 3) -
        volAvg Ω₀ (fun x => ((D.F x).det) ^ ((2 : ℝ) / 3)) := sub_pos.mpr h_strict
    have h_term_pos : 0 < (3 / 2 : ℝ) * G_min *
        ((volAvg Ω₀ (fun x => (D.F x).det)) ^ ((2 : ℝ) / 3) -
          volAvg Ω₀ (fun x => ((D.F x).det) ^ ((2 : ℝ) / 3))) :=
      mul_pos (mul_pos (by norm_num) hGmin) h_diff_pos
    linarith [h_part_2a, h_term_pos]
  have h_part_2b :
      let G_H := (volAvg Ω₀ (fun x => (G x)⁻¹))⁻¹
      volAvg Ω₀ (fun x => (G x / 2) * frobNormSq (D.F x)) =
        (G_H / 2) * frobNormSq Fbar +
          (1 / 2 : ℝ) * volAvg Ω₀ (fun x => G x * frobNormSq (D.F x - (G_H / G x) • Fbar)) ∧
      (3 / 2 : ℝ) * G_H * (volAvg Ω₀ (fun x => (D.F x).det)) ^ ((2 : ℝ) / 3) ≤
        volAvg Ω₀ (fun x => (G x / 2) * frobNormSq (D.F x)) := by
    have hG_pos_le : ∀ᵐ x ∂(volume.restrict Ω₀), 0 < G x ∧ G x ≤ G x := by
      filter_upwards [hG_bd] with x hx using ⟨lt_of_lt_of_le hGmin hx.1, le_rfl⟩
    have hG_inv_abs : ∀ᵐ x ∂(volume.restrict Ω₀), |(G x)⁻¹| ≤ G_min⁻¹ := by
      filter_upwards [hG_bd] with x hx
      have hGx_pos : 0 < G x := lt_of_lt_of_le hGmin hx.1
      rw [abs_of_pos (inv_pos.mpr hGx_pos)]
      have h1 := one_div_le_one_div_of_le hGmin hx.1
      simpa only [one_div] using h1
    have hG_inv_int : IntegrableOn (fun x => (G x)⁻¹) Ω₀ volume :=
      integrableOn_of_ae_abs_le hΩ_fin hG_meas.inv₀ hG_inv_abs
    exact weighted_pythagorean_and_floor hΩ_pos hΩ_fin hG_bd hJbar D hG_meas hG_pos_le hG_inv_int
  exact ⟨h_part_w, h_part_2a, h_part_2a_strict, h_part_2b⟩

/-- Theorem 5(3) (`thm:composite`, Part 3, Eq. `eq:thm5_mobius`):
Exact 3D Reshetnyak–Liouville conformal frustration dichotomy on a connected bounded open
set `Ω₀ ⊆ ℝ³` (`0 < G_min ≤ G ≤ G_max`, `|χ| ≤ χ_bound`, `μ ≤ 0`).
Taking Reshetnyak's generalized 3D Liouville theorem (`ReshetnyakLiouvilleProp Ω₀`,
Reshetnyak 1967 / Iwaniec–Martin Thm 5.10.1) as the named external input:
1. There exists an admissible `W^{1,3}` deformation gradient `F` satisfying
   `ReshetnyakLiouvilleProp Ω₀ F` that attains the Reuss lower bound
   `V₀⁻¹ Ω_FR[F; μ] = ⟨Ψ_iso*(μ; G, χ)⟩`
   **if and only if** there exists a measurable pointwise global minimizer selection
   `J_free(X) ∈ argmin_{s > 1} Ψ_iso(s; μ, G(X), χ(X))` a.e. satisfying
   `IsFlatMobiusJacobian Ω₀ J_free` (either `c³` or `c³ |X - X₀|⁻⁶` a.e. with `X₀ ∉ closure Ω₀`).
2. Whenever no such flat-Möbius minimizer selection exists, every admissible deformation `F`
   satisfying `ReshetnyakLiouvilleProp Ω₀ F` incurs strictly positive total Reuss frustration:
   `V₀⁻¹ E_dist[F] + ⟨Ψ_iso(det F) - Ψ_iso*⟩ > 0`. -/
theorem theorem_5_part3
    {Ω₀ : Set E3} (hΩ_open : IsOpen Ω₀) (hΩ_conn : IsConnected Ω₀)
    (hΩ_bdd : Bornology.IsBounded Ω₀)
    (hΩ_pos : 0 < volReal Ω₀) (hΩ_fin : volume Ω₀ ≠ ⊤)
    {kBT v_s G_min G_max χ_bound α f_ion μ : ℝ}
    (hkBT : 0 < kBT) (hvs : 0 < v_s) (hGmin : 0 < G_min) (hGmax : G_min ≤ G_max)
    (hχb : 0 ≤ χ_bound) (hα : 0 ≤ α) (hfion : 0 ≤ f_ion) (hμ : μ ≤ 0)
    {G χ : E3 → ℝ}
    (hG_meas : AEStronglyMeasurable G (volume.restrict Ω₀))
    (hχ_meas : AEStronglyMeasurable χ (volume.restrict Ω₀))
    (hG_bd : ∀ᵐ x ∂(volume.restrict Ω₀), G_min ≤ G x ∧ G x ≤ G_max)
    (hχ_bd : ∀ᵐ x ∂(volume.restrict Ω₀), |χ x| ≤ χ_bound)
    (IsW13 : (E3 → E3) → Prop)
    (hW13_sim : ∀ (y₀ : E3) (c : ℝ) (R : M3), 0 < c → IsSO3 R → IsW13 (similarityMap y₀ c R))
    (hW13_inv : ∀ (y₀ X₀ : E3) (c : ℝ) (O : M3),
      X₀ ∉ closure Ω₀ → 0 < c → IsO3Neg O → IsW13 (sphereInversionMap y₀ X₀ c O))
    (hReshetnyak : ∀ χ_map : E3 → E3, IsW13 χ_map →
      ReshetnyakLiouvilleProp Ω₀ (fderivMatrix χ_map)) :
    ((∃ χ_map : E3 → E3,
        IsW13 χ_map ∧
        let F := fderivMatrix χ_map
        (∀ᵐ x ∂(volume.restrict Ω₀), 1 < (F x).det) ∧
        IntegrableOn (fun x => G x * D_iso (F x)) Ω₀ volume ∧
        IntegrableOn (fun x => Psi_iso kBT v_s (G x) (χ x) α f_ion μ (F x).det) Ω₀ volume ∧
        Omega_FR Ω₀ kBT v_s α f_ion μ G χ F / volReal Ω₀ =
          volAvg Ω₀ (fun x => Psi_iso_min kBT v_s (G x) (χ x) α f_ion μ)) ↔
     (∃ J_free : E3 → ℝ,
        AEStronglyMeasurable J_free (volume.restrict Ω₀) ∧
        (∀ᵐ x ∂(volume.restrict Ω₀), 1 < J_free x ∧
          Psi_iso kBT v_s (G x) (χ x) α f_ion μ (J_free x) =
            Psi_iso_min kBT v_s (G x) (χ x) α f_ion μ) ∧
        IsFlatMobiusJacobian Ω₀ J_free)) ∧
    ((¬ ∃ J_free : E3 → ℝ,
        AEStronglyMeasurable J_free (volume.restrict Ω₀) ∧
        (∀ᵐ x ∂(volume.restrict Ω₀), 1 < J_free x ∧
          Psi_iso kBT v_s (G x) (χ x) α f_ion μ (J_free x) =
            Psi_iso_min kBT v_s (G x) (χ x) α f_ion μ) ∧
        IsFlatMobiusJacobian Ω₀ J_free) →
      ∀ χ_map : E3 → E3, IsW13 χ_map →
        let F := fderivMatrix χ_map
        (∀ᵐ x ∂(volume.restrict Ω₀), 1 < (F x).det) →
        IntegrableOn (fun x => G x * D_iso (F x)) Ω₀ volume →
        IntegrableOn (fun x => Psi_iso kBT v_s (G x) (χ x) α f_ion μ (F x).det) Ω₀ volume →
        0 < E_dist Ω₀ G F / volReal Ω₀ +
              volAvg Ω₀ (fun x => Psi_iso kBT v_s (G x) (χ x) α f_ion μ (F x).det -
                Psi_iso_min kBT v_s (G x) (χ x) α f_ion μ)) := by
  let _ := hΩ_conn
  let _ := hΩ_bdd
  have hPsiMin_int : IntegrableOn (fun x => Psi_iso_min kBT v_s (G x) (χ x) α f_ion μ) Ω₀ volume :=
    Psi_iso_min_integrableOn hΩ_fin hkBT hvs hGmin hGmax hχb hα hfion hμ hG_meas hχ_meas hG_bd hχ_bd
  obtain ⟨J_min, J_max, hJmin1, hJminmax, hCoerc⟩ :=
    psi_iso_uniform_coercivity hkBT hvs hGmin hGmax hχb hα hfion hμ
  have hJmin_pos : 0 < J_min := by linarith
  have hJmax_pos : 0 < J_max := lt_of_lt_of_le hJmin_pos hJminmax
  have h_iff :
      (∃ χ_map : E3 → E3,
        IsW13 χ_map ∧
        let F := fderivMatrix χ_map
        (∀ᵐ x ∂(volume.restrict Ω₀), 1 < (F x).det) ∧
        IntegrableOn (fun x => G x * D_iso (F x)) Ω₀ volume ∧
        IntegrableOn (fun x => Psi_iso kBT v_s (G x) (χ x) α f_ion μ (F x).det) Ω₀ volume ∧
        Omega_FR Ω₀ kBT v_s α f_ion μ G χ F / volReal Ω₀ =
          volAvg Ω₀ (fun x => Psi_iso_min kBT v_s (G x) (χ x) α f_ion μ)) ↔
      (∃ J_free : E3 → ℝ,
        AEStronglyMeasurable J_free (volume.restrict Ω₀) ∧
        (∀ᵐ x ∂(volume.restrict Ω₀), 1 < J_free x ∧
          Psi_iso kBT v_s (G x) (χ x) α f_ion μ (J_free x) =
            Psi_iso_min kBT v_s (G x) (χ x) α f_ion μ) ∧
        IsFlatMobiusJacobian Ω₀ J_free) := by
    constructor
    · rintro ⟨χ_map, hW13_χ, hdet1, hDist_int, hPsi_int, hEq⟩
      let F := fderivMatrix χ_map
      have hRL : ReshetnyakLiouvilleProp Ω₀ F := hReshetnyak χ_map hW13_χ
      have h_decomp := Omega_FR_div_volReal_eq hΩ_pos hDist_int hPsi_int
      rw [h_decomp] at hEq
      have hEdist_eq : E_dist Ω₀ G F / volReal Ω₀ =
          (1 / 2 : ℝ) * volAvg Ω₀ (fun x => G x * D_iso (F x)) := by
        unfold E_dist volAvg
        ring
      have h_sum_zero :
          (1 / 2 : ℝ) * volAvg Ω₀ (fun x => G x * D_iso (F x)) +
            volAvg Ω₀ (fun x => Psi_iso kBT v_s (G x) (χ x) α f_ion μ (F x).det -
              Psi_iso_min kBT v_s (G x) (χ x) α f_ion μ) = 0 := by
        rw [← hEdist_eq, volAvg_sub hPsi_int hPsiMin_int]
        linarith
      have hDist_nn : ∀ᵐ x ∂(volume.restrict Ω₀), 0 ≤ G x * D_iso (F x) := by
        filter_upwards [hG_bd, hdet1] with x hGx hdet
        exact mul_nonneg (lt_of_lt_of_le hGmin hGx.1).le (D_iso_nonneg (by linarith))
      have hPsiDiff_nn : ∀ᵐ x ∂(volume.restrict Ω₀),
          0 ≤ Psi_iso kBT v_s (G x) (χ x) α f_ion μ (F x).det -
            Psi_iso_min kBT v_s (G x) (χ x) α f_ion μ := by
        filter_upwards [hG_bd, hχ_bd, hdet1] with x hGx hχx hdet
        have hle := (hCoerc (G x) (χ x) hGx.1 hGx.2 hχx).2.1 (F x).det hdet
        linarith
      have hAvg1_nn : 0 ≤ volAvg Ω₀ (fun x => G x * D_iso (F x)) :=
        volAvg_nonneg_ae hΩ_pos hDist_nn
      have hAvg2_nn : 0 ≤ volAvg Ω₀ (fun x =>
          Psi_iso kBT v_s (G x) (χ x) α f_ion μ (F x).det -
            Psi_iso_min kBT v_s (G x) (χ x) α f_ion μ) :=
        volAvg_nonneg_ae hΩ_pos hPsiDiff_nn
      have hAvg1_zero : volAvg Ω₀ (fun x => G x * D_iso (F x)) = 0 := by linarith
      have hAvg2_zero : volAvg Ω₀ (fun x =>
          Psi_iso kBT v_s (G x) (χ x) α f_ion μ (F x).det -
            Psi_iso_min kBT v_s (G x) (χ x) α f_ion μ) = 0 := by linarith
      have hInt1_zero : (∫ x in Ω₀, G x * D_iso (F x)) = 0 := by
        unfold volAvg at hAvg1_zero
        exact (mul_eq_zero.mp hAvg1_zero).resolve_left (inv_ne_zero hΩ_pos.ne')
      have hInt2_zero : (∫ x in Ω₀,
          (Psi_iso kBT v_s (G x) (χ x) α f_ion μ (F x).det -
            Psi_iso_min kBT v_s (G x) (χ x) α f_ion μ)) = 0 := by
        unfold volAvg at hAvg2_zero
        exact (mul_eq_zero.mp hAvg2_zero).resolve_left (inv_ne_zero hΩ_pos.ne')
      have hDist_ae0 : (fun x => G x * D_iso (F x)) =ᵐ[volume.restrict Ω₀] 0 :=
        (integral_eq_zero_iff_of_nonneg_ae hDist_nn hDist_int).mp hInt1_zero
      have hPsiDiff_ae0 :
          (fun x => Psi_iso kBT v_s (G x) (χ x) α f_ion μ (F x).det -
            Psi_iso_min kBT v_s (G x) (χ x) α f_ion μ) =ᵐ[volume.restrict Ω₀] 0 :=
        (integral_eq_zero_iff_of_nonneg_ae hPsiDiff_nn (hPsi_int.sub hPsiMin_int)).mp hInt2_zero
      have hPsi_eq_ae : ∀ᵐ x ∂(volume.restrict Ω₀),
          Psi_iso kBT v_s (G x) (χ x) α f_ion μ (F x).det =
            Psi_iso_min kBT v_s (G x) (χ x) α f_ion μ := by
        filter_upwards [hPsiDiff_ae0] with x hx
        simp only [Pi.zero_apply] at hx
        linarith
      have hRL_hyp : ∀ᵐ X ∂(volume.restrict Ω₀),
          1 < (F X).det ∧ ∃ R : M3, IsSO3 R ∧ F X = ((F X).det) ^ ((1 : ℝ) / 3) • R := by
        filter_upwards [hdet1, hG_bd, hDist_ae0] with x hdet hGx hGD0
        simp only [Pi.zero_apply] at hGD0
        have hG_ne : G x ≠ 0 := (lt_of_lt_of_le hGmin hGx.1).ne'
        have hD0 : D_iso (F x) = 0 := (mul_eq_zero.mp hGD0).resolve_left hG_ne
        exact ⟨hdet, (D_iso_eq_zero_iff (by linarith)).mp hD0⟩
      rcases hRL hRL_hyp with
        ⟨c, R, hc_pos, hR_so3, hF_sim⟩ | ⟨X₀, c, O, hX0_not_mem, hc_pos, hO_neg, hF_inv⟩
      · have hdet_c3 : ∀ᵐ X ∂(volume.restrict Ω₀), (F X).det = c ^ 3 := by
          filter_upwards [hF_sim] with X hFX
          rw [hFX, Matrix.det_smul, Fintype.card_fin, hR_so3.2, mul_one]
        have hc3_gt1 : 1 < c ^ 3 := by
          by_contra hle
          push_neg at hle
          refine not_ae_false_of_volReal_pos hΩ_pos ?_
          filter_upwards [hdet1, hdet_c3] with X h1 h2
          linarith
        have hc_gt1 : 1 < c := by
          by_contra hle
          push_neg at hle
          have hc2 : c ^ 2 ≤ 1 := by nlinarith
          nlinarith
        refine ⟨fun _ => c ^ 3, aestronglyMeasurable_const, ?_, ?_⟩
        · filter_upwards [hdet_c3, hPsi_eq_ae] with x hdet_eq hPsi_eq
          refine ⟨hc3_gt1, ?_⟩
          rwa [← hdet_eq]
        · exact Or.inl ⟨c, hc_gt1, Filter.Eventually.of_forall fun _ => rfl⟩
      · let _ := hX0_not_mem
        let _ := hO_neg
        have hc3_pos : 0 < c ^ 3 := pow_pos hc_pos 3
        have h_ae_bounds : ∀ᵐ x ∂(volume.restrict Ω₀),
            c ^ 3 / J_max ≤ ‖x - X₀‖ ^ 6 ∧ ‖x - X₀‖ ^ 6 ≤ c ^ 3 / J_min := by
          filter_upwards [hG_bd, hχ_bd, hdet1, hPsi_eq_ae, hF_inv] with
            x hGx hχx hdet hPsi_eq hinv
          have hJ_bds :=
            (hCoerc (G x) (χ x) hGx.1 hGx.2 hχx).2.2 (F x).det hdet hPsi_eq
          rw [hinv] at hJ_bds
          have hr6_ne : ‖x - X₀‖ ^ 6 ≠ 0 := by
            intro h0
            rw [h0, div_zero] at hJ_bds
            linarith [hJ_bds.1]
          have hr6_pos : 0 < ‖x - X₀‖ ^ 6 :=
            lt_of_le_of_ne (pow_nonneg (norm_nonneg _) 6) (Ne.symm hr6_ne)
          have h1 : J_min * ‖x - X₀‖ ^ 6 ≤ c ^ 3 := (le_div_iff₀ hr6_pos).mp hJ_bds.1
          have h2 : c ^ 3 ≤ J_max * ‖x - X₀‖ ^ 6 := (div_le_iff₀ hr6_pos).mp hJ_bds.2
          refine ⟨?_, ?_⟩
          · exact (div_le_iff₀ hJmax_pos).mpr (by linarith)
          · exact (le_div_iff₀ hJmin_pos).mpr (by linarith)
        have hg_cont : Continuous (fun x : E3 => ‖x - X₀‖ ^ 6) :=
          ((continuous_id.sub continuous_const).norm).pow 6
        have h_lo_all : ∀ x ∈ Ω₀, c ^ 3 / J_max ≤ ‖x - X₀‖ ^ 6 :=
          le_on_open_of_ae_le hΩ_open continuous_const hg_cont
            (by filter_upwards [h_ae_bounds] with x hx using hx.1)
        have h_hi_all : ∀ x ∈ Ω₀, ‖x - X₀‖ ^ 6 ≤ c ^ 3 / J_min :=
          le_on_open_of_ae_le hΩ_open hg_cont continuous_const
            (by filter_upwards [h_ae_bounds] with x hx using hx.2)
        have hX0_not_cl : X₀ ∉ closure Ω₀ := by
          have ha_pos : 0 < c ^ 3 / J_max := div_pos hc3_pos hJmax_pos
          have h_closed : IsClosed { x : E3 | c ^ 3 / J_max ≤ ‖x - X₀‖ ^ 6 } :=
            isClosed_le continuous_const hg_cont
          have h_cl_sub : closure Ω₀ ⊆ { x : E3 | c ^ 3 / J_max ≤ ‖x - X₀‖ ^ 6 } :=
            closure_minimal (fun x hx => h_lo_all x hx) h_closed
          intro hX0_cl
          have hmem : c ^ 3 / J_max ≤ ‖X₀ - X₀‖ ^ 6 := h_cl_sub hX0_cl
          rw [sub_self, norm_zero, zero_pow (by norm_num : 6 ≠ 0)] at hmem
          linarith
        let δ : ℝ := c ^ 3 - c ^ 3 / J_min
        have hδ_pos : 0 < δ := by
          have hlt : c ^ 3 / J_min < c ^ 3 :=
            (div_lt_iff₀ hJmin_pos).mpr (by nlinarith)
          dsimp only [δ]
          linarith
        have hδ_le : ∀ X ∈ Ω₀, ‖X - X₀‖ ^ 6 + δ ≤ c ^ 3 := by
          intro X hX
          have hhi := h_hi_all X hX
          dsimp only [δ]
          linarith
        let J_free : E3 → ℝ := fun x => c ^ 3 / ‖x - X₀‖ ^ 6
        have hJfree_meas : AEStronglyMeasurable J_free (volume.restrict Ω₀) := by
          have hfun : J_free = fun x : E3 => (c ^ 3) * (‖x - X₀‖ ^ 6)⁻¹ := by
            ext x; dsimp only [J_free]; rw [div_eq_mul_inv]
          rw [hfun]
          exact aestronglyMeasurable_const.mul hg_cont.aestronglyMeasurable.inv₀
        refine ⟨J_free, hJfree_meas, ?_, ?_⟩
        · filter_upwards [hdet1, hPsi_eq_ae, hF_inv] with x hdet hPsi_eq hinv
          dsimp only [J_free]
          rw [← hinv]
          exact ⟨hdet, hPsi_eq⟩
        · exact Or.inr ⟨X₀, c, hX0_not_cl, hc_pos, ⟨δ, hδ_pos, hδ_le⟩,
            Filter.Eventually.of_forall fun _ => rfl⟩
    · rintro ⟨J_free, _, hJfree_min, hMobius⟩
      rcases hMobius with
        ⟨c, hc_gt1, hJfree_c⟩ | ⟨X₀, c, hX0_not_cl, hc_pos, ⟨δ, hδ_pos, hδ_le⟩, hJfree_inv⟩
      · have hc_pos : 0 < c := by linarith
        have hc3_gt1 : 1 < c ^ 3 := one_lt_pow₀ hc_gt1 (by norm_num)
        let χ_sim : E3 → E3 := similarityMap 0 c 1
        have hχ_sim_fun : χ_sim = fun X : E3 => c • X := by
          ext X i
          simp [χ_sim, similarityMap, matVecMul]
        have hF_eq : fderivMatrix χ_sim = fun _ => c • (1 : M3) := by
          rw [hχ_sim_fun]
          ext X i j; exact congrFun (congrFun (fderivMatrix_smul_id c X) i) j
        let F : E3 → M3 := fderivMatrix χ_sim
        have hF_det : ∀ x : E3, (F x).det = c ^ 3 := fun x => by
          change (fderivMatrix χ_sim x).det = c ^ 3; rw [hF_eq]; exact det_smul_one c
        have hF_diso : ∀ x : E3, D_iso (F x) = 0 := fun x => by
          change D_iso (fderivMatrix χ_sim x) = 0; rw [hF_eq]; exact D_iso_smul_SO3 isSO3_one hc_pos
        have hDist_ae0 : ∀ᵐ x ∂(volume.restrict Ω₀), G x * D_iso (F x) = 0 :=
          Filter.Eventually.of_forall fun x => by rw [hF_diso x, mul_zero]
        have hDist_zero : IntegrableOn (fun x => G x * D_iso (F x)) Ω₀ volume :=
          integrableOn_zero.congr (hDist_ae0.mono fun _ hx => hx.symm)
        have hPsi_ae_eq :
            (fun x => Psi_iso_min kBT v_s (G x) (χ x) α f_ion μ) =ᵐ[volume.restrict Ω₀]
            (fun x => Psi_iso kBT v_s (G x) (χ x) α f_ion μ (F x).det) := by
          filter_upwards [hJfree_min, hJfree_c] with x hmin hJc
          rw [hF_det x, ← hJc, hmin.2]
        have hPsiF_int :
            IntegrableOn (fun x => Psi_iso kBT v_s (G x) (χ x) α f_ion μ (F x).det) Ω₀ volume :=
          hPsiMin_int.congr hPsi_ae_eq
        refine ⟨χ_sim, hW13_sim 0 c 1 hc_pos isSO3_one, ?_, hDist_zero, hPsiF_int, ?_⟩
        · exact Filter.Eventually.of_forall fun x => by rw [hF_det x]; exact hc3_gt1
        · rw [Omega_FR_div_volReal_eq hΩ_pos hDist_zero hPsiF_int]
          have hEdist0 : E_dist Ω₀ G F = 0 := by
            unfold E_dist
            rw [integral_congr_ae hDist_ae0, integral_zero, mul_zero]
          rw [hEdist0, zero_div, zero_add, ← volAvg_congr_ae hPsi_ae_eq]
      · have hX0_not_mem : X₀ ∉ Ω₀ := fun hx => hX0_not_cl (subset_closure hx)
        let χ_inv : E3 → E3 := sphereInversionMap 0 X₀ c (-(1 : M3))
        let F : E3 → M3 := fderivMatrix χ_inv
        have hF_on : ∀ x ∈ Ω₀,
            (F x).det = c ^ 3 / ‖x - X₀‖ ^ 6 ∧ D_iso (F x) = 0 ∧ 1 < (F x).det := by
          intro x hx
          have hx_ne : x ≠ X₀ := by
            intro h
            rw [h] at hx
            exact hX0_not_mem hx
          have h_inv := sphereInversionMap_fderiv_det 0 X₀ hc_pos isO3Neg_neg_one hx_ne
          have hr_pos : 0 < ‖x - X₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hx_ne)
          have hr6_pos : 0 < ‖x - X₀‖ ^ 6 := pow_pos hr_pos 6
          have h_lt : ‖x - X₀‖ ^ 6 < c ^ 3 := by linarith [hδ_le x hx]
          have h_gt1 : 1 < (F x).det := by
            rw [h_inv.1, one_lt_div hr6_pos]
            exact h_lt
          exact ⟨h_inv.1, h_inv.2, h_gt1⟩
        have h_mem_ae : ∀ᵐ x ∂(volume.restrict Ω₀), x ∈ Ω₀ :=
          ae_restrict_mem hΩ_open.measurableSet
        have hDist_ae0 :
            (fun x => G x * D_iso (F x)) =ᵐ[volume.restrict Ω₀] (fun _ : E3 => (0 : ℝ)) := by
          filter_upwards [h_mem_ae] with x hx
          rw [(hF_on x hx).2.1, mul_zero]
        have hDist_zero : IntegrableOn (fun x => G x * D_iso (F x)) Ω₀ volume :=
          integrableOn_zero.congr hDist_ae0.symm
        have hPsi_ae_eq :
            (fun x => Psi_iso_min kBT v_s (G x) (χ x) α f_ion μ) =ᵐ[volume.restrict Ω₀]
            (fun x => Psi_iso kBT v_s (G x) (χ x) α f_ion μ (F x).det) := by
          filter_upwards [h_mem_ae, hJfree_min, hJfree_inv] with x hx hmin hJinv
          rw [(hF_on x hx).1, ← hJinv, hmin.2]
        have hPsiF_int :
            IntegrableOn (fun x => Psi_iso kBT v_s (G x) (χ x) α f_ion μ (F x).det) Ω₀ volume :=
          hPsiMin_int.congr hPsi_ae_eq
        refine ⟨χ_inv, hW13_inv 0 X₀ c (-(1 : M3)) hX0_not_cl hc_pos isO3Neg_neg_one,
          ?_, hDist_zero, hPsiF_int, ?_⟩
        · filter_upwards [h_mem_ae] with x hx using (hF_on x hx).2.2
        · rw [Omega_FR_div_volReal_eq hΩ_pos hDist_zero hPsiF_int]
          have hEdist0 : E_dist Ω₀ G F = 0 := by
            unfold E_dist
            rw [integral_congr_ae hDist_ae0, integral_zero, mul_zero]
          rw [hEdist0, zero_div, zero_add, ← volAvg_congr_ae hPsi_ae_eq]
  refine ⟨h_iff, ?_⟩
  intro h_no_Jfree χ_map hW13_χ F hdet1 hDist_int hPsi_int
  have hEdist_nn : 0 ≤ E_dist Ω₀ G F / volReal Ω₀ := by
    unfold E_dist
    refine div_nonneg (mul_nonneg (by norm_num) (integral_nonneg_of_ae ?_)) hΩ_pos.le
    filter_upwards [hG_bd, hdet1] with x hGx hdet
    exact mul_nonneg (lt_of_lt_of_le hGmin hGx.1).le (D_iso_nonneg (by linarith))
  have hPsiDiff_nn : 0 ≤ volAvg Ω₀ (fun x =>
      Psi_iso kBT v_s (G x) (χ x) α f_ion μ (F x).det -
        Psi_iso_min kBT v_s (G x) (χ x) α f_ion μ) := by
    refine volAvg_nonneg_ae hΩ_pos ?_
    filter_upwards [hG_bd, hχ_bd, hdet1] with x hGx hχx hdet
    have hle := (hCoerc (G x) (χ x) hGx.1 hGx.2 hχx).2.1 (F x).det hdet
    linarith
  have h_tot_nn : 0 ≤ E_dist Ω₀ G F / volReal Ω₀ +
      volAvg Ω₀ (fun x => Psi_iso kBT v_s (G x) (χ x) α f_ion μ (F x).det -
        Psi_iso_min kBT v_s (G x) (χ x) α f_ion μ) :=
    add_nonneg hEdist_nn hPsiDiff_nn
  refine lt_of_le_of_ne h_tot_nn ?_
  intro h_zero
  have hOmega_eq : Omega_FR Ω₀ kBT v_s α f_ion μ G χ F / volReal Ω₀ =
      volAvg Ω₀ (fun x => Psi_iso_min kBT v_s (G x) (χ x) α f_ion μ) := by
    rw [Omega_FR_div_volReal_eq hΩ_pos hDist_int hPsi_int]
    rw [volAvg_sub hPsi_int hPsiMin_int] at h_zero
    linarith
  exact h_no_Jfree (h_iff.mp ⟨χ_map, hW13_χ, hdet1, hDist_int, hPsi_int, hOmega_eq⟩)

/-- Concrete 3D composite frustration corollary (Theorem 5(3), bilayer / laminate / core–shell):
If a heterogeneous gel on a connected bounded open `Ω₀` contains two positive-measure regions
`A₁, A₂ ⊆ Ω₀` on which `(G, χ)` takes constant phase values `(G₁, χ₁)` and `(G₂, χ₂)` whose
global minimizer sets `argmin_{J > 1} Ψ_iso(J; μ, G_i, χ_i)` are disjoint, then EVERY admissible
`W^{1,3}` deformation `χ_map : E3 → E3` (`IsW13 χ_map`) incurs strictly positive total Reuss frustration! -/
theorem theorem_5_part3_bilayer_frustration
    {Ω₀ A₁ A₂ : Set E3} (hΩ_open : IsOpen Ω₀) (hΩ_conn : IsConnected Ω₀)
    (hΩ_bdd : Bornology.IsBounded Ω₀)
    (hΩ_pos : 0 < volReal Ω₀) (hΩ_fin : volume Ω₀ ≠ ⊤)
    (hA₁_sub : A₁ ⊆ Ω₀) (hA₂_sub : A₂ ⊆ Ω₀)
    (hA₁_meas : MeasurableSet A₁) (hA₂_meas : MeasurableSet A₂)
    (hA₁_pos : 0 < volume A₁) (hA₂_pos : 0 < volume A₂)
    {kBT v_s G_min G_max χ_bound α f_ion μ G₁ χ₁ G₂ χ₂ : ℝ}
    (hkBT : 0 < kBT) (hvs : 0 < v_s) (hGmin : 0 < G_min) (hGmax : G_min ≤ G_max)
    (hχb : 0 ≤ χ_bound) (hα : 0 ≤ α) (hfion : 0 ≤ f_ion) (hμ : μ ≤ 0)
    (hG₁_pos : 0 < G₁)
    {G χ : E3 → ℝ}
    (hG_meas : AEStronglyMeasurable G (volume.restrict Ω₀))
    (hχ_meas : AEStronglyMeasurable χ (volume.restrict Ω₀))
    (hG_bd : ∀ᵐ x ∂(volume.restrict Ω₀), G_min ≤ G x ∧ G x ≤ G_max)
    (hχ_bd : ∀ᵐ x ∂(volume.restrict Ω₀), |χ x| ≤ χ_bound)
    (hphase₁ : ∀ᵐ x ∂(volume.restrict A₁), G x = G₁ ∧ χ x = χ₁)
    (hphase₂ : ∀ᵐ x ∂(volume.restrict A₂), G x = G₂ ∧ χ x = χ₂)
    (hdisj : Disjoint
      { J : ℝ | 1 < J ∧ Psi_iso kBT v_s G₁ χ₁ α f_ion μ J = Psi_iso_min kBT v_s G₁ χ₁ α f_ion μ }
      { J : ℝ | 1 < J ∧ Psi_iso kBT v_s G₂ χ₂ α f_ion μ J = Psi_iso_min kBT v_s G₂ χ₂ α f_ion μ })
    (IsW13 : (E3 → E3) → Prop)
    (hW13_sim : ∀ (y₀ : E3) (c : ℝ) (R : M3), 0 < c → IsSO3 R → IsW13 (similarityMap y₀ c R))
    (hW13_inv : ∀ (y₀ X₀ : E3) (c : ℝ) (O : M3),
      X₀ ∉ closure Ω₀ → 0 < c → IsO3Neg O → IsW13 (sphereInversionMap y₀ X₀ c O))
    (hReshetnyak : ∀ χ_map : E3 → E3, IsW13 χ_map →
      ReshetnyakLiouvilleProp Ω₀ (fderivMatrix χ_map)) :
    ∀ (χ_map : E3 → E3), IsW13 χ_map →
      let F := fderivMatrix χ_map
      (∀ᵐ x ∂(volume.restrict Ω₀), 1 < (F x).det) →
      IntegrableOn (fun x => G x * D_iso (F x)) Ω₀ volume →
      IntegrableOn (fun x => Psi_iso kBT v_s (G x) (χ x) α f_ion μ (F x).det) Ω₀ volume →
      0 < E_dist Ω₀ G F / volReal Ω₀ +
        volAvg Ω₀ (fun x =>
          Psi_iso kBT v_s (G x) (χ x) α f_ion μ (F x).det -
            Psi_iso_min kBT v_s (G x) (χ x) α f_ion μ) := by
  let _ := hA₁_meas
  let _ := hA₂_meas
  have h53 := theorem_5_part3 hΩ_open hΩ_conn hΩ_bdd hΩ_pos hΩ_fin hkBT hvs hGmin hGmax hχb hα
    hfion hμ hG_meas hχ_meas hG_bd hχ_bd IsW13 hW13_sim hW13_inv hReshetnyak
  refine h53.2 ?_
  rintro ⟨J_free, _, hJfree_min, hMobius⟩
  let S₁ : Set ℝ :=
    { J : ℝ | 1 < J ∧ Psi_iso kBT v_s G₁ χ₁ α f_ion μ J = Psi_iso_min kBT v_s G₁ χ₁ α f_ion μ }
  let S₂ : Set ℝ :=
    { J : ℝ | 1 < J ∧ Psi_iso kBT v_s G₂ χ₂ α f_ion μ J = Psi_iso_min kBT v_s G₂ χ₂ α f_ion μ }
  have hS₁_ct : S₁.Countable := argmin_Psi_iso_countable hkBT hvs hG₁_pos hα hfion hμ
  have hJ₁ : ∀ᵐ x ∂(volume.restrict A₁), J_free x ∈ S₁ := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hA₁_sub hJfree_min, hphase₁] with x hmin hph
    exact ⟨hmin.1, by rw [← hph.1, ← hph.2]; exact hmin.2⟩
  have hJ₂ : ∀ᵐ x ∂(volume.restrict A₂), J_free x ∈ S₂ := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hA₂_sub hJfree_min, hphase₂] with x hmin hph
    exact ⟨hmin.1, by rw [← hph.1, ← hph.2]; exact hmin.2⟩
  exact bilayer_not_flat_mobius hA₁_sub hA₂_sub hA₁_pos hA₂_pos hS₁_ct hdisj hJ₁ hJ₂ hMobius

end PolymerGelSwelling

end
