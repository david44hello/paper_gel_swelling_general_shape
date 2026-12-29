-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PolymerGelSwelling.Defs
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.Tactic

/-!
# Automatic Integrability, Canonical `P₁` Projection, and Linear-Map Derivatives

Proves structural lemmas that eliminate redundant integrability and projection hypotheses
from the main theorem statements:
1. Unconditional finite-dimensionality (`dim ≤ 4`) and orthogonal projection onto
   `affinePressureSubspace Ω` for any `Ω : Set E3`.
2. Automatic `BddAbove` of the Rayleigh quotient of any bounded linear operator `invLap`
   on `affinePressureSubspace Ω`.
3. Exact deformation gradient `fderivMatrix (fun X => c • X) X = c • 1`.
4. Global Lipschitz continuity of `W_mix_max` in `χ`, yielding automatic integrability.
5. Uniform compact minimizer bounds `[J_min, J_max] ⊂ (1, ∞)`, local Lipschitz continuity,
   and automatic integrability of `Psi_iso_min(μ; G(x), χ(x))` on any finite-measure domain
   with `0 < G_min ≤ G ≤ G_max` and `|χ| ≤ χ_bound`.
-/

@[expose] public section

noncomputable section

namespace PolymerGelSwelling

open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal RealInnerProductSpace BigOperators

/-! ## 1. Canonical Orthogonal Projection onto `affinePressureSubspace Ω` -/

lemma affinePressureSubspace_finiteDimensional (Ω : Set E3) :
    FiniteDimensional ℝ (affinePressureSubspace Ω) := by
  let μ : Measure E3 := volume.restrict Ω
  have hmeas_aff : ∀ p : ℝ × E3,
      AEStronglyMeasurable (fun x : E3 => p.1 + inner ℝ p.2 x) μ := fun p =>
    ((continuous_const : Continuous fun _ : E3 => p.1).add
      ((continuous_const : Continuous fun _ : E3 => p.2).inner continuous_id)).aestronglyMeasurable
  let φ : (ℝ × E3) →ₗ[ℝ] (E3 →ₘ[μ] ℝ) :=
    { toFun := fun p => AEEqFun.mk (fun x : E3 => p.1 + inner ℝ p.2 x) (hmeas_aff p)
      map_add' := fun p q => by
        apply AEEqFun.ext
        filter_upwards [AEEqFun.coeFn_add (AEEqFun.mk _ (hmeas_aff p)) (AEEqFun.mk _ (hmeas_aff q)),
          AEEqFun.coeFn_mk _ (hmeas_aff (p + q)),
          AEEqFun.coeFn_mk _ (hmeas_aff p),
          AEEqFun.coeFn_mk _ (hmeas_aff q)] with x h1 h2 h3 h4
        rw [h1, Pi.add_apply, h2, h3, h4]
        simp only [Prod.fst_add, Prod.snd_add, inner_add_left]
        ring
      map_smul' := fun r p => by
        apply AEEqFun.ext
        simp only [RingHom.id_apply]
        filter_upwards [AEEqFun.coeFn_smul r (AEEqFun.mk _ (hmeas_aff p)),
          AEEqFun.coeFn_mk _ (hmeas_aff (r • p)),
          AEEqFun.coeFn_mk _ (hmeas_aff p)] with x h1 h2 h3
        rw [h1, Pi.smul_apply, smul_eq_mul, h2, h3]
        simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, inner_smul_left, RCLike.conj_to_real]
        ring }
  let ι : affinePressureSubspace Ω →ₗ[ℝ] LinearMap.range φ :=
    { toFun := fun p =>
        ⟨p.1.1, by
          rcases p.2 with ⟨c₀, c, hp⟩
          refine ⟨(c₀, c), ?_⟩
          apply AEEqFun.ext
          filter_upwards [AEEqFun.coeFn_mk _ (hmeas_aff (c₀, c)), hp] with x hmk hpx
          change (AEEqFun.mk _ (hmeas_aff (c₀, c))) x = (p.1 : E3 → ℝ) x
          rw [hmk, hpx]⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hinj : Function.Injective ι := by
    intro p q hpq
    have h1 : p.1.1 = q.1.1 := congrArg (fun z : LinearMap.range φ => z.1) hpq
    exact Subtype.ext (Subtype.ext h1)
  have : FiniteDimensional ℝ (LinearMap.range φ) := Module.Finite.range φ
  exact Module.Finite.of_injective ι hinj

attribute [local instance] affinePressureSubspace_hasOrthogonalProjection

lemma canonicalProjP1_eq_starProjection (Ω : Set E3) :
    canonicalProjP1 Ω = (affinePressureSubspace Ω).starProjection := rfl

lemma canonicalProjP1_mem (Ω : Set E3) (p : L2Dom Ω) :
    canonicalProjP1 Ω p ∈ affinePressureSubspace Ω :=
  Submodule.starProjection_apply_mem (affinePressureSubspace Ω) p

lemma canonicalProjP1_sub_mem_orthogonal (Ω : Set E3) (p : L2Dom Ω) :
    p - canonicalProjP1 Ω p ∈ (affinePressureSubspace Ω)ᗮ :=
  Submodule.sub_starProjection_mem_orthogonal p

/-! ## 2. Automatic `BddAbove` for Bounded Linear Operator Rayleigh Quotients -/

lemma invLap_rayleigh_bddAbove {Ω : Set E3} (invLap : L2Dom Ω →L[ℝ] L2Dom Ω) :
    BddAbove { r : ℝ | ∃ ψ ∈ affinePressureSubspace Ω, ψ ≠ 0 ∧
      r = inner ℝ ψ (invLap ψ) / ‖ψ‖ ^ 2 } := by
  refine ⟨‖invLap‖, ?_⟩
  rintro r ⟨ψ, _, hψ, rfl⟩
  have hnorm_pos : 0 < ‖ψ‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hψ)
  rw [div_le_iff₀ hnorm_pos]
  calc inner ℝ ψ (invLap ψ)
      ≤ |inner ℝ ψ (invLap ψ)| := le_abs_self _
    _ ≤ ‖ψ‖ * ‖invLap ψ‖ := abs_real_inner_le_norm ψ (invLap ψ)
    _ ≤ ‖ψ‖ * (‖invLap‖ * ‖ψ‖) := by
        gcongr
        exact invLap.le_opNorm ψ
    _ = ‖invLap‖ * ‖ψ‖ ^ 2 := by ring

/-! ## 3. Deformation Gradient of Uniform Scaling -/

lemma fderivMatrix_smul_id (c : ℝ) (X : E3) :
    fderivMatrix (fun Y : E3 => c • Y) X = c • (1 : M3) := by
  ext i j
  have hL : (fun Y : E3 => c • Y) = ⇑(c • ContinuousLinearMap.id ℝ E3) := rfl
  rw [fderivMatrix, Matrix.of_apply, hL, ContinuousLinearMap.fderiv]
  change (c • (EuclideanSpace.single j (1 : ℝ))).ofLp i = (c • (1 : M3)) i j
  have hsingle : (EuclideanSpace.single j (1 : ℝ)).ofLp i = if i = j then 1 else 0 := by
    simp [EuclideanSpace.single]
  simp only [PiLp.smul_apply, smul_eq_mul, hsingle, Matrix.smul_apply, Matrix.one_apply]

/-! ## 4. Global Lipschitz Continuity and Integrability of `W_mix_max` -/

lemma mul_log_one_sub_inv_ge_neg_one {J : ℝ} (hJ : 1 < J) :
    -1 ≤ (J - 1) * Real.log (1 - 1 / J) := by
  have hJ0 : 0 < J := by linarith
  have hJm1 : 0 < J - 1 := by linarith
  have h1sub : 1 - 1 / J = (J - 1) / J := by field_simp
  have hpos : 0 < J / (J - 1) := by positivity
  have hlog := Real.log_le_sub_one_of_pos hpos
  have hinv : Real.log (1 - 1 / J) = -Real.log (J / (J - 1)) := by
    rw [h1sub, ← Real.log_inv, inv_div]
  have hsub : J / (J - 1) - 1 = 1 / (J - 1) := by field_simp; ring
  rw [hsub] at hlog
  have hmul : (J - 1) * Real.log (J / (J - 1)) ≤ 1 := by
    calc (J - 1) * Real.log (J / (J - 1))
        ≤ (J - 1) * (1 / (J - 1)) := mul_le_mul_of_nonneg_left hlog hJm1.le
      _ = 1 := by field_simp
  rw [hinv]
  linarith

lemma W_mix_ge_neg {kBT v_s χ J : ℝ} (hkBT : 0 < kBT) (hvs : 0 < v_s) (hJ : 1 < J) :
    -(kBT / v_s) * (1 + |χ|) ≤ W_mix kBT v_s χ J := by
  unfold W_mix
  have h1 : -1 ≤ (J - 1) * Real.log (1 - 1 / J) := mul_log_one_sub_inv_ge_neg_one hJ
  have hfrac0 : 0 ≤ 1 - 1 / J := by
    have : 1 / J < 1 := (div_lt_one (by linarith)).mpr hJ
    linarith
  have hfrac1 : 1 - 1 / J ≤ 1 := by
    have : 0 < 1 / J := by positivity
    linarith
  have hχ : -|χ| ≤ χ * (1 - 1 / J) := by
    calc -|χ| = -(|χ| * 1) := by ring
      _ ≤ -(|χ| * (1 - 1 / J)) := by gcongr
      _ ≤ χ * (1 - 1 / J) := by
          have : -|χ| ≤ χ := neg_abs_le χ
          nlinarith
  have hc : 0 < kBT / v_s := by positivity
  nlinarith

lemma W_mix_bddBelow {kBT v_s χ : ℝ} (hkBT : 0 < kBT) (hvs : 0 < v_s) :
    BddBelow ((fun J => W_mix kBT v_s χ J) '' Set.Ioi (1 : ℝ)) := by
  refine ⟨-(kBT / v_s) * (1 + |χ|), ?_⟩
  rintro _ ⟨J, hJ, rfl⟩
  exact W_mix_ge_neg hkBT hvs hJ

lemma W_mix_max_lipschitz {kBT v_s : ℝ} (hkBT : 0 < kBT) (hvs : 0 < v_s) (χ₁ χ₂ : ℝ) :
    |W_mix_max kBT v_s χ₁ - W_mix_max kBT v_s χ₂| ≤ (kBT / v_s) * |χ₁ - χ₂| := by
  have hone : ∀ a b : ℝ,
      W_mix_max kBT v_s a - W_mix_max kBT v_s b ≤ (kBT / v_s) * |a - b| := by
    intro a b
    unfold W_mix_max
    have hne : ((fun J => W_mix kBT v_s a J) '' Set.Ioi (1 : ℝ)).Nonempty :=
      ⟨W_mix kBT v_s a 2, 2, by norm_num, rfl⟩
    have hle : sInf ((fun J => W_mix kBT v_s b J) '' Set.Ioi (1 : ℝ)) ≤
        sInf ((fun J => W_mix kBT v_s a J) '' Set.Ioi (1 : ℝ)) + (kBT / v_s) * |a - b| := by
      rw [← sub_le_iff_le_add]
      refine le_csInf hne ?_
      rintro _ ⟨J, hJ, rfl⟩
      have hJ' : 1 < J := hJ
      have hfrac0 : 0 ≤ 1 - 1 / J := by
        have : 1 / J < 1 := (div_lt_one (by linarith)).mpr hJ'
        linarith
      have hfrac1 : 1 - 1 / J ≤ 1 := by
        have : 0 < 1 / J := by positivity
        linarith
      have hinf_le : sInf ((fun J => W_mix kBT v_s b J) '' Set.Ioi (1 : ℝ)) ≤
          W_mix kBT v_s b J :=
        csInf_le (W_mix_bddBelow hkBT hvs) ⟨J, hJ, rfl⟩
      have hdiff : W_mix kBT v_s b J - W_mix kBT v_s a J =
          (kBT / v_s) * ((b - a) * (1 - 1 / J)) := by
        unfold W_mix; ring
      have hbd : (b - a) * (1 - 1 / J) ≤ |a - b| := by
        calc (b - a) * (1 - 1 / J) ≤ |b - a| * (1 - 1 / J) :=
              mul_le_mul_of_nonneg_right (le_abs_self _) hfrac0
          _ ≤ |b - a| * 1 := mul_le_mul_of_nonneg_left hfrac1 (abs_nonneg _)
          _ = |a - b| := by rw [mul_one, abs_sub_comm]
      have hc : 0 < kBT / v_s := by positivity
      nlinarith
    linarith
  exact abs_le.mpr ⟨by have := hone χ₂ χ₁; rw [abs_sub_comm] at this; linarith, hone χ₁ χ₂⟩

lemma W_mix_max_continuous {kBT v_s : ℝ} (hkBT : 0 < kBT) (hvs : 0 < v_s) :
    Continuous (fun χ : ℝ => W_mix_max kBT v_s χ) := by
  let K : NNReal := ⟨kBT / v_s, by positivity⟩
  have hlip : LipschitzWith K (fun χ : ℝ => W_mix_max kBT v_s χ) := by
    rw [lipschitzWith_iff_dist_le_mul]
    intro χ₁ χ₂
    rw [Real.dist_eq, Real.dist_eq]
    exact W_mix_max_lipschitz hkBT hvs χ₁ χ₂
  exact hlip.continuous

lemma W_mix_max_integrableOn
    {Ω₀ : Set E3} (hΩ_fin : volume Ω₀ ≠ ⊤)
    {kBT v_s χ_bound : ℝ} (hkBT : 0 < kBT) (hvs : 0 < v_s)
    {χ : E3 → ℝ}
    (hχ_meas : AEStronglyMeasurable χ (volume.restrict Ω₀))
    (hχ_bd : ∀ᵐ x ∂(volume.restrict Ω₀), |χ x| ≤ χ_bound) :
    IntegrableOn (fun x => W_mix_max kBT v_s (χ x)) Ω₀ volume := by
  have : IsFiniteMeasure (volume.restrict Ω₀) :=
    ⟨by simpa [Measure.restrict_apply_univ] using lt_top_iff_ne_top.mpr hΩ_fin⟩
  have hmeas : AEStronglyMeasurable (fun x => W_mix_max kBT v_s (χ x)) (volume.restrict Ω₀) :=
    (W_mix_max_continuous hkBT hvs).comp_aestronglyMeasurable hχ_meas
  refine Integrable.of_bound hmeas
    (|W_mix_max kBT v_s 0| + (kBT / v_s) * χ_bound) ?_
  filter_upwards [hχ_bd] with x hx
  rw [Real.norm_eq_abs]
  have hlip := W_mix_max_lipschitz hkBT hvs (χ x) 0
  rw [sub_zero] at hlip
  have htri : |W_mix_max kBT v_s (χ x)| ≤
      |W_mix_max kBT v_s (χ x) - W_mix_max kBT v_s 0| + |W_mix_max kBT v_s 0| := by
    simpa [sub_add_cancel] using abs_add_le (W_mix_max kBT v_s (χ x) - W_mix_max kBT v_s 0)
      (W_mix_max kBT v_s 0)
  have hc : 0 < kBT / v_s := by positivity
  nlinarith

/-! ## 5. Uniform Compact Minimizer Bounds, Lipschitz Continuity, and Integrability of `Psi_iso_min` -/

lemma Psi_iso_hasDerivAt {kBT v_s G χ α f_ion μ J : ℝ} (hJ : 1 < J) :
    HasDerivAt (Psi_iso kBT v_s G χ α f_ion μ) (Psi_iso_deriv kBT v_s G χ α f_ion μ J) J := by
  have hJ0 : 0 < J := by linarith
  have hJne : J ≠ 0 := hJ0.ne'
  have h1sub_pos : 0 < 1 - 1 / J := by
    have : 1 / J < 1 := (div_lt_one hJ0).mpr hJ
    linarith
  have hne1 : 1 - 1 / J ≠ 0 := h1sub_pos.ne'
  have hpow : HasDerivAt (fun s : ℝ => s ^ ((2 : ℝ) / 3))
      (((2 : ℝ) / 3) * J ^ ((2 : ℝ) / 3 - 1)) J :=
    Real.hasDerivAt_rpow_const (Or.inl hJne)
  have hlog : HasDerivAt (fun s : ℝ => Real.log s) J⁻¹ J := Real.hasDerivAt_log hJne
  have hinv : HasDerivAt (fun s : ℝ => 1 - 1 / s) (1 / J ^ 2) J := by
    have h1 : HasDerivAt (fun s : ℝ => 1 / s) (-(J ^ 2)⁻¹) J := by
      simpa [one_div] using hasDerivAt_inv hJne
    have h2 : HasDerivAt (fun s : ℝ => 1 - 1 / s) (0 - -(J ^ 2)⁻¹) J :=
      (hasDerivAt_const J (1 : ℝ)).sub h1
    simpa [one_div] using h2
  have hlog1sub : HasDerivAt (fun s : ℝ => Real.log (1 - 1 / s))
      ((1 / J ^ 2) / (1 - 1 / J)) J :=
    hinv.log hne1
  have hWmix : HasDerivAt (fun s : ℝ => W_mix kBT v_s χ s) (W_mix_deriv kBT v_s χ J) J := by
    have hprod : HasDerivAt (fun s : ℝ => (s - 1) * Real.log (1 - 1 / s))
        (1 * Real.log (1 - 1 / J) + (J - 1) * ((1 / J ^ 2) / (1 - 1 / J))) J :=
      ((hasDerivAt_id J).sub_const 1).mul hlog1sub
    have hterm2 : HasDerivAt (fun s : ℝ => χ * (1 - 1 / s)) (χ * (1 / J ^ 2)) J :=
      hinv.const_mul χ
    have hsum : HasDerivAt (fun s : ℝ => (kBT / v_s) * ((s - 1) * Real.log (1 - 1 / s) + χ * (1 - 1 / s)))
        ((kBT / v_s) * (1 * Real.log (1 - 1 / J) + (J - 1) * ((1 / J ^ 2) / (1 - 1 / J)) + χ * (1 / J ^ 2))) J :=
      (hprod.add hterm2).const_mul (kBT / v_s)
    have hder : (kBT / v_s) * (1 * Real.log (1 - 1 / J) + (J - 1) * ((1 / J ^ 2) / (1 - 1 / J)) + χ * (1 / J ^ 2)) =
        W_mix_deriv kBT v_s χ J := by
      unfold W_mix_deriv
      field_simp [hJne, hne1]
    rw [hder] at hsum
    exact hsum
  have h1 : HasDerivAt (fun s : ℝ => (G / 2) * (3 * s ^ ((2 : ℝ) / 3) - 3 - 2 * α * Real.log s))
      ((G / 2) * (3 * (((2 : ℝ) / 3) * J ^ ((2 : ℝ) / 3 - 1)) - 2 * α * J⁻¹)) J :=
    (((hpow.const_mul 3).sub_const 3).sub (hlog.const_mul (2 * α))).const_mul (G / 2)
  have h3 : HasDerivAt (fun s : ℝ => (kBT / v_s) * f_ion * Real.log s)
      ((kBT / v_s) * f_ion * J⁻¹) J :=
    hlog.const_mul ((kBT / v_s) * f_ion)
  have h4 : HasDerivAt (fun s : ℝ => (μ / v_s) * (s - 1)) ((μ / v_s) * 1) J :=
    ((hasDerivAt_id J).sub_const 1).const_mul (μ / v_s)
  have htot : HasDerivAt
      (fun s : ℝ => (G / 2) * (3 * s ^ ((2 : ℝ) / 3) - 3 - 2 * α * Real.log s)
        + W_mix kBT v_s χ s - (kBT / v_s) * f_ion * Real.log s - (μ / v_s) * (s - 1))
      ((G / 2) * (3 * (((2 : ℝ) / 3) * J ^ ((2 : ℝ) / 3 - 1)) - 2 * α * J⁻¹)
        + W_mix_deriv kBT v_s χ J - (kBT / v_s) * f_ion * J⁻¹ - (μ / v_s) * 1) J :=
    ((h1.add hWmix).sub h3).sub h4
  have hder : (G / 2) * (3 * (((2 : ℝ) / 3) * J ^ ((2 : ℝ) / 3 - 1)) - 2 * α * J⁻¹)
      + W_mix_deriv kBT v_s χ J - (kBT / v_s) * f_ion * J⁻¹ - (μ / v_s) * 1 =
      Psi_iso_deriv kBT v_s G χ α f_ion μ J := by
    unfold Psi_iso_deriv
    have hexp : (2 : ℝ) / 3 - 1 = -(1 : ℝ) / 3 := by norm_num
    rw [hexp]
    field_simp [hJne]
  rw [hder] at htot
  exact htot

lemma Psi_iso_continuousOn {kBT v_s G χ α f_ion μ : ℝ} :
    ContinuousOn (Psi_iso kBT v_s G χ α f_ion μ) (Set.Ioi (1 : ℝ)) := by
  intro J hJ
  exact (Psi_iso_hasDerivAt hJ).continuousAt.continuousWithinAt

lemma log_le_rpow_two_thirds_mul (J : ℝ) (hJ : 1 < J) :
    Real.log J ≤ 3 * J ^ ((1 : ℝ) / 3) := by
  have hJ0 : 0 < J := by linarith
  have hp : 0 < J ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos hJ0 _
  have h := Real.log_le_sub_one_of_pos hp
  rw [Real.log_rpow hJ0] at h
  linarith

lemma psi_iso_uniform_compact_bounds
    {kBT v_s G_min G_max χ_bound α f_ion μ : ℝ}
    (hkBT : 0 < kBT) (hvs : 0 < v_s) (hGmin : 0 < G_min) (hGmax : G_min ≤ G_max)
    (hχb : 0 ≤ χ_bound) (hα : 0 ≤ α) (hfion : 0 ≤ f_ion) (hμ : μ ≤ 0) :
    ∃ J_min J_max : ℝ, 1 < J_min ∧ J_min ≤ 2 ∧ 2 ≤ J_max ∧
      ∀ G χ : ℝ, G_min ≤ G → G ≤ G_max → |χ| ≤ χ_bound →
        (∀ J : ℝ, 1 < J → J < J_min →
          Psi_iso kBT v_s G χ α f_ion μ J_min < Psi_iso kBT v_s G χ α f_ion μ J) ∧
        (∀ J : ℝ, J_max < J →
          Psi_iso kBT v_s G χ α f_ion μ 2 < Psi_iso kBT v_s G χ α f_ion μ J) := by
  have hnegμ : 0 ≤ -μ := by linarith
  have hGmax_pos : 0 < G_max := lt_of_lt_of_le hGmin hGmax
  set M_deriv : ℝ :=
    G_max + (kBT / v_s) * (1 + χ_bound) + (-μ) / v_s + 1
  have hM_pos : 0 < M_deriv := by positivity
  set t₀ : ℝ := Real.exp (-(v_s / kBT) * M_deriv)
  have ht₀_pos : 0 < t₀ := Real.exp_pos _
  have ht₀_lt : t₀ < 1 := by
    rw [Real.exp_lt_one_iff]
    have : 0 < (v_s / kBT) * M_deriv := by positivity
    linarith
  set δ₀ : ℝ := min (1 / 2 : ℝ) (t₀ / 2)
  have hδ₀_pos : 0 < δ₀ := lt_min (by norm_num) (by positivity)
  have hδ₀_le_half : δ₀ ≤ 1 / 2 := min_le_left _ _
  have hδ₀_lt_t₀ : δ₀ < t₀ := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  set J_min : ℝ := 1 + δ₀
  have hJmin_gt : 1 < J_min := by linarith
  have hJmin_le2 : J_min ≤ 2 := by linarith
  set C_top : ℝ :=
    (G_max / 2) * (3 * (2 : ℝ) ^ ((2 : ℝ) / 3)) + (kBT / v_s) * χ_bound + (-μ) / v_s + 1
  set B_lin : ℝ := 3 * (G_max * α + (kBT / v_s) * f_ion)
  set C_const : ℝ := (3 / 2 : ℝ) * G_max + (kBT / v_s) * (1 + χ_bound)
  set R_root : ℝ := max 2 ((B_lin + 1 + C_top + C_const) / (3 * G_min / 2) + 1)
  have hR_ge2 : 2 ≤ R_root := le_max_left _ _
  set J_max : ℝ := R_root ^ (3 : ℕ)
  have hJmax_ge2 : 2 ≤ J_max := by
    have : (2 : ℝ) ^ (3 : ℕ) ≤ R_root ^ (3 : ℕ) := by gcongr
    linarith [show (2 : ℝ) ^ (3 : ℕ) = 8 by norm_num]
  refine ⟨J_min, J_max, hJmin_gt, hJmin_le2, hJmax_ge2, ?_⟩
  intro G χ hG1 hG2 hχ
  have hGpos : 0 < G := lt_of_lt_of_le hGmin hG1
  constructor
  · intro J hJ1 hJlt
    have hderiv_neg : ∀ s ∈ Set.Ioo J J_min, Psi_iso_deriv kBT v_s G χ α f_ion μ s < 0 := by
      intro s hs
      have hs1 : 1 < s := lt_trans hJ1 hs.1
      have hs2 : s < J_min := hs.2
      have h1sub_lt : 1 - 1 / s < t₀ := by
        have h1 : 1 - 1 / s = (s - 1) / s := by field_simp
        rw [h1]
        have h2 : (s - 1) / s < s - 1 := by
          rw [div_lt_iff₀ (by linarith)]
          nlinarith
        linarith
      have h1sub_pos : 0 < 1 - 1 / s := by
        have : 1 / s < 1 := (div_lt_one (by linarith)).mpr hs1
        linarith
      have hlog_lt : Real.log (1 - 1 / s) < -(v_s / kBT) * M_deriv := by
        calc Real.log (1 - 1 / s) < Real.log t₀ := Real.log_lt_log h1sub_pos h1sub_lt
          _ = -(v_s / kBT) * M_deriv := Real.log_exp _
      have hrpow_le : s ^ (-(1 : ℝ) / 3) ≤ 1 := by
        have : s ^ (-(1 : ℝ) / 3) ≤ (1 : ℝ) ^ (-(1 : ℝ) / 3) :=
          Real.rpow_le_rpow_of_nonpos (by norm_num) hs1.le (by norm_num)
        simpa using this
      have hinv_le : 1 / s ≤ 1 := by
        rw [div_le_one (by linarith)]; exact hs1.le
      have hχ_le : χ / s ^ 2 ≤ χ_bound := by
        have h1 : χ / s ^ 2 ≤ |χ| / s ^ 2 := by
          gcongr; exact le_abs_self χ
        have h2 : |χ| / s ^ 2 ≤ χ_bound / 1 := by
          calc |χ| / s ^ 2 ≤ χ_bound / s ^ 2 := by gcongr
            _ ≤ χ_bound / 1 := by
                have : (1 : ℝ) ≤ s ^ 2 := by nlinarith
                exact div_le_div_of_nonneg_left hχb (by norm_num) this
        simpa using h1.trans h2
      have hα_nonneg : 0 ≤ α / s := by positivity
      have hfion_nonneg : 0 ≤ (kBT / v_s) * f_ion / s := by positivity
      unfold Psi_iso_deriv W_mix_deriv
      have hc : 0 < kBT / v_s := by positivity
      have hterm_log : (kBT / v_s) * Real.log (1 - 1 / s) < -M_deriv := by
        have hmul := mul_lt_mul_of_pos_left hlog_lt hc
        have hsimp : (kBT / v_s) * (-(v_s / kBT) * M_deriv) = -M_deriv := by field_simp
        linarith
      have h1 : G * (s ^ (-(1 : ℝ) / 3) - α / s) ≤ G_max := by
        have : s ^ (-(1 : ℝ) / 3) - α / s ≤ 1 := by linarith
        nlinarith
      have h2 : (kBT / v_s) * (Real.log (1 - 1 / s) + 1 / s + χ / s ^ 2) <
          -M_deriv + (kBT / v_s) * (1 + χ_bound) := by
        have h3 : (kBT / v_s) * (1 / s + χ / s ^ 2) ≤ (kBT / v_s) * (1 + χ_bound) := by
          gcongr
        linarith
      have h4 : -(μ / v_s) = (-μ) / v_s := by ring
      linarith
    have hcont : ContinuousOn (Psi_iso kBT v_s G χ α f_ion μ) (Set.Icc J J_min) :=
      Psi_iso_continuousOn.mono fun s hs => lt_of_lt_of_le hJ1 hs.1
    obtain ⟨c, hc, hmv⟩ := exists_hasDerivAt_eq_slope (Psi_iso kBT v_s G χ α f_ion μ)
      (Psi_iso_deriv kBT v_s G χ α f_ion μ) hJlt hcont
      (fun s hs => Psi_iso_hasDerivAt (lt_trans hJ1 hs.1))
    have hneg := hderiv_neg c hc
    have hpos : 0 < J_min - J := by linarith
    rw [hmv, div_lt_iff₀ hpos, zero_mul] at hneg
    linarith
  · intro J hJgt
    have hJ1 : 1 < J := by linarith
    have hJ0 : 0 < J := by linarith
    have h2_le : Psi_iso kBT v_s G χ α f_ion μ 2 ≤ C_top := by
      unfold Psi_iso W_mix
      have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
      have hloghalf : Real.log (1 - 1 / (2 : ℝ)) ≤ 0 :=
        Real.log_nonpos (by norm_num) (by norm_num)
      have hχ_le : χ * (1 - 1 / (2 : ℝ)) ≤ χ_bound := by
        have : χ ≤ χ_bound := le_trans (le_abs_self χ) hχ
        nlinarith
      have hc : 0 < kBT / v_s := by positivity
      have hpow2_pos : 0 ≤ (2 : ℝ) ^ ((2 : ℝ) / 3) := by positivity
      have h1 : (G / 2) * (3 * (2 : ℝ) ^ ((2 : ℝ) / 3) - 3 - 2 * α * Real.log 2) ≤
          (G_max / 2) * (3 * (2 : ℝ) ^ ((2 : ℝ) / 3)) := by
        have ha : 3 * (2 : ℝ) ^ ((2 : ℝ) / 3) - 3 - 2 * α * Real.log 2 ≤
            3 * (2 : ℝ) ^ ((2 : ℝ) / 3) := by nlinarith
        nlinarith
      have h2 : (kBT / v_s) * ((2 - 1) * Real.log (1 - 1 / 2) + χ * (1 - 1 / 2)) ≤
          (kBT / v_s) * χ_bound := by nlinarith
      have h3 : 0 ≤ (kBT / v_s) * f_ion * Real.log 2 := by positivity
      have h4 : -((μ / v_s) * (2 - 1)) = (-μ) / v_s := by ring
      dsimp only [C_top]
      linarith
    set u : ℝ := J ^ ((1 : ℝ) / 3)
    have hu_gt : R_root < u := by
      have h1 : R_root ^ (3 : ℕ) < J := hJgt
      have hR0 : 0 < R_root := by linarith
      have hu3 : u ^ (3 : ℕ) = J := by
        rw [← Real.rpow_natCast u 3, ← Real.rpow_mul hJ0.le]
        norm_num
      by_contra hle
      push Not at hle
      have : u ^ (3 : ℕ) ≤ R_root ^ (3 : ℕ) := by gcongr
      linarith
    have hu2 : u ^ 2 = J ^ ((2 : ℝ) / 3) := by
      rw [← Real.rpow_natCast u 2, ← Real.rpow_mul hJ0.le]
      norm_num
    have hu_pos : 0 < u := by linarith
    have hu_ge1 : 1 ≤ u := by linarith
    have hlogJ : Real.log J ≤ 3 * u := log_le_rpow_two_thirds_mul J hJ1
    have hWmix : -(kBT / v_s) * (1 + χ_bound) ≤ W_mix kBT v_s χ J := by
      have h1 := W_mix_ge_neg hkBT hvs hJ1 (χ := χ)
      have hc : 0 < kBT / v_s := by positivity
      nlinarith
    have hμ_term : 0 ≤ -((μ / v_s) * (J - 1)) := by
      have h1 : 0 ≤ (-μ) / v_s := by positivity
      have h2 : -((μ / v_s) * (J - 1)) = ((-μ) / v_s) * (J - 1) := by ring
      rw [h2]
      exact mul_nonneg h1 (by linarith)
    have hPsi_ge : (3 * G_min / 2) * u ^ 2 - B_lin * u - C_const ≤
        Psi_iso kBT v_s G χ α f_ion μ J := by
      unfold Psi_iso
      have hlog_nonneg : 0 ≤ Real.log J := Real.log_nonneg hJ1.le
      have hG_u : (3 * G_min / 2) * u ^ 2 ≤ (G / 2) * (3 * u ^ 2) := by
        have : 0 ≤ u ^ 2 := sq_nonneg u
        nlinarith
      have hG_3 : (G / 2) * 3 ≤ (3 / 2 : ℝ) * G_max := by linarith
      have hG_log : G * α * Real.log J ≤ G_max * α * (3 * u) :=
        calc G * α * Real.log J ≤ G_max * α * Real.log J :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hG2 hα) hlog_nonneg
          _ ≤ G_max * α * (3 * u) :=
              mul_le_mul_of_nonneg_left hlogJ (by positivity)
      have h1 : (3 * G_min / 2) * u ^ 2 - (3 / 2 : ℝ) * G_max - G_max * α * (3 * u) ≤
          (G / 2) * (3 * J ^ ((2 : ℝ) / 3) - 3 - 2 * α * Real.log J) := by
        rw [← hu2]
        have hexpand : (G / 2) * (3 * u ^ 2 - 3 - 2 * α * Real.log J) =
            (G / 2) * (3 * u ^ 2) - (G / 2) * 3 - G * α * Real.log J := by ring
        rw [hexpand]
        linarith
      have h2 : (kBT / v_s) * f_ion * Real.log J ≤ (kBT / v_s) * f_ion * (3 * u) :=
        mul_le_mul_of_nonneg_left hlogJ (by positivity)
      have hB_eq : B_lin * u = G_max * α * (3 * u) + (kBT / v_s) * f_ion * (3 * u) := by
        simp only [B_lin]; ring
      have hC_eq : C_const = (3 / 2 : ℝ) * G_max + (kBT / v_s) * (1 + χ_bound) := rfl
      linarith
    have hR_big : (B_lin + 1 + C_top + C_const) / (3 * G_min / 2) < u := by
      have : (B_lin + 1 + C_top + C_const) / (3 * G_min / 2) + 1 ≤ R_root := le_max_right _ _
      linarith
    have hquad : C_top < (3 * G_min / 2) * u ^ 2 - B_lin * u - C_const := by
      have hGmin3 : 0 < 3 * G_min / 2 := by positivity
      have hmul : B_lin + 1 + C_top + C_const < (3 * G_min / 2) * u := by
        rwa [div_lt_iff₀ hGmin3, mul_comm] at hR_big
      have hB_nonneg : 0 ≤ B_lin := by positivity
      have hCtop_nonneg : 0 ≤ C_top := by positivity
      have hCconst_nonneg : 0 ≤ C_const := by positivity
      have hstep : (3 * G_min / 2) * u ^ 2 - B_lin * u =
          ((3 * G_min / 2) * u - B_lin) * u := by ring
      have hgt1 : 1 + C_top + C_const < (3 * G_min / 2) * u - B_lin := by linarith
      have hgt2 : (1 + C_top + C_const) * 1 ≤ ((3 * G_min / 2) * u - B_lin) * u := by
        have hpos_lhs : 0 ≤ 1 + C_top + C_const := by linarith
        exact mul_le_mul hgt1.le hu_ge1 (by norm_num) (by linarith)
      linarith
    linarith

lemma Psi_iso_min_eq_min_Icc
    {kBT v_s α f_ion μ J_min J_max : ℝ}
    (hJmin : 1 < J_min) (hJmin2 : J_min ≤ 2) (hJmax2 : 2 ≤ J_max)
    {G χ : ℝ}
    (hleft : ∀ J : ℝ, 1 < J → J < J_min →
      Psi_iso kBT v_s G χ α f_ion μ J_min < Psi_iso kBT v_s G χ α f_ion μ J)
    (hright : ∀ J : ℝ, J_max < J →
      Psi_iso kBT v_s G χ α f_ion μ 2 < Psi_iso kBT v_s G χ α f_ion μ J) :
    ∃ Jstar ∈ Set.Icc J_min J_max,
      Psi_iso kBT v_s G χ α f_ion μ Jstar = Psi_iso_min kBT v_s G χ α f_ion μ ∧
      (∀ J : ℝ, 1 < J → Psi_iso kBT v_s G χ α f_ion μ Jstar ≤ Psi_iso kBT v_s G χ α f_ion μ J) := by
  have hne : (Set.Icc J_min J_max).Nonempty := ⟨2, hJmin2, hJmax2⟩
  have hcont : ContinuousOn (Psi_iso kBT v_s G χ α f_ion μ) (Set.Icc J_min J_max) :=
    Psi_iso_continuousOn.mono fun s hs => lt_of_lt_of_le hJmin hs.1
  obtain ⟨Jstar, hJstar_mem, hJstar_min⟩ := isCompact_Icc.exists_isMinOn hne hcont
  have hle_all : ∀ J : ℝ, 1 < J →
      Psi_iso kBT v_s G χ α f_ion μ Jstar ≤ Psi_iso kBT v_s G χ α f_ion μ J := by
    intro J hJ
    by_cases h1 : J < J_min
    · exact le_trans (hJstar_min ⟨le_rfl, hJmin2.trans hJmax2⟩) (hleft J hJ h1).le
    · push Not at h1
      by_cases h2 : J ≤ J_max
      · exact hJstar_min ⟨h1, h2⟩
      · push Not at h2
        exact le_trans (hJstar_min ⟨hJmin2, hJmax2⟩) (hright J h2).le
  have hmin_eq : Psi_iso kBT v_s G χ α f_ion μ Jstar = Psi_iso_min kBT v_s G χ α f_ion μ := by
    unfold Psi_iso_min
    apply le_antisymm
    · refine le_csInf ⟨_, Jstar, lt_of_lt_of_le hJmin hJstar_mem.1, rfl⟩ ?_
      rintro _ ⟨J, hJ, rfl⟩
      exact hle_all J hJ
    · refine csInf_le ?_ ⟨Jstar, lt_of_lt_of_le hJmin hJstar_mem.1, rfl⟩
      exact ⟨Psi_iso kBT v_s G χ α f_ion μ Jstar, by rintro _ ⟨J, hJ, rfl⟩; exact hle_all J hJ⟩
  exact ⟨Jstar, hJstar_mem, hmin_eq, hle_all⟩

private lemma abs_min_sub_min_le (c x y : ℝ) : |min c x - min c y| ≤ |x - y| := by
  by_cases hcx : c ≤ x <;> by_cases hcy : c ≤ y
  · rw [min_eq_left hcx, min_eq_left hcy, sub_self, abs_zero]; exact abs_nonneg _
  · have hyc : y ≤ c := le_of_not_ge hcy
    rw [min_eq_left hcx, min_eq_right hyc, abs_of_nonneg (by linarith)]
    exact le_trans (by linarith) (le_abs_self (x - y))
  · have hxc : x ≤ c := le_of_not_ge hcx
    rw [min_eq_right hxc, min_eq_left hcy, abs_of_nonpos (by linarith)]
    exact le_trans (by linarith) (neg_le_abs (x - y))
  · have hxc : x ≤ c := le_of_not_ge hcx
    have hyc : y ≤ c := le_of_not_ge hcy
    rw [min_eq_right hxc, min_eq_right hyc]

private lemma abs_max_sub_max_le (c x y : ℝ) : |max c x - max c y| ≤ |x - y| := by
  by_cases hcx : c ≤ x <;> by_cases hcy : c ≤ y
  · rw [max_eq_right hcx, max_eq_right hcy]
  · have hyc : y ≤ c := le_of_not_ge hcy
    rw [max_eq_right hcx, max_eq_left hyc, abs_of_nonneg (by linarith)]
    exact le_trans (by linarith) (le_abs_self (x - y))
  · have hxc : x ≤ c := le_of_not_ge hcx
    rw [max_eq_left hxc, max_eq_right hcy, abs_of_nonpos (by linarith)]
    exact le_trans (by linarith) (neg_le_abs (x - y))
  · have hxc : x ≤ c := le_of_not_ge hcx
    have hyc : y ≤ c := le_of_not_ge hcy
    rw [max_eq_left hxc, max_eq_left hyc, sub_self, abs_zero]; exact abs_nonneg _

lemma Psi_iso_min_integrableOn
    {Ω₀ : Set E3} (hΩ_fin : volume Ω₀ ≠ ⊤)
    {kBT v_s G_min G_max χ_bound α f_ion μ : ℝ}
    (hkBT : 0 < kBT) (hvs : 0 < v_s) (hGmin : 0 < G_min) (hGmax : G_min ≤ G_max)
    (hχb : 0 ≤ χ_bound) (hα : 0 ≤ α) (hfion : 0 ≤ f_ion) (hμ : μ ≤ 0)
    {G χ : E3 → ℝ}
    (hG_meas : AEStronglyMeasurable G (volume.restrict Ω₀))
    (hχ_meas : AEStronglyMeasurable χ (volume.restrict Ω₀))
    (hG_bd : ∀ᵐ x ∂(volume.restrict Ω₀), G_min ≤ G x ∧ G x ≤ G_max)
    (hχ_bd : ∀ᵐ x ∂(volume.restrict Ω₀), |χ x| ≤ χ_bound) :
    IntegrableOn (fun x => Psi_iso_min kBT v_s (G x) (χ x) α f_ion μ) Ω₀ volume := by
  have : IsFiniteMeasure (volume.restrict Ω₀) :=
    ⟨by simpa [Measure.restrict_apply_univ] using lt_top_iff_ne_top.mpr hΩ_fin⟩
  obtain ⟨J_min, J_max, hJmin, hJmin2, hJmax2, hbox⟩ :=
    psi_iso_uniform_compact_bounds hkBT hvs hGmin hGmax hχb hα hfion hμ
  set L_G : ℝ := (1 / 2 : ℝ) * (3 * J_max ^ ((2 : ℝ) / 3) + 3 + 2 * α * Real.log J_max)
  set L_χ : ℝ := kBT / v_s
  have hLG_pos : 0 ≤ L_G := by
    have hlog_nonneg : 0 ≤ Real.log J_max := Real.log_nonneg (by linarith)
    positivity
  have hLχ_pos : 0 ≤ L_χ := by positivity
  have hlip : ∀ G₁ χ₁ G₂ χ₂ : ℝ,
      G_min ≤ G₁ → G₁ ≤ G_max → |χ₁| ≤ χ_bound →
      G_min ≤ G₂ → G₂ ≤ G_max → |χ₂| ≤ χ_bound →
      |Psi_iso_min kBT v_s G₁ χ₁ α f_ion μ - Psi_iso_min kBT v_s G₂ χ₂ α f_ion μ| ≤
        L_G * |G₁ - G₂| + L_χ * |χ₁ - χ₂| := by
    have hone : ∀ G₁ χ₁ G₂ χ₂ : ℝ,
        G_min ≤ G₁ → G₁ ≤ G_max → |χ₁| ≤ χ_bound →
        G_min ≤ G₂ → G₂ ≤ G_max → |χ₂| ≤ χ_bound →
        Psi_iso_min kBT v_s G₂ χ₂ α f_ion μ - Psi_iso_min kBT v_s G₁ χ₁ α f_ion μ ≤
          L_G * |G₁ - G₂| + L_χ * |χ₁ - χ₂| := by
      intro G₁ χ₁ G₂ χ₂ hG1a hG1b hχ1 hG2a hG2b hχ2
      obtain ⟨J₁, hJ₁_mem, hJ₁_eq, _⟩ := Psi_iso_min_eq_min_Icc hJmin hJmin2 hJmax2
        (hbox G₁ χ₁ hG1a hG1b hχ1).1 (hbox G₁ χ₁ hG1a hG1b hχ1).2
      obtain ⟨J₂, _, hJ₂_eq, hJ₂_min⟩ := Psi_iso_min_eq_min_Icc hJmin hJmin2 hJmax2
        (hbox G₂ χ₂ hG2a hG2b hχ2).1 (hbox G₂ χ₂ hG2a hG2b hχ2).2
      have hJ₁_gt1 : 1 < J₁ := lt_of_lt_of_le hJmin hJ₁_mem.1
      have hle : Psi_iso_min kBT v_s G₂ χ₂ α f_ion μ ≤ Psi_iso kBT v_s G₂ χ₂ α f_ion μ J₁ := by
        rw [← hJ₂_eq]; exact hJ₂_min J₁ hJ₁_gt1
      have hdiff : Psi_iso kBT v_s G₂ χ₂ α f_ion μ J₁ - Psi_iso kBT v_s G₁ χ₁ α f_ion μ J₁ =
          ((G₂ - G₁) / 2) * (3 * J₁ ^ ((2 : ℝ) / 3) - 3 - 2 * α * Real.log J₁) +
          (kBT / v_s) * ((χ₂ - χ₁) * (1 - 1 / J₁)) := by
        unfold Psi_iso W_mix; ring
      have hterm1 : |3 * J₁ ^ ((2 : ℝ) / 3) - 3 - 2 * α * Real.log J₁| ≤
          3 * J_max ^ ((2 : ℝ) / 3) + 3 + 2 * α * Real.log J_max := by
        have h1 : J₁ ^ ((2 : ℝ) / 3) ≤ J_max ^ ((2 : ℝ) / 3) :=
          Real.rpow_le_rpow (by linarith) hJ₁_mem.2 (by norm_num)
        have h2 : 0 ≤ J₁ ^ ((2 : ℝ) / 3) := by positivity
        have h3 : 0 ≤ Real.log J₁ := Real.log_nonneg hJ₁_gt1.le
        have h4 : Real.log J₁ ≤ Real.log J_max := Real.log_le_log (by linarith) hJ₁_mem.2
        rw [abs_le]
        constructor <;> nlinarith
      have hterm2 : |1 - 1 / J₁| ≤ 1 := by
        have h0 : 0 ≤ 1 - 1 / J₁ := by
          have : 1 / J₁ < 1 := (div_lt_one (by linarith)).mpr hJ₁_gt1; linarith
        have h1 : 1 - 1 / J₁ ≤ 1 := by
          have hpos : 0 < 1 / J₁ := by positivity
          linarith
        rw [abs_of_nonneg h0]; exact h1
      have hbd1 : ((G₂ - G₁) / 2) * (3 * J₁ ^ ((2 : ℝ) / 3) - 3 - 2 * α * Real.log J₁) ≤
          L_G * |G₁ - G₂| := by
        calc ((G₂ - G₁) / 2) * (3 * J₁ ^ ((2 : ℝ) / 3) - 3 - 2 * α * Real.log J₁)
            ≤ |((G₂ - G₁) / 2) * (3 * J₁ ^ ((2 : ℝ) / 3) - 3 - 2 * α * Real.log J₁)| :=
              le_abs_self _
          _ = (|G₁ - G₂| / 2) * |3 * J₁ ^ ((2 : ℝ) / 3) - 3 - 2 * α * Real.log J₁| := by
              rw [abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_sub_comm]
          _ ≤ (|G₁ - G₂| / 2) * (3 * J_max ^ ((2 : ℝ) / 3) + 3 + 2 * α * Real.log J_max) := by
              gcongr
          _ = L_G * |G₁ - G₂| := by ring
      have hbd2 : (kBT / v_s) * ((χ₂ - χ₁) * (1 - 1 / J₁)) ≤ L_χ * |χ₁ - χ₂| := by
        calc (kBT / v_s) * ((χ₂ - χ₁) * (1 - 1 / J₁))
            ≤ (kBT / v_s) * |(χ₂ - χ₁) * (1 - 1 / J₁)| := by
              gcongr; exact le_abs_self _
          _ = (kBT / v_s) * (|χ₁ - χ₂| * |1 - 1 / J₁|) := by
              rw [abs_mul, abs_sub_comm]
          _ ≤ (kBT / v_s) * (|χ₁ - χ₂| * 1) := by gcongr
          _ = L_χ * |χ₁ - χ₂| := by ring
      rw [← hJ₁_eq]
      linarith
    intro G₁ χ₁ G₂ χ₂ hG1a hG1b hχ1 hG2a hG2b hχ2
    exact abs_le.mpr
      ⟨by have := hone G₁ χ₁ G₂ χ₂ hG1a hG1b hχ1 hG2a hG2b hχ2; linarith,
       by have := hone G₂ χ₂ G₁ χ₁ hG2a hG2b hχ2 hG1a hG1b hχ1
          rw [abs_sub_comm G₂ G₁, abs_sub_comm χ₂ χ₁] at this; linarith⟩
  let clampG : ℝ → ℝ := fun g => max G_min (min G_max g)
  let clampχ : ℝ → ℝ := fun c => max (-χ_bound) (min χ_bound c)
  have hclampG_mem : ∀ g : ℝ, G_min ≤ clampG g ∧ clampG g ≤ G_max := fun g =>
    ⟨le_max_left _ _, max_le hGmax (min_le_left _ _)⟩
  have hclampχ_mem : ∀ c : ℝ, |clampχ c| ≤ χ_bound := fun c =>
    abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  let f : ℝ × ℝ → ℝ := fun p => Psi_iso_min kBT v_s (clampG p.1) (clampχ p.2) α f_ion μ
  have hf_cont : Continuous f := by
    rw [Metric.continuous_iff]
    intro p ε hε
    set L : ℝ := L_G + L_χ + 1
    have hL : 0 < L := by positivity
    refine ⟨ε / L, by positivity, ?_⟩
    intro q hq
    have h1 : |q.1 - p.1| < ε / L := lt_of_le_of_lt (le_max_left _ _) hq
    have h2 : |q.2 - p.2| < ε / L := lt_of_le_of_lt (le_max_right _ _) hq
    have hcG : |clampG q.1 - clampG p.1| ≤ |q.1 - p.1| :=
      (abs_max_sub_max_le G_min _ _).trans (abs_min_sub_min_le G_max _ _)
    have hcχ : |clampχ q.2 - clampχ p.2| ≤ |q.2 - p.2| :=
      (abs_max_sub_max_le (-χ_bound) _ _).trans (abs_min_sub_min_le χ_bound _ _)
    have hdiff := hlip (clampG q.1) (clampχ q.2) (clampG p.1) (clampχ p.2)
      (hclampG_mem q.1).1 (hclampG_mem q.1).2 (hclampχ_mem q.2)
      (hclampG_mem p.1).1 (hclampG_mem p.1).2 (hclampχ_mem p.2)
    rw [Real.dist_eq]
    calc |f q - f p|
        ≤ L_G * |clampG q.1 - clampG p.1| + L_χ * |clampχ q.2 - clampχ p.2| := hdiff
      _ ≤ L_G * |q.1 - p.1| + L_χ * |q.2 - p.2| := by gcongr
      _ ≤ L_G * (ε / L) + L_χ * (ε / L) := by
          have : |q.1 - p.1| ≤ ε / L := h1.le
          have : |q.2 - p.2| ≤ ε / L := h2.le
          gcongr
      _ < L * (ε / L) := by
          have : 0 < ε / L := by positivity
          nlinarith
      _ = ε := mul_div_cancel₀ ε hL.ne'
  have hcomp_meas : AEStronglyMeasurable (fun x => f (G x, χ x)) (volume.restrict Ω₀) :=
    hf_cont.comp_aestronglyMeasurable (hG_meas.prodMk hχ_meas)
  have hae_eq : (fun x => f (G x, χ x)) =ᵐ[volume.restrict Ω₀]
      (fun x => Psi_iso_min kBT v_s (G x) (χ x) α f_ion μ) := by
    filter_upwards [hG_bd, hχ_bd] with x hGx hχx
    have h1 : clampG (G x) = G x := by
      simp only [clampG, min_eq_right hGx.2, max_eq_right hGx.1]
    have h2 : clampχ (χ x) = χ x := by
      rcases abs_le.mp hχx with ⟨hlo, hhi⟩
      simp only [clampχ, min_eq_right hhi, max_eq_right hlo]
    simp only [f, h1, h2]
  have hmeas : AEStronglyMeasurable (fun x => Psi_iso_min kBT v_s (G x) (χ x) α f_ion μ)
      (volume.restrict Ω₀) := hcomp_meas.congr hae_eq
  refine Integrable.of_bound hmeas
    (|Psi_iso_min kBT v_s G_min 0 α f_ion μ| + L_G * (G_max - G_min) + L_χ * χ_bound) ?_
  filter_upwards [hG_bd, hχ_bd] with x hGx hχx
  rw [Real.norm_eq_abs]
  have hdiff := hlip (G x) (χ x) G_min 0 hGx.1 hGx.2 hχx le_rfl hGmax (by simpa using hχb)
  rw [sub_zero] at hdiff
  have hGdiff : |G x - G_min| ≤ G_max - G_min := by
    rw [abs_of_nonneg (by linarith [hGx.1])]; linarith [hGx.2]
  have htri : |Psi_iso_min kBT v_s (G x) (χ x) α f_ion μ| ≤
      |Psi_iso_min kBT v_s (G x) (χ x) α f_ion μ - Psi_iso_min kBT v_s G_min 0 α f_ion μ| +
      |Psi_iso_min kBT v_s G_min 0 α f_ion μ| := by
    simpa [sub_add_cancel] using abs_add_le
      (Psi_iso_min kBT v_s (G x) (χ x) α f_ion μ - Psi_iso_min kBT v_s G_min 0 α f_ion μ)
      (Psi_iso_min kBT v_s G_min 0 α f_ion μ)
  nlinarith

end PolymerGelSwelling

end
