-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PolymerGelSwelling.Defs
public import PolymerGelSwelling.IntegrabilityAndProjection
public import PolymerGelSwelling.Proofs.AlgebraAMGM
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic

/-!
# Theorem 2: Universal Osmotic Work Ceiling, Dilatation Virial Law,
# and Confined-Swelling Heterogeneity–Distortion Floor

Formalizes Section 4 (Theorem 2):
- **Part (1):** Exact 4-way isothermal energy budget `W_out ≤ Ω_FR[χ₀; μ] - ∫ Ψ_iso* - E_dist[χ₁] - D_visc`,
  undeformed dry-to-swollen pure-solvent ceiling `W_out / V₀ ≤ -⟨Ψ_iso*(0; G, χ)⟩ < ⟨W_mix^{max}(χ)⟩`,
  and exact formula for `W_mix^{max}(χ)` for both `χ ≤ 1/2` and `χ > 1/2` (plus `W_mix^{max}(χ) ≤ kBT / v_s` for `χ ≥ 0`).
- **Part (2):** Exact finite-strain dilatation virial identity
  `∫_{Ω₀} J Ψ_iso'(J; μ, G, χ) = -(1/3) ∫_{Ω₀} G D_iso(∇χ*) ≤ 0`, strict when `E_dist > 0`.
- **Part (3):** 3D confined-swelling heterogeneity–distortion inequality
  `⟨J²⟩ (V₀⁻¹ ∫ |∂₃χ₃|²) ≥ (π² / 16) ⟨J⟩⁴` (proved via Bathtub principle + 1D Poincaré),
  sharpening to `(π² / 12) J₀²` for uniform `J ≡ J₀`, horizontally periodic `+ 2` gradient floor,
  and the explicit `W^{1,∞}` mushroom-eruption asymptotic sharpness ratio `2401 π² / 1115136`.
-/

@[expose] public section

noncomputable section

namespace PolymerGelSwelling

open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal RealInnerProductSpace BigOperators

private theorem neg_log_one_sub_gt {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) :
    u + u ^ 2 / 2 < -Real.log (1 - u) := by
  let f : ℝ → ℝ := fun s => -Real.log (1 - s) - s - (1 / 2 : ℝ) * s ^ 2
  have hderiv : ∀ t : ℝ, t < 1 → HasDerivAt f (t ^ 2 / (1 - t)) t := by
    intro t ht
    have h1t : 1 - t ≠ 0 := sub_ne_zero.mpr (ne_of_gt ht)
    have hd_sub : HasDerivAt (fun s : ℝ => 1 - s) (-1) t := (hasDerivAt_id' t).const_sub 1
    have hd_nlog : HasDerivAt (fun s : ℝ => -Real.log (1 - s)) (-((-1) / (1 - t))) t :=
      (hd_sub.log h1t).fun_neg
    have hd_sq : HasDerivAt (fun s : ℝ => (1 / 2 : ℝ) * s ^ 2)
        ((1 / 2 : ℝ) * ((2 : ℝ) * t ^ (2 - 1) * 1)) t :=
      ((hasDerivAt_id' t).fun_pow 2).const_mul (1 / 2 : ℝ)
    have hd := (hd_nlog.fun_sub (hasDerivAt_id' t)).fun_sub hd_sq
    have heq : -((-1) / (1 - t)) - 1 - (1 / 2 : ℝ) * ((2 : ℝ) * t ^ (2 - 1) * 1) =
        t ^ 2 / (1 - t) := by
      have h21 : (2 - 1 : ℕ) = 1 := rfl
      rw [h21, pow_one]
      field_simp
      ring
    rwa [heq] at hd
  have hcont : ContinuousOn f (Set.Icc 0 u) :=
    HasDerivAt.continuousOn fun t ht => hderiv t (lt_of_le_of_lt ht.2 hu1)
  have hmono : StrictMonoOn f (Set.Icc 0 u) := by
    refine strictMonoOn_of_hasDerivWithinAt_pos (f' := fun t => t ^ 2 / (1 - t)) (convex_Icc 0 u) hcont ?_ ?_
    · intro t ht
      rw [interior_Icc] at ht
      exact (hderiv t (lt_trans ht.2 hu1)).hasDerivWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      exact div_pos (sq_pos_of_pos ht.1) (sub_pos.mpr (lt_trans ht.2 hu1))
  have hlt : f 0 < f u := hmono ⟨le_rfl, hu0.le⟩ ⟨hu0.le, le_rfl⟩ hu0
  have hf0 : f 0 = 0 := by
    simp [f]
  rw [hf0] at hlt
  dsimp [f] at hlt
  linarith

private theorem neg_log_one_sub_lt_half {u : ℝ} (hu0 : 0 < u) (hu2 : u ≤ 1 / 2) :
    -Real.log (1 - u) < u + u ^ 2 / 2 + (2 / 3 : ℝ) * u ^ 3 := by
  let f : ℝ → ℝ := fun s => s + (1 / 2 : ℝ) * s ^ 2 + (2 / 3 : ℝ) * s ^ 3 + Real.log (1 - s)
  have hderiv : ∀ t : ℝ, t < 1 → HasDerivAt f (t ^ 2 * (1 - 2 * t) / (1 - t)) t := by
    intro t ht
    have h1t : 1 - t ≠ 0 := sub_ne_zero.mpr (ne_of_gt ht)
    have hd1 := hasDerivAt_id' t
    have hd2 := ((hasDerivAt_id' t).fun_pow 2).const_mul (1 / 2 : ℝ)
    have hd3 := ((hasDerivAt_id' t).fun_pow 3).const_mul (2 / 3 : ℝ)
    have hd4 := ((hasDerivAt_id' t).const_sub 1).log h1t
    have hd := ((hd1.fun_add hd2).fun_add hd3).fun_add hd4
    refine hd.congr_deriv ?_
    push_cast
    field_simp
    ring
  have hu1 : u < 1 := by linarith
  have hcont : ContinuousOn f (Set.Icc 0 u) :=
    HasDerivAt.continuousOn fun t ht => hderiv t (lt_of_le_of_lt ht.2 hu1)
  have hmono : StrictMonoOn f (Set.Icc 0 u) := by
    refine strictMonoOn_of_hasDerivWithinAt_pos (f' := fun t => t ^ 2 * (1 - 2 * t) / (1 - t))
      (convex_Icc 0 u) hcont ?_ ?_
    · intro t ht
      rw [interior_Icc] at ht
      exact (hderiv t (lt_trans ht.2 hu1)).hasDerivWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      have ht_half : t < 1 / 2 := lt_of_lt_of_le ht.2 hu2
      exact div_pos (mul_pos (sq_pos_of_pos ht.1) (by linarith)) (by linarith)
  have hlt : f 0 < f u := hmono ⟨le_rfl, hu0.le⟩ ⟨hu0.le, le_rfl⟩ hu0
  have hf0 : f 0 = 0 := by
    dsimp [f]
    rw [sub_zero, Real.log_one]
    ring
  rw [hf0] at hlt
  dsimp [f] at hlt
  linarith

private theorem one_sub_mul_log_one_sub_gt_cubic {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) :
    u ^ 2 / 2 + u ^ 3 / 6 < (1 - u) * Real.log (1 - u) + u := by
  let r : ℝ → ℝ := fun s => (1 - s) * Real.log (1 - s) + s - (1 / 2 : ℝ) * s ^ 2 - (1 / 6 : ℝ) * s ^ 3
  have hderiv : ∀ t : ℝ, t < 1 → HasDerivAt r (-Real.log (1 - t) - t - t ^ 2 / 2) t := by
    intro t ht
    have h1t : 1 - t ≠ 0 := sub_ne_zero.mpr (ne_of_gt ht)
    have hd_sub : HasDerivAt (fun s : ℝ => 1 - s) (-1) t := (hasDerivAt_id' t).const_sub 1
    have hd_prod := hd_sub.fun_mul (hd_sub.log h1t)
    have hd2 := ((hasDerivAt_id' t).fun_pow 2).const_mul (1 / 2 : ℝ)
    have hd3 := ((hasDerivAt_id' t).fun_pow 3).const_mul (1 / 6 : ℝ)
    have hd := ((hd_prod.fun_add (hasDerivAt_id' t)).fun_sub hd2).fun_sub hd3
    refine hd.congr_deriv ?_
    push_cast
    field_simp
    ring
  have hcont : ContinuousOn r (Set.Icc 0 u) :=
    HasDerivAt.continuousOn fun t ht => hderiv t (lt_of_le_of_lt ht.2 hu1)
  have hmono : StrictMonoOn r (Set.Icc 0 u) := by
    refine strictMonoOn_of_hasDerivWithinAt_pos (f' := fun t => -Real.log (1 - t) - t - t ^ 2 / 2)
      (convex_Icc 0 u) hcont ?_ ?_
    · intro t ht
      rw [interior_Icc] at ht
      exact (hderiv t (lt_trans ht.2 hu1)).hasDerivWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      have hgt := neg_log_one_sub_gt ht.1 (lt_trans ht.2 hu1)
      linarith
  have hlt : r 0 < r u := hmono ⟨le_rfl, hu0.le⟩ ⟨hu0.le, le_rfl⟩ hu0
  have hr0 : r 0 = 0 := by
    dsimp [r]
    rw [sub_zero, Real.log_one]
    ring
  rw [hr0] at hlt
  dsimp [r] at hlt
  linarith

private theorem j_sub_one_mul_log_gt_quad {J : ℝ} (hJ : 1 < J) :
    -1 + (1 / J) / 2 + (1 / J) ^ 2 / 6 < (J - 1) * Real.log (1 - 1 / J) := by
  have hJ0 : 0 < J := lt_trans zero_lt_one hJ
  have hJ_ne : J ≠ 0 := hJ0.ne'
  let u : ℝ := 1 / J
  have hu0 : 0 < u := one_div_pos.mpr hJ0
  have hu1 : u < 1 := (div_lt_one hJ0).mpr hJ
  have hcub := one_sub_mul_log_one_sub_gt_cubic hu0 hu1
  have hmul : J * (u ^ 2 / 2 + u ^ 3 / 6) < J * ((1 - u) * Real.log (1 - u) + u) :=
    mul_lt_mul_of_pos_left hcub hJ0
  have hL : J * (u ^ 2 / 2 + u ^ 3 / 6) = (1 / J) / 2 + (1 / J) ^ 2 / 6 := by
    dsimp [u]
    field_simp
  have hR : J * ((1 - u) * Real.log (1 - u) + u) = (J - 1) * Real.log (1 - 1 / J) + 1 := by
    dsimp [u]
    field_simp
  linarith

private theorem j_sub_one_mul_log_ge_neg_one {J : ℝ} (hJ : 1 < J) :
    -1 ≤ (J - 1) * Real.log (1 - 1 / J) := by
  have hJ0 : 0 < J := lt_trans zero_lt_one hJ
  have hJ_ne : J ≠ 0 := hJ0.ne'
  have hJm1 : 0 < J - 1 := sub_pos.mpr hJ
  have hJm1_ne : J - 1 ≠ 0 := hJm1.ne'
  have hinv : 1 - 1 / J = (J / (J - 1))⁻¹ := by
    field_simp
  have hlog : Real.log (1 - 1 / J) = -Real.log (J / (J - 1)) := by
    rw [hinv, Real.log_inv]
  have hle : Real.log (J / (J - 1)) ≤ J / (J - 1) - 1 :=
    Real.log_le_sub_one_of_pos (div_pos hJ0 hJm1)
  have hsub : J / (J - 1) - 1 = 1 / (J - 1) := by
    field_simp
    ring
  have hlog_ge : -(1 / (J - 1)) ≤ Real.log (1 - 1 / J) := by
    linarith
  have hmul : (J - 1) * (-(1 / (J - 1))) ≤ (J - 1) * Real.log (1 - 1 / J) :=
    mul_le_mul_of_nonneg_left hlog_ge hJm1.le
  have hcancel : (J - 1) * (-(1 / (J - 1))) = -1 := by
    field_simp
  linarith

private theorem flory_k_pos {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) :
    0 < u ^ 2 / (1 - u) + 2 * Real.log (1 - u) + 2 * u := by
  let k : ℝ → ℝ := fun s => s ^ 2 / (1 - s) + 2 * Real.log (1 - s) + 2 * s
  have hderiv : ∀ t : ℝ, t < 1 → HasDerivAt k (t ^ 2 / (1 - t) ^ 2) t := by
    intro t ht
    have h1t : 1 - t ≠ 0 := sub_ne_zero.mpr (ne_of_gt ht)
    have hd_num := (hasDerivAt_id' t).fun_pow 2
    have hd_den : HasDerivAt (fun s : ℝ => 1 - s) (-1) t := (hasDerivAt_id' t).const_sub 1
    have hd1 := hd_num.fun_div hd_den h1t
    have hd2 := (hd_den.log h1t).const_mul 2
    have hd3 := (hasDerivAt_id' t).const_mul 2
    have hd := (hd1.fun_add hd2).fun_add hd3
    refine hd.congr_deriv ?_
    push_cast
    field_simp
    ring
  have hcont : ContinuousOn k (Set.Icc 0 u) :=
    HasDerivAt.continuousOn fun t ht => hderiv t (lt_of_le_of_lt ht.2 hu1)
  have hmono : StrictMonoOn k (Set.Icc 0 u) := by
    refine strictMonoOn_of_hasDerivWithinAt_pos (f' := fun t => t ^ 2 / (1 - t) ^ 2)
      (convex_Icc 0 u) hcont ?_ ?_
    · intro t ht
      rw [interior_Icc] at ht
      exact (hderiv t (lt_trans ht.2 hu1)).hasDerivWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      exact div_pos (sq_pos_of_pos ht.1) (sq_pos_of_pos (sub_pos.mpr (lt_trans ht.2 hu1)))
  have hlt : k 0 < k u := hmono ⟨le_rfl, hu0.le⟩ ⟨hu0.le, le_rfl⟩ hu0
  have hk0 : k 0 = 0 := by
    dsimp [k]
    rw [sub_zero, Real.log_one]
    ring
  rw [hk0] at hlt
  simpa [k] using hlt

private theorem hasDerivAt_flory_h {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) :
    HasDerivAt (fun s : ℝ => (-Real.log (1 - s) - s) / s ^ 2)
      ((u ^ 2 / (1 - u) + 2 * Real.log (1 - u) + 2 * u) / u ^ 3) u := by
  have hu_ne : u ≠ 0 := hu0.ne'
  have hu2_ne : u ^ 2 ≠ 0 := pow_ne_zero 2 hu_ne
  have h1u : 1 - u ≠ 0 := sub_ne_zero.mpr (ne_of_gt hu1)
  have hd_sub : HasDerivAt (fun s : ℝ => 1 - s) (-1) u := (hasDerivAt_id' u).const_sub 1
  have hd_num := ((hd_sub.log h1u).fun_neg).fun_sub (hasDerivAt_id' u)
  have hd_den := (hasDerivAt_id' u).fun_pow 2
  have hd := hd_num.fun_div hd_den hu2_ne
  refine hd.congr_deriv ?_
  push_cast
  field_simp
  ring

private theorem strictMonoOn_flory_h :
    StrictMonoOn (fun s : ℝ => (-Real.log (1 - s) - s) / s ^ 2) (Set.Ioo 0 1) := by
  have hcont : ContinuousOn (fun s : ℝ => (-Real.log (1 - s) - s) / s ^ 2) (Set.Ioo 0 1) :=
    HasDerivAt.continuousOn fun u hu => hasDerivAt_flory_h hu.1 hu.2
  refine strictMonoOn_of_hasDerivWithinAt_pos
    (f' := fun u => (u ^ 2 / (1 - u) + 2 * Real.log (1 - u) + 2 * u) / u ^ 3)
    (convex_Ioo 0 1) hcont ?_ ?_
  · intro u hu
    rw [isOpen_Ioo.interior_eq] at hu
    exact (hasDerivAt_flory_h hu.1 hu.2).hasDerivWithinAt
  · intro u hu
    rw [isOpen_Ioo.interior_eq] at hu
    exact div_pos (flory_k_pos hu.1 hu.2) (pow_pos hu.1 3)

private theorem hasDerivAt_flory_phi (χ : ℝ) {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) :
    HasDerivAt (fun s : ℝ => (s⁻¹ - 1) * Real.log (1 - s) + χ * (1 - s))
      ((-Real.log (1 - u) - u) / u ^ 2 - χ) u := by
  have hu_ne : u ≠ 0 := hu0.ne'
  have h1u : 1 - u ≠ 0 := sub_ne_zero.mpr (ne_of_gt hu1)
  have hd_inv : HasDerivAt (fun s : ℝ => s⁻¹ - 1) (-(u ^ 2)⁻¹) u :=
    (hasDerivAt_inv hu_ne).sub_const 1
  have hd_sub : HasDerivAt (fun s : ℝ => 1 - s) (-1) u := (hasDerivAt_id' u).const_sub 1
  have hd_log : HasDerivAt (fun s : ℝ => Real.log (1 - s)) ((-1) / (1 - u)) u := hd_sub.log h1u
  have hd_chi : HasDerivAt (fun s : ℝ => χ * (1 - s)) (χ * (-1)) u := hd_sub.const_mul χ
  have hd := (hd_inv.fun_mul hd_log).fun_add hd_chi
  have heq : (-(u ^ 2)⁻¹) * Real.log (1 - u) + (u⁻¹ - 1) * ((-1) / (1 - u)) + χ * (-1) =
      (-Real.log (1 - u) - u) / u ^ 2 - χ := by
    field_simp
    ring
  rwa [heq] at hd

private theorem exists_flory_ustar {χ : ℝ} (hχ : (1 / 2 : ℝ) < χ) :
    ∃ ustar ∈ Set.Ioo (0 : ℝ) 1,
      (-Real.log (1 - ustar) - ustar) / ustar ^ 2 = χ ∧
      (∀ u ∈ Set.Ioo (0 : ℝ) 1,
        (ustar⁻¹ - 1) * Real.log (1 - ustar) + χ * (1 - ustar) ≤
          (u⁻¹ - 1) * Real.log (1 - u) + χ * (1 - u)) ∧
      StrictMonoOn (fun s : ℝ => (s⁻¹ - 1) * Real.log (1 - s) + χ * (1 - s))
        (Set.Ico ustar 1) := by
  let h : ℝ → ℝ := fun s => (-Real.log (1 - s) - s) / s ^ 2
  let φ : ℝ → ℝ := fun s => (s⁻¹ - 1) * Real.log (1 - s) + χ * (1 - s)
  let u_lo : ℝ := min (1 / 2 : ℝ) ((3 / 4 : ℝ) * (χ - 1 / 2))
  let u_hi : ℝ := 1 - Real.exp (-(χ + 2))
  have hu_lo_pos : 0 < u_lo := lt_min (by norm_num) (by linarith)
  have hu_lo_half : u_lo ≤ 1 / 2 := min_le_left _ _
  have hu_lo_bd : u_lo ≤ (3 / 4 : ℝ) * (χ - 1 / 2) := min_le_right _ _
  have hexp_ge : 3 < Real.exp (χ + 2) := by
    have h1 := Real.add_one_le_exp (χ + 2)
    linarith
  have hexp_pos : 0 < Real.exp (-(χ + 2)) := Real.exp_pos _
  have hexp_mul : Real.exp (-(χ + 2)) * Real.exp (χ + 2) = 1 := by
    rw [← Real.exp_add]
    simp
  have hexp_lt : Real.exp (-(χ + 2)) < 1 / 2 := by
    nlinarith
  have hu_hi_gt_half : 1 / 2 < u_hi := by
    dsimp [u_hi]
    linarith
  have hu_hi_lt_one : u_hi < 1 := by
    dsimp [u_hi]
    linarith
  have hu_lo_lt_hi : u_lo < u_hi := lt_of_le_of_lt hu_lo_half hu_hi_gt_half
  have hh_lo : h u_lo < χ := by
    have h1 := neg_log_one_sub_lt_half hu_lo_pos hu_lo_half
    have hsq : 0 < u_lo ^ 2 := sq_pos_of_pos hu_lo_pos
    have hnum : -Real.log (1 - u_lo) - u_lo < χ * u_lo ^ 2 := by
      nlinarith
    exact (div_lt_iff₀ hsq).mpr hnum
  have hh_hi : χ < h u_hi := by
    have h1uhi : 1 - u_hi = Real.exp (-(χ + 2)) := by
      dsimp [u_hi]
      ring
    have hlog_hi : Real.log (1 - u_hi) = -(χ + 2) := by
      rw [h1uhi, Real.log_exp]
    have hu_hi_pos : 0 < u_hi := lt_trans (by norm_num : (0 : ℝ) < 1 / 2) hu_hi_gt_half
    have hsq : 0 < u_hi ^ 2 := sq_pos_of_pos hu_hi_pos
    have hsq_lt : u_hi ^ 2 < 1 := by
      nlinarith
    have hnum : χ * u_hi ^ 2 < -Real.log (1 - u_hi) - u_hi := by
      rw [hlog_hi]
      nlinarith
    exact (lt_div_iff₀ hsq).mpr hnum
  have hIcc_sub : Set.Icc u_lo u_hi ⊆ Set.Ioo 0 1 := fun t ht =>
    ⟨lt_of_lt_of_le hu_lo_pos ht.1, lt_of_le_of_lt ht.2 hu_hi_lt_one⟩
  have h_cont : ContinuousOn h (Set.Icc u_lo u_hi) :=
    HasDerivAt.continuousOn fun t ht => hasDerivAt_flory_h (hIcc_sub ht).1 (hIcc_sub ht).2
  obtain ⟨ustar, hustar_sub, hustar_eq⟩ :=
    intermediate_value_Ioo hu_lo_lt_hi.le h_cont ⟨hh_lo, hh_hi⟩
  have hustar_mem : ustar ∈ Set.Ioo (0 : ℝ) 1 :=
    hIcc_sub (Set.Ioo_subset_Icc_self hustar_sub)
  have hφ_mono_right : StrictMonoOn φ (Set.Ico ustar 1) := by
    intro x hx y hy hxy
    have hsub : Set.Icc x y ⊆ Set.Ioo 0 1 := fun t ht =>
      ⟨lt_of_lt_of_le (lt_of_lt_of_le hustar_mem.1 hx.1) ht.1, lt_of_le_of_lt ht.2 hy.2⟩
    have hφ_cont : ContinuousOn φ (Set.Icc x y) :=
      HasDerivAt.continuousOn fun t ht => hasDerivAt_flory_phi χ (hsub ht).1 (hsub ht).2
    have hmono_xy : StrictMonoOn φ (Set.Icc x y) := by
      refine strictMonoOn_of_hasDerivWithinAt_pos
        (f' := fun t => (-Real.log (1 - t) - t) / t ^ 2 - χ) (convex_Icc x y) hφ_cont ?_ ?_
      · intro t ht
        rw [interior_Icc] at ht
        have ht_mem : t ∈ Set.Ioo 0 1 := hsub ⟨ht.1.le, ht.2.le⟩
        exact (hasDerivAt_flory_phi χ ht_mem.1 ht_mem.2).hasDerivWithinAt
      · intro t ht
        rw [interior_Icc] at ht
        have ht_gt : ustar < t := lt_of_le_of_lt hx.1 ht.1
        have ht_lt : t < 1 := lt_trans ht.2 hy.2
        have hlt : h ustar < h t :=
          strictMonoOn_flory_h hustar_mem ⟨lt_trans hustar_mem.1 ht_gt, ht_lt⟩ ht_gt
        dsimp [h] at hlt hustar_eq
        linarith
    exact hmono_xy ⟨le_rfl, hxy.le⟩ ⟨hxy.le, le_rfl⟩ hxy
  have hφ_left : ∀ u ∈ Set.Ioo 0 ustar, φ ustar < φ u := by
    intro u hu
    have hsub : Set.Icc u ustar ⊆ Set.Ioo 0 1 := fun t ht =>
      ⟨lt_of_lt_of_le hu.1 ht.1, lt_of_le_of_lt ht.2 hustar_mem.2⟩
    have hφ_cont : ContinuousOn φ (Set.Icc u ustar) :=
      HasDerivAt.continuousOn fun t ht => hasDerivAt_flory_phi χ (hsub ht).1 (hsub ht).2
    have hanti : StrictAntiOn φ (Set.Icc u ustar) := by
      refine strictAntiOn_of_hasDerivWithinAt_neg
        (f' := fun t => (-Real.log (1 - t) - t) / t ^ 2 - χ) (convex_Icc u ustar) hφ_cont ?_ ?_
      · intro t ht
        rw [interior_Icc] at ht
        exact (hasDerivAt_flory_phi χ (lt_trans hu.1 ht.1) (lt_trans ht.2 hustar_mem.2)).hasDerivWithinAt
      · intro t ht
        rw [interior_Icc] at ht
        have hlt : h t < h ustar :=
          strictMonoOn_flory_h ⟨lt_trans hu.1 ht.1, lt_trans ht.2 hustar_mem.2⟩ hustar_mem ht.2
        dsimp [h] at hlt hustar_eq
        linarith
    exact hanti ⟨le_rfl, hu.2.le⟩ ⟨hu.2.le, le_rfl⟩ hu.2
  have hφ_min : ∀ u ∈ Set.Ioo (0 : ℝ) 1, φ ustar ≤ φ u := by
    intro u hu
    rcases lt_trichotomy u ustar with h1 | rfl | h2
    · exact (hφ_left u ⟨hu.1, h1⟩).le
    · exact le_rfl
    · exact (hφ_mono_right ⟨le_rfl, hustar_mem.2⟩ ⟨h2.le, hu.2⟩ h2).le
  exact ⟨ustar, hustar_mem, hustar_eq, hφ_min, hφ_mono_right⟩

/-- Exact closed form of the elastic-free mixing work ceiling `W_mix^{max}(χ)` (Eq. `eq:thm2_Wmixmax`):
1. For `χ ≤ 1/2`: `W_mix^{max}(χ) = (kBT / v_s) * (1 - χ)` (and `W_mix(J; χ) > -(kBT / v_s)(1 - χ)` for all `J > 1`).
2. For `χ > 1/2`: there exists a unique `J_* > 1` satisfying `-log(1 - 1/J_*) - 1/J_* = χ / J_*²`,
   and `W_mix^{max}(χ) = -W_mix(J_*; χ)`.
3. For all `χ ≥ 0`: `W_mix^{max}(χ) ≤ kBT / v_s`. -/
theorem W_mix_max_formula {kBT v_s χ : ℝ} (hkBT : 0 < kBT) (hvs : 0 < v_s) :
    (χ ≤ (1 / 2 : ℝ) → W_mix_max kBT v_s χ = (kBT / v_s) * (1 - χ)) ∧
    ((1 / 2 : ℝ) < χ →
      ∃! Jstar : ℝ, 1 < Jstar ∧
        -Real.log (1 - 1 / Jstar) - 1 / Jstar = χ / Jstar ^ 2 ∧
        W_mix_max kBT v_s χ = -W_mix kBT v_s χ Jstar) ∧
    (0 ≤ χ → W_mix_max kBT v_s χ ≤ kBT / v_s) := by
  let c : ℝ := kBT / v_s
  have hc : 0 < c := div_pos hkBT hvs
  refine ⟨?_, ?_, ?_⟩
  · intro hχ
    have hsInf :
        sInf ((fun J => W_mix kBT v_s χ J) '' Set.Ioi (1 : ℝ)) = -c * (1 - χ) := by
      refine csInf_eq_of_forall_ge_of_forall_gt_exists_lt
        ⟨W_mix kBT v_s χ 2, 2, by norm_num, rfl⟩ ?_ ?_
      · rintro y ⟨J, hJ, rfl⟩
        have hJ1 : 1 < J := hJ
        have hJ0 : 0 < J := lt_trans zero_lt_one hJ1
        have hu0 : 0 < 1 / J := one_div_pos.mpr hJ0
        have hquad := j_sub_one_mul_log_gt_quad hJ1
        have hinner : -(1 - χ) ≤ (J - 1) * Real.log (1 - 1 / J) + χ * (1 - 1 / J) := by
          nlinarith
        have hmul := mul_le_mul_of_nonneg_left hinner hc.le
        unfold W_mix
        dsimp [c] at hmul
        linarith
      · intro w hw
        let ε : ℝ := w - (-c * (1 - χ))
        have hε : 0 < ε := by linarith
        have h1χ : 0 < 1 - χ := by linarith
        have hden : 0 < 2 * c * (1 - χ) := by positivity
        let u : ℝ := min (1 / 2 : ℝ) (ε / (2 * c * (1 - χ)))
        have hu0 : 0 < u := lt_min (by norm_num) (div_pos hε hden)
        have hu_ne : u ≠ 0 := hu0.ne'
        have hu1 : u < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
        have hu_bd : u ≤ ε / (2 * c * (1 - χ)) := min_le_right _ _
        let J : ℝ := 1 / u
        have hJ1 : 1 < J := (lt_div_iff₀ hu0).mpr (by linarith)
        have h1J : 1 / J = u := by
          dsimp [J]
          field_simp
        have hJm1 : J - 1 = (1 - u) / u := by
          dsimp [J]
          field_simp
        have hlog_le : Real.log (1 - u) ≤ -u := by
          have h1 := Real.log_le_sub_one_of_pos (by linarith : 0 < 1 - u)
          linarith
        have h1u_div : 0 < (1 - u) / u := div_pos (by linarith) hu0
        have hmul_le : ((1 - u) / u) * Real.log (1 - u) ≤ ((1 - u) / u) * (-u) :=
          mul_le_mul_of_nonneg_left hlog_le h1u_div.le
        have hsimp : ((1 - u) / u) * (-u) = -1 + u := by
          field_simp
          ring
        have hW_le : W_mix kBT v_s χ J ≤ -c * (1 - χ) + c * (1 - χ) * u := by
          unfold W_mix
          rw [h1J, hJm1]
          have hinner : ((1 - u) / u) * Real.log (1 - u) + χ * (1 - u) ≤
              -(1 - χ) + (1 - χ) * u := by
            linarith
          have hm := mul_le_mul_of_nonneg_left hinner hc.le
          dsimp [c] at hm ⊢
          linarith
        have hcu_le : c * (1 - χ) * u ≤ ε / 2 := by
          have hc_ne : c ≠ 0 := hc.ne'
          have h1χ_ne : 1 - χ ≠ 0 := h1χ.ne'
          have hm := mul_le_mul_of_nonneg_left hu_bd (mul_pos hc h1χ).le
          have hcancel : c * (1 - χ) * (ε / (2 * c * (1 - χ))) = ε / 2 := by
            field_simp
          linarith
        exact ⟨W_mix kBT v_s χ J, ⟨J, hJ1, rfl⟩, by linarith⟩
    unfold W_mix_max
    rw [hsInf]
    dsimp [c]
    ring
  · intro hχ
    obtain ⟨ustar, hustar_mem, hustar_eq, hustar_min, _⟩ := exists_flory_ustar hχ
    have hustar_ne : ustar ≠ 0 := hustar_mem.1.ne'
    let Jstar : ℝ := 1 / ustar
    have hJstar1 : 1 < Jstar := (lt_div_iff₀ hustar_mem.1).mpr (by linarith [hustar_mem.2])
    have h1Jstar : 1 / Jstar = ustar := by
      dsimp [Jstar]
      field_simp
    have hJstar_eq : -Real.log (1 - 1 / Jstar) - 1 / Jstar = χ / Jstar ^ 2 := by
      rw [h1Jstar]
      dsimp [Jstar]
      have h1 : -Real.log (1 - ustar) - ustar = χ * ustar ^ 2 := by
        have h2 := hustar_eq
        field_simp at h2
        linarith
      rw [h1]
      field_simp
    have hW_rewrite : ∀ J : ℝ, 1 < J →
        W_mix kBT v_s χ J =
          c * (((1 / J)⁻¹ - 1) * Real.log (1 - 1 / J) + χ * (1 - 1 / J)) := by
      intro J hJ
      have hJ_ne : J ≠ 0 := (lt_trans zero_lt_one hJ).ne'
      unfold W_mix
      dsimp [c]
      field_simp
    have hW_min : ∀ J : ℝ, 1 < J → W_mix kBT v_s χ Jstar ≤ W_mix kBT v_s χ J := by
      intro J hJ
      have hJ0 : 0 < J := lt_trans zero_lt_one hJ
      have hu_mem : 1 / J ∈ Set.Ioo (0 : ℝ) 1 := ⟨one_div_pos.mpr hJ0, (div_lt_one hJ0).mpr hJ⟩
      rw [hW_rewrite Jstar hJstar1, hW_rewrite J hJ, h1Jstar]
      exact mul_le_mul_of_nonneg_left (hustar_min (1 / J) hu_mem) hc.le
    have hsInf :
        sInf ((fun J => W_mix kBT v_s χ J) '' Set.Ioi (1 : ℝ)) = W_mix kBT v_s χ Jstar := by
      apply le_antisymm
      · refine csInf_le ⟨W_mix kBT v_s χ Jstar, ?_⟩ ⟨Jstar, hJstar1, rfl⟩
        rintro _ ⟨J, hJ, rfl⟩
        exact hW_min J hJ
      · refine le_csInf ⟨W_mix kBT v_s χ Jstar, Jstar, hJstar1, rfl⟩ ?_
        rintro _ ⟨J, hJ, rfl⟩
        exact hW_min J hJ
    have hJstar_max : W_mix_max kBT v_s χ = -W_mix kBT v_s χ Jstar := by
      unfold W_mix_max
      rw [hsInf]
    refine ⟨Jstar, ⟨hJstar1, hJstar_eq, hJstar_max⟩, ?_⟩
    rintro J₁ ⟨hJ₁_gt, hJ₁_eq, _⟩
    have hJ₁0 : 0 < J₁ := lt_trans zero_lt_one hJ₁_gt
    have hJ₁_ne : J₁ ≠ 0 := hJ₁0.ne'
    let u₁ : ℝ := 1 / J₁
    have hu₁_mem : u₁ ∈ Set.Ioo (0 : ℝ) 1 :=
      ⟨one_div_pos.mpr hJ₁0, (div_lt_one hJ₁0).mpr hJ₁_gt⟩
    have hu₁_eq : (-Real.log (1 - u₁) - u₁) / u₁ ^ 2 = χ := by
      dsimp [u₁]
      rw [hJ₁_eq]
      field_simp
    have hu_eq : u₁ = ustar :=
      strictMonoOn_flory_h.injOn hu₁_mem hustar_mem (hu₁_eq.trans hustar_eq.symm)
    dsimp [u₁, Jstar] at hu_eq ⊢
    field_simp at hu_eq ⊢
    linarith
  · intro hχ
    have hlb : -c ≤ sInf ((fun J => W_mix kBT v_s χ J) '' Set.Ioi (1 : ℝ)) := by
      refine le_csInf ⟨W_mix kBT v_s χ 2, 2, by norm_num, rfl⟩ ?_
      rintro _ ⟨J, hJ, rfl⟩
      have hJ1 : 1 < J := hJ
      have hJ0 : 0 < J := lt_trans zero_lt_one hJ1
      have h1 : -1 ≤ (J - 1) * Real.log (1 - 1 / J) := j_sub_one_mul_log_ge_neg_one hJ1
      have h2 : 0 ≤ χ * (1 - 1 / J) :=
        mul_nonneg hχ (sub_nonneg.mpr ((div_lt_one hJ0).mpr hJ1).le)
      have hinner : -1 ≤ (J - 1) * Real.log (1 - 1 / J) + χ * (1 - 1 / J) := by linarith
      have hm := mul_le_mul_of_nonneg_left hinner hc.le
      unfold W_mix
      dsimp [c] at hm ⊢
      linarith
    unfold W_mix_max
    dsimp [c] at hlb
    linarith

private theorem setIntegral_pos_of_ae_pos {Ω₀ : Set E3} (hΩ_pos : 0 < volReal Ω₀)
    {f : E3 → ℝ} (hf_int : IntegrableOn f Ω₀ volume)
    (hf_pos : ∀ᵐ x ∂(volume.restrict Ω₀), 0 < f x) :
    0 < ∫ x in Ω₀, f x := by
  have hf_nonneg : 0 ≤ᵐ[volume.restrict Ω₀] f := hf_pos.mono fun _ hx => le_of_lt hx
  rw [integral_pos_iff_support_of_nonneg_ae hf_nonneg hf_int]
  have hne : ∀ᵐ x ∂(volume.restrict Ω₀), f x ≠ 0 := hf_pos.mono fun _ hx => ne_of_gt hx
  have hcompl : (volume.restrict Ω₀) { x | ¬ f x ≠ 0 } = 0 := ae_iff.mp hne
  have hsupp_compl : { x | ¬ f x ≠ 0 } = (Function.support f)ᶜ := by
    ext x
    simp [Function.mem_support]
  rw [hsupp_compl] at hcompl
  have hΩ_ne : volume Ω₀ ≠ 0 := by
    intro h0
    unfold volReal at hΩ_pos
    simp [h0] at hΩ_pos
  have hΩ_meas_pos : 0 < volume Ω₀ := pos_iff_ne_zero.mpr hΩ_ne
  have huniv : volume Ω₀ ≤ (volume.restrict Ω₀) (Function.support f) := by
    calc
      volume Ω₀ = (volume.restrict Ω₀) Set.univ := (Measure.restrict_apply_univ Ω₀).symm
      _ = (volume.restrict Ω₀) (Function.support f ∪ (Function.support f)ᶜ) := by
        rw [Set.union_compl_self]
      _ ≤ (volume.restrict Ω₀) (Function.support f) + (volume.restrict Ω₀) (Function.support f)ᶜ :=
        measure_union_le _ _
      _ = (volume.restrict Ω₀) (Function.support f) := by rw [hcompl, add_zero]
  exact lt_of_lt_of_le hΩ_meas_pos huniv

private theorem W_mix_lower_bound_abs {kBT v_s : ℝ} (hkBT : 0 < kBT) (hvs : 0 < v_s)
    (χ : ℝ) {J : ℝ} (hJ : 1 < J) :
    -(kBT / v_s) * (1 + |χ|) ≤ W_mix kBT v_s χ J := by
  have hc : 0 < kBT / v_s := div_pos hkBT hvs
  have hJ0 : 0 < J := lt_trans zero_lt_one hJ
  have h1 : -1 ≤ (J - 1) * Real.log (1 - 1 / J) := j_sub_one_mul_log_ge_neg_one hJ
  have hu_pos : 0 < 1 - 1 / J := sub_pos.mpr ((div_lt_one hJ0).mpr hJ)
  have hu_lt : 1 - 1 / J < 1 := by
    have hinv : 0 < 1 / J := one_div_pos.mpr hJ0
    linarith
  have hχ_ge : -|χ| ≤ χ := neg_abs_le χ
  have h2 : -|χ| ≤ χ * (1 - 1 / J) := by
    have hm : -|χ| * (1 - 1 / J) ≤ χ * (1 - 1 / J) :=
      mul_le_mul_of_nonneg_right hχ_ge hu_pos.le
    have h_abs : 0 ≤ |χ| := abs_nonneg χ
    nlinarith
  have hinner : -(1 + |χ|) ≤ (J - 1) * Real.log (1 - 1 / J) + χ * (1 - 1 / J) := by linarith
  have hm := mul_le_mul_of_nonneg_left hinner hc.le
  unfold W_mix
  linarith

private theorem Psi_iso_bddBelow {kBT v_s G α f_ion μ : ℝ}
    (hkBT : 0 < kBT) (hvs : 0 < v_s) (hG : 0 < G) (hα : 0 ≤ α) (hfion : 0 ≤ f_ion) (hμ : μ ≤ 0)
    (χ : ℝ) :
    BddBelow ((fun J => Psi_iso kBT v_s G χ α f_ion μ J) '' Set.Ioi (1 : ℝ)) := by
  let A : ℝ := (3 / 2 : ℝ) * G
  let B : ℝ := G * α + (kBT / v_s) * f_ion + 1
  have hA : 0 < A := by dsimp [A]; linarith
  have hB : 0 < B := by
    have hc : 0 < kBT / v_s := div_pos hkBT hvs
    dsimp [B]
    positivity
  let c : ℝ := (3 / 2 : ℝ) * B / A
  have hc : 0 < c := div_pos (by positivity) hA
  refine ⟨-(3 / 2 : ℝ) * B * (Real.log c - 1) - (3 / 2 : ℝ) * G - (kBT / v_s) * (1 + |χ|), ?_⟩
  rintro _ ⟨J, hJ, rfl⟩
  have hJ1 : 1 < J := hJ
  have hJ0 : 0 < J := lt_trans zero_lt_one hJ1
  have hlogJ_pos : 0 < Real.log J := Real.log_pos hJ1
  have ht_pos : 0 < J ^ ((2 : ℝ) / 3) := Real.rpow_pos_of_pos hJ0 _
  have hlog_t : Real.log (J ^ ((2 : ℝ) / 3)) = ((2 : ℝ) / 3) * Real.log J :=
    Real.log_rpow hJ0 ((2 : ℝ) / 3)
  have hlog_div : Real.log (J ^ ((2 : ℝ) / 3) / c) ≤ J ^ ((2 : ℝ) / 3) / c - 1 :=
    Real.log_le_sub_one_of_pos (div_pos ht_pos hc)
  rw [Real.log_div ht_pos.ne' hc.ne'] at hlog_div
  have hBlog : B * Real.log J ≤ (3 / 2 : ℝ) * B * (Real.log c - 1) + A * J ^ ((2 : ℝ) / 3) := by
    have h1 : Real.log J = (3 / 2 : ℝ) * Real.log (J ^ ((2 : ℝ) / 3)) := by linarith
    have hm : (3 / 2 : ℝ) * B * Real.log (J ^ ((2 : ℝ) / 3)) ≤
        (3 / 2 : ℝ) * B * (Real.log c + J ^ ((2 : ℝ) / 3) / c - 1) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have hc_eq : (3 / 2 : ℝ) * B / c = A := by
      dsimp [c]
      have hA_ne : A ≠ 0 := hA.ne'
      have hB_ne : B ≠ 0 := hB.ne'
      field_simp
    have h_exp : (3 / 2 : ℝ) * B * (Real.log c + J ^ ((2 : ℝ) / 3) / c - 1) =
        (3 / 2 : ℝ) * B * (Real.log c - 1) + ((3 / 2 : ℝ) * B / c) * J ^ ((2 : ℝ) / 3) := by
      ring
    rw [h_exp, hc_eq] at hm
    nlinarith
  have h_coeff_le : (G * α + (kBT / v_s) * f_ion) * Real.log J ≤ B * Real.log J := by
    dsimp [B]
    nlinarith
  have hW : -(kBT / v_s) * (1 + |χ|) ≤ W_mix kBT v_s χ J :=
    W_mix_lower_bound_abs hkBT hvs χ hJ1
  have hmu_term : 0 ≤ -(μ / v_s) * (J - 1) := by
    have h1 : μ / v_s ≤ 0 := div_nonpos_of_nonpos_of_nonneg hμ hvs.le
    have h2 : 0 < J - 1 := sub_pos.mpr hJ1
    nlinarith
  unfold Psi_iso
  dsimp [A] at hBlog
  linarith

private theorem elastic_lower_bound {G α J : ℝ} (hG : 0 ≤ G) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hJ : 1 < J) :
    (3 / 2 : ℝ) * G * (J ^ ((1 : ℝ) / 3) - 1) ^ 2 ≤
      (G / 2) * (3 * J ^ ((2 : ℝ) / 3) - 3 - 2 * α * Real.log J) := by
  have _ := hα0
  have hJ0 : 0 < J := lt_trans zero_lt_one hJ
  let r : ℝ := J ^ ((1 : ℝ) / 3)
  have hr1 : 1 < r := Real.one_lt_rpow hJ (by norm_num)
  have hr0 : 0 < r := lt_trans zero_lt_one hr1
  have hr2 : r ^ 2 = J ^ ((2 : ℝ) / 3) := by
    dsimp [r]
    rw [← Real.rpow_natCast (J ^ ((1 : ℝ) / 3)) 2, ← Real.rpow_mul hJ0.le]
    norm_num
  have hlog_r : Real.log r = ((1 : ℝ) / 3) * Real.log J :=
    Real.log_rpow hJ0 ((1 : ℝ) / 3)
  have hlogJ_pos : 0 < Real.log J := Real.log_pos hJ
  have hlog_le : Real.log r ≤ r - 1 := Real.log_le_sub_one_of_pos hr0
  have hinner : 3 * (r - 1) ^ 2 ≤ 3 * J ^ ((2 : ℝ) / 3) - 3 - 2 * α * Real.log J := by
    rw [← hr2]
    nlinarith
  have hm := mul_le_mul_of_nonneg_left hinner (by linarith : 0 ≤ G / 2)
  dsimp [r] at hm
  linarith

private theorem neg_Psi_iso_min_lt_W_mix_max {kBT v_s G α : ℝ}
    (hkBT : 0 < kBT) (hvs : 0 < v_s) (hG : 0 < G) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (χ : ℝ) :
    -Psi_iso_min kBT v_s G χ α 0 0 < W_mix_max kBT v_s χ := by
  have hc : 0 < kBT / v_s := div_pos hkBT hvs
  rcases le_or_gt χ (1 / 2 : ℝ) with hχ | hχ
  · have hWmax : W_mix_max kBT v_s χ = (kBT / v_s) * (1 - χ) :=
      (W_mix_max_formula hkBT hvs).1 hχ
    let δ₁ : ℝ := (kBT / v_s) / 24
    let r₂ : ℝ := (2 : ℝ) ^ ((1 : ℝ) / 3)
    have hr₂ : 1 < r₂ := Real.one_lt_rpow (by norm_num) (by norm_num)
    let δ₂ : ℝ := (3 / 2 : ℝ) * G * (r₂ - 1) ^ 2
    let δ₀ : ℝ := min δ₁ δ₂
    have hδ₁ : 0 < δ₁ := div_pos hc (by norm_num)
    have hδ₂ : 0 < δ₂ := mul_pos (by positivity) (sq_pos_of_pos (by linarith))
    have hδ₀ : 0 < δ₀ := lt_min hδ₁ hδ₂
    have hlb : -W_mix_max kBT v_s χ + δ₀ ≤ Psi_iso_min kBT v_s G χ α 0 0 := by
      unfold Psi_iso_min
      refine le_csInf ⟨Psi_iso kBT v_s G χ α 0 0 2, 2, by norm_num, rfl⟩ ?_
      rintro _ ⟨J, hJ, rfl⟩
      have hJ1 : 1 < J := hJ
      have hJ0 : 0 < J := lt_trans zero_lt_one hJ1
      have hEl := elastic_lower_bound hG.le hα0 hα1 hJ1
      have hquad := j_sub_one_mul_log_gt_quad hJ1
      have hu_pos : 0 < 1 / J := one_div_pos.mpr hJ0
      rcases le_or_gt J 2 with hJ2 | hJ2
      · have hu_half : (1 / 2 : ℝ) ≤ 1 / J := by
          have hm : (1 / J) * J ≤ (1 / J) * 2 := mul_le_mul_of_nonneg_left hJ2 hu_pos.le
          have h1 : (1 / J) * J = 1 := one_div_mul_cancel hJ0.ne'
          linarith
        have hW_gap : -(kBT / v_s) * (1 - χ) + δ₁ ≤ W_mix kBT v_s χ J := by
          have hsq : (1 / 4 : ℝ) ≤ (1 / J) ^ 2 := by nlinarith
          have hinner : -(1 - χ) + (1 / 24 : ℝ) ≤
              (J - 1) * Real.log (1 - 1 / J) + χ * (1 - 1 / J) := by
            nlinarith
          have hm := mul_le_mul_of_nonneg_left hinner hc.le
          unfold W_mix
          dsimp [δ₁]
          linarith
        have hEl_nn : 0 ≤ (G / 2) * (3 * J ^ ((2 : ℝ) / 3) - 3 - 2 * α * Real.log J) :=
          le_trans (by positivity) hEl
        have hδ_le : δ₀ ≤ δ₁ := min_le_left _ _
        change -W_mix_max kBT v_s χ + δ₀ ≤ Psi_iso kBT v_s G χ α 0 0 J
        unfold Psi_iso
        rw [hWmax]
        simp only [mul_zero, zero_mul, zero_div, sub_zero]
        linarith
      · have hr_le : r₂ ≤ J ^ ((1 : ℝ) / 3) :=
          Real.rpow_le_rpow (by norm_num) hJ2.le (by norm_num)
        have hsq : (r₂ - 1) ^ 2 ≤ (J ^ ((1 : ℝ) / 3) - 1) ^ 2 := by nlinarith
        have hEl_gap : δ₂ ≤ (G / 2) * (3 * J ^ ((2 : ℝ) / 3) - 3 - 2 * α * Real.log J) := by
          have hm := mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ (3 / 2 : ℝ) * G)
          dsimp [δ₂]
          linarith
        have hW_ge : -(kBT / v_s) * (1 - χ) ≤ W_mix kBT v_s χ J := by
          have hsq0 : 0 ≤ (1 / J) ^ 2 := sq_nonneg _
          have hinner : -(1 - χ) ≤ (J - 1) * Real.log (1 - 1 / J) + χ * (1 - 1 / J) := by
            nlinarith
          have hm := mul_le_mul_of_nonneg_left hinner hc.le
          unfold W_mix
          linarith
        have hδ_le : δ₀ ≤ δ₂ := min_le_right _ _
        change -W_mix_max kBT v_s χ + δ₀ ≤ Psi_iso kBT v_s G χ α 0 0 J
        unfold Psi_iso
        rw [hWmax]
        simp only [mul_zero, zero_mul, zero_div, sub_zero]
        linarith
    linarith
  · obtain ⟨ustar, hustar_mem, _, hustar_min, hustar_mono⟩ := exists_flory_ustar hχ
    let φ : ℝ → ℝ := fun s => (s⁻¹ - 1) * Real.log (1 - s) + χ * (1 - s)
    have hW_phi : ∀ J : ℝ, 1 < J → W_mix kBT v_s χ J = (kBT / v_s) * φ (1 / J) := by
      intro J hJ
      have hJ_ne : J ≠ 0 := (lt_trans zero_lt_one hJ).ne'
      unfold W_mix
      dsimp [φ]
      field_simp
    let Jstar : ℝ := 1 / ustar
    have hJstar1 : 1 < Jstar := (lt_div_iff₀ hustar_mem.1).mpr (by linarith [hustar_mem.2])
    have h1Jstar : 1 / Jstar = ustar := by
      dsimp [Jstar]
      have hu_ne : ustar ≠ 0 := hustar_mem.1.ne'
      field_simp
    have hW_min : ∀ J : ℝ, 1 < J → W_mix kBT v_s χ Jstar ≤ W_mix kBT v_s χ J := by
      intro J hJ
      have hJ0 : 0 < J := lt_trans zero_lt_one hJ
      have hu_mem : 1 / J ∈ Set.Ioo (0 : ℝ) 1 := ⟨one_div_pos.mpr hJ0, (div_lt_one hJ0).mpr hJ⟩
      rw [hW_phi Jstar hJstar1, hW_phi J hJ, h1Jstar]
      exact mul_le_mul_of_nonneg_left (hustar_min (1 / J) hu_mem) hc.le
    have hsInf_W :
        sInf ((fun J => W_mix kBT v_s χ J) '' Set.Ioi (1 : ℝ)) = W_mix kBT v_s χ Jstar := by
      apply le_antisymm
      · refine csInf_le ⟨W_mix kBT v_s χ Jstar, ?_⟩ ⟨Jstar, hJstar1, rfl⟩
        rintro _ ⟨J, hJ, rfl⟩
        exact hW_min J hJ
      · refine le_csInf ⟨W_mix kBT v_s χ Jstar, Jstar, hJstar1, rfl⟩ ?_
        rintro _ ⟨J, hJ, rfl⟩
        exact hW_min J hJ
    have hWmax : -W_mix_max kBT v_s χ = W_mix kBT v_s χ Jstar := by
      unfold W_mix_max
      rw [hsInf_W, neg_neg]
    let umid : ℝ := (ustar + 1) / 2
    have humid_gt : ustar < umid := by dsimp [umid]; linarith [hustar_mem.2]
    have humid_lt : umid < 1 := by dsimp [umid]; linarith [hustar_mem.2]
    have humid_pos : 0 < umid := lt_trans hustar_mem.1 humid_gt
    let Jmid : ℝ := 1 / umid
    have hJmid1 : 1 < Jmid := (lt_div_iff₀ humid_pos).mpr (by linarith)
    have h1Jmid : 1 / Jmid = umid := by
      dsimp [Jmid]
      have hm_ne : umid ≠ 0 := humid_pos.ne'
      field_simp
    have hφ_lt : φ ustar < φ umid :=
      hustar_mono ⟨le_rfl, hustar_mem.2⟩ ⟨humid_gt.le, humid_lt⟩ humid_gt
    have hWmid_gt : W_mix kBT v_s χ Jstar < W_mix kBT v_s χ Jmid := by
      rw [hW_phi Jstar hJstar1, hW_phi Jmid hJmid1, h1Jstar, h1Jmid]
      exact mul_lt_mul_of_pos_left hφ_lt hc
    let δ₁ : ℝ := W_mix kBT v_s χ Jmid - W_mix kBT v_s χ Jstar
    let r_mid : ℝ := Jmid ^ ((1 : ℝ) / 3)
    have hr_mid : 1 < r_mid := Real.one_lt_rpow hJmid1 (by norm_num)
    let δ₂ : ℝ := (3 / 2 : ℝ) * G * (r_mid - 1) ^ 2
    let δ₀ : ℝ := min δ₁ δ₂
    have hδ₁ : 0 < δ₁ := sub_pos.mpr hWmid_gt
    have hδ₂ : 0 < δ₂ := mul_pos (by positivity) (sq_pos_of_pos (by linarith))
    have hδ₀ : 0 < δ₀ := lt_min hδ₁ hδ₂
    have hlb : -W_mix_max kBT v_s χ + δ₀ ≤ Psi_iso_min kBT v_s G χ α 0 0 := by
      unfold Psi_iso_min
      refine le_csInf ⟨Psi_iso kBT v_s G χ α 0 0 2, 2, by norm_num, rfl⟩ ?_
      rintro _ ⟨J, hJ, rfl⟩
      have hJ1 : 1 < J := hJ
      have hJ0 : 0 < J := lt_trans zero_lt_one hJ1
      have hEl := elastic_lower_bound hG.le hα0 hα1 hJ1
      rcases le_or_gt J Jmid with hJ_le | hJ_gt
      · have hu_lt1 : 1 / J < 1 := (div_lt_one hJ0).mpr hJ1
        have humid_le : umid ≤ 1 / J := by
          have hpos : 0 < (1 / J) * umid := mul_pos (one_div_pos.mpr hJ0) humid_pos
          have hm : ((1 / J) * umid) * J ≤ ((1 / J) * umid) * Jmid :=
            mul_le_mul_of_nonneg_left hJ_le hpos.le
          have hL : ((1 / J) * umid) * J = umid := by
            have hJ_ne : J ≠ 0 := hJ0.ne'
            field_simp
          have hR : ((1 / J) * umid) * Jmid = 1 / J := by
            dsimp [Jmid]
            have hm_ne : umid ≠ 0 := humid_pos.ne'
            field_simp
          linarith
        have hφ_ge : φ umid ≤ φ (1 / J) := by
          rcases eq_or_lt_of_le humid_le with heq | hlt
          · rw [heq]
          · exact (hustar_mono ⟨humid_gt.le, humid_lt⟩ ⟨(lt_trans humid_gt hlt).le, hu_lt1⟩ hlt).le
        have hW_ge_mid : W_mix kBT v_s χ Jmid ≤ W_mix kBT v_s χ J := by
          rw [hW_phi Jmid hJmid1, hW_phi J hJ1, h1Jmid]
          exact mul_le_mul_of_nonneg_left hφ_ge hc.le
        have hEl_nn : 0 ≤ (G / 2) * (3 * J ^ ((2 : ℝ) / 3) - 3 - 2 * α * Real.log J) :=
          le_trans (by positivity) hEl
        have hδ_le : δ₀ ≤ δ₁ := min_le_left _ _
        change -W_mix_max kBT v_s χ + δ₀ ≤ Psi_iso kBT v_s G χ α 0 0 J
        unfold Psi_iso
        rw [hWmax]
        dsimp [δ₁] at hδ_le
        simp only [mul_zero, zero_mul, zero_div, sub_zero]
        linarith
      · have hr_le : r_mid ≤ J ^ ((1 : ℝ) / 3) :=
          Real.rpow_le_rpow (lt_trans zero_lt_one hJmid1).le hJ_gt.le (by norm_num)
        have hsq : (r_mid - 1) ^ 2 ≤ (J ^ ((1 : ℝ) / 3) - 1) ^ 2 := by nlinarith
        have hEl_gap : δ₂ ≤ (G / 2) * (3 * J ^ ((2 : ℝ) / 3) - 3 - 2 * α * Real.log J) := by
          have hm := mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ (3 / 2 : ℝ) * G)
          dsimp [δ₂]
          linarith
        have hW_ge : W_mix kBT v_s χ Jstar ≤ W_mix kBT v_s χ J := hW_min J hJ1
        have hδ_le : δ₀ ≤ δ₂ := min_le_right _ _
        change -W_mix_max kBT v_s χ + δ₀ ≤ Psi_iso kBT v_s G χ α 0 0 J
        unfold Psi_iso
        rw [hWmax]
        simp only [mul_zero, zero_mul, zero_div, sub_zero]
        linarith
    linarith

/-- Theorem 2(1) (`thm:actuation`, Part 1, Eqs. `eq:thm2_budget` & `eq:thm2_ceiling`):
1. Exact 4-way energy budget `W_out = Ω₀_val - Ω₁_val - D_visc ≤ Ω₀_val - ∫ Ψ_iso* - E_dist[F₁] - D_visc`.
2. Dry-to-swollen pure-solvent stroke (`Ω₀_val = 0`, `μ = 0`, `f_ion = 0`, `0 ≤ α ≤ 1`, `D_visc ≥ 0`):
   `W_out / V₀ ≤ -⟨Ψ_iso*(0; G, χ)⟩ < ⟨W_mix^{max}(χ)⟩`, and if `χ ≤ 1/2` a.e. then
   `W_out / V₀ < (kBT / v_s) * (1 - ⟨χ⟩)`. -/
theorem theorem_2_part1
    {Ω₀ : Set E3} (hΩ_meas : MeasurableSet Ω₀) (hΩ_pos : 0 < volReal Ω₀) (hΩ_fin : volume Ω₀ ≠ ⊤)
    {kBT v_s G_min G_max χ_bound α f_ion μ : ℝ}
    (hkBT : 0 < kBT) (hvs : 0 < v_s) (hGmin : 0 < G_min) (hGmax : G_min ≤ G_max)
    (hχb : 0 ≤ χ_bound) (hα : 0 ≤ α) (hfion : 0 ≤ f_ion) (hμ : μ ≤ 0)
    {G χ : E3 → ℝ}
    (hG_meas : AEStronglyMeasurable G (volume.restrict Ω₀))
    (hχ_meas : AEStronglyMeasurable χ (volume.restrict Ω₀))
    (hG_bd : ∀ᵐ x ∂(volume.restrict Ω₀), G_min ≤ G x ∧ G x ≤ G_max)
    (hχ_bd : ∀ᵐ x ∂(volume.restrict Ω₀), |χ x| ≤ χ_bound)
    {F₁ : E3 → M3}
    (hJ₁ : ∀ᵐ x ∂(volume.restrict Ω₀), 1 < (F₁ x).det)
    (hD₁_int : IntegrableOn (fun x => G x * D_iso (F₁ x)) Ω₀ volume)
    (hPsi₁_int : IntegrableOn (fun x => Psi_iso kBT v_s (G x) (χ x) α f_ion μ (F₁ x).det) Ω₀ volume)
    {Ω₀_val W_out D_visc : ℝ}
    (hDvisc : 0 ≤ D_visc)
    (hbal : Omega_FR Ω₀ kBT v_s α f_ion μ G χ F₁ + W_out + D_visc = Ω₀_val) :
    W_out ≤ Ω₀_val - (∫ x in Ω₀, Psi_iso_min kBT v_s (G x) (χ x) α f_ion μ)
        - E_dist Ω₀ G F₁ - D_visc ∧
    (Ω₀_val = 0 → μ = 0 → f_ion = 0 → α ≤ 1 →
      W_out / volReal Ω₀ ≤ -volAvg Ω₀ (fun x => Psi_iso_min kBT v_s (G x) (χ x) α 0 0) ∧
      -volAvg Ω₀ (fun x => Psi_iso_min kBT v_s (G x) (χ x) α 0 0) <
        volAvg Ω₀ (fun x => W_mix_max kBT v_s (χ x)) ∧
      ((∀ᵐ x ∂(volume.restrict Ω₀), χ x ≤ (1 / 2 : ℝ)) →
        W_out / volReal Ω₀ < (kBT / v_s) * (1 - volAvg Ω₀ χ))) := by
  let _ := hΩ_meas
  have hPsiMin_int : IntegrableOn (fun x => Psi_iso_min kBT v_s (G x) (χ x) α f_ion μ) Ω₀ volume :=
    Psi_iso_min_integrableOn hΩ_fin hkBT hvs hGmin hGmax hχb hα hfion hμ hG_meas hχ_meas hG_bd hχ_bd
  have hOmega_split :
      Omega_FR Ω₀ kBT v_s α f_ion μ G χ F₁ =
        E_dist Ω₀ G F₁ +
          ∫ x in Ω₀, Psi_iso kBT v_s (G x) (χ x) α f_ion μ (F₁ x).det := by
    unfold Omega_FR E_dist
    have hfun :
        (fun x => W_FR kBT v_s (G x) (χ x) α f_ion (F₁ x) - (μ / v_s) * ((F₁ x).det - 1)) =
        (fun x => (1 / 2 : ℝ) * (G x * D_iso (F₁ x)) +
          Psi_iso kBT v_s (G x) (χ x) α f_ion μ (F₁ x).det) := by
      ext x
      rw [W_FR_eq_dist_add_Psi_iso]
      ring
    rw [hfun, integral_add (hD₁_int.const_mul (1 / 2 : ℝ)) hPsi₁_int, integral_const_mul]
  have hPsi_ae :
      ∀ᵐ x ∂(volume.restrict Ω₀),
        Psi_iso_min kBT v_s (G x) (χ x) α f_ion μ ≤
          Psi_iso kBT v_s (G x) (χ x) α f_ion μ (F₁ x).det := by
    filter_upwards [hJ₁, hG_bd] with x hJx hGx
    have hGx_pos : 0 < G x := lt_of_lt_of_le hGmin hGx.1
    exact csInf_le (Psi_iso_bddBelow hkBT hvs hGx_pos hα hfion hμ (χ x)) ⟨(F₁ x).det, hJx, rfl⟩
  have hPsi_int_le :
      (∫ x in Ω₀, Psi_iso_min kBT v_s (G x) (χ x) α f_ion μ) ≤
        ∫ x in Ω₀, Psi_iso kBT v_s (G x) (χ x) α f_ion μ (F₁ x).det :=
    setIntegral_mono_ae_restrict hPsiMin_int hPsi₁_int hPsi_ae
  have hbudget :
      W_out ≤ Ω₀_val - (∫ x in Ω₀, Psi_iso_min kBT v_s (G x) (χ x) α f_ion μ) -
        E_dist Ω₀ G F₁ - D_visc := by
    linarith
  refine ⟨hbudget, ?_⟩
  intro hΩ₀_eq hμ_eq hfion_eq hα1
  have hWmax_int : IntegrableOn (fun x => W_mix_max kBT v_s (χ x)) Ω₀ volume :=
    W_mix_max_integrableOn hΩ_fin hkBT hvs hχ_meas hχ_bd
  have hEdist_nonneg : 0 ≤ E_dist Ω₀ G F₁ := by
    unfold E_dist
    have hae_nn : 0 ≤ᵐ[volume.restrict Ω₀] fun x => G x * D_iso (F₁ x) := by
      filter_upwards [hJ₁, hG_bd] with x hJx hGx
      have hGx_nn : 0 ≤ G x := (lt_of_lt_of_le hGmin hGx.1).le
      have hD_nn : 0 ≤ D_iso (F₁ x) := D_iso_nonneg (lt_trans zero_lt_one hJx)
      exact mul_nonneg hGx_nn hD_nn
    have hint_nn : 0 ≤ ∫ x in Ω₀, G x * D_iso (F₁ x) := integral_nonneg_of_ae hae_nn
    linarith
  have hPsiMin0_int : IntegrableOn (fun x => Psi_iso_min kBT v_s (G x) (χ x) α 0 0) Ω₀ volume := by
    simpa [hμ_eq, hfion_eq] using hPsiMin_int
  have hWout_le : W_out ≤ -(∫ x in Ω₀, Psi_iso_min kBT v_s (G x) (χ x) α 0 0) := by
    have hb := hbudget
    rw [hΩ₀_eq, hμ_eq, hfion_eq] at hb
    linarith
  have hpart_le :
      W_out / volReal Ω₀ ≤ -volAvg Ω₀ (fun x => Psi_iso_min kBT v_s (G x) (χ x) α 0 0) := by
    unfold volAvg
    rw [div_eq_inv_mul]
    have hm := mul_le_mul_of_nonneg_left hWout_le (inv_pos.mpr hΩ_pos).le
    linarith
  have hpart_lt :
      -volAvg Ω₀ (fun x => Psi_iso_min kBT v_s (G x) (χ x) α 0 0) <
        volAvg Ω₀ (fun x => W_mix_max kBT v_s (χ x)) := by
    let diff_fn : E3 → ℝ :=
      fun x => W_mix_max kBT v_s (χ x) + Psi_iso_min kBT v_s (G x) (χ x) α 0 0
    have hdiff_int : IntegrableOn diff_fn Ω₀ volume := hWmax_int.add hPsiMin0_int
    have hdiff_pos : ∀ᵐ x ∂(volume.restrict Ω₀), 0 < diff_fn x := by
      filter_upwards [hG_bd] with x hGx
      have hGx_pos : 0 < G x := lt_of_lt_of_le hGmin hGx.1
      have hlt := neg_Psi_iso_min_lt_W_mix_max hkBT hvs hGx_pos hα hα1 (χ x)
      dsimp [diff_fn]
      linarith
    have hint_pos : 0 < ∫ x in Ω₀, diff_fn x :=
      setIntegral_pos_of_ae_pos hΩ_pos hdiff_int hdiff_pos
    rw [show (∫ x in Ω₀, diff_fn x) =
        (∫ x in Ω₀, W_mix_max kBT v_s (χ x)) +
          (∫ x in Ω₀, Psi_iso_min kBT v_s (G x) (χ x) α 0 0) from
      integral_add hWmax_int hPsiMin0_int] at hint_pos
    have hinv_pos : 0 < (volReal Ω₀)⁻¹ := inv_pos.mpr hΩ_pos
    have hm := mul_lt_mul_of_pos_left hint_pos hinv_pos
    unfold volAvg
    linarith
  refine ⟨hpart_le, hpart_lt, ?_⟩
  intro hχ_half
  have hconst_χ : IntegrableOn (fun _ : E3 => χ_bound) Ω₀ volume := integrableOn_const hΩ_fin
  have hχ_int : IntegrableOn χ Ω₀ volume :=
    hconst_χ.mono' hχ_meas (hχ_bd.mono fun x hx => by simpa [Real.norm_eq_abs] using hx)
  have hW_ae :
      (fun x => W_mix_max kBT v_s (χ x)) =ᵐ[volume.restrict Ω₀]
        (fun x => (kBT / v_s) * (1 - χ x)) :=
    hχ_half.mono fun x hx => (W_mix_max_formula hkBT hvs).1 hx
  have hconst_one : IntegrableOn (fun _ : E3 => (1 : ℝ)) Ω₀ volume := integrableOn_const hΩ_fin
  have hW_avg :
      volAvg Ω₀ (fun x => W_mix_max kBT v_s (χ x)) = (kBT / v_s) * (1 - volAvg Ω₀ χ) := by
    unfold volAvg
    rw [integral_congr_ae hW_ae, integral_const_mul, integral_sub hconst_one hχ_int,
      setIntegral_const, measureReal_def, smul_eq_mul, mul_one]
    have hV_ne : volReal Ω₀ ≠ 0 := hΩ_pos.ne'
    unfold volReal at hV_ne ⊢
    field_simp
  linarith

private theorem frobNormSq_nonneg (A : M3) : 0 ≤ frobNormSq A := by
  unfold frobNormSq
  exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg (A i j)

private theorem frobNormSq_smul (c : ℝ) (A : M3) :
    frobNormSq (c • A) = c ^ 2 * frobNormSq A := by
  simp only [frobNormSq, Fin.sum_univ_three, Matrix.smul_apply, smul_eq_mul]
  ring

private theorem det_smul_M3 (c : ℝ) (A : M3) :
    (c • A).det = c ^ 3 * A.det := by
  rw [Matrix.det_smul, Fintype.card_fin]

private theorem aestronglyMeasurable_log_comp {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ} (hf : AEStronglyMeasurable f μ) :
    AEStronglyMeasurable (fun x => Real.log (f x)) μ :=
  (Real.measurable_log.comp_aemeasurable hf.aemeasurable).aestronglyMeasurable

set_option maxHeartbeats 800000 in
/-- Theorem 2(2) (`thm:actuation`, Part 2, Eq. `eq:thm2_virial`):
Exact finite-strain dilatation virial identity.
If `F : Ω₀ → M3` is dilation-stationary (`HasDerivAt (fun ε => Omega_FR ... ((1+ε) • F)) 0 0`),
with `|F|_F²` and `det F` integrable on `Ω₀`, `0 < G_min ≤ G ≤ G_max`, `|χ| ≤ χ_bound`, and
`essinf J > 1` (`1 + δ ≤ (F x).det` a.e. for some `δ > 0`), then:
`∫_{Ω₀} J(X) Ψ_iso'(J(X); μ, G(X), χ(X)) dV₀ = -(1/3) ∫_{Ω₀} G(X) D_iso(F(X)) dV₀ ≤ 0`,
with strict inequality `< 0` whenever `E_dist Ω₀ G F > 0`. -/
theorem theorem_2_part2
    {Ω₀ : Set E3} (hΩ_meas : MeasurableSet Ω₀) (hΩ_fin : volume Ω₀ ≠ ⊤)
    {kBT v_s G_min G_max χ_bound α f_ion μ δ : ℝ}
    (hkBT : 0 < kBT) (hvs : 0 < v_s) (hGmin : 0 < G_min) (hGmax : G_min ≤ G_max)
    (hχb : 0 ≤ χ_bound) (hα : 0 ≤ α) (hfion : 0 ≤ f_ion) (hμ : μ ≤ 0) (hδ : 0 < δ)
    {G χ : E3 → ℝ}
    (hG_meas : AEStronglyMeasurable G (volume.restrict Ω₀))
    (hχ_meas : AEStronglyMeasurable χ (volume.restrict Ω₀))
    (hG_bd : ∀ᵐ x ∂(volume.restrict Ω₀), G_min ≤ G x ∧ G x ≤ G_max)
    (hχ_bd : ∀ᵐ x ∂(volume.restrict Ω₀), |χ x| ≤ χ_bound)
    {F : E3 → M3}
    (hF_meas : AEStronglyMeasurable F (volume.restrict Ω₀))
    (hFsq_int : IntegrableOn (fun x => frobNormSq (F x)) Ω₀ volume)
    (hJ_int : IntegrableOn (fun x => (F x).det) Ω₀ volume)
    (hJ_essinf : ∀ᵐ x ∂(volume.restrict Ω₀), 1 + δ ≤ (F x).det)
    (hstat : HasDerivAt
      (fun ε : ℝ => Omega_FR Ω₀ kBT v_s α f_ion μ G χ (fun x => (1 + ε) • F x)) 0 0) :
    (∫ x in Ω₀, (F x).det * Psi_iso_deriv kBT v_s (G x) (χ x) α f_ion μ (F x).det) =
      -(1 / 3 : ℝ) * (∫ x in Ω₀, G x * D_iso (F x)) ∧
    (∫ x in Ω₀, (F x).det * Psi_iso_deriv kBT v_s (G x) (χ x) α f_ion μ (F x).det) ≤ 0 ∧
    (0 < E_dist Ω₀ G F →
      (∫ x in Ω₀, (F x).det * Psi_iso_deriv kBT v_s (G x) (χ x) α f_ion μ (F x).det) < 0) := by
  let _ := hΩ_meas
  let _ := hF_meas
  have hc_pos : 0 < kBT / v_s := div_pos hkBT hvs
  have hGmax_pos : 0 < G_max := lt_of_lt_of_le hGmin hGmax
  let μR : Measure E3 := volume.restrict Ω₀
  have hN_meas : AEStronglyMeasurable (fun x => frobNormSq (F x)) μR :=
    hFsq_int.aestronglyMeasurable
  have hJ_meas : AEStronglyMeasurable (fun x => (F x).det) μR :=
    hJ_int.aestronglyMeasurable
  let g : ℝ → E3 → ℝ := fun ε x =>
    W_FR kBT v_s (G x) (χ x) α f_ion ((1 + ε) • F x) - (μ / v_s) * (((1 + ε) • F x).det - 1)
  let g' : ℝ → E3 → ℝ := fun ε x =>
    G x * (1 + ε) * frobNormSq (F x) -
      (G x * α + (kBT / v_s) * f_ion) * (3 / (1 + ε)) +
      W_mix_deriv kBT v_s (χ x) ((1 + ε) ^ 3 * (F x).det) * (3 * (1 + ε) ^ 2 * (F x).det) -
      (μ / v_s) * (3 * (1 + ε) ^ 2 * (F x).det)
  let ε₀ : ℝ := min (1 / 4 : ℝ) (δ / (8 * (1 + δ)))
  have hε₀_pos : 0 < ε₀ := lt_min (by norm_num) (div_pos hδ (by linarith))
  let s_nhd : Set ℝ := Set.Ioo (-ε₀) ε₀
  have hs_mem : s_nhd ∈ 𝓝 (0 : ℝ) := Ioo_mem_nhds (neg_lt_zero.mpr hε₀_pos) hε₀_pos
  have hg_meas : ∀ ε : ℝ, AEStronglyMeasurable (g ε) μR := by
    intro ε
    have hfun : g ε = fun x =>
        (G x / 2) * ((1 + ε) ^ 2 * frobNormSq (F x) - 3 -
          2 * α * Real.log ((1 + ε) ^ 3 * (F x).det)) +
        (kBT / v_s) * ((((1 + ε) ^ 3 * (F x).det - 1) *
          Real.log (1 - 1 / ((1 + ε) ^ 3 * (F x).det))) +
          χ x * (1 - 1 / ((1 + ε) ^ 3 * (F x).det))) -
        (kBT / v_s) * f_ion * Real.log ((1 + ε) ^ 3 * (F x).det) -
        (μ / v_s) * ((1 + ε) ^ 3 * (F x).det - 1) := by
      ext x
      dsimp [g]
      unfold W_FR W_mix
      rw [frobNormSq_smul, det_smul_M3]
    rw [hfun]
    have hs_m : AEStronglyMeasurable (fun x => (1 + ε) ^ 3 * (F x).det) μR :=
      hJ_meas.const_mul ((1 + ε) ^ 3)
    have hlogs_m : AEStronglyMeasurable (fun x => Real.log ((1 + ε) ^ 3 * (F x).det)) μR :=
      aestronglyMeasurable_log_comp hs_m
    have h1ms_m : AEStronglyMeasurable (fun x => 1 - 1 / ((1 + ε) ^ 3 * (F x).det)) μR :=
      aestronglyMeasurable_const.sub (aestronglyMeasurable_const.div₀ hs_m)
    have hlog1m_m :
        AEStronglyMeasurable (fun x => Real.log (1 - 1 / ((1 + ε) ^ 3 * (F x).det))) μR :=
      aestronglyMeasurable_log_comp h1ms_m
    have hsm1_m : AEStronglyMeasurable (fun x => (1 + ε) ^ 3 * (F x).det - 1) μR :=
      hs_m.sub aestronglyMeasurable_const
    have hp1 : AEStronglyMeasurable
        (fun x => (G x / 2) * ((1 + ε) ^ 2 * frobNormSq (F x) - 3 -
          2 * α * Real.log ((1 + ε) ^ 3 * (F x).det))) μR :=
      (hG_meas.div₀ aestronglyMeasurable_const).mul
        (((hN_meas.const_mul ((1 + ε) ^ 2)).sub aestronglyMeasurable_const).sub
          (hlogs_m.const_mul (2 * α)))
    have hp2 : AEStronglyMeasurable
        (fun x => (kBT / v_s) * ((((1 + ε) ^ 3 * (F x).det - 1) *
          Real.log (1 - 1 / ((1 + ε) ^ 3 * (F x).det))) +
          χ x * (1 - 1 / ((1 + ε) ^ 3 * (F x).det)))) μR :=
      ((hsm1_m.mul hlog1m_m).add (hχ_meas.mul h1ms_m)).const_mul (kBT / v_s)
    have hp3 : AEStronglyMeasurable
        (fun x => (kBT / v_s) * f_ion * Real.log ((1 + ε) ^ 3 * (F x).det)) μR :=
      hlogs_m.const_mul ((kBT / v_s) * f_ion)
    have hp4 : AEStronglyMeasurable
        (fun x => (μ / v_s) * ((1 + ε) ^ 3 * (F x).det - 1)) μR :=
      hsm1_m.const_mul (μ / v_s)
    exact ((hp1.add hp2).sub hp3).sub hp4
  have hg'0_meas : AEStronglyMeasurable (g' 0) μR := by
    have h1m_m : AEStronglyMeasurable (fun x => 1 - 1 / ((1 + (0 : ℝ)) ^ 3 * (F x).det)) μR :=
      aestronglyMeasurable_const.sub
        (aestronglyMeasurable_const.div₀ (hJ_meas.const_mul ((1 + (0 : ℝ)) ^ 3)))
    have hs0_m : AEStronglyMeasurable (fun x => (1 + (0 : ℝ)) ^ 3 * (F x).det) μR :=
      hJ_meas.const_mul ((1 + (0 : ℝ)) ^ 3)
    have hs0_sq_m : AEStronglyMeasurable (fun x => ((1 + (0 : ℝ)) ^ 3 * (F x).det) ^ 2) μR :=
      hs0_m.pow 2
    have hwderiv_m : AEStronglyMeasurable
        (fun x => W_mix_deriv kBT v_s (χ x) ((1 + (0 : ℝ)) ^ 3 * (F x).det)) μR :=
      (((aestronglyMeasurable_log_comp h1m_m).add
        (aestronglyMeasurable_const.div₀ hs0_m)).add
        (hχ_meas.div₀ hs0_sq_m)).const_mul (kBT / v_s)
    have hq1 : AEStronglyMeasurable (fun x => G x * (1 + (0 : ℝ)) * frobNormSq (F x)) μR :=
      (hG_meas.mul_const (1 + (0 : ℝ))).mul hN_meas
    have hq2 : AEStronglyMeasurable
        (fun x => (G x * α + (kBT / v_s) * f_ion) * (3 / (1 + (0 : ℝ)))) μR :=
      ((hG_meas.mul_const α).add aestronglyMeasurable_const).mul_const (3 / (1 + (0 : ℝ)))
    have hq3 : AEStronglyMeasurable
        (fun x => W_mix_deriv kBT v_s (χ x) ((1 + (0 : ℝ)) ^ 3 * (F x).det) *
          (3 * (1 + (0 : ℝ)) ^ 2 * (F x).det)) μR :=
      hwderiv_m.mul (hJ_meas.const_mul (3 * (1 + (0 : ℝ)) ^ 2))
    have hq4 : AEStronglyMeasurable
        (fun x => (μ / v_s) * (3 * (1 + (0 : ℝ)) ^ 2 * (F x).det)) μR :=
      (hJ_meas.const_mul (3 * (1 + (0 : ℝ)) ^ 2)).const_mul (μ / v_s)
    exact ((hq1.sub hq2).add hq3).sub hq4
  have hg0_int : Integrable (g 0) μR := by
    let C₀ : ℝ := (3 / 2 : ℝ) * G_max + (kBT / v_s) * (1 + χ_bound)
    let C₁ : ℝ := G_max / 2
    let C₂ : ℝ := G_max * α + (kBT / v_s) * f_ion + (-μ / v_s)
    have hC₀_int : IntegrableOn (fun _ : E3 => C₀) Ω₀ volume := integrableOn_const hΩ_fin
    have hbd0_int : Integrable (fun x => C₀ + C₁ * frobNormSq (F x) + C₂ * (F x).det) μR :=
      (hC₀_int.add (hFsq_int.const_mul C₁)).add (hJ_int.const_mul C₂)
    refine hbd0_int.mono' (hg_meas 0) ?_
    filter_upwards [hJ_essinf, hG_bd, hχ_bd] with x hJx hGx hχx
    rw [Real.norm_eq_abs]
    have hJ1 : 1 < (F x).det := by linarith
    have hJ0 : 0 < (F x).det := lt_trans zero_lt_one hJ1
    have hN_nn : 0 ≤ frobNormSq (F x) := frobNormSq_nonneg (F x)
    have hG_nn : 0 ≤ G x := (lt_of_lt_of_le hGmin hGx.1).le
    have hlogJ_pos : 0 < Real.log (F x).det := Real.log_pos hJ1
    have hlogJ_le : Real.log (F x).det ≤ (F x).det := by
      have h1 := Real.log_le_sub_one_of_pos hJ0
      linarith
    have hu_pos : 0 < 1 - 1 / (F x).det := sub_pos.mpr ((div_lt_one hJ0).mpr hJ1)
    have hu_lt : 1 - 1 / (F x).det < 1 := by
      have hinv : 0 < 1 / (F x).det := one_div_pos.mpr hJ0
      linarith
    have hJlog_ge : -1 ≤ ((F x).det - 1) * Real.log (1 - 1 / (F x).det) :=
      j_sub_one_mul_log_ge_neg_one hJ1
    have hJlog_le : ((F x).det - 1) * Real.log (1 - 1 / (F x).det) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (sub_pos.mpr hJ1).le (Real.log_neg hu_pos hu_lt).le
    obtain ⟨hχ_lo, hχ_hi⟩ := abs_le.mp hχx
    have hχ_term_lo : -χ_bound ≤ χ x * (1 - 1 / (F x).det) := by nlinarith
    have hχ_term_hi : χ x * (1 - 1 / (F x).det) ≤ χ_bound := by nlinarith
    have hmu_div : μ / v_s ≤ 0 := div_nonpos_of_nonpos_of_nonneg hμ hvs.le
    have hmu_term_nn : 0 ≤ -(μ / v_s) * ((F x).det - 1) := by nlinarith
    have hmu_term_le : -(μ / v_s) * ((F x).det - 1) ≤ (-μ / v_s) * (F x).det := by
      have heq : -(μ / v_s) = -μ / v_s := (neg_div v_s μ).symm
      nlinarith
    have hg0_eq : g 0 x =
        (G x / 2) * (frobNormSq (F x) - 3 - 2 * α * Real.log (F x).det) +
        (kBT / v_s) * ((((F x).det - 1) * Real.log (1 - 1 / (F x).det)) +
          χ x * (1 - 1 / (F x).det)) -
        (kBT / v_s) * f_ion * Real.log (F x).det -
        (μ / v_s) * ((F x).det - 1) := by
      dsimp [g]
      rw [add_zero, one_smul]
      rfl
    rw [hg0_eq]
    have ht1_lo : -((3 / 2 : ℝ) * G_max + G_max * α * (F x).det) ≤
        (G x / 2) * (frobNormSq (F x) - 3 - 2 * α * Real.log (F x).det) := by
      have h1 : -3 - 2 * α * (F x).det ≤ frobNormSq (F x) - 3 - 2 * α * Real.log (F x).det := by
        nlinarith
      have h2 : (G_max / 2) * (-3 - 2 * α * (F x).det) ≤ (G x / 2) * (-3 - 2 * α * (F x).det) := by
        have hneg : -3 - 2 * α * (F x).det ≤ 0 := by nlinarith
        nlinarith [hGx.2]
      have h3 : (G x / 2) * (-3 - 2 * α * (F x).det) ≤
          (G x / 2) * (frobNormSq (F x) - 3 - 2 * α * Real.log (F x).det) :=
        mul_le_mul_of_nonneg_left h1 (by linarith)
      linarith
    have ht1_hi : (G x / 2) * (frobNormSq (F x) - 3 - 2 * α * Real.log (F x).det) ≤
        (G_max / 2) * frobNormSq (F x) := by
      have h1 : frobNormSq (F x) - 3 - 2 * α * Real.log (F x).det ≤ frobNormSq (F x) := by
        nlinarith
      have h2 : (G x / 2) * (frobNormSq (F x) - 3 - 2 * α * Real.log (F x).det) ≤
          (G x / 2) * frobNormSq (F x) := mul_le_mul_of_nonneg_left h1 (by linarith)
      have h3 : (G x / 2) * frobNormSq (F x) ≤ (G_max / 2) * frobNormSq (F x) :=
        mul_le_mul_of_nonneg_right (by linarith [hGx.2]) hN_nn
      linarith
    have ht2_lo : -(kBT / v_s) * (1 + χ_bound) ≤
        (kBT / v_s) * ((((F x).det - 1) * Real.log (1 - 1 / (F x).det)) +
          χ x * (1 - 1 / (F x).det)) := by
      nlinarith
    have ht2_hi :
        (kBT / v_s) * ((((F x).det - 1) * Real.log (1 - 1 / (F x).det)) +
          χ x * (1 - 1 / (F x).det)) ≤ (kBT / v_s) * (1 + χ_bound) := by
      nlinarith
    have ht3_nn : 0 ≤ (kBT / v_s) * f_ion * Real.log (F x).det := by positivity
    have ht3_hi : (kBT / v_s) * f_ion * Real.log (F x).det ≤
        (kBT / v_s) * f_ion * (F x).det := by
      have hcf : 0 ≤ (kBT / v_s) * f_ion := mul_nonneg hc_pos.le hfion
      exact mul_le_mul_of_nonneg_left hlogJ_le hcf
    have hC0_nn : 0 ≤ (3 / 2 : ℝ) * G_max := by positivity
    have hC1_nn : 0 ≤ (G_max / 2) * frobNormSq (F x) := by positivity
    have hC2a_nn : 0 ≤ G_max * α * (F x).det := by positivity
    have hC2b_nn : 0 ≤ (kBT / v_s) * f_ion * (F x).det := by positivity
    have hC2c_nn : 0 ≤ (-μ / v_s) * (F x).det := by
      have : 0 ≤ -μ / v_s := div_nonneg (by linarith) hvs.le
      exact mul_nonneg this hJ0.le
    refine abs_le.mpr ⟨?_, ?_⟩
    · dsimp only [C₀, C₁, C₂]; linarith
    · dsimp only [C₀, C₁, C₂]; linarith
  let D₀ : ℝ := 4 * (G_max * α + (kBT / v_s) * f_ion) + 4 * (kBT / v_s) * (2 / δ + χ_bound)
  let D₁ : ℝ := (5 / 4 : ℝ) * G_max
  let D₂ : ℝ := 5 * (-μ / v_s)
  let bound : E3 → ℝ := fun x => D₀ + D₁ * frobNormSq (F x) + D₂ * (F x).det
  have hD₀_int : IntegrableOn (fun _ : E3 => D₀) Ω₀ volume := integrableOn_const hΩ_fin
  have hbound_int : Integrable bound μR :=
    (hD₀_int.add (hFsq_int.const_mul D₁)).add (hJ_int.const_mul D₂)
  have hs_lower : ∀ (J ε : ℝ), 1 + δ ≤ J → ε ∈ s_nhd →
      3 / 4 < 1 + ε ∧ 1 + ε < 5 / 4 ∧ 1 + δ / 2 ≤ (1 + ε) ^ 3 * J := by
    intro J ε hJ hε
    have hε_lo1 : -(1 / 4 : ℝ) < ε := lt_of_le_of_lt (neg_le_neg (min_le_left _ _)) hε.1
    have hε_hi1 : ε < 1 / 4 := lt_of_lt_of_le hε.2 (min_le_left _ _)
    have hε_lo2 : -(δ / (8 * (1 + δ))) < ε :=
      lt_of_le_of_lt (neg_le_neg (min_le_right _ _)) hε.1
    have hcube : 1 + 3 * ε ≤ (1 + ε) ^ 3 := by
      have hdiff : (1 + ε) ^ 3 - (1 + 3 * ε) = ε ^ 2 * (3 + ε) := by ring
      have hnn : 0 ≤ ε ^ 2 * (3 + ε) := mul_nonneg (sq_nonneg ε) (by linarith)
      linarith
    have h13_pos : 0 < 1 + 3 * ε := by linarith
    have hm1 : (1 + 3 * ε) * (1 + δ) ≤ (1 + ε) ^ 3 * J := by
      have ha : (1 + 3 * ε) * (1 + δ) ≤ (1 + 3 * ε) * J :=
        mul_le_mul_of_nonneg_left hJ h13_pos.le
      have hb : (1 + 3 * ε) * J ≤ (1 + ε) ^ 3 * J :=
        mul_le_mul_of_nonneg_right hcube (by linarith)
      exact le_trans ha hb
    have h1d_pos : 0 < 1 + δ := by linarith
    have hm2 : -(δ / 8) < ε * (1 + δ) := by
      have hlt := mul_lt_mul_of_pos_right hε_lo2 h1d_pos
      have hsimp : -(δ / (8 * (1 + δ))) * (1 + δ) = -(δ / 8) := by
        have hne : 1 + δ ≠ 0 := h1d_pos.ne'
        field_simp
      linarith
    refine ⟨by linarith, by linarith, by linarith⟩
  have h_bound : ∀ᵐ x ∂μR, ∀ ε ∈ s_nhd, ‖g' ε x‖ ≤ bound x := by
    filter_upwards [hJ_essinf, hG_bd, hχ_bd] with x hJx hGx hχx
    intro ε hε
    rw [Real.norm_eq_abs]
    obtain ⟨h1e_lo, h1e_hi, hs_ge⟩ := hs_lower (F x).det ε hJx hε
    have h1e_pos : 0 < 1 + ε := by linarith
    let s : ℝ := (1 + ε) ^ 3 * (F x).det
    have hs1 : 1 < s := by dsimp [s]; linarith
    have hs0 : 0 < s := lt_trans zero_lt_one hs1
    have hsm1 : δ / 2 ≤ s - 1 := by dsimp [s]; linarith
    have hsm1_pos : 0 < s - 1 := by linarith
    have hN_nn : 0 ≤ frobNormSq (F x) := frobNormSq_nonneg (F x)
    have hG_nn : 0 ≤ G x := (lt_of_lt_of_le hGmin hGx.1).le
    have hJ_pos : 0 < (F x).det := by linarith
    -- Bound term 1: G x * (1 + ε) * frobNormSq (F x)
    have hb1_nn : 0 ≤ G x * (1 + ε) * frobNormSq (F x) := by positivity
    have hb1_hi : G x * (1 + ε) * frobNormSq (F x) ≤ D₁ * frobNormSq (F x) := by
      have h1 : G x * (1 + ε) ≤ (5 / 4 : ℝ) * G_max := by
        calc G x * (1 + ε) ≤ G_max * (5 / 4 : ℝ) :=
              mul_le_mul hGx.2 h1e_hi.le h1e_pos.le hGmax_pos.le
          _ = (5 / 4 : ℝ) * G_max := by ring
      dsimp only [D₁]
      exact mul_le_mul_of_nonneg_right h1 hN_nn
    -- Bound term 2: (G x * α + (kBT / v_s) * f_ion) * (3 / (1 + ε))
    have h3div_pos : 0 < 3 / (1 + ε) := div_pos (by norm_num) h1e_pos
    have h3div_lt : 3 / (1 + ε) < 4 := (div_lt_iff₀ h1e_pos).mpr (by linarith)
    have hb2_nn : 0 ≤ (G x * α + (kBT / v_s) * f_ion) * (3 / (1 + ε)) := by positivity
    have hb2_hi : (G x * α + (kBT / v_s) * f_ion) * (3 / (1 + ε)) ≤
        4 * (G_max * α + (kBT / v_s) * f_ion) := by
      have h1 : G x * α + (kBT / v_s) * f_ion ≤ G_max * α + (kBT / v_s) * f_ion := by
        nlinarith [hGx.2]
      have h2 : 0 ≤ G_max * α + (kBT / v_s) * f_ion := by positivity
      nlinarith
    -- Bound term 3: W_mix_deriv kBT v_s (χ x) s * (3 * (1 + ε) ^ 2 * (F x).det)
    have h1ms_pos : 0 < 1 - 1 / s := sub_pos.mpr ((div_lt_one hs0).mpr hs1)
    have hlog_up : Real.log (1 - 1 / s) + 1 / s ≤ 0 := by
      have h1 := Real.log_le_sub_one_of_pos h1ms_pos
      linarith
    have hslog_ge : -1 ≤ (s - 1) * Real.log (1 - 1 / s) := j_sub_one_mul_log_ge_neg_one hs1
    have hs_log_lo : -(2 / δ) ≤ s * (Real.log (1 - 1 / s) + 1 / s) := by
      have h1 : -1 + (s - 1) / s ≤ (s - 1) * (Real.log (1 - 1 / s) + 1 / s) := by
        have h_eq : (s - 1) * (Real.log (1 - 1 / s) + 1 / s) =
            (s - 1) * Real.log (1 - 1 / s) + (s - 1) / s := by ring
        linarith
      have h2 : (-1 + (s - 1) / s) * s = -1 := by
        have hs_ne : s ≠ 0 := hs0.ne'
        field_simp
        ring
      have hm : (-1 + (s - 1) / s) * s ≤ ((s - 1) * (Real.log (1 - 1 / s) + 1 / s)) * s :=
        mul_le_mul_of_nonneg_right h1 hs0.le
      rw [h2] at hm
      have hcomm : ((s - 1) * (Real.log (1 - 1 / s) + 1 / s)) * s =
          (s - 1) * (s * (Real.log (1 - 1 / s) + 1 / s)) := by ring
      rw [hcomm] at hm
      have h_nonpos : s * (Real.log (1 - 1 / s) + 1 / s) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hs0.le hlog_up
      have h_sm1_ge : (δ / 2) * (s * (Real.log (1 - 1 / s) + 1 / s)) ≥
          (s - 1) * (s * (Real.log (1 - 1 / s) + 1 / s)) := by
        nlinarith
      have h_delta_ineq : -1 ≤ (δ / 2) * (s * (Real.log (1 - 1 / s) + 1 / s)) :=
        le_trans hm h_sm1_ge
      have h_inv_pos : 0 < 2 / δ := div_pos (by norm_num) hδ
      have hm2 := mul_le_mul_of_nonneg_left h_delta_ineq h_inv_pos.le
      have hcancel : (2 / δ) * ((δ / 2) * (s * (Real.log (1 - 1 / s) + 1 / s))) =
          s * (Real.log (1 - 1 / s) + 1 / s) := by
        have hδ_ne : δ ≠ 0 := hδ.ne'
        field_simp
      linarith
    have hs_log_hi : s * (Real.log (1 - 1 / s) + 1 / s) ≤ 2 / δ := by
      have h_nonpos : s * (Real.log (1 - 1 / s) + 1 / s) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hs0.le hlog_up
      have h_pos : 0 < 2 / δ := div_pos (by norm_num) hδ
      linarith
    obtain ⟨hχ_lo, hχ_hi⟩ := abs_le.mp hχx
    have hχs_lo : -χ_bound ≤ χ x / s := by
      rw [le_div_iff₀ hs0]
      nlinarith
    have hχs_hi : χ x / s ≤ χ_bound := by
      rw [div_le_iff₀ hs0]
      nlinarith
    have hw_rewrite :
        W_mix_deriv kBT v_s (χ x) s * (3 * (1 + ε) ^ 2 * (F x).det) =
          (3 / (1 + ε)) * (kBT / v_s) * (s * (Real.log (1 - 1 / s) + 1 / s) + χ x / s) := by
      unfold W_mix_deriv
      have h1e_ne : 1 + ε ≠ 0 := h1e_pos.ne'
      have hs_ne : s ≠ 0 := hs0.ne'
      have hs_def : s = (1 + ε) ^ 3 * (F x).det := rfl
      have h3s : 3 * (1 + ε) ^ 2 * (F x).det = (3 / (1 + ε)) * s := by
        rw [hs_def]
        field_simp
      rw [h3s]
      field_simp
    have hb3_lo : -(4 * (kBT / v_s) * (2 / δ + χ_bound)) ≤
        W_mix_deriv kBT v_s (χ x) s * (3 * (1 + ε) ^ 2 * (F x).det) := by
      rw [hw_rewrite]
      have hsum_lo : -(2 / δ + χ_bound) ≤ s * (Real.log (1 - 1 / s) + 1 / s) + χ x / s := by
        linarith
      have hfac_pos : 0 < (3 / (1 + ε)) * (kBT / v_s) := mul_pos h3div_pos hc_pos
      have hfac_lt : (3 / (1 + ε)) * (kBT / v_s) ≤ 4 * (kBT / v_s) := by nlinarith
      have hbd_nn : 0 ≤ 2 / δ + χ_bound := by
        have : 0 < 2 / δ := div_pos (by norm_num) hδ
        linarith
      nlinarith
    have hb3_hi :
        W_mix_deriv kBT v_s (χ x) s * (3 * (1 + ε) ^ 2 * (F x).det) ≤
          4 * (kBT / v_s) * (2 / δ + χ_bound) := by
      rw [hw_rewrite]
      have hsum_hi : s * (Real.log (1 - 1 / s) + 1 / s) + χ x / s ≤ 2 / δ + χ_bound := by
        linarith
      have hfac_pos : 0 < (3 / (1 + ε)) * (kBT / v_s) := mul_pos h3div_pos hc_pos
      have hfac_lt : (3 / (1 + ε)) * (kBT / v_s) ≤ 4 * (kBT / v_s) := by nlinarith
      have hbd_nn : 0 ≤ 2 / δ + χ_bound := by
        have : 0 < 2 / δ := div_pos (by norm_num) hδ
        linarith
      nlinarith
    -- Bound term 4: -(μ / v_s) * (3 * (1 + ε) ^ 2 * (F x).det)
    have hmu_div : μ / v_s ≤ 0 := div_nonpos_of_nonpos_of_nonneg hμ hvs.le
    have h3sq_le : 3 * (1 + ε) ^ 2 ≤ 5 := by nlinarith
    have hb4_nn : 0 ≤ -(μ / v_s) * (3 * (1 + ε) ^ 2 * (F x).det) := by
      have : 0 ≤ 3 * (1 + ε) ^ 2 * (F x).det := by positivity
      nlinarith
    have hb4_hi : -(μ / v_s) * (3 * (1 + ε) ^ 2 * (F x).det) ≤ D₂ * (F x).det := by
      have heq : -(μ / v_s) = -μ / v_s := (neg_div v_s μ).symm
      have hmu_nn : 0 ≤ -μ / v_s := by linarith
      dsimp only [D₂]
      rw [heq]
      calc (-μ / v_s) * (3 * (1 + ε) ^ 2 * (F x).det)
          = (3 * (1 + ε) ^ 2) * ((-μ / v_s) * (F x).det) := by ring
        _ ≤ 5 * ((-μ / v_s) * (F x).det) :=
            mul_le_mul_of_nonneg_right h3sq_le (mul_nonneg hmu_nn hJ_pos.le)
        _ = 5 * (-μ / v_s) * (F x).det := by ring
    dsimp [g', bound, D₀, s] at hb3_lo hb3_hi ⊢
    refine abs_le.mpr ⟨by linarith, by linarith⟩
  have h_diff : ∀ᵐ x ∂μR, ∀ ε ∈ s_nhd, HasDerivAt (fun t => g t x) (g' ε x) ε := by
    filter_upwards [hJ_essinf] with x hJx
    intro ε hε
    obtain ⟨h1e_lo, _, hs_ge⟩ := hs_lower (F x).det ε hJx hε
    have h1e_pos : 0 < 1 + ε := by linarith
    have h1e_ne : 1 + ε ≠ 0 := h1e_pos.ne'
    let J : ℝ := (F x).det
    let N : ℝ := frobNormSq (F x)
    have hJ_pos : 0 < J := by dsimp [J]; linarith
    have hJ_ne : J ≠ 0 := hJ_pos.ne'
    let s_fn : ℝ → ℝ := fun t => (1 + t) ^ 3 * J
    let s₀ : ℝ := s_fn ε
    let s' : ℝ := 3 * (1 + ε) ^ 2 * J
    have hs_gt1 : 1 < s₀ := by dsimp [s₀, s_fn, J]; linarith
    have hs0_pos : 0 < s₀ := lt_trans zero_lt_one hs_gt1
    have hs0_ne : s₀ ≠ 0 := hs0_pos.ne'
    have hsm1_ne : s₀ - 1 ≠ 0 := (sub_pos.mpr hs_gt1).ne'
    have h1ms_pos : 0 < 1 - 1 / s₀ := sub_pos.mpr ((div_lt_one hs0_pos).mpr hs_gt1)
    have h1ms_ne : 1 - 1 / s₀ ≠ 0 := h1ms_pos.ne'
    have hfun : (fun t => g t x) = fun t =>
        (G x / 2) * ((1 + t) ^ 2 * N - 3 - 2 * α * Real.log (s_fn t)) +
        (kBT / v_s) * ((s_fn t - 1) * Real.log (1 - (1 : ℝ) / s_fn t) +
          χ x * (1 - (1 : ℝ) / s_fn t)) -
        (kBT / v_s) * f_ion * Real.log (s_fn t) -
        (μ / v_s) * (s_fn t - 1) := by
      ext t
      dsimp [g, s_fn, J, N]
      unfold W_FR W_mix
      rw [frobNormSq_smul, det_smul_M3]
    rw [hfun]
    have hd_1t : HasDerivAt (fun t : ℝ => 1 + t) 1 ε := (hasDerivAt_id' ε).const_add 1
    have hd_s : HasDerivAt s_fn s' ε := by
      have hd := (hd_1t.fun_pow 3).mul_const J
      refine hd.congr_deriv ?_
      push_cast
      dsimp [s']
      ring
    have hd_sqN : HasDerivAt (fun t : ℝ => (1 + t) ^ 2 * N) (2 * (1 + ε) * N) ε := by
      have hd := (hd_1t.fun_pow 2).mul_const N
      refine hd.congr_deriv ?_
      push_cast
      ring
    have hd_logs : HasDerivAt (fun t : ℝ => Real.log (s_fn t)) (s' / s₀) ε :=
      hd_s.log hs0_ne
    have hd_part1 :=
      (((hd_sqN.sub_const 3).fun_sub (hd_logs.const_mul (2 * α))).const_mul (G x / 2))
    have hd_1divs : HasDerivAt (fun t : ℝ => (1 : ℝ) / s_fn t)
        ((0 * s₀ - 1 * s') / s₀ ^ 2) ε :=
      (hasDerivAt_const ε (1 : ℝ)).fun_div hd_s hs0_ne
    have hd_1m : HasDerivAt (fun t : ℝ => 1 - (1 : ℝ) / s_fn t) (s' / s₀ ^ 2) ε := by
      have hd := hd_1divs.const_sub 1
      have heq : -((0 * s₀ - 1 * s') / s₀ ^ 2) = s' / s₀ ^ 2 := by ring
      rwa [heq] at hd
    have hd_log1m : HasDerivAt (fun t : ℝ => Real.log (1 - (1 : ℝ) / s_fn t))
        ((s' / s₀ ^ 2) / (1 - 1 / s₀)) ε :=
      hd_1m.log h1ms_ne
    have hd_sm1 : HasDerivAt (fun t : ℝ => s_fn t - 1) s' ε := hd_s.sub_const 1
    have hd_part2 :=
      ((hd_sm1.fun_mul hd_log1m).fun_add (hd_1m.const_mul (χ x))).const_mul (kBT / v_s)
    have hd_part3 := hd_logs.const_mul ((kBT / v_s) * f_ion)
    have hd_part4 := hd_sm1.const_mul (μ / v_s)
    have hd_all := ((hd_part1.fun_add hd_part2).fun_sub hd_part3).fun_sub hd_part4
    have h_sdiv : s' / s₀ = 3 / (1 + ε) := by
      dsimp [s', s₀, s_fn]
      field_simp
    have h_1ms_eq : 1 - 1 / s₀ = (s₀ - 1) / s₀ := by
      field_simp
    have h_wmix_eq :
        (kBT / v_s) * ((s' * Real.log (1 - 1 / s₀) +
          (s₀ - 1) * ((s' / s₀ ^ 2) / (1 - 1 / s₀))) + χ x * (s' / s₀ ^ 2)) =
          W_mix_deriv kBT v_s (χ x) s₀ * s' := by
      unfold W_mix_deriv
      have hcancel : (s₀ - 1) * ((s' / s₀ ^ 2) / (1 - 1 / s₀)) = s' / s₀ := by
        rw [h_1ms_eq]
        field_simp
      rw [hcancel]
      field_simp
    have heq_all :
        (G x / 2) * (2 * (1 + ε) * N - 2 * α * (s' / s₀)) +
        (kBT / v_s) * ((s' * Real.log (1 - 1 / s₀) +
          (s₀ - 1) * ((s' / s₀ ^ 2) / (1 - 1 / s₀))) + χ x * (s' / s₀ ^ 2)) -
        ((kBT / v_s) * f_ion) * (s' / s₀) -
        (μ / v_s) * s' = g' ε x := by
      rw [h_wmix_eq, h_sdiv]
      dsimp [g', s₀, s_fn, s', J, N]
      ring
    exact heq_all ▸ hd_all
  have h_param := hasDerivAt_integral_of_dominated_loc_of_deriv_le hs_mem
    (Eventually.of_forall hg_meas) hg0_int hg'0_meas h_bound hbound_int h_diff
  have hint_g'0_zero : (∫ x, g' 0 x ∂μR) = 0 := h_param.2.unique hstat
  have hg'0_ae :
      g' 0 =ᵐ[μR] fun x =>
        G x * D_iso (F x) +
          3 * ((F x).det * Psi_iso_deriv kBT v_s (G x) (χ x) α f_ion μ (F x).det) := by
    filter_upwards [hJ_essinf] with x hJx
    have hJ0 : 0 < (F x).det := by linarith
    have hJ_ne : (F x).det ≠ 0 := hJ0.ne'
    have hrpow : (F x).det * ((F x).det) ^ (-(1 : ℝ) / 3) = ((F x).det) ^ ((2 : ℝ) / 3) := by
      calc
        (F x).det * ((F x).det) ^ (-(1 : ℝ) / 3) =
            ((F x).det) ^ (1 : ℝ) * ((F x).det) ^ (-(1 : ℝ) / 3) := by
          rw [Real.rpow_one]
        _ = ((F x).det) ^ ((1 : ℝ) + (-(1 : ℝ) / 3)) := (Real.rpow_add hJ0 _ _).symm
        _ = ((F x).det) ^ ((2 : ℝ) / 3) := by norm_num
    dsimp [g']
    unfold D_iso Psi_iso_deriv
    have h1 : (1 + (0 : ℝ)) ^ 3 * (F x).det = (F x).det := by ring
    have h2 : (1 + (0 : ℝ)) ^ 2 = 1 := by ring
    have h3 : 1 + (0 : ℝ) = 1 := by ring
    rw [h1, h2, h3]
    have h_expand :
        3 * ((F x).det * (G x * (((F x).det) ^ (-(1 : ℝ) / 3) - α / (F x).det) +
          W_mix_deriv kBT v_s (χ x) (F x).det -
          (kBT / v_s) * f_ion / (F x).det - μ / v_s)) =
        3 * G x * ((F x).det * ((F x).det) ^ (-(1 : ℝ) / 3)) -
          3 * G x * α +
          W_mix_deriv kBT v_s (χ x) (F x).det * (3 * (F x).det) -
          3 * (kBT / v_s) * f_ion -
          (μ / v_s) * (3 * (F x).det) := by
      field_simp
    rw [h_expand, hrpow]
    ring
  have hGDiso_int : Integrable (fun x => G x * D_iso (F x)) μR := by
    have hJ23_m : AEStronglyMeasurable (fun x => ((F x).det) ^ ((2 : ℝ) / 3)) μR :=
      (Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 2 / 3)).comp_aestronglyMeasurable hJ_meas
    have hDiso_m : AEStronglyMeasurable (fun x => D_iso (F x)) μR :=
      hN_meas.sub (hJ23_m.const_mul 3)
    refine (hFsq_int.const_mul G_max).mono' (hG_meas.mul hDiso_m) ?_
    filter_upwards [hJ_essinf, hG_bd] with x hJx hGx
    rw [Real.norm_eq_abs]
    have hJ0 : 0 < (F x).det := by linarith
    have hD_nn : 0 ≤ D_iso (F x) := D_iso_nonneg hJ0
    have hD_le : D_iso (F x) ≤ frobNormSq (F x) := by
      unfold D_iso
      have hr_nn : 0 ≤ ((F x).det) ^ ((2 : ℝ) / 3) := Real.rpow_nonneg hJ0.le _
      linarith
    have hG_nn : 0 ≤ G x := (lt_of_lt_of_le hGmin hGx.1).le
    rw [abs_of_nonneg (mul_nonneg hG_nn hD_nn)]
    exact mul_le_mul hGx.2 hD_le hD_nn hGmax_pos.le
  have hsum_int :
      Integrable
        (fun x => G x * D_iso (F x) +
          3 * ((F x).det * Psi_iso_deriv kBT v_s (G x) (χ x) α f_ion μ (F x).det)) μR :=
    h_param.1.congr hg'0_ae
  have h3JPsi_int :
      Integrable
        (fun x => 3 * ((F x).det * Psi_iso_deriv kBT v_s (G x) (χ x) α f_ion μ (F x).det)) μR := by
    refine (hsum_int.sub hGDiso_int).congr (Eventually.of_forall fun x => ?_)
    simp only [Pi.sub_apply]
    ring
  have hJPsi_int :
      Integrable
        (fun x => (F x).det * Psi_iso_deriv kBT v_s (G x) (χ x) α f_ion μ (F x).det) μR := by
    refine (h3JPsi_int.const_mul (1 / 3 : ℝ)).congr (Eventually.of_forall fun x => ?_)
    ring
  have hsum_zero :
      (∫ x in Ω₀, G x * D_iso (F x)) +
        3 * (∫ x in Ω₀, (F x).det * Psi_iso_deriv kBT v_s (G x) (χ x) α f_ion μ (F x).det) = 0 := by
    have h1 : (∫ x, g' 0 x ∂μR) =
        (∫ x in Ω₀, G x * D_iso (F x)) +
          3 * (∫ x in Ω₀, (F x).det * Psi_iso_deriv kBT v_s (G x) (χ x) α f_ion μ (F x).det) := by
      rw [integral_congr_ae hg'0_ae, integral_add hGDiso_int (hJPsi_int.const_mul 3),
        integral_const_mul]
    linarith
  have hvirial :
      (∫ x in Ω₀, (F x).det * Psi_iso_deriv kBT v_s (G x) (χ x) α f_ion μ (F x).det) =
        -(1 / 3 : ℝ) * (∫ x in Ω₀, G x * D_iso (F x)) := by
    linarith
  have hGDiso_nn : 0 ≤ ∫ x in Ω₀, G x * D_iso (F x) := by
    refine integral_nonneg_of_ae ?_
    filter_upwards [hJ_essinf, hG_bd] with x hJx hGx
    have hJ0 : 0 < (F x).det := by linarith
    have hG_nn : 0 ≤ G x := (lt_of_lt_of_le hGmin hGx.1).le
    exact mul_nonneg hG_nn (D_iso_nonneg hJ0)
  refine ⟨hvirial, by linarith, ?_⟩
  intro hEdist_pos
  unfold E_dist at hEdist_pos
  linarith

/-- Lieb–Loss Bathtub height-moment inequalities (proved directly in Lean, Step 2.3):
for any measurable set `E` with `μ(E) = areaOmega * hbar` (`hbar > 0`, `areaOmega > 0`),
`∫_E x₃ ≥ (1/2) areaOmega hbar²`, and whenever `x₃²` is integrable on `E`,
`∫_E x₃² ≥ (1/3) areaOmega hbar³`. -/
theorem bathtub_slab_moments
    {Ω₀ : Set E3} (hΩ_meas : MeasurableSet Ω₀) {H areaOmega : ℝ} (hH : 0 < H) (hArea : 0 < areaOmega)
    (S : ConfinedSlabData Ω₀ H areaOmega) :
    let hbar := volAvg Ω₀ S.J * H
    (1 / 2 : ℝ) * areaOmega * hbar ^ 2 ≤ ∫ x in S.imgSet, S.targetHeight x ∂S.μImg ∧
    (IntegrableOn (fun x => (S.targetHeight x) ^ 2) S.imgSet S.μImg →
      (1 / 3 : ℝ) * areaOmega * hbar ^ 3 ≤ ∫ x in S.imgSet, (S.targetHeight x) ^ 2 ∂S.μImg) := by
  intro hbar
  let _ := hΩ_meas
  have hΩ_pos : 0 < volReal Ω₀ := by
    rw [S.hvol_eq]
    exact mul_pos hArea hH
  have hJ_int_pos : 0 < ∫ X in Ω₀, S.J X :=
    setIntegral_pos_of_ae_pos hΩ_pos S.hJ_int S.hJ_pos
  have hJ_avg_pos : 0 < volAvg Ω₀ S.J :=
    mul_pos (inv_pos.mpr hΩ_pos) hJ_int_pos
  have hhbar_pos : 0 < hbar := mul_pos hJ_avg_pos hH
  let E : Set S.ImgSpace := S.imgSet
  let B : Set S.ImgSpace := { x | 0 < S.targetHeight x ∧ S.targetHeight x < hbar }
  have hE_meas : MeasurableSet E := S.himgSet_meas
  have hB_meas : MeasurableSet B := S.hslab_meas hbar hhbar_pos
  have hE_fin : S.μImg E ≠ ⊤ := S.hcov_fin
  have hB_fin : S.μImg B ≠ ⊤ := S.hslab_fin hbar hhbar_pos
  have hvol_EB : S.μImg.real E = S.μImg.real B := by
    rw [measureReal_def, measureReal_def, S.hcov_vol, S.hslab_vol hbar hhbar_pos]
    dsimp [hbar]
    unfold volAvg
    rw [S.hvol_eq]
    have hA_ne : areaOmega ≠ 0 := hArea.ne'
    have hH_ne : H ≠ 0 := hH.ne'
    field_simp
  have hdiff_vol : S.μImg.real (E \ B) = S.μImg.real (B \ E) := by
    have h1 := measureReal_inter_add_sdiff hB_meas hE_fin
    have h2 := measureReal_inter_add_sdiff hE_meas hB_fin
    rw [Set.inter_comm B E] at h2
    linarith
  have hEB_meas : MeasurableSet (E \ B) := hE_meas.diff hB_meas
  have hBE_meas : MeasurableSet (B \ E) := hB_meas.diff hE_meas
  have hEB_fin : S.μImg (E \ B) ≠ ⊤ := measure_ne_top_of_subset sdiff_subset hE_fin
  have hBE_fin : S.μImg (B \ E) ≠ ⊤ := measure_ne_top_of_subset sdiff_subset hB_fin
  have hEB_ge : ∀ x ∈ E \ B, hbar ≤ S.targetHeight x := by
    intro x hx
    have hpos : 0 < S.targetHeight x := S.htarget_pos x hx.1
    have hnot : ¬ (0 < S.targetHeight x ∧ S.targetHeight x < hbar) := hx.2
    by_contra hlt
    exact hnot ⟨hpos, lt_of_not_ge hlt⟩
  have hBE_le : ∀ x ∈ B \ E, S.targetHeight x ≤ hbar := fun _ hx => hx.1.2.le
  have hIntB1 : IntegrableOn S.targetHeight B S.μImg := by
    by_contra hnot
    have h0 : ∫ x in B, S.targetHeight x ∂S.μImg = 0 := integral_undef hnot
    have h1 := S.hslab_mom1 hbar hhbar_pos
    have hpos : 0 < (1 / 2 : ℝ) * areaOmega * hbar ^ 2 := by positivity
    dsimp [B] at h0
    linarith
  have hIntB2 : IntegrableOn (fun x => (S.targetHeight x) ^ 2) B S.μImg := by
    by_contra hnot
    have h0 : ∫ x in B, (S.targetHeight x) ^ 2 ∂S.μImg = 0 := integral_undef hnot
    have h1 := S.hslab_mom2 hbar hhbar_pos
    have hpos : 0 < (1 / 3 : ℝ) * areaOmega * hbar ^ 3 := by positivity
    dsimp [B] at h0
    linarith
  refine ⟨?_, ?_⟩
  · have hsplitE := integral_inter_add_sdiff hB_meas S.htarget_int_E
    have hsplitB := integral_inter_add_sdiff hE_meas hIntB1
    rw [Set.inter_comm B E] at hsplitB
    have hconst_EB : IntegrableOn (fun _ : S.ImgSpace => hbar) (E \ B) S.μImg :=
      integrableOn_const hEB_fin
    have hconst_BE : IntegrableOn (fun _ : S.ImgSpace => hbar) (B \ E) S.μImg :=
      integrableOn_const hBE_fin
    have hlow : S.μImg.real (E \ B) * hbar ≤ ∫ x in E \ B, S.targetHeight x ∂S.μImg := by
      have hc : (∫ _ in E \ B, hbar ∂S.μImg) = S.μImg.real (E \ B) * hbar := by
        rw [setIntegral_const, smul_eq_mul]
      rw [← hc]
      exact setIntegral_mono_on hconst_EB (S.htarget_int_E.mono_set sdiff_subset) hEB_meas hEB_ge
    have hhigh : (∫ x in B \ E, S.targetHeight x ∂S.μImg) ≤ S.μImg.real (B \ E) * hbar := by
      have hc : (∫ _ in B \ E, hbar ∂S.μImg) = S.μImg.real (B \ E) * hbar := by
        rw [setIntegral_const, smul_eq_mul]
      rw [← hc]
      exact setIntegral_mono_on (hIntB1.mono_set sdiff_subset) hconst_BE hBE_meas hBE_le
    rw [hdiff_vol] at hlow
    have hmom := S.hslab_mom1 hbar hhbar_pos
    change (∫ x in B, S.targetHeight x ∂S.μImg) = (1 / 2 : ℝ) * areaOmega * hbar ^ 2 at hmom
    change (1 / 2 : ℝ) * areaOmega * hbar ^ 2 ≤ ∫ x in E, S.targetHeight x ∂S.μImg
    linarith
  · intro htarget2_int_E
    have hsplitE := integral_inter_add_sdiff hB_meas htarget2_int_E
    have hsplitB := integral_inter_add_sdiff hE_meas hIntB2
    rw [Set.inter_comm B E] at hsplitB
    have hconst_EB : IntegrableOn (fun _ : S.ImgSpace => hbar ^ 2) (E \ B) S.μImg :=
      integrableOn_const hEB_fin
    have hconst_BE : IntegrableOn (fun _ : S.ImgSpace => hbar ^ 2) (B \ E) S.μImg :=
      integrableOn_const hBE_fin
    have hlow : S.μImg.real (E \ B) * hbar ^ 2 ≤ ∫ x in E \ B, (S.targetHeight x) ^ 2 ∂S.μImg := by
      have hc : (∫ _ in E \ B, hbar ^ 2 ∂S.μImg) = S.μImg.real (E \ B) * hbar ^ 2 := by
        rw [setIntegral_const, smul_eq_mul]
      rw [← hc]
      refine setIntegral_mono_on hconst_EB (htarget2_int_E.mono_set sdiff_subset) hEB_meas ?_
      intro x hx
      have h1 := hEB_ge x hx
      nlinarith
    have hhigh : (∫ x in B \ E, (S.targetHeight x) ^ 2 ∂S.μImg) ≤ S.μImg.real (B \ E) * hbar ^ 2 := by
      have hc : (∫ _ in B \ E, hbar ^ 2 ∂S.μImg) = S.μImg.real (B \ E) * hbar ^ 2 := by
        rw [setIntegral_const, smul_eq_mul]
      rw [← hc]
      refine setIntegral_mono_on (hIntB2.mono_set sdiff_subset) hconst_BE hBE_meas ?_
      intro x hx
      have hpos : 0 < S.targetHeight x := hx.1.1
      have h1 := hBE_le x hx
      nlinarith
    rw [hdiff_vol] at hlow
    have hmom := S.hslab_mom2 hbar hhbar_pos
    change (∫ x in B, (S.targetHeight x) ^ 2 ∂S.μImg) = (1 / 3 : ℝ) * areaOmega * hbar ^ 3 at hmom
    change (1 / 3 : ℝ) * areaOmega * hbar ^ 3 ≤ ∫ x in E, (S.targetHeight x) ^ 2 ∂S.μImg
    linarith

/-- Theorem 2(3) (`thm:actuation`, Part 3, Eqs. `eq:thm2_confined` & `eq:thm2_confined_grad`):
3D confined-swelling heterogeneity–distortion inequality across arbitrary folds:
1. `⟨J²⟩ * (V₀⁻¹ ∫ |∂₃χ₃|²) ≥ (π² / 16) ⟨J⟩⁴` and `V₀⁻¹ ∫ |∂₃χ₃|² ≥ (π² / 16) ⟨J⟩⁴ / ⟨J²⟩`.
2. If `J ≡ J₀` a.e. (`J₀ > 0`), the constant sharpens to `V₀⁻¹ ∫ |∂₃χ₃|² ≥ (π² / 12) J₀²`.
3. Under horizontal periodicity (where `V₀⁻¹ ∫ (|∂₁χ₁|² + |∂₂χ₂|²) ≥ 2` and
   `frobNormSq F ≥ |∂₁χ₁|² + |∂₂χ₂|² + |∂₃χ₃|²`),
   `V₀⁻¹ ∫ |∇χ|_F² ≥ 2 + (π² / 16) ⟨J⟩⁴ / ⟨J²⟩` (and `≥ 2 + (π² / 12) J₀²` for uniform `J ≡ J₀`). -/
theorem theorem_2_part3
    {Ω₀ : Set E3} (hΩ_meas : MeasurableSet Ω₀) (hΩ_pos : 0 < volReal Ω₀) (hΩ_fin : volume Ω₀ ≠ ⊤)
    {H areaOmega : ℝ} (hH : 0 < H) (hArea : 0 < areaOmega)
    (S : ConfinedSlabData Ω₀ H areaOmega) :
    (Real.pi ^ 2 / 16) * (volAvg Ω₀ S.J) ^ 4 ≤
      volAvg Ω₀ (fun X => (S.J X) ^ 2) * volAvg Ω₀ (fun X => (S.d3chi3 X) ^ 2) ∧
    (Real.pi ^ 2 / 16) * (volAvg Ω₀ S.J) ^ 4 / volAvg Ω₀ (fun X => (S.J X) ^ 2) ≤
      volAvg Ω₀ (fun X => (S.d3chi3 X) ^ 2) ∧
    (∀ J₀ : ℝ, 0 < J₀ → (∀ᵐ X ∂(volume.restrict Ω₀), S.J X = J₀) →
      IntegrableOn (fun x => (S.targetHeight x) ^ 2) S.imgSet S.μImg →
      (∫ X in Ω₀, (S.chi3 X) ^ 2 * S.J X) = (∫ x in S.imgSet, (S.targetHeight x) ^ 2 ∂S.μImg) →
      (Real.pi ^ 2 / 12) * J₀ ^ 2 ≤ volAvg Ω₀ (fun X => (S.d3chi3 X) ^ 2)) ∧
    (∀ (F : E3 → M3),
      IntegrableOn (fun X => frobNormSq (F X)) Ω₀ volume →
      (∀ᵐ X ∂(volume.restrict Ω₀), (F X 0 0) ^ 2 + (F X 1 1) ^ 2 + (S.d3chi3 X) ^ 2 ≤ frobNormSq (F X)) →
      IntegrableOn (fun X => (F X 0 0) ^ 2 + (F X 1 1) ^ 2) Ω₀ volume →
      2 ≤ volAvg Ω₀ (fun X => (F X 0 0) ^ 2 + (F X 1 1) ^ 2) →
      2 + (Real.pi ^ 2 / 16) * (volAvg Ω₀ S.J) ^ 4 / volAvg Ω₀ (fun X => (S.J X) ^ 2) ≤
        volAvg Ω₀ (fun X => frobNormSq (F X)) ∧
      (∀ J₀ : ℝ, 0 < J₀ → (∀ᵐ X ∂(volume.restrict Ω₀), S.J X = J₀) →
        IntegrableOn (fun x => (S.targetHeight x) ^ 2) S.imgSet S.μImg →
        (∫ X in Ω₀, (S.chi3 X) ^ 2 * S.J X) = (∫ x in S.imgSet, (S.targetHeight x) ^ 2 ∂S.μImg) →
        2 + (Real.pi ^ 2 / 12) * J₀ ^ 2 ≤ volAvg Ω₀ (fun X => frobNormSq (F X)))) := by
  let _ := hΩ_fin
  let V₀ : ℝ := volReal Ω₀
  have hV_pos : 0 < V₀ := hΩ_pos
  have hV_ne : V₀ ≠ 0 := hV_pos.ne'
  have hH_ne : H ≠ 0 := hH.ne'
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hpi_ne : Real.pi ≠ 0 := hpi_pos.ne'
  let A : ℝ := ∫ X in Ω₀, (S.chi3 X) ^ 2
  let B : ℝ := ∫ X in Ω₀, (S.J X) ^ 2
  let C : ℝ := ∫ X in Ω₀, S.chi3 X * S.J X
  let D : ℝ := ∫ X in Ω₀, (S.d3chi3 X) ^ 2
  have hB_pos : 0 < B :=
    setIntegral_pos_of_ae_pos hΩ_pos S.hJ2_int (S.hJ_pos.mono fun _ hX => sq_pos_of_pos hX)
  have hJ2_avg_pos : 0 < volAvg Ω₀ (fun X => (S.J X) ^ 2) := by
    unfold volAvg
    exact mul_pos (inv_pos.mpr hΩ_pos) hB_pos
  -- Elementary quadratic Cauchy-Schwarz: C ^ 2 ≤ A * B
  have hCS : C ^ 2 ≤ A * B := by
    let q : E3 → ℝ := fun X =>
      (B ^ 2 * (S.chi3 X) ^ 2 - (2 * B * C) * (S.chi3 X * S.J X)) + C ^ 2 * (S.J X) ^ 2
    have hq_nn : 0 ≤ ∫ X in Ω₀, q X := by
      refine integral_nonneg fun X => ?_
      have heq : q X = (B * S.chi3 X - C * S.J X) ^ 2 := by
        dsimp [q]
        ring
      rw [heq]
      exact sq_nonneg _
    have hq_eq : (∫ X in Ω₀, q X) = (B ^ 2 * A - (2 * B * C) * C) + C ^ 2 * B := by
      have h1 : IntegrableOn (fun X => B ^ 2 * (S.chi3 X) ^ 2) Ω₀ volume :=
        S.hchi3_sq_int.const_mul (B ^ 2)
      have h2 : IntegrableOn (fun X => (2 * B * C) * (S.chi3 X * S.J X)) Ω₀ volume :=
        S.hchi3J_int.const_mul (2 * B * C)
      have h3 : IntegrableOn (fun X => C ^ 2 * (S.J X) ^ 2) Ω₀ volume :=
        S.hJ2_int.const_mul (C ^ 2)
      calc (∫ X in Ω₀, q X)
          = (∫ X in Ω₀, (B ^ 2 * (S.chi3 X) ^ 2 - (2 * B * C) * (S.chi3 X * S.J X))) +
              (∫ X in Ω₀, C ^ 2 * (S.J X) ^ 2) := integral_add (h1.sub h2) h3
        _ = ((∫ X in Ω₀, B ^ 2 * (S.chi3 X) ^ 2) -
              (∫ X in Ω₀, (2 * B * C) * (S.chi3 X * S.J X))) +
              (∫ X in Ω₀, C ^ 2 * (S.J X) ^ 2) := by rw [integral_sub h1 h2]
        _ = (B ^ 2 * A - (2 * B * C) * C) + C ^ 2 * B := by
            rw [integral_const_mul, integral_const_mul, integral_const_mul]
    rw [hq_eq] at hq_nn
    nlinarith
  have hbat := bathtub_slab_moments hΩ_meas hH hArea S
  have hM1 : (1 / 2 : ℝ) * V₀ * H * (volAvg Ω₀ S.J) ^ 2 ≤ C := by
    have hb1 := hbat.1
    rw [← S.hcov_mom1] at hb1
    have hLHS : (1 / 2 : ℝ) * areaOmega * (volAvg Ω₀ S.J * H) ^ 2 =
        (1 / 2 : ℝ) * V₀ * H * (volAvg Ω₀ S.J) ^ 2 := by
      dsimp [V₀]
      rw [S.hvol_eq]
      ring
    dsimp [C]
    linarith
  have hM1_sq : (1 / 4 : ℝ) * V₀ ^ 2 * H ^ 2 * (volAvg Ω₀ S.J) ^ 4 ≤ C ^ 2 := by
    have hL_nn : 0 ≤ (1 / 2 : ℝ) * V₀ * H * (volAvg Ω₀ S.J) ^ 2 := by positivity
    nlinarith
  have hAD_B : A * B ≤ ((4 * H ^ 2 / Real.pi ^ 2) * D) * B :=
    mul_le_mul_of_nonneg_right S.hpoincare_1d hB_pos.le
  have hchain :
      (1 / 4 : ℝ) * V₀ ^ 2 * H ^ 2 * (volAvg Ω₀ S.J) ^ 4 ≤
        ((4 * H ^ 2 / Real.pi ^ 2) * D) * B :=
    le_trans hM1_sq (le_trans hCS hAD_B)
  have hpart1 :
      (Real.pi ^ 2 / 16) * (volAvg Ω₀ S.J) ^ 4 ≤
        volAvg Ω₀ (fun X => (S.J X) ^ 2) * volAvg Ω₀ (fun X => (S.d3chi3 X) ^ 2) := by
    have hfac_pos : 0 < Real.pi ^ 2 / (4 * H ^ 2 * V₀ ^ 2) := by positivity
    have hm := mul_le_mul_of_nonneg_left hchain hfac_pos.le
    have hL : (Real.pi ^ 2 / (4 * H ^ 2 * V₀ ^ 2)) *
        ((1 / 4 : ℝ) * V₀ ^ 2 * H ^ 2 * (volAvg Ω₀ S.J) ^ 4) =
        (Real.pi ^ 2 / 16) * (volAvg Ω₀ S.J) ^ 4 := by
      field_simp
      ring
    have hR : (Real.pi ^ 2 / (4 * H ^ 2 * V₀ ^ 2)) * (((4 * H ^ 2 / Real.pi ^ 2) * D) * B) =
        volAvg Ω₀ (fun X => (S.J X) ^ 2) * volAvg Ω₀ (fun X => (S.d3chi3 X) ^ 2) := by
      unfold volAvg
      dsimp [V₀, B, D] at *
      field_simp
    linarith
  have hpart2 :
      (Real.pi ^ 2 / 16) * (volAvg Ω₀ S.J) ^ 4 / volAvg Ω₀ (fun X => (S.J X) ^ 2) ≤
        volAvg Ω₀ (fun X => (S.d3chi3 X) ^ 2) := by
    rw [div_le_iff₀ hJ2_avg_pos]
    linarith
  have hpart3 : ∀ J₀ : ℝ, 0 < J₀ → (∀ᵐ X ∂(volume.restrict Ω₀), S.J X = J₀) →
      IntegrableOn (fun x => (S.targetHeight x) ^ 2) S.imgSet S.μImg →
      (∫ X in Ω₀, (S.chi3 X) ^ 2 * S.J X) = (∫ x in S.imgSet, (S.targetHeight x) ^ 2 ∂S.μImg) →
      (Real.pi ^ 2 / 12) * J₀ ^ 2 ≤ volAvg Ω₀ (fun X => (S.d3chi3 X) ^ 2) := by
    intro J₀ hJ₀_pos hJ₀_ae htarget2_int_E hcov_mom2
    have hJ₀_ne : J₀ ≠ 0 := hJ₀_pos.ne'
    have hJ_int_eq : (∫ X in Ω₀, S.J X) = V₀ * J₀ := by
      rw [integral_congr_ae hJ₀_ae, setIntegral_const, measureReal_def, smul_eq_mul]
      rfl
    have hJ_avg_eq : volAvg Ω₀ S.J = J₀ := by
      unfold volAvg
      rw [hJ_int_eq]
      dsimp [V₀] at hV_ne ⊢
      field_simp
    have hb2 := hbat.2 htarget2_int_E
    rw [← hcov_mom2, hJ_avg_eq] at hb2
    have hmom2_eq : (∫ X in Ω₀, (S.chi3 X) ^ 2 * S.J X) = J₀ * A := by
      have hae : (fun X => (S.chi3 X) ^ 2 * S.J X) =ᵐ[volume.restrict Ω₀]
          (fun X => J₀ * (S.chi3 X) ^ 2) :=
        hJ₀_ae.mono fun X hX => by dsimp only; rw [hX, mul_comm]
      dsimp [A]
      rw [integral_congr_ae hae, integral_const_mul]
    rw [hmom2_eq] at hb2
    have hLHS : (1 / 3 : ℝ) * areaOmega * (J₀ * H) ^ 3 =
        (1 / 3 : ℝ) * V₀ * H ^ 2 * J₀ ^ 3 := by
      dsimp [V₀]
      rw [S.hvol_eq]
      ring
    rw [hLHS] at hb2
    have hA_D : J₀ * A ≤ J₀ * ((4 * H ^ 2 / Real.pi ^ 2) * D) :=
      mul_le_mul_of_nonneg_left S.hpoincare_1d hJ₀_pos.le
    have hchain2 : (1 / 3 : ℝ) * V₀ * H ^ 2 * J₀ ^ 3 ≤ J₀ * ((4 * H ^ 2 / Real.pi ^ 2) * D) :=
      le_trans hb2 hA_D
    have hfac_pos : 0 < Real.pi ^ 2 / (4 * H ^ 2 * V₀ * J₀) := by positivity
    have hm := mul_le_mul_of_nonneg_left hchain2 hfac_pos.le
    have hL : (Real.pi ^ 2 / (4 * H ^ 2 * V₀ * J₀)) * ((1 / 3 : ℝ) * V₀ * H ^ 2 * J₀ ^ 3) =
        (Real.pi ^ 2 / 12) * J₀ ^ 2 := by
      field_simp
      ring
    have hR : (Real.pi ^ 2 / (4 * H ^ 2 * V₀ * J₀)) * (J₀ * ((4 * H ^ 2 / Real.pi ^ 2) * D)) =
        volAvg Ω₀ (fun X => (S.d3chi3 X) ^ 2) := by
      unfold volAvg
      dsimp [V₀, D] at *
      field_simp
    linarith
  refine ⟨hpart1, hpart2, hpart3, ?_⟩
  intro F hF_int hF_le hF01_int hF01_ge
  have hint_le :
      (∫ X in Ω₀, (F X 0 0) ^ 2 + (F X 1 1) ^ 2) + (∫ X in Ω₀, (S.d3chi3 X) ^ 2) ≤
        ∫ X in Ω₀, frobNormSq (F X) := by
    rw [← integral_add hF01_int S.hd3_sq_int]
    exact setIntegral_mono_ae_restrict (hF01_int.add S.hd3_sq_int) hF_int hF_le
  have havg_le :
      volAvg Ω₀ (fun X => (F X 0 0) ^ 2 + (F X 1 1) ^ 2) +
        volAvg Ω₀ (fun X => (S.d3chi3 X) ^ 2) ≤
        volAvg Ω₀ (fun X => frobNormSq (F X)) := by
    unfold volAvg
    have hm := mul_le_mul_of_nonneg_left hint_le (inv_pos.mpr hΩ_pos).le
    linarith
  refine ⟨by linarith, ?_⟩
  intro J₀ hJ₀_pos hJ₀_ae htarget2_int_E hcov_mom2
  have h3 := hpart3 J₀ hJ₀_pos hJ₀_ae htarget2_int_E hcov_mom2
  linarith

end PolymerGelSwelling

end
