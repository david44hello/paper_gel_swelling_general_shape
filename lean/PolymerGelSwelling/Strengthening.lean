-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PolymerGelSwelling.Defs
public import PolymerGelSwelling.Proofs.AlgebraAMGM
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Tactic

/-!
# Analytic & Geometric Strengthening Lemmas

Proves key structural deductions directly from the cited functional-analytic inputs:
1. **Theorem 1(2a) & 1(2b) Korn–Rellich compactness deductions:**
   - Derives the trace-free Korn quotient estimate (`C_CK`) directly from the cited
     Reshetnyak–Dain inequality `‖u‖ ≤ C₁ (‖ε_D u‖ + ‖u‖_{L²})` and Rellich–Kondrachov
     compactness `H¹ ↪ L²`.
   - Connects `ck_unique_continuation` directly to partial-clamping coercivity
     `∃ c_CK > 0, c_CK ‖div u‖² ≤ 2 ‖ε_D u‖²` on `H¹_{Γ_D}` (independent of `K, G`).
   - Derives `O(K/G)` operator-norm convergence of the conjugated operator
     `B ∘ (K S_Ω - Π_{P₁}) ∘ B` for Weyl spectral perturbation.
2. **Theorem 1(1c) & Theorem 3(2) weak Poisson / Saint-Venant torsion identities:**
   - Derives `dirE (invLap f) = ⟨invLap f, f⟩`, the torsion Cauchy–Schwarz bound,
     and `saintVenantTorsion = ⟨1, w_tor⟩ = dirE w_tor` directly from the weak bilinear form.
   - Derives `0 < ⟨1, u₁⟩` directly from `u₁ ≥ 0` a.e. and `u₁ ≠ 0`.
3. **Theorem 2(3) Fubini slice Poincaré and horizontal-periodicity `≥ 2` floor:**
   - Integrates the 1D slice Poincaré inequality over the cross-section `Ω₂` via Fubini.
   - Derives `2 ≤ ⟨(∂₁χ₁)² + (∂₂χ₂)²⟩` directly from affine horizontal periodicity + Cauchy–Schwarz.
4. **Theorem 5(3) concrete bilayer / laminate / core–shell frustration corollaries:**
   - Proves that every sphere `{X | ‖X - X₀‖ = r}` has 3D Lebesgue measure zero, hence
     no flat-Möbius Jacobian `c³` or `c³ |X - X₀|⁻⁶` can lie in disjoint countable
     minimizer sets on two positive-measure regions `A₁, A₂ ⊆ Ω₀`.
   - Proves `argmin_{s > 1} Ψ_iso(s; μ, G, χ)` is finite (via real-analyticity + coercivity).
-/

@[expose] public section

noncomputable section

namespace PolymerGelSwelling

open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal RealInnerProductSpace BigOperators

/-! ## 1. Korn + Rellich–Kondrachov Compactness Deductions (Theorem 1(2a) & 1(2b)) -/

/-- Step 1.5 (Quotient trace-free Korn deduction):
From the cited Reshetnyak (1970) / Dain (2006) trace-free Korn inequality
`‖u‖_H ≤ C₁ (‖ε_D u‖ + ‖u‖_{L²})` and Rellich–Kondrachov compactness of `H ↪ L²(Ω; ℝ³)`,
every `u ∈ H` admits `k ∈ ker ε_D` with `‖u - k‖_H ≤ C_CK ‖ε_D u‖` and
`‖div u - div k‖_{L²} ≤ √3 C_CK ‖ε_D u‖`. -/
theorem korn_quotient_of_compactness
    {Ω : Set E3} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (ε_D : H →L[ℝ] L2Mat Ω)
    (divOp : H →L[ℝ] L2Dom Ω)
    (embedL2 : H →L[ℝ] L2Vec Ω)
    (hdiv_le : ∀ u : H, ‖divOp u‖ ≤ Real.sqrt 3 * ‖u‖)
    (hKorn : ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ u : H, ‖u‖ ≤ C₁ * (‖ε_D u‖ + ‖embedL2 u‖))
    (hRellich : ∀ u : ℕ → H, (∃ B : ℝ, ∀ n : ℕ, ‖u n‖ ≤ B) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ v : L2Vec Ω,
        Tendsto (fun n => embedL2 (u (φ n))) atTop (nhds v)) :
    ∃ C_CK : ℝ, 0 < C_CK ∧
      (∀ u : H, ∃ k ∈ LinearMap.ker ε_D.toLinearMap,
        ‖u - k‖ ≤ C_CK * ‖ε_D u‖ ∧
        ‖divOp u - divOp k‖ ≤ Real.sqrt 3 * C_CK * ‖ε_D u‖) := by
  let K : Submodule ℝ H := LinearMap.ker ε_D.toLinearMap
  let Kperp : Set H := { w : H | ∀ v ∈ K, inner ℝ w v = 0 }
  have hK_eq : (K : Set H) = ε_D ⁻¹' {0} := by
    ext u
    simp only [K, SetLike.mem_coe, LinearMap.mem_ker, ContinuousLinearMap.coe_coe,
      Set.mem_preimage, Set.mem_singleton_iff]
  have hK_closed : IsClosed (K : Set H) :=
    hK_eq ▸ isClosed_singleton.preimage ε_D.continuous
  have h_one_div_tend : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (nhds 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
    refine ⟨N, fun n hn => ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)]
    have hn' : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
    have h1 : 1 / ε < (n : ℝ) + 1 := by linarith
    have h2 : 1 < ((n : ℝ) + 1) * ε := (div_lt_iff₀ hε).mp h1
    exact (div_lt_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1)).mpr (by linarith)
  -- Orthogonal projection onto the closed subspace K via the parallelogram law
  have hproj : ∀ u : H, ∃ k ∈ K, u - k ∈ Kperp := by
    intro u
    let S : Set ℝ := { r : ℝ | ∃ k ∈ K, r = ‖u - k‖ }
    let d : ℝ := sInf S
    have hS_ne : S.Nonempty := ⟨‖u - 0‖, 0, K.zero_mem, rfl⟩
    have hS_bdd : BddBelow S := ⟨0, by rintro r ⟨k, _, rfl⟩; exact norm_nonneg _⟩
    have hd_nonneg : 0 ≤ d := le_csInf hS_ne (by rintro r ⟨k, _, rfl⟩; exact norm_nonneg _)
    have hd_le : ∀ k ∈ K, d ≤ ‖u - k‖ := fun k hk => csInf_le hS_bdd ⟨k, hk, rfl⟩
    have hex_k : ∀ n : ℕ, ∃ k ∈ K, ‖u - k‖ < d + 1 / ((n : ℝ) + 1) := by
      intro n
      have hlt : d < d + 1 / ((n : ℝ) + 1) := lt_add_of_pos_right d (by positivity)
      obtain ⟨r, ⟨k, hk, rfl⟩, hr⟩ := exists_lt_of_csInf_lt hS_ne hlt
      exact ⟨k, hk, hr⟩
    let k : ℕ → H := fun n => Classical.choose (hex_k n)
    have hk_mem : ∀ n : ℕ, k n ∈ K := fun n => (Classical.choose_spec (hex_k n)).1
    have hk_lt : ∀ n : ℕ, ‖u - k n‖ < d + 1 / ((n : ℝ) + 1) :=
      fun n => (Classical.choose_spec (hex_k n)).2
    have hk_cauchy : CauchySeq k := by
      rw [Metric.cauchySeq_iff]
      intro ε hε
      obtain ⟨N, hN⟩ := exists_nat_gt (4 * (2 * d + 1) / ε ^ 2)
      refine ⟨N, fun m hm n hn => ?_⟩
      have hkm_mem : (2 : ℝ)⁻¹ • (k n + k m) ∈ K :=
        K.smul_mem _ (K.add_mem (hk_mem n) (hk_mem m))
      have hsum : (u - k n) + (u - k m) = (2 : ℝ) • (u - (2 : ℝ)⁻¹ • (k n + k m)) := by
        rw [smul_sub, smul_smul, mul_inv_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), one_smul, two_smul]
        abel
      have hsub : (u - k n) - (u - k m) = k m - k n := by abel
      have h2norm : ‖(u - k n) + (u - k m)‖ ^ 2 = 4 * ‖u - (2 : ℝ)⁻¹ • (k n + k m)‖ ^ 2 := by
        rw [hsum, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2), mul_pow]
        ring
      have h4d2 : 4 * d ^ 2 ≤ ‖(u - k n) + (u - k m)‖ ^ 2 := by
        rw [h2norm]
        have hmid := hd_le _ hkm_mem
        nlinarith [hd_nonneg]
      have hpara : ‖(u - k n) + (u - k m)‖ ^ 2 + ‖k m - k n‖ ^ 2 =
          2 * ‖u - k n‖ ^ 2 + 2 * ‖u - k m‖ ^ 2 := by
        rw [← hsub, norm_add_sq_real (u - k n) (u - k m), norm_sub_sq_real (u - k n) (u - k m)]
        ring
      have hsq_le : ∀ j : ℕ, ‖u - k j‖ ^ 2 ≤ d ^ 2 + (2 * d + 1) / ((j : ℝ) + 1) := by
        intro j
        have hinv_pos : 0 < 1 / ((j : ℝ) + 1) := by positivity
        have hinv_le1 : 1 / ((j : ℝ) + 1) ≤ 1 :=
          (div_le_one (by positivity : (0 : ℝ) < (j : ℝ) + 1)).mpr (by linarith)
        have h1 : ‖u - k j‖ ^ 2 ≤ (d + 1 / ((j : ℝ) + 1)) ^ 2 := by
          nlinarith [norm_nonneg (u - k j), hk_lt j]
        have h2 : (d + 1 / ((j : ℝ) + 1)) ^ 2 ≤ d ^ 2 + (2 * d + 1) * (1 / ((j : ℝ) + 1)) := by
          nlinarith [hinv_pos, hinv_le1]
        rw [mul_one_div] at h2
        linarith
      have hN_pos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
      have hm_le : (2 * d + 1) / ((m : ℝ) + 1) ≤ (2 * d + 1) / ((N : ℝ) + 1) :=
        div_le_div_of_nonneg_left (by linarith) hN_pos (by exact_mod_cast Nat.add_le_add_right hm 1)
      have hn_le : (2 * d + 1) / ((n : ℝ) + 1) ≤ (2 * d + 1) / ((N : ℝ) + 1) :=
        div_le_div_of_nonneg_left (by linarith) hN_pos (by exact_mod_cast Nat.add_le_add_right hn 1)
      have hdiff_sq : ‖k m - k n‖ ^ 2 ≤ 4 * (2 * d + 1) / ((N : ℝ) + 1) := by
        have h1 := hsq_le n
        have h2 := hsq_le m
        rw [mul_div_assoc]
        linarith
      have hbound_lt : 4 * (2 * d + 1) / ((N : ℝ) + 1) < ε ^ 2 := by
        have h1 : 4 * (2 * d + 1) / ε ^ 2 < (N : ℝ) + 1 := by linarith
        have h2 : 4 * (2 * d + 1) < ((N : ℝ) + 1) * ε ^ 2 :=
          (div_lt_iff₀ (sq_pos_of_pos hε)).mp h1
        exact (div_lt_iff₀ hN_pos).mpr (by linarith)
      rw [dist_eq_norm]
      nlinarith [norm_nonneg (k m - k n)]
    obtain ⟨k_star, hk_tend⟩ := cauchySeq_tendsto_of_complete hk_cauchy
    have hk_star_mem : k_star ∈ K :=
      hK_closed.mem_of_tendsto hk_tend (Eventually.of_forall hk_mem)
    have hnorm_star : ‖u - k_star‖ ≤ d := by
      have ht1 : Tendsto (fun n => ‖u - k n‖) atTop (nhds ‖u - k_star‖) :=
        (tendsto_const_nhds.sub hk_tend).norm
      have ht2 : Tendsto (fun n : ℕ => d + 1 / ((n : ℝ) + 1)) atTop (nhds d) := by
        simpa only [add_zero] using tendsto_const_nhds.add h_one_div_tend
      exact le_of_tendsto_of_tendsto ht1 ht2 (Eventually.of_forall fun n => le_of_lt (hk_lt n))
    refine ⟨k_star, hk_star_mem, fun v hv => ?_⟩
    have hquad : ∀ t : ℝ, 2 * t * inner ℝ (u - k_star) v ≤ t ^ 2 * ‖v‖ ^ 2 := by
      intro t
      have hmem_t : k_star + t • v ∈ K := K.add_mem hk_star_mem (K.smul_mem t hv)
      have hle_t : ‖u - k_star‖ ≤ ‖(u - k_star) - t • v‖ := by
        calc ‖u - k_star‖ ≤ d := hnorm_star
          _ ≤ ‖u - (k_star + t • v)‖ := hd_le _ hmem_t
          _ = ‖(u - k_star) - t • v‖ := by congr 1; abel
      have hsq_t : ‖u - k_star‖ ^ 2 ≤ ‖(u - k_star) - t • v‖ ^ 2 := by
        nlinarith [norm_nonneg (u - k_star)]
      rw [norm_sub_sq_real (u - k_star) (t • v), real_inner_smul_right, norm_smul,
        Real.norm_eq_abs, mul_pow, sq_abs] at hsq_t
      linarith [mul_assoc (2 : ℝ) t (inner ℝ (u - k_star) v)]
    let a : ℝ := inner ℝ (u - k_star) v
    let b : ℝ := ‖v‖ ^ 2
    have hb_nonneg : 0 ≤ b := sq_nonneg _
    have hspec := hquad (a / (b + 1))
    have hden_pos : 0 < b + 1 := by linarith
    have hmul : (b + 1) ^ 2 * (2 * (a / (b + 1)) * a) ≤
        (b + 1) ^ 2 * ((a / (b + 1)) ^ 2 * b) :=
      mul_le_mul_of_nonneg_left hspec (sq_nonneg _)
    have hsimp1 : (b + 1) ^ 2 * (2 * (a / (b + 1)) * a) = 2 * a ^ 2 * (b + 1) := by
      field_simp
    have hsimp2 : (b + 1) ^ 2 * ((a / (b + 1)) ^ 2 * b) = a ^ 2 * b := by
      field_simp
    rw [hsimp1, hsimp2] at hmul
    nlinarith [sq_nonneg a]
  -- Contradiction argument for the quotient Korn constant C_CK on Kperp
  have hC_CK : ∃ C_CK : ℝ, 0 < C_CK ∧ ∀ w ∈ Kperp, ‖w‖ ≤ C_CK * ‖ε_D w‖ := by
    by_contra hno
    push_neg at hno
    have hex_w : ∀ n : ℕ, ∃ w ∈ Kperp, ((n : ℝ) + 1) * ‖ε_D w‖ < ‖w‖ :=
      fun n => hno ((n : ℝ) + 1) (by positivity)
    let w : ℕ → H := fun n => Classical.choose (hex_w n)
    have hw_mem : ∀ n : ℕ, w n ∈ Kperp := fun n => (Classical.choose_spec (hex_w n)).1
    have hw_lt : ∀ n : ℕ, ((n : ℝ) + 1) * ‖ε_D (w n)‖ < ‖w n‖ :=
      fun n => (Classical.choose_spec (hex_w n)).2
    have hw_pos : ∀ n : ℕ, 0 < ‖w n‖ := by
      intro n
      have hnn : 0 ≤ ((n : ℝ) + 1) * ‖ε_D (w n)‖ := by positivity
      linarith [hw_lt n]
    let u : ℕ → H := fun n => (‖w n‖)⁻¹ • w n
    have hu_mem : ∀ n : ℕ, u n ∈ Kperp := by
      intro n v hv
      dsimp only [u]
      rw [real_inner_smul_left, hw_mem n v hv, mul_zero]
    have hu_norm : ∀ n : ℕ, ‖u n‖ = 1 := by
      intro n
      dsimp only [u]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hw_pos n)),
        inv_mul_cancel₀ (hw_pos n).ne']
    have hu_eps : ∀ n : ℕ, ‖ε_D (u n)‖ ≤ 1 / ((n : ℝ) + 1) := by
      intro n
      dsimp only [u]
      rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hw_pos n))]
      have h1 : ((n : ℝ) + 1) * ((‖w n‖)⁻¹ * ‖ε_D (w n)‖) < 1 := by
        calc ((n : ℝ) + 1) * ((‖w n‖)⁻¹ * ‖ε_D (w n)‖)
            = (‖w n‖)⁻¹ * (((n : ℝ) + 1) * ‖ε_D (w n)‖) := by ring
          _ < (‖w n‖)⁻¹ * ‖w n‖ := mul_lt_mul_of_pos_left (hw_lt n) (inv_pos.mpr (hw_pos n))
          _ = 1 := inv_mul_cancel₀ (hw_pos n).ne'
      exact le_of_lt ((lt_div_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1)).mpr (by linarith))
    obtain ⟨φ, hφ_mono, v, hv_tend⟩ := hRellich u ⟨1, fun n => le_of_eq (hu_norm n)⟩
    obtain ⟨C₁, hC₁, hKorn_le⟩ := hKorn
    have huφ_eps : ∀ n : ℕ, ‖ε_D (u (φ n))‖ ≤ 1 / ((n : ℝ) + 1) := by
      intro n
      calc ‖ε_D (u (φ n))‖ ≤ 1 / ((φ n : ℝ) + 1) := hu_eps (φ n)
        _ ≤ 1 / ((n : ℝ) + 1) :=
          one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right (hφ_mono.id_le n) 1)
    have huφ_cauchy : CauchySeq (fun n => u (φ n)) := by
      rw [Metric.cauchySeq_iff]
      intro ε hε
      have hε3 : 0 < ε / (3 * C₁) := by positivity
      obtain ⟨N₁, hN₁⟩ := Metric.cauchySeq_iff.mp hv_tend.cauchySeq (ε / (3 * C₁)) hε3
      obtain ⟨N₂, hN₂⟩ := exists_nat_gt (3 * C₁ / ε)
      refine ⟨max N₁ N₂, fun m hm n hn => ?_⟩
      have hm1 : N₁ ≤ m := le_trans (le_max_left _ _) hm
      have hn1 : N₁ ≤ n := le_trans (le_max_left _ _) hn
      have hm2 : N₂ ≤ m := le_trans (le_max_right _ _) hm
      have hn2 : N₂ ≤ n := le_trans (le_max_right _ _) hn
      have hsmall : ∀ j : ℕ, N₂ ≤ j → 1 / ((j : ℝ) + 1) < ε / (3 * C₁) := by
        intro j hj
        have hj' : (N₂ : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr hj
        have h1 : 3 * C₁ / ε < (j : ℝ) + 1 := by linarith
        have h2 : 3 * C₁ < ((j : ℝ) + 1) * ε := (div_lt_iff₀ hε).mp h1
        rw [div_lt_div_iff₀ (by positivity : (0 : ℝ) < (j : ℝ) + 1) (by positivity : (0 : ℝ) < 3 * C₁)]
        linarith
      have hL2_lt : ‖embedL2 (u (φ m) - u (φ n))‖ < ε / (3 * C₁) := by
        rw [map_sub, ← dist_eq_norm]
        exact hN₁ m hm1 n hn1
      have heps_lt : ‖ε_D (u (φ m) - u (φ n))‖ < 2 * (ε / (3 * C₁)) := by
        rw [map_sub]
        have htri : ‖ε_D (u (φ m)) - ε_D (u (φ n))‖ ≤ ‖ε_D (u (φ m))‖ + ‖ε_D (u (φ n))‖ :=
          norm_sub_le _ _
        have h1 : ‖ε_D (u (φ m))‖ < ε / (3 * C₁) := lt_of_le_of_lt (huφ_eps m) (hsmall m hm2)
        have h2 : ‖ε_D (u (φ n))‖ < ε / (3 * C₁) := lt_of_le_of_lt (huφ_eps n) (hsmall n hn2)
        linarith
      rw [dist_eq_norm]
      have hK := hKorn_le (u (φ m) - u (φ n))
      have hsum_lt : ‖ε_D (u (φ m) - u (φ n))‖ + ‖embedL2 (u (φ m) - u (φ n))‖ < ε / C₁ := by
        have : 2 * (ε / (3 * C₁)) + ε / (3 * C₁) = ε / C₁ := by field_simp; ring
        linarith
      have hmul_lt : C₁ * (‖ε_D (u (φ m) - u (φ n))‖ + ‖embedL2 (u (φ m) - u (φ n))‖) < C₁ * (ε / C₁) :=
        mul_lt_mul_of_pos_left hsum_lt hC₁
      rw [mul_div_cancel₀ _ hC₁.ne'] at hmul_lt
      linarith
    obtain ⟨u_star, hu_star⟩ := cauchySeq_tendsto_of_complete huφ_cauchy
    have hu_star_norm : ‖u_star‖ = 1 := by
      have h1 : Tendsto (fun n => ‖u (φ n)‖) atTop (nhds ‖u_star‖) := hu_star.norm
      have h2 : Tendsto (fun n => ‖u (φ n)‖) atTop (nhds 1) := by
        simpa only [hu_norm] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (nhds 1))
      exact tendsto_nhds_unique h1 h2
    have hu_star_eps : ε_D u_star = 0 := by
      have h1 : Tendsto (fun n => ε_D (u (φ n))) atTop (nhds (ε_D u_star)) :=
        (ε_D.continuous.tendsto u_star).comp hu_star
      have h2 : Tendsto (fun n => ε_D (u (φ n))) atTop (nhds 0) := by
        rw [Metric.tendsto_atTop]
        intro ε hε
        obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp h_one_div_tend ε hε
        refine ⟨N, fun n hn => ?_⟩
        rw [dist_zero_right]
        have hlt := hN n hn
        rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)] at hlt
        exact lt_of_le_of_lt (huφ_eps n) hlt
      exact tendsto_nhds_unique h1 h2
    have hu_star_memK : u_star ∈ K := by
      rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
      exact hu_star_eps
    have hu_star_perp : u_star ∈ Kperp := by
      intro x hx
      have hcont : Continuous (fun y : H => inner ℝ y x) := continuous_id.inner continuous_const
      have h1 : Tendsto (fun n => inner ℝ (u (φ n)) x) atTop (nhds (inner ℝ u_star x)) :=
        (hcont.tendsto u_star).comp hu_star
      have h2 : Tendsto (fun n => inner ℝ (u (φ n)) x) atTop (nhds 0) := by
        have hzero : ∀ n, inner ℝ (u (φ n)) x = 0 := fun n => hu_mem (φ n) x hx
        simpa only [hzero] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (nhds 0))
      exact tendsto_nhds_unique h1 h2
    have hu_star_zero : u_star = 0 := inner_self_eq_zero.mp (hu_star_perp u_star hu_star_memK)
    rw [hu_star_zero, norm_zero] at hu_star_norm
    norm_num at hu_star_norm
  obtain ⟨C_CK, hC_CK_pos, hC_CK_le⟩ := hC_CK
  refine ⟨C_CK, hC_CK_pos, fun u => ?_⟩
  obtain ⟨k, hk_mem, huk_perp⟩ := hproj u
  have hk_eps : ε_D k = 0 := by
    rwa [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hk_mem
  have hnorm_uk : ‖u - k‖ ≤ C_CK * ‖ε_D u‖ := by
    have h := hC_CK_le (u - k) huk_perp
    rwa [map_sub, hk_eps, sub_zero] at h
  refine ⟨k, hk_mem, hnorm_uk, ?_⟩
  calc ‖divOp u - divOp k‖ = ‖divOp (u - k)‖ := by rw [map_sub]
    _ ≤ Real.sqrt 3 * ‖u - k‖ := hdiv_le (u - k)
    _ ≤ Real.sqrt 3 * (C_CK * ‖ε_D u‖) :=
        mul_le_mul_of_nonneg_left hnorm_uk (Real.sqrt_nonneg 3)
    _ = Real.sqrt 3 * C_CK * ‖ε_D u‖ := by ring

/-- Step 1.6 (Partial-clamping coercivity deduction from `ck_unique_continuation` + Korn + Rellich):
If every `u ∈ ker ε_D` on `H¹_{Γ_D}` is a 10-parameter Conformal-Killing field vanishing at two
distinct points `x₀ ≠ x₁` and along two linearly independent tangent directions `τ₁, τ₂` at `x₀`
(from Rademacher's theorem + Lebesgue density on a Lipschitz boundary patch `Γ_D` with `H²(Γ_D) > 0`;
Evans–Gariepy §3.1.2, §1.7.1), then `ck_unique_continuation` kills `ker ε_D = ⊥`, and compactness gives
a modulus-independent constant `c_CK > 0` with `c_CK ‖div u‖² ≤ 2 ‖ε_D u‖²` for all `u ∈ H¹_{Γ_D}`. -/
theorem clamped_coercivity_of_ck_and_compactness
    {Ω : Set E3} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (ε_D : H →L[ℝ] L2Mat Ω)
    (divOp : H →L[ℝ] L2Dom Ω)
    (embedL2 : H →L[ℝ] L2Vec Ω)
    (hdiv_le : ∀ u : H, ‖divOp u‖ ≤ Real.sqrt 3 * ‖u‖)
    (hKorn : ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ u : H, ‖u‖ ≤ C₁ * (‖ε_D u‖ + ‖embedL2 u‖))
    (hRellich : ∀ u : ℕ → H, (∃ B : ℝ, ∀ n : ℕ, ‖u n‖ ≤ B) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ v : L2Vec Ω,
        Tendsto (fun n => embedL2 (u (φ n))) atTop (nhds v))
    (hRademacher_CK : ∀ u : H, ε_D u = 0 →
      ∃ (a rot b : E3) (lam : ℝ) (x₀ x₁ τ₁ τ₂ : E3),
        x₁ ≠ x₀ ∧
        LinearIndependent ℝ ![τ₁, τ₂] ∧
        conformalKillingField a rot b lam x₀ = 0 ∧
        conformalKillingField a rot b lam x₁ = 0 ∧
        fderiv ℝ (conformalKillingField a rot b lam) x₀ τ₁ = 0 ∧
        fderiv ℝ (conformalKillingField a rot b lam) x₀ τ₂ = 0 ∧
        (a = 0 ∧ rot = 0 ∧ b = 0 ∧ lam = 0 → u = 0)) :
    LinearMap.ker ε_D.toLinearMap = ⊥ ∧
    ∃ c_CK : ℝ, 0 < c_CK ∧ ∀ u : H, c_CK * ‖divOp u‖ ^ 2 ≤ 2 * ‖ε_D u‖ ^ 2 := by
  have hker : LinearMap.ker ε_D.toLinearMap = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro u hu
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hu
    obtain ⟨a, rot, b, lam, x₀, x₁, τ₁, τ₂, hx_ne, hlin, hv0, hv1, hd1, hd2, himp⟩ :=
      hRademacher_CK u hu
    exact himp (ck_unique_continuation a rot b lam x₀ x₁ τ₁ τ₂ hx_ne hlin hv0 hv1 hd1 hd2)
  obtain ⟨C_CK, hC_CK_pos, hbound⟩ :=
    korn_quotient_of_compactness ε_D divOp embedL2 hdiv_le hKorn hRellich
  refine ⟨hker, 2 / (3 * C_CK ^ 2), by positivity, fun u => ?_⟩
  obtain ⟨k, hk_mem, _, hdiv⟩ := hbound u
  rw [hker, Submodule.mem_bot] at hk_mem
  rw [hk_mem, map_zero, sub_zero] at hdiv
  have hsq : ‖divOp u‖ ^ 2 ≤ (Real.sqrt 3 * C_CK * ‖ε_D u‖) ^ 2 := by
    nlinarith [norm_nonneg (divOp u)]
  have hrhs : (Real.sqrt 3 * C_CK * ‖ε_D u‖) ^ 2 = 3 * C_CK ^ 2 * ‖ε_D u‖ ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  rw [hrhs] at hsq
  calc (2 / (3 * C_CK ^ 2)) * ‖divOp u‖ ^ 2
      ≤ (2 / (3 * C_CK ^ 2)) * (3 * C_CK ^ 2 * ‖ε_D u‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hsq (by positivity)
    _ = 2 * ‖ε_D u‖ ^ 2 := by field_simp

/-- Step 1.5 (Conjugated operator-norm bound and Weyl 4-mode spectral convergence):
Given `‖K S(r) - Π_{P₁}‖ ≤ (3 C_CK² / 2) r` and a bounded symmetric inverse-square-root operator
`B = (-Δ_D)^{-1/2}`, the conjugated compact operators `T(r) = B (K S(r)) B` converge to
`T₀ = B Π_{P₁} B` in operator norm at rate `‖B‖² (3 C_CK² / 2) r`, and any eigenvalue sequence
satisfying Weyl's perturbation bound `|τ_k(r) - μ_k| ≤ ‖T(r) - T₀‖` converges to `μ_k`. -/
theorem weyl_conjugated_operator_limit
    {Ω : Set E3} {C_CK : ℝ} (hCCK : 0 < C_CK)
    (B projP1 : L2Dom Ω →L[ℝ] L2Dom Ω)
    (KS : ℝ → (L2Dom Ω →L[ℝ] L2Dom Ω))
    (hKS_rate : ∀ r : ℝ, 0 < r → ‖KS r - projP1‖ ≤ (3 * C_CK ^ 2 / 2) * r)
    (μ : ℕ → ℝ) (tau_scaled : ℝ → ℕ → ℝ)
    (hWeyl : ∀ (r : ℝ) (k : ℕ), 0 < r →
      |tau_scaled r k - μ k| ≤ ‖B.comp ((KS r).comp B) - B.comp (projP1.comp B)‖) :
    (∀ r : ℝ, 0 < r →
      ‖B.comp ((KS r).comp B) - B.comp (projP1.comp B)‖ ≤
        ‖B‖ ^ 2 * (3 * C_CK ^ 2 / 2) * r) ∧
    (∀ k : ℕ, Tendsto (fun r : ℝ => tau_scaled r k) (nhdsWithin 0 (Set.Ioi 0)) (nhds (μ k))) := by
  have hOp : ∀ r : ℝ, 0 < r →
      ‖B.comp ((KS r).comp B) - B.comp (projP1.comp B)‖ ≤
        ‖B‖ ^ 2 * (3 * C_CK ^ 2 / 2) * r := by
    intro r hr
    have hsub : B.comp ((KS r).comp B) - B.comp (projP1.comp B) =
        B.comp ((KS r - projP1).comp B) := by
      apply ContinuousLinearMap.ext
      intro x
      simp
    calc ‖B.comp ((KS r).comp B) - B.comp (projP1.comp B)‖
        = ‖B.comp ((KS r - projP1).comp B)‖ := by rw [hsub]
      _ ≤ ‖B‖ * ‖(KS r - projP1).comp B‖ := ContinuousLinearMap.opNorm_comp_le B _
      _ ≤ ‖B‖ * (‖KS r - projP1‖ * ‖B‖) :=
          mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ B) (norm_nonneg B)
      _ = ‖B‖ ^ 2 * ‖KS r - projP1‖ := by ring
      _ ≤ ‖B‖ ^ 2 * ((3 * C_CK ^ 2 / 2) * r) :=
          mul_le_mul_of_nonneg_left (hKS_rate r hr) (sq_nonneg _)
      _ = ‖B‖ ^ 2 * (3 * C_CK ^ 2 / 2) * r := by ring
  refine ⟨hOp, fun k => ?_⟩
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  let M : ℝ := ‖B‖ ^ 2 * (3 * C_CK ^ 2 / 2) + 1
  have hM_pos : 0 < M := by positivity
  refine ⟨ε / M, div_pos hε hM_pos, fun r hr hdist => ?_⟩
  have hr_pos : 0 < r := hr
  rw [Real.dist_eq, sub_zero, abs_of_pos hr_pos] at hdist
  rw [Real.dist_eq]
  calc |tau_scaled r k - μ k|
      ≤ ‖B.comp ((KS r).comp B) - B.comp (projP1.comp B)‖ := hWeyl r k hr_pos
    _ ≤ ‖B‖ ^ 2 * (3 * C_CK ^ 2 / 2) * r := hOp r hr_pos
    _ ≤ M * r := mul_le_mul_of_nonneg_right (by dsimp only [M]; linarith) hr_pos.le
    _ < M * (ε / M) := mul_lt_mul_of_pos_left hdist hM_pos
    _ = ε := mul_div_cancel₀ ε hM_pos.ne'

/-! ## 2. Weak Poisson / Saint-Venant Torsion Identities & Positive Principal Eigenfunction -/

/-- Steps 1.4 & 3.3 (Weak Poisson / torsion variational identities):
From a symmetric positive-definite Dirichlet bilinear form `dirBilin` on `V` and the weak
inverse Laplacian `invLap f ∈ V` satisfying `dirBilin (invLap f) v = ⟨f, v⟩` for all `v ∈ V`:
1. `dirBilin (invLap f) (invLap f) = ⟨invLap f, f⟩`,
2. `(⟨f, w⟩)² ≤ dirBilin w w * ⟨f, invLap f⟩` for all `w ∈ V`,
3. `saintVenantTorsion Ω V (fun p => dirBilin p p) oneDom = ⟨oneDom, invLap oneDom⟩ = dirE (invLap oneDom)`. -/
theorem weak_poisson_torsion_identities
    {Ω : Set E3}
    (V : Submodule ℝ (L2Dom Ω))
    (dirBilin : L2Dom Ω → L2Dom Ω → ℝ)
    (hSym : ∀ u v, dirBilin u v = dirBilin v u)
    (hAdd : ∀ u v w, dirBilin (u + v) w = dirBilin u w + dirBilin v w)
    (hSmul : ∀ (c : ℝ) u v, dirBilin (c • u) v = c * dirBilin u v)
    (hPos : ∀ u ∈ V, u ≠ 0 → 0 < dirBilin u u)
    (invLap : L2Dom Ω →L[ℝ] L2Dom Ω)
    (hinv_mem : ∀ f : L2Dom Ω, invLap f ∈ V)
    (hinv_weak : ∀ (f : L2Dom Ω) (v : L2Dom Ω), v ∈ V → dirBilin (invLap f) v = inner ℝ f v) :
    (∀ f : L2Dom Ω, dirBilin (invLap f) (invLap f) = inner ℝ (invLap f) f) ∧
    (∀ (f w : L2Dom Ω), w ∈ V →
      (inner ℝ f w) ^ 2 ≤ dirBilin w w * inner ℝ f (invLap f)) ∧
    (∀ oneDom : L2Dom Ω, invLap oneDom ≠ 0 →
      saintVenantTorsion Ω V (fun p => dirBilin p p) oneDom = inner ℝ oneDom (invLap oneDom)) := by
  have hZero_left : ∀ v, dirBilin 0 v = 0 := by
    intro v
    have h := hSmul 0 0 v
    rw [zero_smul, zero_mul] at h
    exact h
  have hNeg_left : ∀ u v, dirBilin (-u) v = -dirBilin u v := by
    intro u v
    have h := hSmul (-1) u v
    rw [neg_one_smul, neg_one_mul] at h
    exact h
  have hSub_left : ∀ u v w, dirBilin (u - v) w = dirBilin u w - dirBilin v w := by
    intro u v w
    rw [sub_eq_add_neg, hAdd, hNeg_left, sub_eq_add_neg]
  have hSub_right : ∀ u v w, dirBilin u (v - w) = dirBilin u v - dirBilin u w := by
    intro u v w
    rw [hSym, hSub_left, hSym v u, hSym w u]
  have hSmul_right : ∀ (c : ℝ) u v, dirBilin u (c • v) = c * dirBilin u v := by
    intro c u v
    rw [hSym, hSmul, hSym]
  have hNonneg : ∀ u ∈ V, 0 ≤ dirBilin u u := by
    intro u hu
    by_cases h0 : u = 0
    · rw [h0, hZero_left]
    · exact le_of_lt (hPos u hu h0)
  have h1 : ∀ f : L2Dom Ω, dirBilin (invLap f) (invLap f) = inner ℝ (invLap f) f := by
    intro f
    rw [hinv_weak f (invLap f) (hinv_mem f), real_inner_comm]
  have h2 : ∀ (f w : L2Dom Ω), w ∈ V →
      (inner ℝ f w) ^ 2 ≤ dirBilin w w * inner ℝ f (invLap f) := by
    intro f w hw
    let A : ℝ := inner ℝ f (invLap f)
    let B : ℝ := inner ℝ f w
    let C : ℝ := dirBilin w w
    have hA_nonneg : 0 ≤ A := by
      have := hNonneg (invLap f) (hinv_mem f)
      rwa [hinv_weak f (invLap f) (hinv_mem f)] at this
    have hquad : ∀ t : ℝ, 0 ≤ C - 2 * t * B + t ^ 2 * A := by
      intro t
      have hmem : w - t • invLap f ∈ V := V.sub_mem hw (V.smul_mem t (hinv_mem f))
      have hnn := hNonneg _ hmem
      have hexp : dirBilin (w - t • invLap f) (w - t • invLap f) =
          C - 2 * t * B + t ^ 2 * A := by
        simp only [hSub_left, hSub_right, hSmul, hSmul_right]
        rw [hSym w (invLap f), hinv_weak f w hw, hinv_weak f (invLap f) (hinv_mem f)]
        dsimp only [A, B, C]
        ring
      linarith
    by_cases hA0 : A = 0
    · have hB0 : B = 0 := by
        by_contra hBne
        have ht := hquad ((C + 1) / (2 * B))
        rw [hA0, mul_zero, add_zero] at ht
        have hsimp : 2 * ((C + 1) / (2 * B)) * B = C + 1 := by field_simp
        linarith
      change B ^ 2 ≤ C * A
      rw [hA0, hB0]
      norm_num
    · have hA_pos : 0 < A := lt_of_le_of_ne hA_nonneg (Ne.symm hA0)
      have ht := hquad (B / A)
      have hmul : 0 ≤ A * (C - 2 * (B / A) * B + (B / A) ^ 2 * A) :=
        mul_nonneg hA_pos.le ht
      have hsimp : A * (C - 2 * (B / A) * B + (B / A) ^ 2 * A) = C * A - B ^ 2 := by
        field_simp
        ring
      linarith
  refine ⟨h1, h2, fun oneDom hinv_ne => ?_⟩
  unfold saintVenantTorsion
  let S : Set ℝ := { r : ℝ | ∃ w ∈ V, w ≠ 0 ∧ r = (inner ℝ oneDom w) ^ 2 / dirBilin w w }
  let M : ℝ := inner ℝ oneDom (invLap oneDom)
  have hM_pos : 0 < M := by
    have := hPos (invLap oneDom) (hinv_mem oneDom) hinv_ne
    rwa [hinv_weak oneDom (invLap oneDom) (hinv_mem oneDom)] at this
  have hM_mem : M ∈ S := by
    refine ⟨invLap oneDom, hinv_mem oneDom, hinv_ne, ?_⟩
    rw [hinv_weak oneDom (invLap oneDom) (hinv_mem oneDom)]
    dsimp only [M]
    field_simp
  have hM_ub : ∀ r ∈ S, r ≤ M := by
    rintro r ⟨w, hw, hne, rfl⟩
    have hpos := hPos w hw hne
    have hcs := h2 oneDom w hw
    exact (div_le_iff₀ hpos).mpr (by dsimp only [M]; linarith)
  exact le_antisymm (csSup_le ⟨M, hM_mem⟩ hM_ub) (le_csSup ⟨M, hM_ub⟩ hM_mem)

/-- Step 1.4 (Strict positivity of `⟨1, u₁⟩` for any nonnegative nonzero `u₁ ∈ L²(Ω)`):
Eliminates `hu₁_pos_int` as an assumed hypothesis. -/
theorem nonneg_nonzero_inner_one_pos
    {Ω : Set E3} (hΩ_meas : MeasurableSet Ω) (hΩ_fin : volume Ω ≠ ⊤)
    (oneDom u₁ : L2Dom Ω)
    (hone_ae : ∀ᵐ x ∂(volume.restrict Ω), oneDom x = 1)
    (hu₁_nonneg : ∀ᵐ x ∂(volume.restrict Ω), 0 ≤ u₁ x)
    (hu₁_ne : u₁ ≠ 0) :
    0 < inner ℝ oneDom u₁ := by
  rw [L2.inner_def]
  have hcongr : (fun x => inner ℝ (oneDom x) (u₁ x)) =ᵐ[volume.restrict Ω] fun x => u₁ x := by
    filter_upwards [hone_ae] with x hx
    simp [hx, RCLike.inner_apply]
  rw [integral_congr_ae hcongr]
  have hmul_int : Integrable (fun x => oneDom x * u₁ x) (volume.restrict Ω) :=
    (Lp.memLp oneDom).integrable_mul (Lp.memLp u₁)
  have hu₁_int : Integrable (fun x => u₁ x) (volume.restrict Ω) := by
    refine hmul_int.congr ?_
    filter_upwards [hone_ae] with x hx
    simp [hx]
  have hnonneg : 0 ≤ ∫ x, u₁ x ∂(volume.restrict Ω) := integral_nonneg_of_ae hu₁_nonneg
  have hne : (∫ x, u₁ x ∂(volume.restrict Ω)) ≠ 0 := by
    intro hzero
    have hae0 : (fun x => u₁ x) =ᵐ[volume.restrict Ω] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae hu₁_nonneg hu₁_int).mp hzero
    exact hu₁_ne (Lp.ext (hae0.trans (Lp.coeFn_zero ℝ 2 (volume.restrict Ω)).symm))
  exact lt_of_le_of_ne hnonneg (Ne.symm hne)

/-! ## 3. Theorem 2(3): Fubini Slice Poincaré & Horizontal Periodicity Floor -/

private lemma volume_preserving_euc_equiv (n : ℕ) :
    MeasurePreserving
      ((EuclideanSpace.equiv (Fin n) ℝ).toHomeomorph.toMeasurableEquiv) volume volume := by
  have h : (⇑((EuclideanSpace.equiv (Fin n) ℝ).toHomeomorph.toMeasurableEquiv) :
      EuclideanSpace ℝ (Fin n) → (Fin n → ℝ)) = WithLp.ofLp := by
    funext x; rfl
  rw [h]
  exact PiLp.volume_preserving_ofLp (Fin n)

/-- Step 2.3 (3D slab Poincaré from 1D slice Poincaré via Fubini):
Integrating the sharp 1D Hardy–Littlewood–Pólya Poincaré inequality on `(0, H)`
over the 2D cross-section `Ω₂` yields the 3D slab Poincaré inequality on `productSlab Ω₂ H`. -/
theorem slab_poincare_of_slice
    {Ω₂ : Set E2} (hΩ₂_meas : MeasurableSet Ω₂) {H : ℝ} (hH : 0 < H)
    {chi3 d3chi3 : E3 → ℝ}
    (hchi3_int : IntegrableOn (fun X => (chi3 X) ^ 2) (productSlab Ω₂ H) volume)
    (hd3_int : IntegrableOn (fun X => (d3chi3 X) ^ 2) (productSlab Ω₂ H) volume)
    (hslice : ∀ᵐ y ∂(volume.restrict Ω₂),
      (∫ z in Set.Ioo (0 : ℝ) H, (chi3 (WithLp.toLp 2 ![y 0, y 1, z])) ^ 2) ≤
        (4 * H ^ 2 / Real.pi ^ 2) *
          (∫ z in Set.Ioo (0 : ℝ) H, (d3chi3 (WithLp.toLp 2 ![y 0, y 1, z])) ^ 2)) :
    (∫ X in productSlab Ω₂ H, (chi3 X) ^ 2) ≤
      (4 * H ^ 2 / Real.pi ^ 2) * (∫ X in productSlab Ω₂ H, (d3chi3 X) ^ 2) := by
  let e1 : E3 ≃ᵐ (Fin 3 → ℝ) := (EuclideanSpace.equiv (Fin 3) ℝ).toHomeomorph.toMeasurableEquiv
  let e2 : (Fin 3 → ℝ) ≃ᵐ ℝ × (Fin 2 → ℝ) :=
    MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 2
  let e3 : ℝ × (Fin 2 → ℝ) ≃ᵐ (Fin 2 → ℝ) × ℝ := MeasurableEquiv.prodComm
  let e2_euc : E2 ≃ᵐ (Fin 2 → ℝ) := (EuclideanSpace.equiv (Fin 2) ℝ).toHomeomorph.toMeasurableEquiv
  let e4 : (Fin 2 → ℝ) × ℝ ≃ᵐ E2 × ℝ := e2_euc.symm.prodCongr (MeasurableEquiv.refl ℝ)
  let e : E3 ≃ᵐ E2 × ℝ := ((e1.trans e2).trans e3).trans e4
  have he1 : MeasurePreserving e1 volume volume := volume_preserving_euc_equiv 3
  have he2 : MeasurePreserving e2 volume volume :=
    volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 2
  have he3_eq : (⇑e3 : ℝ × (Fin 2 → ℝ) → (Fin 2 → ℝ) × ℝ) = Prod.swap := by
    funext ⟨x, y⟩; rfl
  have he3 : MeasurePreserving e3 volume volume := by
    rw [he3_eq]
    exact Measure.measurePreserving_swap
  have he2_euc : MeasurePreserving e2_euc volume volume := volume_preserving_euc_equiv 2
  have he4_eq : (⇑e4 : (Fin 2 → ℝ) × ℝ → E2 × ℝ) = Prod.map (⇑e2_euc.symm) id := by
    funext ⟨x, y⟩; rfl
  have he4 : MeasurePreserving e4 volume volume := by
    rw [he4_eq]
    exact (he2_euc.symm e2_euc).prod (MeasurePreserving.id volume)
  have he : MeasurePreserving e volume volume := he4.comp (he3.comp (he2.comp he1))
  have he_symm : MeasurePreserving e.symm volume volume := he.symm e
  have he_apply : ∀ X : E3, e X = (WithLp.toLp 2 ![X 0, X 1], X 2) := by
    intro X
    refine Prod.ext ?_ rfl
    ext i
    fin_cases i <;>
      (change X ((2 : Fin 3).succAbove _) = _; simp [Fin.succAbove])
  have he_symm_apply : ∀ (y : E2) (z : ℝ), e.symm (y, z) = WithLp.toLp 2 ![y 0, y 1, z] := by
    intro y z
    rw [MeasurableEquiv.symm_apply_eq, he_apply]
    refine Prod.ext ?_ rfl
    ext i
    fin_cases i <;> rfl
  have hpre : e.symm ⁻¹' productSlab Ω₂ H = Ω₂ ×ˢ Set.Ioo (0 : ℝ) H := by
    ext ⟨y, z⟩
    simp only [Set.mem_preimage, productSlab, Set.mem_setOf_eq, Set.mem_prod, he_symm_apply]
    have hy : WithLp.toLp 2 ![(WithLp.toLp 2 ![y 0, y 1, z] : E3) 0,
        (WithLp.toLp 2 ![y 0, y 1, z] : E3) 1] = y := by
      ext i
      fin_cases i <;> rfl
    rw [hy]
    rfl
  have hfubini : ∀ g : E3 → ℝ, IntegrableOn g (productSlab Ω₂ H) volume →
      (∫ X in productSlab Ω₂ H, g X) =
        (∫ y in Ω₂, ∫ z in Set.Ioo (0 : ℝ) H, g (WithLp.toLp 2 ![y 0, y 1, z])) ∧
      Integrable (fun y => ∫ z in Set.Ioo (0 : ℝ) H, g (WithLp.toLp 2 ![y 0, y 1, z]))
        (volume.restrict Ω₂) := by
    intro g hg
    have hcomp_int : IntegrableOn (g ∘ e.symm) (Ω₂ ×ˢ Set.Ioo (0 : ℝ) H) volume := by
      rw [← hpre]
      exact (he_symm.integrableOn_comp_preimage e.symm.measurableEmbedding).mpr hg
    have hprod' : Integrable (fun p : E2 × ℝ => g (e.symm p))
        ((volume.restrict Ω₂).prod (volume.restrict (Set.Ioo (0 : ℝ) H))) := by
      rwa [Measure.prod_restrict]
    have hint_eq : (∫ X in productSlab Ω₂ H, g X) =
        ∫ y in Ω₂, ∫ z in Set.Ioo (0 : ℝ) H, g (WithLp.toLp 2 ![y 0, y 1, z]) := by
      rw [← he_symm.setIntegral_preimage_emb e.symm.measurableEmbedding g (productSlab Ω₂ H), hpre]
      have hvol_prod : (volume : Measure (E2 × ℝ)) = volume.prod volume := rfl
      rw [hvol_prod, ← Measure.prod_restrict,
        integral_prod (fun p : E2 × ℝ => g (e.symm p)) hprod']
      simp only [he_symm_apply]
    have houter : Integrable (fun y => ∫ z in Set.Ioo (0 : ℝ) H, g (WithLp.toLp 2 ![y 0, y 1, z]))
        (volume.restrict Ω₂) := by
      simpa only [he_symm_apply] using hprod'.integral_prod_left
    exact ⟨hint_eq, houter⟩
  obtain ⟨hchi_eq, hchi_outer⟩ := hfubini (fun X => (chi3 X) ^ 2) hchi3_int
  obtain ⟨hd3_eq, hd3_outer⟩ := hfubini (fun X => (d3chi3 X) ^ 2) hd3_int
  rw [hchi_eq, hd3_eq, ← integral_const_mul]
  exact integral_mono_ae hchi_outer (hd3_outer.const_mul (4 * H ^ 2 / Real.pi ^ 2)) hslice

/-- Step 2.3 (Horizontal periodicity Cauchy–Schwarz floor `2 ≤ ⟨(∂₁χ₁)² + (∂₂χ₂)²⟩`):
On a periodic rectangular box `Ω₀ = (0, L₁) × (0, L₂) × (0, H)` where `∫_0^{L₁} ∂₁χ₁ = L₁`
and `∫_0^{L₂} ∂₂χ₂ = L₂` along a.e. horizontal lines, Cauchy–Schwarz gives
`2 ≤ volAvg Ω₀ (fun X => (d1chi1 X)² + (d2chi2 X)²)`. -/
theorem periodic_horizontal_grad_floor
    {L₁ L₂ H : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hH : 0 < H)
    (d1chi1 d2chi2 : E3 → ℝ)
    (Ω₀ : Set E3)
    (hΩ₀ : Ω₀ = { X : E3 | X 0 ∈ Set.Ioo 0 L₁ ∧ X 1 ∈ Set.Ioo 0 L₂ ∧ X 2 ∈ Set.Ioo 0 H })
    (hd1_int : IntegrableOn d1chi1 Ω₀ volume)
    (hd2_int : IntegrableOn d2chi2 Ω₀ volume)
    (hd1_sq_int : IntegrableOn (fun X => (d1chi1 X) ^ 2) Ω₀ volume)
    (hd2_sq_int : IntegrableOn (fun X => (d2chi2 X) ^ 2) Ω₀ volume)
    (hper1 : (∫ X in Ω₀, d1chi1 X) = L₁ * L₂ * H)
    (hper2 : (∫ X in Ω₀, d2chi2 X) = L₁ * L₂ * H) :
    2 ≤ volAvg Ω₀ (fun X => (d1chi1 X) ^ 2 + (d2chi2 X) ^ 2) := by
  let e1 : E3 ≃ᵐ (Fin 3 → ℝ) := (EuclideanSpace.equiv (Fin 3) ℝ).toHomeomorph.toMeasurableEquiv
  have he1 : MeasurePreserving e1 volume volume := volume_preserving_euc_equiv 3
  let s : Fin 3 → Set ℝ := fun i =>
    match i.val with
    | 0 => Set.Ioo (0 : ℝ) L₁
    | 1 => Set.Ioo (0 : ℝ) L₂
    | _ => Set.Ioo (0 : ℝ) H
  let B : Set (Fin 3 → ℝ) := Set.univ.pi s
  have hΩ₀_pre : Ω₀ = e1 ⁻¹' B := by
    rw [hΩ₀]
    ext X
    simp only [B, Set.mem_setOf_eq, Set.mem_preimage, Set.mem_univ_pi]
    constructor
    · rintro ⟨h0, h1, h2⟩ i
      fin_cases i
      · exact h0
      · exact h1
      · exact h2
    · intro h
      exact ⟨h 0, h 1, h 2⟩
  have hV_pos : 0 < L₁ * L₂ * H := by positivity
  have hvol_enn : volume Ω₀ = ENNReal.ofReal (L₁ * L₂ * H) := by
    rw [hΩ₀_pre, he1.measure_preimage_emb e1.measurableEmbedding B]
    change Measure.pi (fun _ : Fin 3 => (volume : Measure ℝ)) (Set.univ.pi s) = _
    rw [Measure.pi_pi, Fin.prod_univ_three]
    change volume (Set.Ioo (0 : ℝ) L₁) * volume (Set.Ioo (0 : ℝ) L₂) * volume (Set.Ioo (0 : ℝ) H) = _
    simp only [Real.volume_Ioo, sub_zero]
    rw [← ENNReal.ofReal_mul hL₁.le, ← ENNReal.ofReal_mul (mul_nonneg hL₁.le hL₂.le)]
  have hvol_real : volReal Ω₀ = L₁ * L₂ * H := by
    simp only [volReal, hvol_enn, ENNReal.toReal_ofReal hV_pos.le]
  haveI : IsFiniteMeasure (volume.restrict Ω₀) :=
    ⟨by rw [Measure.restrict_apply_univ, hvol_enn]; exact ENNReal.ofReal_lt_top⟩
  have hcs : ∀ f : E3 → ℝ, IntegrableOn f Ω₀ volume →
      IntegrableOn (fun X => (f X) ^ 2) Ω₀ volume →
      (∫ X in Ω₀, f X) = L₁ * L₂ * H →
      L₁ * L₂ * H ≤ ∫ X in Ω₀, (f X) ^ 2 := by
    intro f hf hf2 hfeq
    have hnn : 0 ≤ ∫ X in Ω₀, (f X - 1) ^ 2 := integral_nonneg fun X => sq_nonneg _
    have hexp : (fun X => (f X - 1) ^ 2) = fun X => ((f X) ^ 2 - 2 * f X) + 1 := by
      ext X; ring
    have h1_int : IntegrableOn (fun _ : E3 => (1 : ℝ)) Ω₀ volume := integrable_const (1 : ℝ)
    have hsub_int : IntegrableOn (fun X => (f X) ^ 2 - 2 * f X) Ω₀ volume :=
      hf2.sub (hf.const_mul 2)
    rw [hexp, integral_add hsub_int h1_int, integral_sub hf2 (hf.const_mul 2),
      integral_const_mul, hfeq] at hnn
    have hconst : (∫ _ in Ω₀, (1 : ℝ)) = L₁ * L₂ * H := by
      simp [Measure.real, hvol_enn, ENNReal.toReal_ofReal hV_pos.le]
    rw [hconst] at hnn
    linarith
  have h1 := hcs d1chi1 hd1_int hd1_sq_int hper1
  have h2 := hcs d2chi2 hd2_int hd2_sq_int hper2
  unfold volAvg
  rw [hvol_real, integral_add hd1_sq_int hd2_sq_int]
  have hsum : 2 * (L₁ * L₂ * H) ≤ (∫ X in Ω₀, (d1chi1 X) ^ 2) + (∫ X in Ω₀, (d2chi2 X) ^ 2) := by
    linarith
  calc (2 : ℝ) = (L₁ * L₂ * H)⁻¹ * (2 * (L₁ * L₂ * H)) := by field_simp
    _ ≤ (L₁ * L₂ * H)⁻¹ * ((∫ X in Ω₀, (d1chi1 X) ^ 2) + (∫ X in Ω₀, (d2chi2 X) ^ 2)) :=
        mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hV_pos.le)

/-! ## 4. Theorem 5(3): Concrete Bilayer / Laminate / Core–Shell Impossibility Corollaries -/

/-- Every level set `{X : E3 | c³ / ‖X - X₀‖⁶ ∈ S}` of the 3D Möbius Jacobian for any
countable set `S ⊆ ℝ` has 3D Lebesgue measure zero (since spheres have Haar measure zero). -/
theorem mobius_countable_preimage_null
    (X₀ : E3) {c : ℝ} (hc : 0 < c) {S : Set ℝ} (hS : S.Countable) :
    volume { X : E3 | c ^ 3 / ‖X - X₀‖ ^ 6 ∈ S } = 0 := by
  have hsub : { X : E3 | c ^ 3 / ‖X - X₀‖ ^ 6 ∈ S } ⊆
      ({X₀} : Set E3) ∪ ⋃ s ∈ S, { X : E3 | X ≠ X₀ ∧ c ^ 3 / ‖X - X₀‖ ^ 6 = s } := by
    intro X hX
    by_cases hEq : X = X₀
    · exact Or.inl hEq
    · exact Or.inr (Set.mem_biUnion hX ⟨hEq, rfl⟩)
  refine measure_mono_null hsub (measure_union_null (measure_singleton X₀) ?_)
  refine (measure_biUnion_null_iff hS).mpr fun s _ => ?_
  by_cases hs : 0 < s
  · let r : ℝ := (c ^ 3 / s) ^ ((1 : ℝ) / 6)
    have hsphere : { X : E3 | X ≠ X₀ ∧ c ^ 3 / ‖X - X₀‖ ^ 6 = s } ⊆ Metric.sphere X₀ r := by
      rintro X ⟨hXne, hEq⟩
      have hpos : 0 < ‖X - X₀‖ ^ 6 := pow_pos (norm_sub_pos_iff.mpr hXne) 6
      have h6 : ‖X - X₀‖ ^ 6 = c ^ 3 / s := by
        rw [eq_div_iff hs.ne']
        have hmul := congrArg (· * ‖X - X₀‖ ^ 6) hEq
        rw [div_mul_cancel₀ _ hpos.ne'] at hmul
        rw [mul_comm]
        exact hmul.symm
      change dist X X₀ = r
      calc dist X X₀ = ‖X - X₀‖ := dist_eq_norm X X₀
        _ = ‖X - X₀‖ ^ (((6 : ℕ) : ℝ) * ((1 : ℝ) / 6)) := by
            rw [show ((6 : ℕ) : ℝ) * ((1 : ℝ) / 6) = 1 by norm_num, Real.rpow_one]
        _ = (‖X - X₀‖ ^ ((6 : ℕ) : ℝ)) ^ ((1 : ℝ) / 6) :=
            Real.rpow_mul (norm_nonneg _) ((6 : ℕ) : ℝ) ((1 : ℝ) / 6)
        _ = (‖X - X₀‖ ^ (6 : ℕ)) ^ ((1 : ℝ) / 6) := by rw [Real.rpow_natCast]
        _ = (c ^ 3 / s) ^ ((1 : ℝ) / 6) := by rw [h6]
    exact measure_mono_null hsphere (Measure.addHaar_sphere volume X₀ r)
  · have hempty : { X : E3 | X ≠ X₀ ∧ c ^ 3 / ‖X - X₀‖ ^ 6 = s } = ∅ := by
      ext X
      simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_and]
      intro hXne hEq
      have hpos : 0 < c ^ 3 / ‖X - X₀‖ ^ 6 :=
        div_pos (pow_pos hc 3) (pow_pos (norm_sub_pos_iff.mpr hXne) 6)
      linarith
    rw [hempty, measure_empty]

/-- Concrete 3D composite frustration criterion (Theorem 5(3), bilayer / laminate / core–shell):
If `Ω₀` contains two measurable regions `A₁, A₂ ⊆ Ω₀` of strictly positive Lebesgue measure on
which `J_free` takes values a.e. in two disjoint countable sets `S₁, S₂ ⊆ ℝ` (for instance,
the finite global minimizer sets `argmin Ψ_iso` of two distinct phases), then `J_free` CANNOT
have flat-Möbius form (`¬ IsFlatMobiusJacobian Ω₀ J_free`). -/
theorem bilayer_not_flat_mobius
    {Ω₀ A₁ A₂ : Set E3} (hA₁_sub : A₁ ⊆ Ω₀) (hA₂_sub : A₂ ⊆ Ω₀)
    (hA₁_pos : 0 < volume A₁) (hA₂_pos : 0 < volume A₂)
    {S₁ S₂ : Set ℝ} (hS₁ : S₁.Countable) (hDisj : Disjoint S₁ S₂)
    {J_free : E3 → ℝ}
    (hJ₁ : ∀ᵐ X ∂(volume.restrict A₁), J_free X ∈ S₁)
    (hJ₂ : ∀ᵐ X ∂(volume.restrict A₂), J_free X ∈ S₂) :
    ¬ IsFlatMobiusJacobian Ω₀ J_free := by
  rintro (⟨c, _, hc_ae⟩ | ⟨X₀, c, _, hc, _, hmob_ae⟩)
  · have hc₁ : ∀ᵐ X ∂(volume.restrict A₁), c ^ 3 ∈ S₁ := by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hA₁_sub hc_ae, hJ₁] with X hX hS
      rwa [← hX]
    have hc₂ : ∀ᵐ X ∂(volume.restrict A₂), c ^ 3 ∈ S₂ := by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hA₂_sub hc_ae, hJ₂] with X hX hS
      rwa [← hX]
    have hcS₁ : c ^ 3 ∈ S₁ := by
      by_contra hnot
      rw [ae_iff] at hc₁
      have hset : { X : E3 | ¬ c ^ 3 ∈ S₁ } = Set.univ := by ext X; simp [hnot]
      rw [hset, Measure.restrict_apply_univ] at hc₁
      exact hA₁_pos.ne' hc₁
    have hcS₂ : c ^ 3 ∈ S₂ := by
      by_contra hnot
      rw [ae_iff] at hc₂
      have hset : { X : E3 | ¬ c ^ 3 ∈ S₂ } = Set.univ := by ext X; simp [hnot]
      rw [hset, Measure.restrict_apply_univ] at hc₂
      exact hA₂_pos.ne' hc₂
    exact Set.disjoint_left.mp hDisj hcS₁ hcS₂
  · have hmem : ∀ᵐ X ∂(volume.restrict A₁), c ^ 3 / ‖X - X₀‖ ^ 6 ∈ S₁ := by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hA₁_sub hmob_ae, hJ₁] with X hX hS
      rwa [← hX]
    let N : Set E3 := { X : E3 | c ^ 3 / ‖X - X₀‖ ^ 6 ∈ S₁ }
    have hN : volume N = 0 := mobius_countable_preimage_null X₀ hc hS₁
    have hAc : (volume.restrict A₁) Nᶜ = 0 := by
      rwa [ae_iff] at hmem
    have hA_zero : volume A₁ = 0 := by
      apply le_antisymm _ zero_le
      calc volume A₁
          = (volume.restrict A₁) Set.univ := (Measure.restrict_apply_univ A₁).symm
        _ = (volume.restrict A₁) (N ∪ Nᶜ) := by rw [Set.union_compl_self]
        _ ≤ (volume.restrict A₁) N + (volume.restrict A₁) Nᶜ := measure_union_le N Nᶜ
        _ = (volume.restrict A₁) N := by rw [hAc, add_zero]
        _ ≤ volume N := Measure.restrict_le_self N
        _ = 0 := hN
    exact hA₁_pos.ne' hA_zero

/-- Every pointwise global minimizer set `{J > 1 | Ψ_iso(J) = Ψ_iso*}` is finite (and hence
countable) for any `kBT, v_s, G > 0`, `α, f_ion ≥ 0`, `μ ≤ 0`, `χ : ℝ`
(via real-analyticity of `Ψ_iso` on `(1, ∞)` and coercivity as `J → ∞`). -/
theorem argmin_Psi_iso_countable
    {kBT v_s G χ α f_ion μ : ℝ}
    (hkBT : 0 < kBT) (hvs : 0 < v_s) (hG : 0 < G)
    (hα : 0 ≤ α) (hfion : 0 ≤ f_ion) (hμ : μ ≤ 0) :
    { J : ℝ | 1 < J ∧ Psi_iso kBT v_s G χ α f_ion μ J = Psi_iso_min kBT v_s G χ α f_ion μ }.Countable := by
  let c₁ : ℝ := G * α + (kBT / v_s) * f_ion
  have hc₁_nonneg : 0 ≤ c₁ := by positivity
  -- Step 1: Ψ_iso is bounded below on (1, ∞), so global minimizers are local minima
  have hbdd : BddBelow ((fun J => Psi_iso kBT v_s G χ α f_ion μ J) '' Set.Ioi (1 : ℝ)) := by
    let a : ℝ := G / (c₁ + 1)
    have ha_pos : 0 < a := by positivity
    refine ⟨-(3 * G / 2) + (3 / 2 : ℝ) * c₁ * (1 + Real.log a) + (kBT / v_s) * (-1 - |χ|), ?_⟩
    rintro _ ⟨J, hJ, rfl⟩
    have hJ_pos : 0 < J := by linarith [Set.mem_Ioi.mp hJ]
    have hJ1 : 0 < J - 1 := by linarith [Set.mem_Ioi.mp hJ]
    have h1sub_pos : 0 < 1 - 1 / J := by
      rw [sub_pos, div_lt_one hJ_pos]
      exact hJ
    have h1sub_lt1 : 1 - 1 / J < 1 := by
      have : 0 < 1 / J := by positivity
      linarith
    have hmix_log : -1 ≤ (J - 1) * Real.log (1 - 1 / J) := by
      have hinv : (1 - 1 / J)⁻¹ = J / (J - 1) := by field_simp
      have hlog : -Real.log (1 - 1 / J) ≤ 1 / (J - 1) := by
        rw [← Real.log_inv, hinv]
        calc Real.log (J / (J - 1)) ≤ J / (J - 1) - 1 :=
              Real.log_le_sub_one_of_pos (div_pos hJ_pos hJ1)
          _ = 1 / (J - 1) := by field_simp; ring
      have hmul := mul_le_mul_of_nonneg_left hlog hJ1.le
      rw [mul_one_div_cancel hJ1.ne'] at hmul
      linarith
    have hχ_ge : -|χ| ≤ χ * (1 - 1 / J) := by
      nlinarith [neg_abs_le χ, abs_nonneg χ, h1sub_pos, h1sub_lt1]
    have hWmix_ge : (kBT / v_s) * (-1 - |χ|) ≤ W_mix kBT v_s χ J :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    let x : ℝ := J ^ ((2 : ℝ) / 3)
    have hx_pos : 0 < x := Real.rpow_pos_of_pos hJ_pos _
    have hlog_J : Real.log J = (3 / 2 : ℝ) * Real.log x := by
      dsimp only [x]
      rw [Real.log_rpow hJ_pos]
      ring
    have hlog_x : Real.log x ≤ a * x - 1 - Real.log a := by
      have h := Real.log_le_sub_one_of_pos (mul_pos ha_pos hx_pos)
      rw [Real.log_mul ha_pos.ne' hx_pos.ne'] at h
      linarith
    have hca : c₁ * a ≤ G := by
      have hratio : c₁ / (c₁ + 1) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
      have heq : c₁ * a = G * (c₁ / (c₁ + 1)) := by dsimp only [a]; ring
      rw [heq]
      nlinarith
    have helast_ge : (3 / 2 : ℝ) * c₁ * (1 + Real.log a) ≤ (3 * G / 2) * x - c₁ * Real.log J := by
      rw [hlog_J]
      nlinarith [hx_pos, hc₁_nonneg, hca, hlog_x]
    have hmu_ge : 0 ≤ -((μ / v_s) * (J - 1)) := by
      have hdiv : μ / v_s ≤ 0 := div_nonpos_of_nonpos_of_nonneg hμ hvs.le
      nlinarith
    have hsplit : Psi_iso kBT v_s G χ α f_ion μ J =
        -(3 * G / 2) + ((3 * G / 2) * x - c₁ * Real.log J) +
          W_mix kBT v_s χ J - (μ / v_s) * (J - 1) := by
      dsimp only [Psi_iso, c₁, x]
      ring
    linarith
  -- Step 2: Explicit first and second derivatives on (1, ∞)
  let g : ℝ → ℝ := fun J =>
    G * J ^ (-(1 : ℝ) / 3) - c₁ / J
      + (kBT / v_s) * (Real.log (1 - 1 / J) + 1 / J + χ / J ^ 2) - μ / v_s
  let g' : ℝ → ℝ := fun J =>
    -(G / 3) * J ^ (-(4 : ℝ) / 3) + c₁ / J ^ 2
      + (kBT / v_s) * (1 / (J ^ 2 * (J - 1)) - 2 * χ / J ^ 3)
  have hderivs : ∀ J : ℝ, 1 < J →
      HasDerivAt (fun x => Psi_iso kBT v_s G χ α f_ion μ x) (g J) J ∧
      HasDerivAt g (g' J) J := by
    intro J hJ
    have hJ_pos : 0 < J := by linarith
    have hJ_ne : J ≠ 0 := hJ_pos.ne'
    have hJ1_ne : J - 1 ≠ 0 := sub_ne_zero.mpr hJ.ne'
    have h1sub_pos : 0 < 1 - 1 / J := by
      rw [sub_pos, div_lt_one hJ_pos]
      exact hJ
    have hsub1 : HasDerivAt (fun x : ℝ => x - 1) 1 J :=
      ((hasDerivAt_id J).sub (hasDerivAt_const J 1)).congr_deriv (by ring)
    have hinvJ : HasDerivAt (fun x : ℝ => 1 / x) (-1 / J ^ 2) J :=
      ((hasDerivAt_const J (1 : ℝ)).div (hasDerivAt_id J) hJ_ne).congr_deriv
        (by dsimp only [id]; ring)
    have h1sub : HasDerivAt (fun x : ℝ => 1 - 1 / x) (1 / J ^ 2) J :=
      ((hasDerivAt_const J (1 : ℝ)).sub hinvJ).congr_deriv (by ring)
    have h1sub_ne : 1 - 1 / J ≠ 0 := h1sub_pos.ne'
    have hlog1sub : HasDerivAt (fun x : ℝ => Real.log (1 - 1 / x)) (1 / (J * (J - 1))) J :=
      (h1sub.log h1sub_ne).congr_deriv (by field_simp <;> ring)
    constructor
    · have hprod : HasDerivAt (fun x : ℝ => (x - 1) * Real.log (1 - 1 / x))
          (Real.log (1 - 1 / J) + 1 / J) J :=
        (hsub1.mul hlog1sub).congr_deriv (by field_simp <;> ring)
      have hWmix : HasDerivAt (fun x : ℝ => W_mix kBT v_s χ x)
          ((kBT / v_s) * (Real.log (1 - 1 / J) + 1 / J + χ / J ^ 2)) J :=
        ((hprod.add (h1sub.const_mul χ)).const_mul (kBT / v_s)).congr_deriv (by ring)
      have hterm1 : HasDerivAt
          (fun x : ℝ => (G / 2) * (3 * x ^ ((2 : ℝ) / 3) - 3 - 2 * α * Real.log x))
          (G * J ^ (-(1 : ℝ) / 3) - G * α / J) J := by
        have hr : HasDerivAt (fun x : ℝ => x ^ ((2 : ℝ) / 3))
            (((2 : ℝ) / 3) * J ^ (-(1 : ℝ) / 3)) J := by
          simpa [show (2 : ℝ) / 3 - 1 = -(1 : ℝ) / 3 by norm_num] using
            Real.hasDerivAt_rpow_const (p := (2 : ℝ) / 3) (Or.inl hJ_ne)
        have h1 := ((hr.const_mul 3).sub (hasDerivAt_const J 3)).sub
          ((Real.hasDerivAt_log hJ_ne).const_mul (2 * α))
        exact (h1.const_mul (G / 2)).congr_deriv (by field_simp <;> ring)
      have hterm3 : HasDerivAt (fun x : ℝ => (kBT / v_s) * f_ion * Real.log x)
          ((kBT / v_s) * f_ion / J) J :=
        ((Real.hasDerivAt_log hJ_ne).const_mul ((kBT / v_s) * f_ion)).congr_deriv
          (by field_simp <;> ring)
      have hterm4 : HasDerivAt (fun x : ℝ => (μ / v_s) * (x - 1)) (μ / v_s) J :=
        (hsub1.const_mul (μ / v_s)).congr_deriv (by ring)
      exact (((hterm1.add hWmix).sub hterm3).sub hterm4).congr_deriv (by dsimp only [g, c₁]; ring)
    · have hr2 : HasDerivAt (fun x : ℝ => G * x ^ (-(1 : ℝ) / 3))
          (-(G / 3) * J ^ (-(4 : ℝ) / 3)) J := by
        have hr : HasDerivAt (fun x : ℝ => x ^ (-(1 : ℝ) / 3))
            ((-(1 : ℝ) / 3) * J ^ (-(4 : ℝ) / 3)) J := by
          simpa [show -(1 : ℝ) / 3 - 1 = -(4 : ℝ) / 3 by norm_num] using
            Real.hasDerivAt_rpow_const (p := -(1 : ℝ) / 3) (Or.inl hJ_ne)
        exact (hr.const_mul G).congr_deriv (by ring)
      have hc1d : HasDerivAt (fun x : ℝ => c₁ / x) (-c₁ / J ^ 2) J :=
        ((hasDerivAt_const J c₁).div (hasDerivAt_id J) hJ_ne).congr_deriv
          (by dsimp only [id]; ring)
      have hχd : HasDerivAt (fun x : ℝ => χ / x ^ 2) (-2 * χ / J ^ 3) J := by
        have hp : HasDerivAt (fun x : ℝ => x ^ 2) (2 * J) J := by
          have hmul : HasDerivAt (fun x : ℝ => x * x) (2 * J) J :=
            ((hasDerivAt_id J).mul (hasDerivAt_id J)).congr_deriv (by dsimp only [id]; ring)
          have heq : (fun x : ℝ => x ^ 2) = fun x : ℝ => x * x := by funext x; ring
          rw [heq]
          exact hmul
        exact ((hasDerivAt_const J χ).div hp (pow_ne_zero 2 hJ_ne)).congr_deriv
          (by field_simp <;> ring)
      have hmix2 : HasDerivAt
          (fun x : ℝ => (kBT / v_s) * (Real.log (1 - 1 / x) + 1 / x + χ / x ^ 2))
          ((kBT / v_s) * (1 / (J ^ 2 * (J - 1)) - 2 * χ / J ^ 3)) J :=
        (((hlog1sub.add hinvJ).add hχd).const_mul (kBT / v_s)).congr_deriv
          (by field_simp <;> ring)
      exact (((hr2.sub hc1d).add hmix2).sub (hasDerivAt_const J (μ / v_s))).congr_deriv
        (by dsimp only [g']; ring)
  -- Step 3: Zeros of g' on (1, ∞) map injectively into roots of a nonzero degree-8 polynomial
  let Z₂ : Set ℝ := { J : ℝ | 1 < J ∧ g' J = 0 }
  let P : Polynomial ℝ :=
    Polynomial.C (-(G / 3)) * Polynomial.X ^ 8
      + Polynomial.C (G / 3) * Polynomial.X ^ 5
      + Polynomial.C c₁ * Polynomial.X ^ 6
      + Polynomial.C (-c₁ + (kBT / v_s) * (1 - 2 * χ)) * Polynomial.X ^ 3
      + Polynomial.C ((kBT / v_s) * (2 * χ))
  have hP_ne : P ≠ 0 := by
    intro hP
    have h8 : P.coeff 8 = -(G / 3) := by
      simp only [P, Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C]
      norm_num
    rw [hP, Polynomial.coeff_zero] at h8
    linarith
  have hZ₂_fin : Z₂.Finite := by
    have hinj : Set.InjOn (fun J : ℝ => J ^ ((1 : ℝ) / 3)) Z₂ := by
      intro J₁ hJ₁ J₂ hJ₂ heq
      dsimp only at heq
      have h1 : (J₁ ^ ((1 : ℝ) / 3)) ^ (3 : ℕ) = J₁ := by
        rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul (by linarith [hJ₁.1]),
          show (1 : ℝ) / 3 * ((3 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one]
      have h2 : (J₂ ^ ((1 : ℝ) / 3)) ^ (3 : ℕ) = J₂ := by
        rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul (by linarith [hJ₂.1]),
          show (1 : ℝ) / 3 * ((3 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one]
      rw [← h1, ← h2, heq]
    have hmaps : Set.MapsTo (fun J : ℝ => J ^ ((1 : ℝ) / 3)) Z₂ (P.roots.toFinset : Set ℝ) := by
      intro J hJ
      simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hP_ne,
        Polynomial.IsRoot.def]
      have hJ_pos : 0 < J := by linarith [hJ.1]
      let u : ℝ := J ^ ((1 : ℝ) / 3)
      have hu_pos : 0 < u := Real.rpow_pos_of_pos hJ_pos _
      have hu3 : u ^ (3 : ℕ) = J := by
        dsimp only [u]
        rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul hJ_pos.le,
          show (1 : ℝ) / 3 * ((3 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one]
      have hJ_m43 : J ^ (-(4 : ℝ) / 3) = (u ^ (4 : ℕ))⁻¹ := by
        rw [← hu3, ← Real.rpow_natCast u 3, ← Real.rpow_mul hu_pos.le]
        have h1 : ((3 : ℕ) : ℝ) * (-(4 : ℝ) / 3) = -((4 : ℕ) : ℝ) := by norm_num
        rw [h1, Real.rpow_neg hu_pos.le, Real.rpow_natCast]
      have hu3_sub_ne : u ^ 3 - 1 ≠ 0 := sub_ne_zero.mpr (by rw [hu3]; exact hJ.1.ne')
      have hP_eval : P.eval u = u ^ 9 * (u ^ 3 - 1) * g' J := by
        dsimp only [P, g']
        simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_pow, Polynomial.eval_X]
        rw [hJ_m43, ← hu3]
        have hu_ne : u ≠ 0 := hu_pos.ne'
        have hvs_ne : v_s ≠ 0 := hvs.ne'
        field_simp <;> ring
      change P.eval u = 0
      rw [hP_eval, hJ.2, mul_zero]
    exact Set.Finite.of_finite_image
      (P.roots.toFinset.finite_toSet.subset (Set.image_subset_iff.mpr hmaps)) hinj
  -- Step 4: By Rolle's theorem, zeros of g on (1, ∞) are finite
  let Z₁ : Set ℝ := { J : ℝ | 1 < J ∧ g J = 0 }
  have hZ₁_fin : Z₁.Finite := by
    by_contra hnotfin
    have hinf : Z₁.Infinite := hnotfin
    obtain ⟨F, hF_sub, hF_card⟩ := hinf.exists_subset_card_eq (hZ₂_fin.toFinset.card + 2)
    let a : Fin (hZ₂_fin.toFinset.card + 2) ↪o ℝ := F.orderEmbOfFin hF_card
    have ha_mem : ∀ i, a i ∈ Z₁ := fun i => hF_sub (F.orderEmbOfFin_mem hF_card i)
    have hex : ∀ i : Fin (hZ₂_fin.toFinset.card + 1),
        ∃ c ∈ Set.Ioo (a i.castSucc) (a i.succ), c ∈ hZ₂_fin.toFinset := by
      intro i
      have hlt : a i.castSucc < a i.succ := a.strictMono (by simp [Fin.lt_def])
      have hcont : ContinuousOn g (Set.Icc (a i.castSucc) (a i.succ)) := by
        intro x hx
        have hx1 : 1 < x := lt_of_lt_of_le (ha_mem i.castSucc).1 hx.1
        exact (hderivs x hx1).2.continuousAt.continuousWithinAt
      have heq : g (a i.castSucc) = g (a i.succ) := by
        rw [(ha_mem i.castSucc).2, (ha_mem i.succ).2]
      obtain ⟨c, hc_mem, hc_deriv⟩ := exists_deriv_eq_zero hlt hcont heq
      refine ⟨c, hc_mem, ?_⟩
      rw [Set.Finite.mem_toFinset]
      have hc1 : 1 < c := lt_trans (ha_mem i.castSucc).1 hc_mem.1
      exact ⟨hc1, by rw [← (hderivs c hc1).2.deriv]; exact hc_deriv⟩
    let cFun : Fin (hZ₂_fin.toFinset.card + 1) → hZ₂_fin.toFinset :=
      fun i => ⟨Classical.choose (hex i), (Classical.choose_spec (hex i)).2⟩
    have hcFun_inj : Function.Injective cFun := by
      intro i j hij
      by_contra hne
      rcases lt_or_gt_of_ne hne with h | h
      · have hval : i.val < j.val := h
        have h1 : (cFun i : ℝ) < a i.succ := (Classical.choose_spec (hex i)).1.2
        have h2 : a i.succ ≤ a j.castSucc :=
          a.monotone (by simp only [Fin.le_def, Fin.val_succ, Fin.val_castSucc]; omega)
        have h3 : a j.castSucc < (cFun j : ℝ) := (Classical.choose_spec (hex j)).1.1
        have heq : (cFun i : ℝ) = (cFun j : ℝ) := congrArg Subtype.val hij
        linarith
      · have hval : j.val < i.val := h
        have h1 : (cFun j : ℝ) < a j.succ := (Classical.choose_spec (hex j)).1.2
        have h2 : a j.succ ≤ a i.castSucc :=
          a.monotone (by simp only [Fin.le_def, Fin.val_succ, Fin.val_castSucc]; omega)
        have h3 : a i.castSucc < (cFun i : ℝ) := (Classical.choose_spec (hex i)).1.1
        have heq : (cFun i : ℝ) = (cFun j : ℝ) := congrArg Subtype.val hij
        linarith
    have hle := Fintype.card_le_of_injective cFun hcFun_inj
    simp only [Fintype.card_fin, Fintype.card_coe] at hle
    omega
  -- Step 5: Every global minimizer in (1, ∞) is a critical point in Z₁
  have hsub : { J : ℝ | 1 < J ∧ Psi_iso kBT v_s G χ α f_ion μ J =
      Psi_iso_min kBT v_s G χ α f_ion μ } ⊆ Z₁ := by
    rintro J ⟨hJ, hmin⟩
    refine ⟨hJ, ?_⟩
    have hloc : IsLocalMin (fun x => Psi_iso kBT v_s G χ α f_ion μ x) J := by
      rw [IsLocalMin, IsMinFilter]
      filter_upwards [Ioi_mem_nhds hJ] with x hx
      rw [hmin]
      exact csInf_le hbdd ⟨x, hx, rfl⟩
    rw [← (hderivs J hJ).1.deriv]
    exact hloc.deriv_eq_zero
  exact (hZ₁_fin.subset hsub).countable

end PolymerGelSwelling

end
