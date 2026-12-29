-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PolymerGelSwelling.Defs
public import PolymerGelSwelling.IntegrabilityAndProjection
public import PolymerGelSwelling.SphericalBessel
public import PolymerGelSwelling.Strengthening
public import PolymerGelSwelling.MushroomSharpness
public import PolymerGelSwelling.Proofs.AlgebraAMGM
public import PolymerGelSwelling.Proofs.Theorem1Core
public import PolymerGelSwelling.Proofs.Theorem1Sphere
public import PolymerGelSwelling.Proofs.Theorem2Actuation
public import PolymerGelSwelling.Proofs.Theorem3Dissipation
public import PolymerGelSwelling.Proofs.Theorem4Phase
public import PolymerGelSwelling.Proofs.Theorem5Composite

/-!
# Public Statements

Three-Dimensional Variational Laws of Polymer-Gel Swelling, Osmotic Actuation,
and Coupled Poroelastic Relaxation.

Every numbered main theorem (Theorems 1–5) and Corollary 1 is stated here with exact
paper numbering and zero custom axioms. Named classical external analytic inputs
(Faber–Krahn, Pólya, Ball null-Lagrangian, Müller–Spector, Hardy–Littlewood–Pólya,
Reshetnyak–Liouville, Reshetnyak–Dain trace-free Korn, Rellich–Kondrachov, Lax–Milgram)
and Sobolev/PDE realization hypotheses (`H¹`, `H₀¹`, `H₀²`, `W^{1,3}`) appear explicitly
as typed hypotheses on the relevant theorems. Spherical Bessel functions (Theorem 1(3)),
the orthogonal `P₁` projection, uniform `Ψ_iso*`/`W_mix^{max}` integrability, and 3D
mushroom-eruption sharpness are proved directly in Lean.
-/

@[expose] public section

noncomputable section

namespace PolymerGelSwelling.Paper

open PolymerGelSwelling MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal RealInnerProductSpace BigOperators


/-! ## From `Theorem1Core.lean` -/

/-- Step 1.1: Universal upper bound `Q_E[p] ≤ K⁻¹ ‖p‖²` and Riesz construction of the bounded,
self-adjoint, positive-semidefinite compliance operator `S_E : L2Dom Ω →L[ℝ] L2Dom Ω` satisfying
`Q_E[p] = ⟨p, S_E p⟩` on any bounded open set `Ω ⊆ ℝ³` and any linear subspace `E ⊆ L2Mat Ω × L2Dom Ω`. -/
theorem compliance_riesz_operator
    {Ω : Set E3} {K G : ℝ} (hK : 0 < K) (hG : 0 < G)
    (E : Submodule ℝ (L2Mat Ω × L2Dom Ω)) :
    (∀ p : L2Dom Ω, 0 ≤ complianceQ Ω K G E p ∧ complianceQ Ω K G E p ≤ K⁻¹ * ‖p‖ ^ 2) ∧
    ∃ S : L2Dom Ω →L[ℝ] L2Dom Ω,
      IsSelfAdjoint S ∧
      (∀ p : L2Dom Ω, inner ℝ p (S p) = complianceQ Ω K G E p) ∧
      (∀ (p : L2Dom Ω) (e : L2Mat Ω) (d : L2Dom Ω),
        (e, d) ∈ E →
        (∀ ed ∈ E, 2 * G * inner ℝ e ed.1 + K * inner ℝ d ed.2 = inner ℝ p ed.2) →
        S p = d) := @PolymerGelSwelling.compliance_riesz_operator Ω K G hK hG E

/-- Theorem 1(1a) (`thm:poroelastic`, Part 1(a), Eq. `eq:thm1_split`):
Exact `H₀²` harmonic–biharmonic orthogonal splitting of `Q_Ω[p]`.
Given the `H₀²` realization hypothesis `hH02_plancherel` (the paper's Step 1.2: every
`p_⊥ ∈ H(Ω)^⊥` is realized with `(e_psi, p_⊥) ∈ E` satisfying
`⟪e_psi, e⟫ = (2/3) ⟪p_⊥, d⟫` for all `(e, d) ∈ E`) and the Riesz operator `S`
(constructed unconditionally by `compliance_riesz_operator`), one has
`S p_⊥ = M⁻¹ p_⊥` and `Q_Ω[p_harm + p_⊥] = M⁻¹ ‖p_⊥‖² + Q_Ω[p_harm]` (`M = K + (4/3) G`). -/
theorem theorem_1_part1a
    {Ω : Set E3} {K G : ℝ} (hK : 0 < K) (hG : 0 < G)
    (E : Submodule ℝ (L2Mat Ω × L2Dom Ω))
    (S : L2Dom Ω →L[ℝ] L2Dom Ω)
    (hS_sa : IsSelfAdjoint S)
    (hS_Q : ∀ p : L2Dom Ω, inner ℝ p (S p) = complianceQ Ω K G E p)
    (hS_riesz : ∀ (p : L2Dom Ω) (e : L2Mat Ω) (d : L2Dom Ω),
      (e, d) ∈ E →
      (∀ ed ∈ E, 2 * G * inner ℝ e ed.1 + K * inner ℝ d ed.2 = inner ℝ p ed.2) →
      S p = d)
    (hH02_plancherel : ∀ p_perp ∈ (harmonicSubspace Ω)ᗮ,
      ∃ e_psi : L2Mat Ω, (e_psi, p_perp) ∈ E ∧
        ∀ ed ∈ E, inner ℝ e_psi ed.1 = (2 / 3 : ℝ) * inner ℝ p_perp ed.2)
    {p_harm p_perp : L2Dom Ω}
    (hharm : p_harm ∈ harmonicSubspace Ω)
    (hperp : p_perp ∈ (harmonicSubspace Ω)ᗮ) :
    let M := K + (4 / 3 : ℝ) * G
    S p_perp = M⁻¹ • p_perp ∧
    complianceQ Ω K G E (p_harm + p_perp) =
      M⁻¹ * ‖p_perp‖ ^ 2 + complianceQ Ω K G E p_harm := @PolymerGelSwelling.theorem_1_part1a Ω K G hK hG E S hS_sa hS_Q hS_riesz hH02_plancherel p_harm p_perp hharm hperp

/-- Theorem 1(1b) (`thm:poroelastic`, Part 1(b), Eq. `eq:thm1_sandwich`):
Universal zero-convexity operator sandwich on arbitrary bounded open `Ω ⊆ ℝ³`.
Given the two trial-field admissibility hypotheses `hCK_mem` (`(0, p₁) ∈ E` for `p₁ ∈ P₁`;
pointwise identity proved by `ckTrialField_devStrain_and_div`) and `hNewtonian` (paper Step 1.3
Newtonian-potential estimate: for `p̃ ∈ P₁^⊥`, `∃ e_phi` with `(e_phi, p̃) ∈ E` and
`‖e_phi‖² ≤ (2/3) ‖p̃‖²`), every `p = p₁ + p̃` (`p₁ ∈ P₁`, `p̃ ∈ P₁^⊥`) satisfies:
`M⁻¹ ‖p‖² + (4G / (3 K M)) ‖p₁‖² ≤ Q_Ω[p] ≤ K⁻¹ ‖p‖²`. -/
theorem theorem_1_part1b
    {Ω : Set E3} {K G : ℝ} (hK : 0 < K) (hG : 0 < G)
    (E : Submodule ℝ (L2Mat Ω × L2Dom Ω))
    (hCK_mem : ∀ p₁ ∈ affinePressureSubspace Ω, ((0 : L2Mat Ω), p₁) ∈ E)
    (hNewtonian : ∀ p_tilde ∈ (affinePressureSubspace Ω)ᗮ,
      ∃ e_phi : L2Mat Ω, (e_phi, p_tilde) ∈ E ∧ ‖e_phi‖ ^ 2 ≤ (2 / 3 : ℝ) * ‖p_tilde‖ ^ 2)
    {p₁ p_tilde : L2Dom Ω}
    (hp₁ : p₁ ∈ affinePressureSubspace Ω)
    (hpt : p_tilde ∈ (affinePressureSubspace Ω)ᗮ) :
    let M := K + (4 / 3 : ℝ) * G
    let p := p₁ + p_tilde
    M⁻¹ * ‖p‖ ^ 2 + (4 * G / (3 * K * M)) * ‖p₁‖ ^ 2 ≤ complianceQ Ω K G E p ∧
    complianceQ Ω K G E p ≤ K⁻¹ * ‖p‖ ^ 2 := @PolymerGelSwelling.theorem_1_part1b Ω K G hK hG E hCK_mem hNewtonian p₁ p_tilde hp₁ hpt

/-- Theorem 1(1c) (`thm:poroelastic`, Part 1(c), Eqs. `eq:thm1_tau_bracket` & `eq:thm1_omega_upper`):
Universal relaxation-time brackets (Saint-Venant lower bound, 4-mode `M_{P₁}` lower bound,
Faber–Krahn upper ceiling, strict upper bound on `ω₁^{free}` with explicit
`γ_{P₁} = ‖Π_{P₁} u₁‖² / ‖u₁‖²`, and Pólya bound `T(Ω)/|Ω| ≤ R_eq²/15`), given trial-field
admissibility (`hCK_mem`, `hNewtonian`), the weak Dirichlet form and inverse Laplacian (`dirBilin`,
`invLap`, `u₁`), and the cited Faber–Krahn (`hFaberKrahn`) and Pólya (`hPolya`) inequalities. -/
theorem theorem_1_part1c
    {Ω : Set E3} (hΩ_meas : MeasurableSet Ω) (hΩ_pos : 0 < volReal Ω) (hΩ_fin : volume Ω ≠ ⊤)
    {K G κ_D : ℝ} (hK : 0 < K) (hG : 0 < G) (hκ : 0 < κ_D)
    (E : Submodule ℝ (L2Mat Ω × L2Dom Ω))
    (hCK_mem : ∀ p₁ ∈ affinePressureSubspace Ω, ((0 : L2Mat Ω), p₁) ∈ E)
    (hNewtonian : ∀ p_tilde ∈ (affinePressureSubspace Ω)ᗮ,
      ∃ e_phi : L2Mat Ω, (e_phi, p_tilde) ∈ E ∧ ‖e_phi‖ ^ 2 ≤ (2 / 3 : ℝ) * ‖p_tilde‖ ^ 2)
    (V : Submodule ℝ (L2Dom Ω))
    (dirBilin : L2Dom Ω → L2Dom Ω → ℝ)
    (hSym : ∀ u v, dirBilin u v = dirBilin v u)
    (hAdd : ∀ u v w, dirBilin (u + v) w = dirBilin u w + dirBilin v w)
    (hSmul : ∀ (c : ℝ) u v, dirBilin (c • u) v = c * dirBilin u v)
    (hPos : ∀ u ∈ V, u ≠ 0 → 0 < dirBilin u u)
    (oneDom : L2Dom Ω) (hone_mem : oneDom ∈ affinePressureSubspace Ω)
    (hone_ae : ∀ᵐ x ∂(volume.restrict Ω), oneDom x = 1)
    (hone_norm : ‖oneDom‖ ^ 2 = volReal Ω)
    (u₁ : L2Dom Ω) (hu₁_mem : u₁ ∈ V) (hu₁_ne : u₁ ≠ 0)
    (hu₁_nonneg : ∀ᵐ x ∂(volume.restrict Ω), 0 ≤ u₁ x)
    (hu₁_eig : dirBilin u₁ u₁ = dirichletLambda1 Ω V (fun p => dirBilin p p) * ‖u₁‖ ^ 2)
    (invLap : L2Dom Ω →L[ℝ] L2Dom Ω)
    (hinv_mem : ∀ f : L2Dom Ω, invLap f ∈ V)
    (hinv_weak : ∀ (f : L2Dom Ω) (v : L2Dom Ω), v ∈ V → dirBilin (invLap f) v = inner ℝ f v)
    (hinv_inj : ∀ f : L2Dom Ω, f ≠ 0 → invLap f ≠ 0)
    (hlam1_pos : 0 < dirichletLambda1 Ω V (fun p => dirBilin p p))
    (hFaberKrahn : FaberKrahnProp Ω (dirichletLambda1 Ω V (fun p => dirBilin p p)))
    (hPolya : PolyaIsoperimetricProp Ω (saintVenantTorsion Ω V (fun p => dirBilin p p) oneDom)) :
    let dirE : L2Dom Ω → ℝ := fun p => dirBilin p p
    let M := K + (4 / 3 : ℝ) * G
    let ω₁ := fundamentalRate Ω K G κ_D E V dirE
    let τ₁ := ω₁⁻¹
    let lam1 := dirichletLambda1 Ω V dirE
    let T_Ω := saintVenantTorsion Ω V dirE oneDom
    let γ_P1 := ‖canonicalProjP1 Ω u₁‖ ^ 2 / ‖u₁‖ ^ 2
    let lamMaxP1 := sSup { r : ℝ | ∃ ψ ∈ affinePressureSubspace Ω, ψ ≠ 0 ∧
      r = inner ℝ ψ (invLap ψ) / ‖ψ‖ ^ 2 }
    (∀ ψ ∈ affinePressureSubspace Ω, ψ ≠ 0 →
      (inner ℝ ψ (invLap ψ) / ‖ψ‖ ^ 2) / (κ_D * K) ≤ τ₁) ∧
    (0 < γ_P1 ∧ γ_P1 ≤ 1 ∧
      ω₁ ≤ (κ_D * M * lam1) / (1 + (4 * G / (3 * K)) * γ_P1) ∧
      (κ_D * M * lam1) / (1 + (4 * G / (3 * K)) * γ_P1) < κ_D * M * lam1) ∧
    τ₁ ≤ 1 / (κ_D * K * lam1) ∧
    1 / (κ_D * K * lam1) ≤ (equivBallRadius Ω) ^ 2 / (Real.pi ^ 2 * κ_D * K) ∧
    T_Ω / volReal Ω ≤ (equivBallRadius Ω) ^ 2 / 15 ∧
    (T_Ω / (κ_D * K * volReal Ω) ≤ lamMaxP1 / (κ_D * K) ∧
      lamMaxP1 / (κ_D * K) ≤ τ₁) :=
  @PolymerGelSwelling.theorem_1_part1c Ω hΩ_meas hΩ_pos hΩ_fin K G κ_D hK hG hκ E
    hCK_mem hNewtonian V dirBilin hSym hAdd hSmul hPos oneDom hone_mem hone_ae hone_norm
    u₁ hu₁_mem hu₁_ne hu₁_nonneg hu₁_eig invLap hinv_mem hinv_weak hinv_inj hlam1_pos hFaberKrahn hPolya

/-- Theorem 1(2a) (`thm:poroelastic`, Part 2(a), Eq. `eq:thm1_4mode`):
Exact `O(K/G)` operator-norm convergence `‖K S_Ω - Π_{P₁}‖ ≤ (3 C_CK² / 2) (K/G)` using the
canonical orthogonal projection `canonicalProjP1 Ω`, given trial-field admissibility (`hCK_mem`)
and the trace-free Korn quotient bound (`hKorn_quot`; abstract compactness derivation proved in
`korn_quotient_of_compactness`). -/
theorem theorem_1_part2a
    {Ω : Set E3} {K G C_CK : ℝ} (hK : 0 < K) (hG : 0 < G) (hCCK : 0 < C_CK)
    (E : Submodule ℝ (L2Mat Ω × L2Dom Ω))
    (S : L2Dom Ω →L[ℝ] L2Dom Ω)
    (hS_sa : IsSelfAdjoint S)
    (hS_Q : ∀ p : L2Dom Ω, inner ℝ p (S p) = complianceQ Ω K G E p)
    (hCK_mem : ∀ p₁ ∈ affinePressureSubspace Ω, ((0 : L2Mat Ω), p₁) ∈ E)
    (hKorn_quot : ∀ ed ∈ E, ∃ v_d ∈ affinePressureSubspace Ω,
      ‖ed.2 - v_d‖ ≤ Real.sqrt 3 * C_CK * ‖ed.1‖) :
    (∀ p_tilde ∈ (affinePressureSubspace Ω)ᗮ,
      complianceQ Ω K G E p_tilde ≤ (3 * C_CK ^ 2 / (2 * G)) * ‖p_tilde‖ ^ 2) ∧
    (∀ p₁ ∈ affinePressureSubspace Ω, K • S p₁ = p₁) ∧
    ‖K • S - canonicalProjP1 Ω‖ ≤ (3 * C_CK ^ 2 / 2) * (K / G) :=
  @PolymerGelSwelling.theorem_1_part2a Ω K G C_CK hK hG hCCK E S hS_sa hS_Q hCK_mem hKorn_quot

/-- Theorem 1(2a) quotient trace-free Korn deduction from Reshetnyak–Dain + Rellich–Kondrachov. -/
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
        ‖divOp u - divOp k‖ ≤ Real.sqrt 3 * C_CK * ‖ε_D u‖) :=
  @PolymerGelSwelling.korn_quotient_of_compactness Ω H _ _ _ ε_D divOp embedL2 hdiv_le hKorn hRellich

/-- Theorem 1(2a) conjugated Weyl operator-norm convergence `‖B (K S(r)) B - B Π_{P₁} B‖ = O(r)`. -/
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
    (∀ k : ℕ, Tendsto (fun r : ℝ => tau_scaled r k) (nhdsWithin 0 (Set.Ioi 0)) (nhds (μ k))) :=
  @PolymerGelSwelling.weyl_conjugated_operator_limit Ω C_CK hCCK B projP1 KS hKS_rate μ tau_scaled hWeyl

/-- Theorem 1(2a) spectral convergence corollary via Weyl perturbation:
for abstract sequences `tau_scaled r k` and `μ k` satisfying the Weyl bound `hWeyl` and
`hμ_zero` (`μ k = 0` for `k ≥ 4`), the first 4 modes converge to `μ k` and all higher modes
converge to `0` as `r = K/G → 0⁺`. (The link identifying `tau_scaled` and `μ` with ordered
eigenvalues of the compact operators is not formalized.) -/
theorem theorem_1_part2a_weyl_limit
    {C : ℝ} (hC : 0 ≤ C)
    (μ : ℕ → ℝ) (hμ_zero : ∀ k : ℕ, 4 ≤ k → μ k = 0)
    (tau_scaled : ℝ → ℕ → ℝ)
    (hWeyl : ∀ (r : ℝ) (k : ℕ), 0 < r → |tau_scaled r k - μ k| ≤ C * r) :
    (∀ k : ℕ, k < 4 → Tendsto (fun r : ℝ => tau_scaled r k) (nhdsWithin 0 (Set.Ioi 0)) (nhds (μ k))) ∧
    (∀ k : ℕ, 4 ≤ k → Tendsto (fun r : ℝ => tau_scaled r k) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0)) := @PolymerGelSwelling.theorem_1_part2a_weyl_limit C hC μ hμ_zero tau_scaled hWeyl

/-- Theorem 1(2b) partial-clamping coercivity deduction from `ck_unique_continuation` + Korn + Rellich:
given the Rademacher/Lebesgue-density boundary hypothesis `hRademacher_CK` (which supplies the
vanishing points and tangent vectors on `Γ_D` for `u ∈ ker ε_D`), Reshetnyak–Dain trace-free
Korn (`hKorn`), and Rellich–Kondrachov compactness (`hRellich`), proves `ker ε_D = ⊥` and a
modulus-independent constant `c_CK > 0` with `c_CK ‖divOp u‖² ≤ 2 ‖ε_D u‖²`. -/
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
    ∃ c_CK : ℝ, 0 < c_CK ∧ ∀ u : H, c_CK * ‖divOp u‖ ^ 2 ≤ 2 * ‖ε_D u‖ ^ 2 :=
  @PolymerGelSwelling.clamped_coercivity_of_ck_and_compactness Ω H _ _ _ ε_D divOp embedL2 hdiv_le hKorn hRellich hRademacher_CK

/-- Theorem 1(2b) (`thm:poroelastic`, Part 2(b), Eq. `eq:thm1_partial_clamp`):
Partial-clamping annihilation of `O(1/K)` critical slowing down.
Given trace-free Korn coercivity `hcoerc` (`c_CK ‖d‖² ≤ 2 ‖e‖²` on `E_clamp`, with `c_CK > 0`
independent of `K, G`), positivity of `dirE`, `complianceQ` (`hQ_pos`), and `λ₁^{mix}` (`hlam_pos`),
proves `Q_Ω^{Γ_D}[p] ≤ (K + c_CK G)⁻¹ ‖p‖²` and
`τ₁^{Γ_D} ≤ (κ_D (K + c_CK G) λ₁^{mix})⁻¹ ≤ (κ_D c_CK G λ₁^{mix})⁻¹`. -/
theorem theorem_1_part2b
    {Ω : Set E3} {K G κ_D c_CK : ℝ} (hK : 0 < K) (hG : 0 < G) (hκ : 0 < κ_D) (hc : 0 < c_CK)
    (E_clamp : Submodule ℝ (L2Mat Ω × L2Dom Ω))
    (hcoerc : ∀ ed ∈ E_clamp, c_CK * ‖ed.2‖ ^ 2 ≤ 2 * ‖ed.1‖ ^ 2)
    (V_mix : Submodule ℝ (L2Dom Ω)) (dirE : L2Dom Ω → ℝ)
    (hV_nontriv : ∃ p ∈ V_mix, p ≠ 0)
    (hdirE_pos : ∀ p ∈ V_mix, p ≠ 0 → 0 < dirE p)
    (hQ_pos : ∀ p ∈ V_mix, p ≠ 0 → 0 < complianceQ Ω K G E_clamp p)
    (hlam_pos : 0 < dirichletLambda1 Ω V_mix dirE) :
    (∀ p : L2Dom Ω, complianceQ Ω K G E_clamp p ≤ (K + c_CK * G)⁻¹ * ‖p‖ ^ 2) ∧
    (fundamentalRate Ω K G κ_D E_clamp V_mix dirE)⁻¹ ≤
      1 / (κ_D * (K + c_CK * G) * dirichletLambda1 Ω V_mix dirE) ∧
    1 / (κ_D * (K + c_CK * G) * dirichletLambda1 Ω V_mix dirE) ≤
      1 / (κ_D * c_CK * G * dirichletLambda1 Ω V_mix dirE) := @PolymerGelSwelling.theorem_1_part2b Ω K G κ_D c_CK hK hG hκ hc E_clamp hcoerc V_mix dirE hV_nontriv hdirE_pos hQ_pos hlam_pos

/-- Theorem 1(2c) (`thm:poroelastic`, Part 2(c), Eq. `eq:thm1_crossover`):
Strict permeable-wall free-versus-clamped crossover.
Given the `H₀¹` identities (`hH01_curl_div`, `hH01_div_zero`), Lax–Milgram attainment (`hLaxMilgram`),
positivity of clamped compliance (`hQclamp_pos`), an attained minimizer `p_star` (`hp_min`) whose
principal-eigenfunction sign property (`hp_eig_sign`) holds, and the free-problem trial-field
hypotheses (`hCK_mem_free`, `hNewtonian_free`), proves:
1. `Q_Ω^{clamped}[p] ≤ M⁻¹ ‖p‖²` for all `p ∈ L²(Ω)`, with strict `<` whenever `⟨1, p⟩ ≠ 0`.
2. Strict universal crossover `ω₁^{free} ≤ κ_D M λ₁^D / (1 + (4G/(3K)) γ_{P₁}) < κ_D M λ₁^D < ω₁^{clamped}`
   with explicit `γ_{P₁} = ‖Π_{P₁} u₁‖² / ‖u₁‖²`. -/
theorem theorem_1_part2c
    {Ω : Set E3} (hΩ_meas : MeasurableSet Ω) (hΩ_fin : volume Ω ≠ ⊤)
    {K G κ_D : ℝ} (hK : 0 < K) (hG : 0 < G) (hκ : 0 < κ_D)
    (E_free E_clamped : Submodule ℝ (L2Mat Ω × L2Dom Ω))
    (V : Submodule ℝ (L2Dom Ω)) (dirE : L2Dom Ω → ℝ)
    (oneDom : L2Dom Ω)
    (hdirE_pos : ∀ p ∈ V, p ≠ 0 → 0 < dirE p)
    (hlam1_pos : 0 < dirichletLambda1 Ω V dirE)
    (hH01_curl_div : ∀ ed ∈ E_clamped, (4 / 3 : ℝ) * ‖ed.2‖ ^ 2 ≤ 2 * ‖ed.1‖ ^ 2)
    (hH01_div_zero : ∀ ed ∈ E_clamped, inner ℝ oneDom ed.2 = 0)
    (hLaxMilgram : ∀ p : L2Dom Ω, ∃ ed ∈ E_clamped,
      complianceQ Ω K G E_clamped p = 2 * inner ℝ p ed.2 - elasticEnergy Ω K G ed)
    (hQclamp_pos : ∀ p ∈ V, p ≠ 0 → 0 < complianceQ Ω K G E_clamped p)
    (p_star : L2Dom Ω) (hp_mem : p_star ∈ V) (hp_ne : p_star ≠ 0)
    (hp_min : fundamentalRate Ω K G κ_D E_clamped V dirE =
      κ_D * (dirE p_star / complianceQ Ω K G E_clamped p_star))
    (hp_eig_sign : dirE p_star = dirichletLambda1 Ω V dirE * ‖p_star‖ ^ 2 →
      inner ℝ oneDom p_star ≠ 0)
    (hCK_mem_free : ∀ p₁ ∈ affinePressureSubspace Ω, ((0 : L2Mat Ω), p₁) ∈ E_free)
    (hNewtonian_free : ∀ p_tilde ∈ (affinePressureSubspace Ω)ᗮ,
      ∃ e_phi : L2Mat Ω, (e_phi, p_tilde) ∈ E_free ∧ ‖e_phi‖ ^ 2 ≤ (2 / 3 : ℝ) * ‖p_tilde‖ ^ 2)
    (hone_mem : oneDom ∈ affinePressureSubspace Ω)
    (hone_ae : ∀ᵐ x ∂(volume.restrict Ω), oneDom x = 1)
    (u₁ : L2Dom Ω) (hu₁_mem : u₁ ∈ V) (hu₁_ne : u₁ ≠ 0)
    (hu₁_nonneg : ∀ᵐ x ∂(volume.restrict Ω), 0 ≤ u₁ x)
    (hu₁_eig : dirE u₁ = dirichletLambda1 Ω V dirE * ‖u₁‖ ^ 2) :
    let M := K + (4 / 3 : ℝ) * G
    let lam1 := dirichletLambda1 Ω V dirE
    let γ_P1 := ‖canonicalProjP1 Ω u₁‖ ^ 2 / ‖u₁‖ ^ 2
    (∀ p : L2Dom Ω, complianceQ Ω K G E_clamped p ≤ M⁻¹ * ‖p‖ ^ 2) ∧
    (∀ p : L2Dom Ω, inner ℝ oneDom p ≠ 0 → complianceQ Ω K G E_clamped p < M⁻¹ * ‖p‖ ^ 2) ∧
    (0 < γ_P1 ∧ γ_P1 ≤ 1 ∧
      fundamentalRate Ω K G κ_D E_free V dirE ≤
        (κ_D * M * lam1) / (1 + (4 * G / (3 * K)) * γ_P1) ∧
      (κ_D * M * lam1) / (1 + (4 * G / (3 * K)) * γ_P1) < κ_D * M * lam1 ∧
      κ_D * M * lam1 < fundamentalRate Ω K G κ_D E_clamped V dirE) :=
  @PolymerGelSwelling.theorem_1_part2c Ω hΩ_meas hΩ_fin K G κ_D hK hG hκ E_free E_clamped V dirE
    oneDom hdirE_pos hlam1_pos hH01_curl_div hH01_div_zero hLaxMilgram hQclamp_pos p_star hp_mem
    hp_ne hp_min hp_eig_sign hCK_mem_free hNewtonian_free hone_mem hone_ae u₁ hu₁_mem hu₁_ne
    hu₁_nonneg hu₁_eig


/-! ## From `AlgebraAMGM.lean` -/

/-- Exact differentiation of the Conformal-Killing trial field `v₁ = ckTrialField K c₀ c` (Step 1.3):
for `K ≠ 0` and every `x : E3`, `ε_D(∇v₁(x)) = 0` and `∇·v₁(x) = (c₀ + c · x) / K`. -/
theorem ckTrialField_devStrain_and_div {K : ℝ} (hK : K ≠ 0) (c₀ : ℝ) (c x : E3) :
    devStrain (fderivMatrix (ckTrialField K c₀ c) x) = 0 ∧
      divE3 (ckTrialField K c₀ c) x = (1 / K) * (c₀ + inner ℝ c x) := @PolymerGelSwelling.ckTrialField_devStrain_and_div K hK c₀ c x

/-- Exact quadratic Conformal-Killing norm identity (Step 1.6):
`|2 (b · x) x - |x|² b|² = |x|⁴ |b|²` for all `b, x ∈ ℝ³`. -/
theorem ck_quadratic_norm_sq (b x : E3) :
    ‖(2 * inner ℝ b x) • x - (‖x‖ ^ 2) • b‖ ^ 2 = ‖x‖ ^ 4 * ‖b‖ ^ 2 := @PolymerGelSwelling.ck_quadratic_norm_sq b x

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
    a = 0 ∧ rot = 0 ∧ b = 0 ∧ lam = 0 := @PolymerGelSwelling.ck_unique_continuation a rot b lam x₀ x₁ τ₁ τ₂ hx_ne hlin hv0 hv1 hd1 hd2

/-- Pointwise 3×3 matrix AM–GM (Step 2.1):
for any `F : M3` with `det F > 0`, `D_iso F = |F|_F² - 3 (det F)^{2/3} ≥ 0`. -/
theorem D_iso_nonneg {F : M3} (hdet : 0 < F.det) :
    0 ≤ D_iso F := @PolymerGelSwelling.D_iso_nonneg F hdet

/-- Exact equality characterization for 3×3 matrix AM–GM (Step 2.1):
for `F : M3` with `det F > 0`, `D_iso F = 0` iff `∃ R ∈ SO(3), F = (det F)^{1/3} • R`. -/
theorem D_iso_eq_zero_iff {F : M3} (hdet : 0 < F.det) :
    D_iso F = 0 ↔ ∃ R : M3, IsSO3 R ∧ F = (F.det) ^ ((1 : ℝ) / 3) • R := @PolymerGelSwelling.D_iso_eq_zero_iff F hdet

/-- Exact derivative, Jacobian determinant, and zero distortion of the 3D sphere-inversion
Möbius map `χ(X) = y₀ + c O ((X - X₀) / |X - X₀|²)` for `X ≠ X₀` (`c > 0`, `O ∈ O(3)`, `det O = -1`).
Matches Step 5.3: `∇((X - X₀)/|X - X₀|²) = |X - X₀|⁻² (I - 2 r̂ r̂ᵀ)` with determinant `-|X - X₀|⁻⁶`,
giving `det ∇χ(X) = c³ / |X - X₀|⁶` and `D_iso(∇χ(X)) = 0`. -/
theorem sphereInversionMap_fderiv_det (y₀ X₀ : E3) {c : ℝ} (hc : 0 < c) {O : M3} (hO : IsO3Neg O)
    {X : E3} (hX : X ≠ X₀) :
    (fderivMatrix (sphereInversionMap y₀ X₀ c O) X).det = c ^ 3 / ‖X - X₀‖ ^ 6 ∧
      D_iso (fderivMatrix (sphereInversionMap y₀ X₀ c O) X) = 0 := @PolymerGelSwelling.sphereInversionMap_fderiv_det y₀ X₀ c hc O hO X hX


/-! ## From `Theorem1Sphere.lean` -/

/-- Theorem 1(3a) (Exact Cosserat stiffness values, bounds, 19× reduction, and `ℓ → ∞` limit):
`c_D(B₁, 0) = 0`, `c_D(B₁, 1) = 0`, `c_D(B₁, 2) = 4/57`, `(4/3) / c_D(B₁, 2) = 19`,
`0 ≤ c_D(B₁, ℓ) < 1/3` for all `ℓ`, `0 < c_D(B₁, ℓ)` for `ℓ ≥ 2`, and `lim_{ℓ → ∞} c_D(B₁, ℓ) = 1/3`. -/
theorem theorem_1_part3_cosserat_stiffness :
    cosseratStiffness 0 = 0 ∧
    cosseratStiffness 1 = 0 ∧
    cosseratStiffness 2 = 4 / 57 ∧
    (4 / 3 : ℝ) / cosseratStiffness 2 = 19 ∧
    (∀ ℓ : ℕ, 0 ≤ cosseratStiffness ℓ ∧ cosseratStiffness ℓ < 1 / 3) ∧
    (∀ ℓ : ℕ, 2 ≤ ℓ → 0 < cosseratStiffness ℓ) ∧
    Tendsto cosseratStiffness atTop (nhds (1 / 3 : ℝ)) := @PolymerGelSwelling.theorem_1_part3_cosserat_stiffness

/-- Theorem 1(3b) (Exact Navier–Lamé bulk & traction-free polynomial ansatz on `B_R`, Step 1.7):
for every `ℓ ≥ 1` and `K, G > 0`, there exist unique ansatz coefficients `(A, B, C)` with
`d_ℓ = 2ℓ A + (ℓ + 3) B = sphereComplianceEig K G ℓ = 1 / (K + c_D(B₁, ℓ) G)` solving:
1. Bulk equilibrium: `G ((4ℓ + 2) A + 2 B) + (K + G / 3) d_ℓ = 1`,
2. Tangential traction-free BC on `r = R`: `2ℓ A + B + 2 (ℓ - 1) C = 0`,
3. Normal traction-free BC on `r = R`: `(K + G / 3) d_ℓ - G B = 1`.
(And for `ℓ = 0`, `d_0 = 1 / K = sphereComplianceEig K G 0`.) -/
theorem theorem_1_part3_ansatz_exact
    {K G : ℝ} (hK : 0 < K) (hG : 0 < G) (ℓ : ℕ) (hℓ : 1 ≤ ℓ) :
    ∃ A B C : ℝ,
      let d_ℓ := 2 * (ℓ : ℝ) * A + ((ℓ : ℝ) + 3) * B
      d_ℓ = sphereComplianceEig K G ℓ ∧
      G * ((4 * (ℓ : ℝ) + 2) * A + 2 * B) + (K + G / 3) * d_ℓ = 1 ∧
      2 * (ℓ : ℝ) * A + B + 2 * ((ℓ : ℝ) - 1) * C = 0 ∧
      (K + G / 3) * d_ℓ - G * B = 1 := @PolymerGelSwelling.theorem_1_part3_ansatz_exact K G hK hG ℓ hℓ

/-- Theorem 1(3c) (Coupled sphere characteristic equation equivalence, Eq. `eq:thm1_sphere_char`, Step 1.7):
with ZERO external Bessel hypotheses (using the from-scratch `sphericalBesselJ`). -/
theorem theorem_1_part3_char_eq_iff
    {K G : ℝ} (hK : 0 < K) (hG : 0 < G) (ℓ : ℕ) {α : ℝ} (hα : 0 < α) :
    let M := K + (4 / 3 : ℝ) * G
    let d_ℓ := sphereComplianceEig K G ℓ
    (∃ A₀ c_ℓ : ℝ, (A₀ ≠ 0 ∨ c_ℓ ≠ 0) ∧
      A₀ * sphericalBesselJ ℓ α = (M * d_ℓ - 1) * c_ℓ ∧
      M * d_ℓ * c_ℓ = (2 * (ℓ : ℝ) + 3) * A₀ * (∫ ρ in Set.Ioo (0 : ℝ) 1, ρ ^ (ℓ + 2) * sphericalBesselJ ℓ (α * ρ))) ↔
    ((K + (4 / 3 : ℝ) * G) / (((4 / 3 : ℝ) - cosseratStiffness ℓ) * G)) * sphericalBesselJ ℓ α =
      (2 * (ℓ : ℝ) + 3) * (sphericalBesselJ (ℓ + 1) α / α) :=
  @PolymerGelSwelling.theorem_1_part3_char_eq_iff K G hK hG ℓ α hα

/-- Theorem 1(3d) (Exact smallest positive root and `K/G → 0⁺` critical asymptotes, Step 1.7):
with ZERO external Bessel hypotheses (using the from-scratch `sphericalBesselJ` and
`sphericalBesselFirstZero`). -/
theorem theorem_1_part3_asymptotes :
    ∃ α₁ : ℕ → ℝ → ℝ,
      (∀ (ℓ : ℕ) (r : ℝ), 0 < r →
        0 < α₁ ℓ r ∧ α₁ ℓ r < sphericalBesselFirstZero ℓ ∧
        ((r + 4 / 3 : ℝ) / ((4 / 3 : ℝ) - cosseratStiffness ℓ)) * sphericalBesselJ ℓ (α₁ ℓ r) =
          (2 * (ℓ : ℝ) + 3) * (sphericalBesselJ (ℓ + 1) (α₁ ℓ r) / α₁ ℓ r) ∧
        ∀ α : ℝ, 0 < α → α < sphericalBesselFirstZero ℓ →
          ((r + 4 / 3 : ℝ) / ((4 / 3 : ℝ) - cosseratStiffness ℓ)) * sphericalBesselJ ℓ α =
            (2 * (ℓ : ℝ) + 3) * (sphericalBesselJ (ℓ + 1) α / α) →
          α = α₁ ℓ r) ∧
      Tendsto (fun r : ℝ => ((r + 4 / 3 : ℝ) / r) * (α₁ 0 r) ^ 2)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 15) ∧
      Tendsto (fun r : ℝ => ((r + 4 / 3 : ℝ) / r) * (α₁ 1 r) ^ 2)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 35) ∧
      (∀ ℓ : ℕ, 2 ≤ ℓ →
        ∃ α₀ : ℝ, 0 < α₀ ∧ α₀ < sphericalBesselFirstZero ℓ ∧
          (4 / (4 - 3 * cosseratStiffness ℓ)) * sphericalBesselJ ℓ α₀ =
            (2 * (ℓ : ℝ) + 3) * (sphericalBesselJ (ℓ + 1) α₀ / α₀) ∧
          Tendsto (fun r : ℝ => (r + 4 / 3 : ℝ) * (α₁ ℓ r) ^ 2)
            (nhdsWithin 0 (Set.Ioi 0)) (nhds ((4 / 3 : ℝ) * α₀ ^ 2))) :=
  @PolymerGelSwelling.theorem_1_part3_asymptotes


/-! ## From `Theorem2Actuation.lean` -/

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
    (0 ≤ χ → W_mix_max kBT v_s χ ≤ kBT / v_s) := @PolymerGelSwelling.W_mix_max_formula kBT v_s χ hkBT hvs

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
        W_out / volReal Ω₀ < (kBT / v_s) * (1 - volAvg Ω₀ χ))) :=
  @PolymerGelSwelling.theorem_2_part1 Ω₀ hΩ_meas hΩ_pos hΩ_fin kBT v_s G_min G_max χ_bound α f_ion μ
    hkBT hvs hGmin hGmax hχb hα hfion hμ G χ hG_meas hχ_meas hG_bd hχ_bd F₁ hJ₁ hD₁_int hPsi₁_int
    Ω₀_val W_out D_visc hDvisc hbal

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
      (∫ x in Ω₀, (F x).det * Psi_iso_deriv kBT v_s (G x) (χ x) α f_ion μ (F x).det) < 0) := @PolymerGelSwelling.theorem_2_part2 Ω₀ hΩ_meas hΩ_fin kBT v_s G_min G_max χ_bound α f_ion μ δ hkBT hvs hGmin hGmax hχb hα hfion hμ hδ G χ hG_meas hχ_meas hG_bd hχ_bd F hF_meas hFsq_int hJ_int hJ_essinf hstat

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
      (1 / 3 : ℝ) * areaOmega * hbar ^ 3 ≤ ∫ x in S.imgSet, (S.targetHeight x) ^ 2 ∂S.μImg) :=
  @PolymerGelSwelling.bathtub_slab_moments Ω₀ hΩ_meas H areaOmega hH hArea S

/-- Theorem 2(3) (`thm:actuation`, Part 3, Eqs. `eq:thm2_confined` & `eq:thm2_confined_grad`):
3D confined-swelling heterogeneity–distortion inequality across arbitrary folds. -/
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
        2 + (Real.pi ^ 2 / 12) * J₀ ^ 2 ≤ volAvg Ω₀ (fun X => frobNormSq (F X)))) :=
  @PolymerGelSwelling.theorem_2_part3 Ω₀ hΩ_meas hΩ_pos hΩ_fin H areaOmega hH hArea S

/-- Theorem 2(3) Fubini integration of the 1D slice Poincaré inequality over the cross-section `Ω₂`. -/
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
      (4 * H ^ 2 / Real.pi ^ 2) * (∫ X in productSlab Ω₂ H, (d3chi3 X) ^ 2) :=
  @PolymerGelSwelling.slab_poincare_of_slice Ω₂ hΩ₂_meas H hH chi3 d3chi3 hchi3_int hd3_int hslice

/-- Theorem 2(3) horizontal-periodicity `≥ 2` Dirichlet floor via Cauchy–Schwarz. -/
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
    2 ≤ volAvg Ω₀ (fun X => (d1chi1 X) ^ 2 + (d2chi2 X) ^ 2) :=
  @PolymerGelSwelling.periodic_horizontal_grad_floor L₁ L₂ H hL₁ hL₂ hH d1chi1 d2chi2 Ω₀ hΩ₀ hd1_int hd2_int hd1_sq_int hd2_sq_int hper1 hper2

/-- Explicit 3D globally injective `W^{1,∞}` mushroom-eruption deformation confinement (Step 2.3). -/
theorem mushroomMap_injective_and_confined {ρ h : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1 / 2) (hh : 0 < h) :
    Set.InjOn (mushroomMap ρ h) unitCylinder ∧
    (∀ X : E3, X 2 = 0 → (mushroomMap ρ h X) 2 = 0) ∧
    (∀ X ∈ unitCylinder,
      (mushroomMap ρ h X) 0 ^ 2 + (mushroomMap ρ h X) 1 ^ 2 < 1 ∧
      (mushroomMap ρ h X) 2 ∈ Set.Ioo (0 : ℝ) (1 + h)) :=
  @PolymerGelSwelling.mushroomMap_injective_and_confined ρ h hρ0 hρ1 hh

/-- Exact `h → ∞` asymptotic integrals and `ρ → 0⁺` sharpness constant `2401 π² / 1115136`
of the actual 3D mushroom-eruption deformation `mushroomMap ρ h` (Step 2.3). -/
theorem mushroomMap_asymptotic_sharpness {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1 / 2) :
    (∀ h : ℝ, 0 < h → ∀ R ∈ Set.Ioo (0 : ℝ) 1, ∀ Z ∈ Set.Ioo (0 : ℝ) 1,
      0 < mushroomJac ρ h R Z) ∧
    Tendsto (fun h : ℝ => cylAvg (mushroomJac ρ h) / ((1 - ρ) ^ 2 * h))
      atTop (nhds (7 / 12 : ℝ)) ∧
    Tendsto (fun h : ℝ => cylAvg (fun R Z => (mushroomJac ρ h R Z) ^ 2) /
        (((1 - ρ) ^ 4 / ρ ^ 2) * h ^ 2))
      atTop (nhds (11 / 6 : ℝ)) ∧
    Tendsto (fun h : ℝ => cylAvg (fun R Z => (mushroomD3z ρ h R Z) ^ 2) / (ρ ^ 2 * h ^ 2))
      atTop (nhds (11 / 6 : ℝ)) ∧
    Tendsto (fun h : ℝ =>
        ((Real.pi ^ 2 / 16) * (cylAvg (mushroomJac ρ h)) ^ 4 /
          cylAvg (fun R Z => (mushroomJac ρ h R Z) ^ 2)) /
          cylAvg (fun R Z => (mushroomD3z ρ h R Z) ^ 2))
      atTop (nhds ((2401 * Real.pi ^ 2 / 1115136) * (1 - ρ) ^ 4)) ∧
    Tendsto (fun r : ℝ => (2401 * Real.pi ^ 2 / 1115136) * (1 - r) ^ 4)
      (nhdsWithin (0 : ℝ) (Set.Ioi (0 : ℝ))) (nhds (2401 * Real.pi ^ 2 / 1115136)) :=
  @PolymerGelSwelling.mushroomMap_asymptotic_sharpness ρ hρ0 hρ1


/-! ## From `Theorem3Dissipation.lean` -/

/-- Step 3.1 (Exact pointwise Piola pullback of Eulerian Darcy dissipation density):
for any invertible `F : M3` (`det F > 0`), `κ > 0`, `η_s > 0`, and Eulerian flux `q : E3`,
setting `Q = piolaFlux F q = J F⁻¹ q` gives
`(η_s / κ) ‖q‖² * det F = quadForm3 (M_ref_inv_tensor F κ η_s) Q`
and `M_ref_tensor F κ η_s * M_ref_inv_tensor F κ η_s = 1`. -/
theorem piola_pullback_dissipation_pointwise
    {F : M3} (hdet : 0 < F.det) {κ η_s : ℝ} (hκ : 0 < κ) (hη : 0 < η_s) (q : E3) :
    (η_s / κ) * ‖q‖ ^ 2 * F.det = quadForm3 (M_ref_inv_tensor F κ η_s) (piolaFlux F q) ∧
    M_ref_tensor F κ η_s * M_ref_inv_tensor F κ η_s = 1 := @PolymerGelSwelling.piola_pullback_dissipation_pointwise F hdet κ η_s hκ hη q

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
      D_ref_total Ω₀ T Q Minv * weightedMobilityEnergy Ω₀ T gradW Mref :=
  @PolymerGelSwelling.theorem_3_part1 Ω₀ hΩ_meas T hT Q Mref Minv hSym hPD hInv w₀ J₀ J₁ gradW
    hQ_int hW_int hCross_int hJdiff_int hweak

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
          matVecMul (Mref p.1 p.2) (gradW_tor p.1) = M_max • gradW_tor p.1))) := @PolymerGelSwelling.theorem_3_part2 Ω₀ hΩ_meas hΩ_pos T M_max T_Ω ΔJ hT hM hTΩ Q Mref Minv hSym hPD hInv hMmax w_tor gradW_tor htor_int htor_dir hQ_int hW_meas hG2_int hCross_int hweak_tor

/-- Weak Poisson / Saint-Venant torsion variational identity connecting `T_Ω = ⟨1, w_tor⟩ = dirE w_tor`. -/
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
      saintVenantTorsion Ω V (fun p => dirBilin p p) oneDom = inner ℝ oneDom (invLap oneDom)) :=
  @PolymerGelSwelling.weak_poisson_torsion_identities Ω V dirBilin hSym hAdd hSmul hPos invLap hinv_mem hinv_weak

/-- Theorem 3(3) (`thm:dissipation`, Part 3, Eq. `eq:thm3_power`):
Finite-time actuator power–efficiency ceiling and inverted Pólya isoperimetric hierarchy
derived from the isothermal energy balance, with Pólya scoped strictly to the all-permeable
isoperimetric conclusion. -/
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
      P_max_ball / volReal Ω₀ ≤ P_max / volReal Ω₀) :=
  @PolymerGelSwelling.theorem_3_part3 Ω₀ hΩ_meas hΩ_pos T M_max T_Ω ΔJ E_mix η_qs W_out E_dist₁
    D_ref F_el_iso₀ F_el_iso₁ F_chem₀ F_chem₁ hT hM hTΩ hΔJ hEmix hη0 hη1 hEdist hD_floor
    hEmix_def hηqs_def hbal


/-! ## From `Theorem4Phase.lean` -/

/-- Theorem 4(1) (`thm:phase`, Part 1, Eq. `eq:thm4_dist_floor`):
Exact bulk null-Lagrangian coexistence distortion floor.
For any homogeneous gel (`G > 0`) on a measurable domain `Ω₀` of positive finite volume and
any `D : NullLagrangianDeformation Ω₀ Fbar` with `Jbar = det Fbar > 1` (carrying the cited
Ball 1977 / Dacorogna 2008 Thm 8.20 null-Lagrangian identity `D.hball_det : ⟨J⟩ = Jbar` as a
typed field), proves `⟨J⟩ = Jbar` and the bulk coexistence distortion floor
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
      0 < (3 * G / 2) * (Fbar.det ^ ((2 : ℝ) / 3) - volAvg Ω₀ (fun x => ((D.F x).det) ^ ((2 : ℝ) / 3)))) := @PolymerGelSwelling.theorem_4_part1 Ω₀ hΩ_meas hΩ_pos hΩ_fin G hG Fbar hJbar D

/-- Exact second-derivative factorization of `Φ` (Step 4.3):
for `kBT, v_s > 0`, `a_eff ≥ 0`, `J > 1`, `t = J - 1 > 0`,
`(v_s / kBT) Φ''(J) = (1 / J³) ( (√a_eff t - 1)² / t + (1 + √a_eff)² - 2χ )`.
Hence for `χ ≤ ½ (1 + √a_eff)²`, `Φ` is strictly convex on `(1, ∞)`. -/
theorem phi_strictConvexOn_Ioi
    {kBT v_s G χ α f_ion : ℝ} (hkBT : 0 < kBT) (hvs : 0 < v_s) (hG : 0 < G)
    (hα : 0 ≤ α) (hfion : 0 ≤ f_ion) (hχ : χ ≤ chi_supp kBT v_s G α f_ion) :
    StrictConvexOn ℝ (Set.Ioi (1 : ℝ)) (Phi kBT v_s (a_eff kBT v_s G α f_ion) χ) := @PolymerGelSwelling.phi_strictConvexOn_Ioi kBT v_s G χ α f_ion hkBT hvs hG hα hfion hχ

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
      Omega_FR Ω₀ kBT v_s α f_ion μ (fun _ => G) (fun _ => χ) D.F / volReal Ω₀ := @PolymerGelSwelling.theorem_4_part2 Ω₀ hΩ_meas hΩ_pos hΩ_fin kBT v_s G χ α f_ion μ hkBT hvs hG hα hfion hχ Fbar hJbar D hW_int

/-- Finiteness (existence of a global affine minorant and upper bound `Φ(J)`) of `Φ**` on `(1, ∞)`
for arbitrary `χ ∈ ℝ` (Step 4.3). -/
theorem phi_biconjugate_finite
    {kBT v_s a_eff_val χ : ℝ} (hkBT : 0 < kBT) (hvs : 0 < v_s) (ha : 0 ≤ a_eff_val) :
    (∃ a b : ℝ, ∀ s : ℝ, 1 < s → a * s + b ≤ Phi kBT v_s a_eff_val χ s) ∧
    (∀ J : ℝ, 1 < J → Phi_biconjugate kBT v_s a_eff_val χ J ≤ Phi kBT v_s a_eff_val χ J) ∧
    ConvexOn ℝ (Set.Ioi (1 : ℝ)) (Phi_biconjugate kBT v_s a_eff_val χ) := @PolymerGelSwelling.phi_biconjugate_finite kBT v_s a_eff_val χ hkBT hvs ha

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
      volAvg Ω₀ (fun x => W_FR kBT v_s G χ α f_ion (D.F x)) := @PolymerGelSwelling.theorem_4_part3 Ω₀ hΩ_meas hΩ_pos hΩ_fin kBT v_s G χ α f_ion hkBT hvs hG hα hfion Fbar hJbar D hW_int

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
      floor < sInf E_set) := @PolymerGelSwelling.corollary_1_relax_gap Ω₀ hΩ_meas hΩ_pos hΩ_fin kBT v_s G χ α f_ion hkBT hvs hG hα hfion Fbar hJbar


/-! ## From `Theorem5Composite.lean` -/

/-- Theorem 5(1) (`thm:composite`, Part 1, Eq. `eq:thm5_RV`):
Exact nonlinear Reuss–Voigt grand-potential sandwich over any admissible 3D deformation
class `IsW13 : (E3 → E3) → Prop` containing smooth uniform similarities (`hW13_sim`) on a
bounded open set `Ω₀` of positive finite volume with `0 < G_min ≤ G ≤ G_max` and
`|χ| ≤ χ_bound` a.e. -/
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
    sInf A_val ≤ Psi_iso_min kBT v_s (volAvg Ω₀ G) (volAvg Ω₀ χ) α f_ion μ :=
  @PolymerGelSwelling.theorem_5_part1 Ω₀ hΩ_meas hΩ_pos hΩ_fin kBT v_s G_min G_max χ_bound α f_ion μ
    hkBT hvs hGmin hGmax hχb hα hfion hμ G χ hG_meas hχ_meas hG_bd hχ_bd IsW13 hW13_sim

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
       volAvg Ω₀ (fun x => (G x / 2) * frobNormSq (D.F x))) := @PolymerGelSwelling.theorem_5_part2 Ω₀ hΩ_meas hΩ_pos hΩ_fin G_min G_max hGmin hGmax G hG_meas hG_bd Fbar hJbar D

/-- Theorem 5(3) (`thm:composite`, Part 3, Eq. `eq:thm5_mobius`):
Exact 3D Reshetnyak–Liouville conformal frustration dichotomy over an admissible `W^{1,3}`
deformation class `IsW13 : (E3 → E3) → Prop` (containing all smooth similarities `hW13_sim`
and pole-free sphere inversions `hW13_inv`, and satisfying Reshetnyak's generalized Liouville
theorem `hReshetnyak`, Reshetnyak 1967 / Iwaniec–Martin Thm 5.10.1) on a connected bounded
open set `Ω₀ ⊆ ℝ³`. -/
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
                Psi_iso_min kBT v_s (G x) (χ x) α f_ion μ)) :=
  @PolymerGelSwelling.theorem_5_part3 Ω₀ hΩ_open hΩ_conn hΩ_bdd hΩ_pos hΩ_fin kBT v_s G_min G_max
    χ_bound α f_ion μ hkBT hvs hGmin hGmax hχb hα hfion hμ G χ hG_meas hχ_meas hG_bd hχ_bd
    IsW13 hW13_sim hW13_inv hReshetnyak

/-- Concrete 3D composite frustration corollary (Theorem 5(3), bilayer / laminate / core–shell):
any heterogeneous gel on a connected bounded open `Ω₀` containing two positive-measure regions
with disjoint global minimizer sets `argmin_{J > 1} Ψ_iso` incurs strictly positive total Reuss
frustration for every admissible `W^{1,3}` deformation `χ_map : E3 → E3` (`IsW13 χ_map`). -/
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
            Psi_iso_min kBT v_s (G x) (χ x) α f_ion μ) :=
  @PolymerGelSwelling.theorem_5_part3_bilayer_frustration Ω₀ A₁ A₂ hΩ_open hΩ_conn hΩ_bdd hΩ_pos
    hΩ_fin hA₁_sub hA₂_sub hA₁_meas hA₂_meas hA₁_pos hA₂_pos kBT v_s G_min G_max χ_bound α f_ion μ G₁ χ₁ G₂ χ₂
    hkBT hvs hGmin hGmax hχb hα hfion hμ hG₁_pos G χ hG_meas hχ_meas hG_bd hχ_bd
    hphase₁ hphase₂ hdisj IsW13 hW13_sim hW13_inv hReshetnyak


end PolymerGelSwelling.Paper

end
