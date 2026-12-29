-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PolymerGelSwelling

/-!
Type checks and axiom printouts of all compared declarations and all public statements in
`PolymerGelSwelling.Paper`. Every theorem depends solely on Lean's standard axioms
(`propext`, `Classical.choice`, `Quot.sound`).
-/

-- Subspace closure & orthogonal projection (Definitions / Theorem 1)
#check @PolymerGelSwelling.harmonicSubspace_closed
#print axioms PolymerGelSwelling.harmonicSubspace_closed
#check @PolymerGelSwelling.affinePressureSubspace_closed
#print axioms PolymerGelSwelling.affinePressureSubspace_closed
#check @PolymerGelSwelling.affinePressureSubspace_hasOrthogonalProjection
#print axioms PolymerGelSwelling.affinePressureSubspace_hasOrthogonalProjection

-- Theorem 1 (`thm:poroelastic`)
#check @PolymerGelSwelling.Paper.compliance_riesz_operator
#print axioms PolymerGelSwelling.Paper.compliance_riesz_operator
#check @PolymerGelSwelling.Paper.theorem_1_part1a
#print axioms PolymerGelSwelling.Paper.theorem_1_part1a
#check @PolymerGelSwelling.Paper.ckTrialField_devStrain_and_div
#print axioms PolymerGelSwelling.Paper.ckTrialField_devStrain_and_div
#check @PolymerGelSwelling.Paper.theorem_1_part1b
#print axioms PolymerGelSwelling.Paper.theorem_1_part1b
#check @PolymerGelSwelling.Paper.theorem_1_part1c
#print axioms PolymerGelSwelling.Paper.theorem_1_part1c
#check @PolymerGelSwelling.Paper.theorem_1_part2a
#print axioms PolymerGelSwelling.Paper.theorem_1_part2a
#check @PolymerGelSwelling.Paper.korn_quotient_of_compactness
#print axioms PolymerGelSwelling.Paper.korn_quotient_of_compactness
#check @PolymerGelSwelling.Paper.weyl_conjugated_operator_limit
#print axioms PolymerGelSwelling.Paper.weyl_conjugated_operator_limit
#check @PolymerGelSwelling.Paper.theorem_1_part2a_weyl_limit
#print axioms PolymerGelSwelling.Paper.theorem_1_part2a_weyl_limit
#check @PolymerGelSwelling.Paper.ck_quadratic_norm_sq
#print axioms PolymerGelSwelling.Paper.ck_quadratic_norm_sq
#check @PolymerGelSwelling.Paper.ck_unique_continuation
#print axioms PolymerGelSwelling.Paper.ck_unique_continuation
#check @PolymerGelSwelling.Paper.clamped_coercivity_of_ck_and_compactness
#print axioms PolymerGelSwelling.Paper.clamped_coercivity_of_ck_and_compactness
#check @PolymerGelSwelling.Paper.theorem_1_part2b
#print axioms PolymerGelSwelling.Paper.theorem_1_part2b
#check @PolymerGelSwelling.Paper.theorem_1_part2c
#print axioms PolymerGelSwelling.Paper.theorem_1_part2c
#check @PolymerGelSwelling.Paper.theorem_1_part3_cosserat_stiffness
#print axioms PolymerGelSwelling.Paper.theorem_1_part3_cosserat_stiffness
#check @PolymerGelSwelling.Paper.theorem_1_part3_ansatz_exact
#print axioms PolymerGelSwelling.Paper.theorem_1_part3_ansatz_exact
#check @PolymerGelSwelling.Paper.theorem_1_part3_char_eq_iff
#print axioms PolymerGelSwelling.Paper.theorem_1_part3_char_eq_iff
#check @PolymerGelSwelling.Paper.theorem_1_part3_asymptotes
#print axioms PolymerGelSwelling.Paper.theorem_1_part3_asymptotes

-- Theorem 2 (`thm:actuation`)
#check @PolymerGelSwelling.Paper.W_mix_max_formula
#print axioms PolymerGelSwelling.Paper.W_mix_max_formula
#check @PolymerGelSwelling.Paper.theorem_2_part1
#print axioms PolymerGelSwelling.Paper.theorem_2_part1
#check @PolymerGelSwelling.Paper.theorem_2_part2
#print axioms PolymerGelSwelling.Paper.theorem_2_part2
#check @PolymerGelSwelling.Paper.bathtub_slab_moments
#print axioms PolymerGelSwelling.Paper.bathtub_slab_moments
#check @PolymerGelSwelling.Paper.theorem_2_part3
#print axioms PolymerGelSwelling.Paper.theorem_2_part3
#check @PolymerGelSwelling.Paper.slab_poincare_of_slice
#print axioms PolymerGelSwelling.Paper.slab_poincare_of_slice
#check @PolymerGelSwelling.Paper.periodic_horizontal_grad_floor
#print axioms PolymerGelSwelling.Paper.periodic_horizontal_grad_floor
#check @PolymerGelSwelling.Paper.mushroomMap_injective_and_confined
#print axioms PolymerGelSwelling.Paper.mushroomMap_injective_and_confined
#check @PolymerGelSwelling.Paper.mushroomMap_asymptotic_sharpness
#print axioms PolymerGelSwelling.Paper.mushroomMap_asymptotic_sharpness

-- Theorem 3 (`thm:dissipation`)
#check @PolymerGelSwelling.Paper.piola_pullback_dissipation_pointwise
#print axioms PolymerGelSwelling.Paper.piola_pullback_dissipation_pointwise
#check @PolymerGelSwelling.Paper.theorem_3_part1
#print axioms PolymerGelSwelling.Paper.theorem_3_part1
#check @PolymerGelSwelling.Paper.weak_poisson_torsion_identities
#print axioms PolymerGelSwelling.Paper.weak_poisson_torsion_identities
#check @PolymerGelSwelling.Paper.theorem_3_part2
#print axioms PolymerGelSwelling.Paper.theorem_3_part2
#check @PolymerGelSwelling.Paper.theorem_3_part3
#print axioms PolymerGelSwelling.Paper.theorem_3_part3

-- Theorem 4 (`thm:phase`) & Corollary 1 (`cor:relax_gap`)
#check @PolymerGelSwelling.Paper.D_iso_nonneg
#print axioms PolymerGelSwelling.Paper.D_iso_nonneg
#check @PolymerGelSwelling.Paper.D_iso_eq_zero_iff
#print axioms PolymerGelSwelling.Paper.D_iso_eq_zero_iff
#check @PolymerGelSwelling.Paper.theorem_4_part1
#print axioms PolymerGelSwelling.Paper.theorem_4_part1
#check @PolymerGelSwelling.Paper.phi_strictConvexOn_Ioi
#print axioms PolymerGelSwelling.Paper.phi_strictConvexOn_Ioi
#check @PolymerGelSwelling.Paper.theorem_4_part2
#print axioms PolymerGelSwelling.Paper.theorem_4_part2
#check @PolymerGelSwelling.Paper.phi_biconjugate_finite
#print axioms PolymerGelSwelling.Paper.phi_biconjugate_finite
#check @PolymerGelSwelling.Paper.theorem_4_part3
#print axioms PolymerGelSwelling.Paper.theorem_4_part3
#check @PolymerGelSwelling.Paper.corollary_1_relax_gap
#print axioms PolymerGelSwelling.Paper.corollary_1_relax_gap

-- Theorem 5 (`thm:composite`)
#check @PolymerGelSwelling.Paper.theorem_5_part1
#print axioms PolymerGelSwelling.Paper.theorem_5_part1
#check @PolymerGelSwelling.Paper.theorem_5_part2
#print axioms PolymerGelSwelling.Paper.theorem_5_part2
#check @PolymerGelSwelling.Paper.sphereInversionMap_fderiv_det
#print axioms PolymerGelSwelling.Paper.sphereInversionMap_fderiv_det
#check @PolymerGelSwelling.Paper.theorem_5_part3
#print axioms PolymerGelSwelling.Paper.theorem_5_part3
#check @PolymerGelSwelling.Paper.theorem_5_part3_bilayer_frustration
#print axioms PolymerGelSwelling.Paper.theorem_5_part3_bilayer_frustration
