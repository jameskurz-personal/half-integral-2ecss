module

public import CrownJewels

/-!
# Axiom audit

Every theorem listed here must depend only on `propext`, `Classical.choice` and `Quot.sound`.
-/

-- Wagner
#print axioms CrownJewels.Wagner.ends_image
#print axioms CrownJewels.Wagner.cubic
#print axioms CrownJewels.Wagner.threeEdgeConnected
#print axioms CrownJewels.Wagner.nontrivial_four_cuts
#print axioms CrownJewels.Wagner.card_perfectMatchings
#print axioms CrownJewels.Wagner.two_le_chords
#print axioms CrownJewels.Wagner.chords_disjoint_from_cuts
#print axioms CrownJewels.Wagner.disjoint_from_cuts_iff
#print axioms CrownJewels.Wagner.uniform_law_mass
#print axioms CrownJewels.Wagner.uniform_law_mass_sharp
#print axioms CrownJewels.Wagner.no_uniform_law
#print axioms CrownJewels.Wagner.no_uniform_law_disjoint

-- PortLaw
#print axioms CrownJewels.PortLaw.load_pair_lower
#print axioms CrownJewels.PortLaw.load_lower_bound
#print axioms CrownJewels.PortLaw.load_lower_bound_K3
#print axioms CrownJewels.PortLaw.load_lower_bound_K3_sharp
#print axioms CrownJewels.PortLaw.root_law_forced
#print axioms CrownJewels.PortLaw.odd_doubled_cycle_obstruction
#print axioms CrownJewels.PortLaw.odd_doubled_cycle_obstruction_A4
#print axioms CrownJewels.PortLaw.odd_doubled_cycle_obstruction_S4
#print axioms CrownJewels.PortLaw.doubled_triangle_obstruction
#print axioms CrownJewels.PortLaw.even_doubled_cycle_closes
#print axioms CrownJewels.PortLaw.even_doubled_cycle_closesAt
#print axioms CrownJewels.PortLaw.doubled_cycle_dichotomy

-- Half-integral 2-ECSS at 3/2
#print axioms CrownJewels.Multigraph.degree_eq_card_cut
#print axioms CrownJewels.Multigraph.twoEdgeConnected_iff_cutTwo
#print axioms CrownJewels.HasLaw.pad
#print axioms CrownJewels.splice
#print axioms CrownJewels.Multigraph.Config.suppress_cubic3
#print axioms CrownJewels.Multigraph.Config.separates
#print axioms CrownJewels.Multigraph.Config.lift_cutTwo
#print axioms CrownJewels.lift_law
#print axioms CrownJewels.Multigraph.uncross
#print axioms CrownJewels.Multigraph.not_both_forbidden
#print axioms CrownJewels.two_directions
#print axioms CrownJewels.balanced_law
#print axioms CrownJewels.atom_law
#print axioms CrownJewels.theta_law
#print axioms CrownJewels.K4_law
#print axioms CrownJewels.theta_cubicAtom
#print axioms CrownJewels.K4_cubicAtom
#print axioms CrownJewels.Multigraph.exists_good_pair
#print axioms CrownJewels.threeEdgeConnected_law
#print axioms CrownJewels.halfFeasible_law
#print axioms CrownJewels.theta_point
#print axioms CrownJewels.K4_feasibility
#print axioms CrownJewels.half_integral_domination
#print axioms CrownJewels.half_integral_rounding
#print axioms CrownJewels.expected_cost_bound
#print axioms CrownJewels.min_bound
#print axioms CrownJewels.bounded_cost_corollary
#print axioms CrownJewels.bound_at_one

-- Below 3/2: exclusion lemma, weighted atom theorem, 126/85 rounding
#print axioms CrownJewels.Multigraph.cut_toggle
#print axioms CrownJewels.Multigraph.CubicAtom.not_two_leave
#print axioms CrownJewels.Multigraph.exclusion_cut
#print axioms CrownJewels.Multigraph.Config.no_paid_cut
#print axioms CrownJewels.Multigraph.exclusion
#print axioms CrownJewels.Multigraph.exclusion_swap
#print axioms CrownJewels.HasLaw.hasRate
#print axioms CrownJewels.splice_rate
#print axioms CrownJewels.exists_dominating
#print axioms CrownJewels.HasRate.hasLaw
#print axioms CrownJewels.hasLaw_iff_hasRate
#print axioms CrownJewels.constants
#print axioms CrownJewels.Multigraph.Config.total
#print axioms CrownJewels.Multigraph.Config.lift_price
#print axioms CrownJewels.Multigraph.Config.step
#print axioms CrownJewels.Multigraph.Config.balanced_new
#print axioms CrownJewels.covered_gain
#print axioms CrownJewels.unblocked_gain
#print axioms CrownJewels.blocked_first
#print axioms CrownJewels.blocked_second
#print axioms CrownJewels.blocked_gain
#print axioms CrownJewels.one_defect
#print axioms CrownJewels.two_defects
#print axioms CrownJewels.two_vertices_saves
#print axioms CrownJewels.rates
#print axioms CrownJewels.rate_balanced
#print axioms CrownJewels.rate_bonus
#print axioms CrownJewels.weighted_atom
#print axioms CrownJewels.threeEdgeConnected_rate
#print axioms CrownJewels.cutTwo_of_contract
#print axioms CrownJewels.halfFeasible_rate
#print axioms CrownJewels.HalfIntegralPoint.halfFeasible
#print axioms CrownJewels.half_integral_rate
#print axioms CrownJewels.half_integral_rounding_126_85
#print axioms CrownJewels.half_integral_rounding_126_85'
#print axioms CrownJewels.factor_lt_three_halves
#print axioms CrownJewels.half_integral_domination_126_85
#print axioms CrownJewels.min_bound_126_85
#print axioms CrownJewels.min_bound_126_85_sharp
#print axioms CrownJewels.bounded_cost_corollary_126_85
#print axioms CrownJewels.bound_126_85_values
#print axioms CrownJewels.bound_126_85_lt
#print axioms CrownJewels.K4_tiers

-- The rounding theorems in Mathlib's `SimpleGraph` vocabulary
#print axioms CrownJewels.SimpleGraphBridge.half_integral_rounding_126_85
#print axioms CrownJewels.SimpleGraphBridge.half_integral_rounding_three_halves
