import IP
import Lean.Util.CollectAxioms
import Lean.Util.Path
import Lean.Elab.Command
import IPGeometry

#check IP.main
#check IP.answers
#print IP.Guarantees
#print IPGeometry.Goal
#print IPGeometry.GaussianMain.Goal
#print IPGeometry.MultipleRecursionMain.Goal
#print IPGeometry.Precision.Solves
#print IPGeometry.Constructions
#check IPGeometry.reduction
#check IPGeometry.GaussianMain.reduction
#check IPGeometry.MultipleRecursionMain.reduction
#print axioms IPGeometry.reduction
#print axioms IPGeometry.GaussianMain.reduction
#print axioms IPGeometry.MultipleRecursionMain.reduction
#check IPGeometry.GaussianExecution.execution_bound
#check IPGeometry.NestedExecution.execution_bound
#check IPGeometry.Precision.solves_iff
#check IPGeometry.Relaxation.scaled_mem_iff
#check IPGeometry.Relaxation.interior_of_real
#check IPGeometry.QueryScale.relaxed_index_bound
#check IPGeometry.QueryScale.width_bound
#check IPGeometry.Search.integer_phase
#print axioms IPGeometry.Search.integer_phase
#check IPGeometry.Search.inputBits_bound
#check IPGeometry.Search.lengthBits_le
#check IPGeometry.Search.phase
#print IPGeometry.Search.PhaseResult
#print IPGeometry.Search.Drop
#check IPGeometry.Search.phase_drop
#check IPGeometry.Search.rounds_large
#check IPGeometry.Saturation.exists_basis
#check IPGeometry.Saturation.mono
#check IPGeometry.Forms.short_rank
#check IPGeometry.Search.adaptive
#print IPGeometry.Search.Retained
#print IPGeometry.Search.Descendant
#check IPGeometry.Search.wordLength_bound
#print axioms IPGeometry.Search.adaptive
#check IPGeometry.Density.main
#print IPGeometry.Density.Estimate
#print IPGeometry.Density.DimensionFree
#check IPGeometry.Density.of_stable
#print axioms IPGeometry.Density.main
#check IPGeometry.Density.lower
#check IPGeometry.Density.normalized_isotropic
#check IPGeometry.OptimizerRange.main
#check IPGeometry.Forms.cell_fundamental
#check IPGeometry.Forms.cell_integral
#check IPGeometry.Forms.variation_limit
#check IPGeometry.Forms.cell_isotropic
#check IPGeometry.Forms.short_span
#check IPGeometry.DualMove.retaining_move
#check IPGeometry.DualMove.primal_volume
#check IPGeometry.CoveringProblems.Isotropic.rounding_cover
#check IPGeometry.CoveringProblems.standard_stable
#check IPGeometry.Search.main
#check IPGeometry.Search.value_bound
#print IPGeometry.Search.Good
#print IPGeometry.Estimator.Within
#check IPGeometry.Estimator.selection
#check IPGeometry.Estimator.table_coin_bound
#check IPGeometry.Estimator.compute_spec
#check IPGeometry.RationalCost.inverse_spec
#check IPGeometry.RationalCost.minimum_spec
#check IPGeometry.PSD.regularTest_iff
#check IPGeometry.Sampling.Rare.words_bound
#check IPGeometry.Forms.sample_bound
#check IPGeometry.Forms.accuracy
#check IPGeometry.Forms.fullValue_attained
#check IPGeometry.Forms.value_eq_integral
#check IPGeometry.Forms.supporting_matrix
#check IPGeometry.Forms.contracted_ball
#check IPGeometry.Forms.EmpiricalGrid.candidate_count
#check IPGeometry.Forms.EmpiricalGrid.maximum
#check IPGeometry.DualMove.family_lattice
#check IPGeometry.RealSelection.search_bound
#check IPGeometry.IndexTwo.phase_exists
#check IPGeometry.IndexTwo.Run.prefix_bound
#check IPGeometry.PiBounds.estimate_spec
#check IPGeometry.CoveringGoals
#print axioms IPGeometry.covering_reduction
#check IPGeometry.CoveringProblems.small_dimensions
#check IPGeometry.CoveringProblems.Isotropic.width_bound
#check IPGeometry.CoveringProblems.mean_fiber
#check IPGeometry.MeanFiber.of_scaled_samples
#check IPGeometry.Relaxation.queryBits_bound
#check IPGeometry.Relaxation.closedBall_subset
#check IPGeometry.Relaxation.denominator_bits
#check IPGeometry.Acceptance.gaussian
#check IPGeometry.Acceptance.nested_relaxed
#check IPGeometry.Nested.Step.of_local_count
#check IPGeometry.LocalCount.count
#check IPGeometry.root_mass
#check IPGeometry.Rounding.sandwich
#check IPGeometry.exposure_integral
#check IPGeometry.Transfer.real_envelope_spec
#check IPGeometry.Lift.Frame.volume_relative_error
#check IPGeometry.solver_weight
#check IPGeometry.slope_formula
#check IPGeometry.Body.moment_two
#check IPGeometry.Body.moment_four
#check IPGeometry.Body.expansion
#check IPGeometry.Family.M_bounds
#check IPGeometry.Family.finite_stretch
#check IPGeometry.Family.log_derivative
#check IPGeometry.potential_price
#check IPGeometry.stretch_transition
#check IPGeometry.Lift.relative_error
#check IPGeometry.averaged_energy_box_cover
#check IPGeometry.Vanishing.certificate
#check IPGeometry.Scales.covering_series
#check IPGeometry.GaussianTree.tree_bound
#check IPGeometry.GaussianTree.enumeration_bound
#check IPGeometry.Nested.scheduled_bound

open Lean in
run_cmd do
  let env ← getEnv
  let modules := (env.header.moduleNames.zip env.header.moduleData).filter
    fun (name, _) => (`IP).isPrefixOf name || (`IPGeometry).isPrefixOf name
  -- Fail if a new source file has silently fallen outside the audited imports.
  for (dir, root) in [("../IP", `IP), ("IPGeometry", `IPGeometry)] do
    forEachModuleInDir dir fun suffix => do
      let mod := root ++ suffix
      unless env.header.moduleNames.contains mod do
        throwError m!"The audit does not import {mod}"
  logInfo "The audit imports every library source file."
  let names := modules.flatMap (fun (_, data) => data.constNames)
  let (_, result) := (((names.forM CollectAxioms.collect).run env).run {})
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let extra := result.axioms.filter fun name => !allowed.contains name
  match extra.toList with
  | [] => logInfo m!"Checked dependencies of {names.size} declarations in {modules.size} project modules. Only standard Lean axioms occur."
  | _ => throwError m!"Unexpected dependencies {extra}"
