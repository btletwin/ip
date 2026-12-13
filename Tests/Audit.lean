import Lean.Util.CollectAxioms
import Lean.Elab.Command
import IP
#print axioms IP.main
#print axioms IP.answers
#print axioms IP.Gaussian.main
#print axioms IP.Nested.main
#print axioms IP.Gaussian.feasible_iff
#print axioms IP.Nested.feasible_iff
#print axioms IP.GaussianCost.tree_bound
#print axioms IP.NestedCost.scale_tree_bound
#print axioms IP.Cover.gaussianPoint
#print axioms IP.Cover.nestedPoint
#print axioms IP.Risk.gaussian_risk
#print axioms IP.Risk.nested_risk
#print axioms IP.decompose
#print axioms IP.BitSize.bounds
#print axioms IP.LatticeSearch.move_count
#print axioms IP.LatticeSearch.survives
#print axioms IP.LatticeSearch.scheduled_search
#print axioms IP.Transfer.attained
#print axioms IP.ProjectionSize.gaussian_length
#print axioms IP.ProjectionSize.nested_length
#print axioms IP.Transfer.envelope_spec
#print axioms IP.ProjectionSize.exponential_projection
#print axioms IP.IntegralFiber.image_iff
#print axioms IP.LatticeFiber.witness_spec
#print axioms IP.LatticeFiber.Embedding.basis_independent
#print axioms IP.IntegralFiber.Chart.fiber_iff
#print axioms IP.IntegralFiber.Strip.run_iff
#print axioms IP.Oblique.strip_count
#print axioms IP.ProjectionSize.oblique_empty
#print axioms IP.ProjectionSize.reject_before_branch

#print axioms IP.Runtime.assemble
#print axioms IP.Runtime.Trace.erase
#print axioms IP.Runtime.goodOutput_iff
#print axioms IP.Policy.Executes.bound
#print axioms IP.Certificates.complete
#print axioms IP.Certificates.empty_strip
#print axioms IP.Certificates.oddSum
#print axioms IP.Certificates.both_decisions
#print axioms IP.MachineRisk.Accounts.bound
#print axioms IP.BitMachine.toss_risk
#print axioms IP.Encoding.run_output_length
#print axioms IP.Encoding.query_length
#print axioms IP.Encoding.decodeInput_iff
#print axioms IP.Encoding.decodeOutput_iff

open Lean in
run_cmd do
  let env ← getEnv
  let modules := (env.header.moduleNames.zip env.header.moduleData).filter
    fun (name, _) => (`IP).isPrefixOf name || (`IPGeometry).isPrefixOf name
  let names := modules.flatMap (fun (_, data) => data.constNames)
  let (_, result) := (((names.forM CollectAxioms.collect).run env).run {})
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let extra := result.axioms.filter fun name => !allowed.contains name
  match extra.toList with
  | [] => logInfo m!"Checked dependencies of {names.size} declarations in {modules.size} project modules. Only standard Lean axioms occur."
  | _ => throwError m!"Unexpected dependencies {extra}"
