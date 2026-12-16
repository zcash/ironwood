module

public import Zcash.Meta.AxiomCheck
public import Zcash.Snark.Soundness.Action.AdaptiveStatementCost

-- Checks below execute compiled code from these modules.
public meta import Zcash.Meta.AxiomCheck
public meta import Zcash.Snark.Soundness.Action.AdaptiveStatementCost
import all Zcash.Snark.Soundness.Action.AdaptiveStatementCost
import all Zcash.Snark.Soundness.AGM.CostedOracle
import all CompElliptic.Curves.PastaOrder

@[expose] public section

/-!
# Cost-accounting computability pins

These pins need `import all` of the cost modules, because the definitions they check have bodies
that are not exposed. `import all` also makes private constructors visible, so the checks that a
sealed constructor cannot be named from outside live in `Zcash/Meta/Tests/CostedOracle.lean`,
which does not use it.
-/

namespace Zcash.Snark

/- Total execution work and its single value-threaded program are computable projections of the
sealed execution. -/
assert_computable Zcash.Snark.ComputedAdaptiveActionStatementFSFamily.AdaptiveStatementCostedExecution.groupWork +choice +native(
  CompElliptic.Curves.Pasta.Pallas.q_nsmul_Gpt,
  CompElliptic.Curves.Pasta.Vesta.p_nsmul_Gpt)
assert_computable Zcash.Snark.ComputedAdaptiveActionStatementFSFamily.AdaptiveStatementCostedExecution.adversaryProgram +choice +native(
  CompElliptic.Curves.Pasta.Pallas.q_nsmul_Gpt,
  CompElliptic.Curves.Pasta.Vesta.p_nsmul_Gpt)
assert_computable Zcash.Snark.ComputedAdaptiveActionStatementFSFamily.AdaptiveStatementCostedExecution.program +choice +native(
  CompElliptic.Curves.Pasta.Pallas.q_nsmul_Gpt,
  CompElliptic.Curves.Pasta.Vesta.p_nsmul_Gpt)

/- Closing an oracle path retains its exact annotation log and group work in one proof-carrying
closed program. -/
assert_computable Zcash.Snark.CostedLabeledOracleComp.materializeWithAnnotationsCertified +choice

end Zcash.Snark
