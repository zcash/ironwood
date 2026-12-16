module

public import Zcash.Circuits.Integration.Assignment
public import Zcash.Circuits.Integration.ExprRich
public import Zcash.Circuits.Integration.FixedColumns
public import Zcash.Circuits.Integration.Permutation
public import Zcash.Circuits.Integration.PermutationCompiler
public import Zcash.Circuits.Integration.PolynomialConstraints
public import Zcash.Circuits.Integration.PolynomialEnvironment
public import Zcash.Circuits.Integration.TopLevelConstraintModel
public import Zcash.Circuits.Integration.TopLevelInstanceCommitment
public import Zcash.Circuits.Integration.TopLevelInterpretation
public import Zcash.Circuits.Integration.VerifierCS

@[expose] public section

/-!
# Clean-to-Ironwood integration

Aggregator for the implementation boundary between Clean formal circuits and the
Ironwood verifier/soundness model: every module of `Zcash/Circuits/Integration/`.

Keep pure verifier-native constraint, permutation, and lookup mathematics in
`Zcash.Snark`; only modules that translate between Clean and Ironwood belong here.
-/
