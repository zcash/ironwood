module

public import Zcash.Snark.Verifier.ConstraintSystem
public import Zcash.Circuits.Integration.VerifierCS

@[expose] public section

/-!
# Verifier circuit compatibility import

The verifier constraint-system type now lives in
`Zcash.Snark.Verifier.ConstraintSystem`, while the concrete circuit translation
lives at the circuit-integration boundary in
`Zcash.Circuits.Integration.VerifierCS`.

This module preserves the original import path.
-/
