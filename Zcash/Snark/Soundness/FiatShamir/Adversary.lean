module

public import Zcash.Common.Oracle.OracleComp
public import Zcash.Snark.Soundness.FiatShamir.Adversary.Adaptive
public import Zcash.Snark.Soundness.FiatShamir.Adversary.PreIpa
public import Zcash.Snark.Soundness.FiatShamir.Adversary.DomainReduction
public import Zcash.Snark.Soundness.FiatShamir.Adversary.Algebraic
public import Zcash.Snark.Soundness.FiatShamir.Adversary.Provenance

@[expose] public section

/-!
# Fiat–Shamir adversary and extraction

Model a querying adversary and package the AGM reduction input.
-/
