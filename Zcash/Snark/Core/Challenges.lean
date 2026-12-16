module

public import Mathlib.Data.Fintype.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The verifier's challenges

The fingerprint MSM's coefficients are assembled from the proof's evaluation scalars and the
verifier's challenges; this module records the challenges: `θ, β, γ, y, x` (the main verifier),
`x₁…x₄` (the multiopen), and `ξ, z` plus the `k` round challenges `uⱼ` (the IPA opening).

This structure only records the sampled values: all the fingerprint needs is that the challenges
are the verifier's randomness, free `F_p` variables the soundness argument (Schwartz–Zippel,
special soundness) quantifies over. How the deployed verifier derives them — Fiat–Shamir over a
BLAKE2b hash of the proof so far — is modeled at the typed level by `deriveChallenges` in
`Verifier/FiatShamir.lean` (the absorb/squeeze schedule over transcript elements), while
`Common.Oracle` and `Soundness.FiatShamir.Execution` model its random-oracle execution and query
accounting; the fixtures check the schedule model against the captured schedule and fold it into
the fingerprint (`deriveChallenges_matches_captured_schedule`, `nonInteractiveFingerprint_matches`).
The byte layer beneath — the serialization of absorbed points and scalars, the domain-prefix bytes,
BLAKE2b, and the digest-to-field conversion — is `halo2Transcript` (`Verifier/Transcript.lean`),
checked against every capture, and the verifying-key digest that opens the transcript is derived
from the pinned key description (`Verifier/KeyDigest.lean`). What stays idealized is BLAKE2b's
behaviour as a random oracle; what stays trusted is that `blake2b_simd` and Rust's proof reader
agree with the Lean byte layer beyond the captures (`Fingerprint/Match.lean`, *What remains
external*).
-/

namespace Zcash.Snark

/-- The verifier's challenges, over a field carrier `F`, in squeeze order.

From the main verifier: `theta` (keeps the lookup columns linearly independent), `beta`, `gamma`,
`y` (keeps the gates linearly independent), and `x` (the evaluation point). From the multiopen:
`x1` (compresses same-point-set openings), `x2` (keeps the multi-point quotient terms independent),
`x3` (the opening point), and `x4` (collapses the remaining openings). From the IPA opening: `xi`
(blinds it), `z` (binds the inner product to the generator `u`), and the `k` round challenges
`ipaRound`. -/
structure Challenges (k : ℕ) (F : Type*) where
  theta : F
  beta : F
  gamma : F
  y : F
  x : F
  x1 : F
  x2 : F
  x3 : F
  x4 : F
  xi : F
  z : F
  ipaRound : Fin k → F
deriving DecidableEq

end Zcash.Snark
