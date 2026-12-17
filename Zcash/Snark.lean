module

-- The Orchard SNARK verifier: transcription and soundness.
--
-- Library layout:
-- * `Core/` — the shared objects that are specific to the verifier: the typed proof string and
--   the challenges. The arithmetic-tier objects the verifier is built from (the scalar field
--   `F_p`, the verifier group and URS, the fingerprint MSM and its Pippenger accelerator) live
--   one tier down, in `Zcash/Arithmetic/`; `Core.lean` is a one-name compatibility alias for
--   the byte-locked fixture captures and nothing else.
-- * `Verifier/` — the transcription layer: the deployed halo2 verifier's MSM assembly as a pure
--   Lean function (queries, expressions, multiopen, IPA fold, Fiat–Shamir schedule). `Transcript`
--   and `ProofBytes` are the byte layer beneath it — halo2's transcript encoding under an
--   executable BLAKE2b (`Common/Hash/Blake2b`), and the canonical proof-string codec. They are
--   deliberately not re-exported here: the capture lanes reach them through their own
--   `Transcript.lean`/`ProofBytes.lean`, and the census through `Zcash/TrustBoundary.lean`.
-- * `Fingerprint/` — the faithfulness cross-check: the captured-fixture match (`native_decide`,
--   loaded in the auto-generated `Fixture.lean`) plus the Schwartz–Zippel bound.
-- * `Soundness/` — the soundness argument, in dependency layers. `Ipa/` (opening relation and the
--   round fold) and `Constraint/` (the vanishing check) are two independent roots; `Argument/`
--   proves the permutation and lookup arguments over `Constraint/`; `Pricing/` measures the
--   challenge bad sets and `Relation/` says what constraint satisfaction buys. Above those,
--   `AGM/`, `StraightLine/`, and `Composition/` carry extraction and composition from the
--   acceptance predicate (`Soundness/Main.lean`), instantiated at Vesta
--   (`Soundness/Deployed/Vesta.lean`). Deliberately NOT re-exported by this umbrella: the
--   byte-locked fixture captures must `import Zcash.Snark` (the header halo2's
--   `dump_vesta_lean_fixture` emits), and re-exporting the soundness argument here put the
--   whole `Soundness/` subtree on every capture lane's build path — most of the cold-build
--   critical path (issue #153). Import `Soundness` modules directly. They stay in the
--   default build through the `Zcash.Snark.Soundness.+` glob on the `Zcash` target, and
--   `scripts/check_build_coverage.sh` asserts the closure property in CI.
-- * `Fixtures/` — concrete Orchard captures and the boundary checks they license, split by
--   capture kind. The namespaces (`Fixture`, `Fixture2`, `FixtureRandom`, `FixtureRandom2`) are
--   emitted by halo2's `dump_vesta_lean_fixture` and cannot be renamed here: the fixture CI
--   regenerates each `Fixture.lean` and diffs it. `FixtureMax` is the shape at any action count.
-- * `Capstones/` — the modeled Action circuit's advertised statements, all in `Capstone`.
--   `Action.lean` states them and is the only endpoint file; the `Action/` subdirectory holds
--   what discharges them at the captured key, `Base` -> `Checks` -> `Budgets`. Those three are
--   instance-level and cannot move under `Soundness/`, which is fixture-free by design: they are
--   stated at the capture and reach it through their imports. The endpoints themselves are the
--   knowledge-soundness bounds that nothing else depends on — the consensus-generic error
--   formula and its staged-certified counterpart, the modeled `2^123` work-factor instantiation
--   over the deployment record, and the conditionally staged-certified `2^125` adversary-work
--   form. The verifier-level endpoints are elsewhere, with the layer that proves them: the
--   straight-line knowledge errors beside their capture, the consensus work factors in
--   `Soundness/AGM/`.
--
-- Import modules here that this umbrella should re-export. Build coverage does not depend on
-- this list: every module under `Zcash/` must be reachable from some default target, which
-- `scripts/check_build_coverage.sh` enforces (the `Soundness/` subtree, for instance, is
-- carried by a lakefile glob instead of an import here).

-- The arithmetic tier the verifier is stated over. The umbrella also re-exports `Fp` and `URS`
-- at the `Zcash` root, which is how they resolve unqualified across the repository.
public import Zcash.Arithmetic
public import Zcash.Arithmetic.Msm
public import Zcash.Arithmetic.FastMsm
-- The `Zcash.Snark`-namespace compatibility alias for the byte-locked fixture captures. Kept in
-- the closure so the captures still elaborate; no editable module depends on it.
public import Zcash.Snark.Core
public import Zcash.Snark.Core.ProofString
public import Zcash.Snark.Core.Challenges
-- The deployed verifier group. The captures state their points in `VestaG` (and open the
-- CompElliptic Pasta namespaces this module carries), so the umbrella must supply it; it was
-- hoisted out of `Soundness/Decoded/Vesta.lean` exactly so that supplying it does not pull
-- the soundness stack back onto the capture lanes (issue #153).
public import Zcash.Snark.Core.Vesta
public import Zcash.Snark.Fingerprint.SchwartzZippel
public import Zcash.Snark.Verifier.Ipa
public import Zcash.Snark.Verifier.Checks
public import Zcash.Snark.Verifier.Queries
public import Zcash.Snark.Verifier.Expressions
public import Zcash.Snark.Verifier.Assemble
public import Zcash.Snark.Verifier.Instances
public import Zcash.Snark.Verifier.FiatShamir
public import Zcash.Snark.Verifier.Deployed
public import Zcash.Snark.Verifier.Parametric
public import Zcash.Snark.Verifier.GroupingRef
public import Zcash.Snark.Fingerprint.Match

-- Checks below execute compiled code from these modules.
public meta import Zcash.Arithmetic
public meta import Zcash.Arithmetic.Msm
public meta import Zcash.Arithmetic.FastMsm
public meta import Zcash.Snark.Core
public meta import Zcash.Snark.Core.ProofString
public meta import Zcash.Snark.Core.Challenges
public meta import Zcash.Snark.Core.Vesta
public meta import Zcash.Snark.Fingerprint.SchwartzZippel
public meta import Zcash.Snark.Verifier.Ipa
public meta import Zcash.Snark.Verifier.Checks
public meta import Zcash.Snark.Verifier.Queries
public meta import Zcash.Snark.Verifier.Expressions
public meta import Zcash.Snark.Verifier.Assemble
public meta import Zcash.Snark.Verifier.Instances
public meta import Zcash.Snark.Verifier.FiatShamir
public meta import Zcash.Snark.Verifier.Deployed
public meta import Zcash.Snark.Verifier.Parametric
public meta import Zcash.Snark.Verifier.GroupingRef
public meta import Zcash.Snark.Fingerprint.Match

@[expose] public section

-- The quantified random match — the sample space, the good event's enumerated denominator
-- factors, and the rational-representation walk (`Fingerprint/SampleSpace`, `Fingerprint/
-- Rational/`, `Fingerprint/Epsilon`) — is deliberately NOT re-exported, for the same reason
-- as `Soundness/` above: the captures reference none of it, and its `Rational/Capstone`
-- chain (~4 min) sat on every capture lane's build path through this umbrella. Its
-- consumers (each random family's `Epsilon.lean`, and the census files through them)
-- import it directly, and the `FixtureCheck` glob keeps it in the default build.
