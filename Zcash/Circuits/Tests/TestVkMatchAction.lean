module

public import Clean.Halo2.Keygen
public import Zcash.Circuits.Fixtures.ActionSelMap
public import Zcash.Circuits.Fixtures.Json
public import Zcash.Circuits.Specs.SinsemillaGenerators
public import Zcash.Circuits.Action.Circuit

-- `#eval` below executes compiled code from these modules.
public meta import Clean.Halo2.Keygen
public meta import Zcash.Circuits.Fixtures.ActionSelMap
public meta import Zcash.Circuits.Fixtures.Json
public meta import Zcash.Circuits.Specs.SinsemillaGenerators
public meta import Zcash.Circuits.Action.Circuit

@[expose] public section

/-!
# VK-match test: the full Orchard Action circuit `configure`

Projects the `ConstraintSystem` produced by the ported `Action.Circuit.configure` to the
`CsFixture` shape — via the Rust-dumped selector map applied mechanically — and checks it
EQUAL to the fixture dumped from the actual Rust circuit after `compress_selectors`
(`actionPost.json`). `configure` is version-independent (post-NU6.2 and 6.3 share the
CS), so this single test covers both top-level circuits.

The fixtures are JSON data files loaded by name at `#eval` time (see `Fixtures/Json.lean`
for the codec, the SHA-256 pinning scheme, and why the data is not a Lean term); a
mismatch or failed load is a build failure, exactly like the former `#guard`s.
-/

namespace Zcash.Circuits.Fixtures.Test.MatchAction

open Halo2
open Fixtures.Json

def actionCS : ConstraintSystem Fp :=
  (Action.Circuit.configure Specs.Sinsemilla.orchardGenerators {}).2

#eval show IO Unit from do
  let actionPost ← loadCsFixture "actionPost.json"
  runChecks [
    -- The Rust-dumped selector map, applied mechanically to the configure-recorded CS,
    -- yields exactly the dumped CS.
    ("actionPost: projected CS = dump",
      projectCS actionSelMap actionCS == actionPost)]

end Zcash.Circuits.Fixtures.Test.MatchAction
