# Fixture provenance

The files in this directory are the empirical binding between the Lean circuit model
(`Zcash/Circuits/Action/Circuit.lean` and the isolated Add/Mul chains) and the actual
Rust halo2 circuit. They were dumped from the Rust circuits, **not** written by hand, and
are consumed by the `CircuitCheck` build target (`Zcash/Circuits/Tests/TestVk*`). This file
records where each artifact comes from, how it is pinned, and how it is checked.

## Generator tooling

The dump tooling is published. A recorder in `halo2_proofs` hooks the real
`Circuit::configure` and synthesis path. It captures the constraint system, the
selector-compression map, the permutation, and the fixed cells. Two test harnesses render
them in the formats of this directory.

| Source | Feature | Harness | Produces |
|---|---|---|---|
| [zcash/halo2#934](https://github.com/zcash/halo2/pull/934) (merged) | `unstable-circuit-fixtures` of `halo2_proofs` | `ecc::chip::layout_dump::dump_ironwood_fixtures` in `halo2_gadgets` | `AddLayout.lean`, `AddPost.lean`, `AddSelMap.lean`, `MulLayout.lean`, `MulPost.lean`, `MulSelMap.lean` |
| [zcash/orchard#547](https://github.com/zcash/orchard/pull/547) (open) | `circuit-fixtures` of `orchard` | `circuit::layout_dump::dump_ironwood_action_fixtures` | `ActionSelMap.lean`, `actionPost.json`, `actionLayout.json`, `actionBaseLayout.json` |

[`scripts/regenerate-circuit-fixtures.sh`](../../../scripts/regenerate-circuit-fixtures.sh)
checks out both sources at the commits under [Source versions](#source-versions), runs the
two harnesses, and diffs every generated file against the committed one. The commands it
runs, each writing its files into `<dir>`:

```
IRONWOOD_FIXTURE_OUT=<dir> cargo test --release -p halo2_gadgets --lib \
  ecc::chip::layout_dump::dump_ironwood_fixtures -- --ignored --nocapture
```

```
IRONWOOD_ACTION_FIXTURE_OUT=<dir> cargo test --release -p orchard --lib \
  circuit::layout_dump::dump_ironwood_action_fixtures --features circuit-fixtures \
  -- --ignored --nocapture
```

The isolated Mul chain is one real variable-base scalar multiplication with
`Value::unknown()` witnesses at `k = 11`, run through the `SimpleFloorPlanner` exactly as
`keygen_vk` does. The Action harness captures two versions of the circuit:
`OrchardCircuitVersion::PostNu6_3` for `ActionSelMap.lean`, `actionPost.json`, and
`actionLayout.json`, and `OrchardCircuitVersion::FixedPostNu6_2` for
`actionBaseLayout.json`.

The header comments inside the generated Lean files name earlier entry points
(`dump_layout_add`, `dump_layout_action`, "sibling-checkout"). The harnesses emit those
headers verbatim, so that the output matches the committed bytes; the commands above are
the ones that work.

## Source versions

| Fact | Status |
|---|---|
| halo2 commit | `e3172f987a8e1274e678d7993b1c9061dd4408b0` of github.com/zcash/halo2, on its `main` |
| orchard commit | `ffa2a50717e132c673cbf72b5ea3540c9996ac05`, on the branch of zcash/orchard#547, which pins halo2 at the commit above |
| Pre-NU6.3 circuit | orchard 0.14.0 — the `actionBase` dump is byte-identical to the 0.14.0 circuit (`TestVkLayoutActionBase.lean`) |
| Post-NU6.3 circuit | orchard 0.15.0 (`Circuit::synthesize` with `synthesize_cross_address_checks`) |

At those two commits, the commands above reproduce all ten generated files in this
directory byte for byte. The pins are single-sourced in the regeneration script. CI runs it
([`.github/workflows/fixtures.yml`](../../../.github/workflows/fixtures.yml)) when a
generated fixture, the script, or the workflow changes, and weekly.

zcash/halo2#922 concerns the *separate* verifier-fingerprint exporter
(`dump_vesta_lean_fixture` → `Zcash/Snark/Fixtures/`), not this pipeline.

The regeneration does not run on every change. What guards the fixtures on every run is
the pair of checks under [Content pinning](#content-pinning). One is the SHA-256 pin in `SHA256SUMS`, a
CI `sha256sum -c` drift/tamper guard. The other is the `CircuitCheck` reconstruction
(`TestVk*`), which asserts the projected Lean CS/layout equals the dumped bytes — a
divergence on either side fails the build.

## Content pinning

Every JSON fixture is pinned by a SHA-256 content hash in
[`SHA256SUMS`](./SHA256SUMS) (standard `sha256sum` format), enforced in CI by the
`Fixtures/*.json` guard in [`.github/workflows/lean.yml`](../../../.github/workflows/lean.yml)
(`sha256sum -c`, the OS tool). SHA-256 — a cryptographic hash — means the pin resists a
crafted swap, not just accidental drift. The hash is **not** recomputed inside the Lean
build: no fast SHA-256 exists in the toolchain (Clean's `Specs.SHA256` reference spec does
not finish over even the 33 KB fixture at `#eval` time), and a hand-rolled one is not worth
maintaining. Regenerate the pins with `sha256sum <files> > SHA256SUMS` from this directory,
then refresh the Lean stamp below with `./stamp.sh > Stamp.lean`. Current artifacts:

| File | SHA-256 | Bytes | Consumed by |
|---|---|---|---|
| `actionPost.json` | `a6083ecd2abc72ea3641fa0d066aabcd91ecb89a1554ef31aa31ab6d7591ff68` | 67,143 | `TestVkMatchAction.lean` |
| `actionLayout.json` | `7ac082324c93ef6c097ad26dfe7a166d1a74e41a5a6b4c0e250bf3e3d2163a87` | 943,608 | `TestVkLayoutAction.lean` |
| `actionBaseLayout.json` | `1c155864b0256ad93b9c4d09394dcf7b302ef5fcf9a7ac356ae15988ba09aa08` | 941,568 | `TestVkLayoutActionBase.lean` |

The Add/Mul fixtures and the SelMaps are small enough to live as Lean literals; they
are pinned by being source files (any edit is a reviewable diff), and their headers
carry the generating tool.

**Rebuild tracking.** Lake tracks a module's imports, not the `.json` files a `#eval`
reads, so a regenerated fixture on its own leaves the `CircuitCheck` reconstruction
cached and unrun on a local incremental build. [`Stamp.lean`](./Stamp.lean) — the pins
rendered as Lean data by [`stamp.sh`](./stamp.sh) and imported by the loader the tests go
through — puts the fixture content in the import graph, so refreshing `SHA256SUMS` and the
stamp together is a source change Lake follows and the check re-runs. CI diffs the stamp
against a fresh rendering, so it cannot fall behind `SHA256SUMS` unnoticed. The loaders
also resolve a fixture by name through the stamp, so a file `SHA256SUMS` does not list
cannot be read by a test at all.

**What the hash does and does not guarantee.** The pin guarantees the bytes have not
drifted since the hash was recorded; it does **not** by itself certify the bytes were
produced from the claimed circuit. That rests on the regeneration recorded under
[Source versions](#source-versions), and on the `CircuitCheck` equality checks (the
projected Lean CS must equal the dump — a divergence in either side surfaces as a build
failure).

## What these dumps are, and what they are not

**What they are.** The recorder hooks the real `Circuit::configure` / `keygen_vk` path of
`zcash/halo2` and `zcash/orchard` and serializes the real constraint system,
selector-compression map, permutation σ, and fixed cells. The files are not hand-written
and not from a reimplementation.

**How the committed bytes relate to the published tooling.** The committed files were first
taken from instrumented local checkouts, before the tooling was published, and the commits
they were taken at were not recorded. That no longer matters for the bytes: the published
harnesses reproduce every file exactly, at the commits under
[Source versions](#source-versions).

**Independent corroboration.**

1. The Lean `configure` was ported by hand from the orchard source (with line-level
   citations), and the projected constraint system matches the dump exactly —
   build-verified by the `CircuitCheck` target. A fabricated or drifted dump would
   have to coincidentally agree with an independent port of the real source across
   193 gate polynomials, all lookup arguments, the query layouts, ~3,000 ordered copy
   constraints, and ~17k fixed cells.
2. The Lean gate definitions were separately diffed term-for-term against
   halo2_gadgets / orchard source during review.

## Follow-ups

- Move the orchard pin to a commit on orchard's `main` once zcash/orchard#547 is merged.
  Until then the pin is a commit on that pull request's branch, fetched by its SHA.
- For the pre-NU6.3 circuit, a stronger check is available: verify the
  dumped constraint system against the actual mainnet Orchard verifying key — a
  fixed public artifact — tying the chain to the deployed network rather than to
  any checkout.
