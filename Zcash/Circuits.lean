module

public import Zcash.Circuits.Specs.Types
public import Zcash.Circuits.Specs.Bitrange
public import Zcash.Circuits.Specs.Pallas
public import Zcash.Circuits.Specs.PallasCert
public import Zcash.Circuits.Specs.Sinsemilla
public import Zcash.Circuits.Specs.SinsemillaBreak
public import Zcash.Circuits.Specs.SinsemillaGenerators
public import Zcash.Circuits.Utilities.RunningSum
public import Zcash.Circuits.Ecc.Defs
public import Zcash.Circuits.Ecc.DoubleAndAdd
public import Zcash.Circuits.Ecc.AddTheorems
public import Zcash.Circuits.Ecc.AddIncompleteTheorems
public import Zcash.Circuits.Ecc.MulTheorems
public import Zcash.Circuits.Ecc.MulIncompleteTheorems
public import Zcash.Circuits.Ecc.MulCompleteTheorems
public import Zcash.Circuits.Ecc.MulOverflowTheorems
public import Zcash.Circuits.Ecc.MulAssignTheorems
public import Zcash.Circuits.Ecc.MulFixed.Theorems
public import Zcash.Circuits.Ecc.MulFixed.BaseFieldElemTheorems
public import Zcash.Circuits.Ecc.MulFixed.ShortTheorems
public import Zcash.Circuits.Ecc.MulFixed.CertCheck
public import Zcash.Circuits.Ecc.MulFixed.Certs.NullifierK
public import Zcash.Circuits.Ecc.MulFixed.Certs.ValueCommitR
public import Zcash.Circuits.Ecc.MulFixed.Certs.SpendAuthG
public import Zcash.Circuits.Ecc.MulFixed.Certs.CommitIvkR
public import Zcash.Circuits.Ecc.MulFixed.Certs.NoteCommitR
public import Zcash.Circuits.Ecc.MulFixed.Certs.ValueCommitV
public import Zcash.Circuits.Sinsemilla.HVec
public import Zcash.Circuits.Sinsemilla.ChipTheorems
public import Zcash.Circuits.Sinsemilla.ChainTheorems
public import Zcash.Circuits.Sinsemilla.CommitDomainTheorems
public import Zcash.Circuits.Poseidon.Constants
public import Zcash.Circuits.Poseidon.Pow5Theorems
public import Zcash.Circuits.Poseidon.SpongeTheorems
public import Zcash.Circuits.Poseidon.HashTheorems
public import Zcash.Circuits.NoteCommit.CanonicityTheorems
public import Zcash.Circuits.NoteCommit.DecomposeTheorems
public import Zcash.Circuits.NoteCommit.MainTheorems
public import Zcash.Circuits.CommitIvk.GateTheorems
public import Zcash.Circuits.CommitIvk.ChunkTheorems
public import Zcash.Circuits.CommitIvk.MainTheorems
public import Zcash.Circuits.Ecc.Basic
public import Zcash.Circuits.Ecc.WitnessPoint
public import Zcash.Circuits.Ecc.AddIncomplete
public import Zcash.Circuits.Ecc.Add
public import Zcash.Circuits.Ecc.MulIncomplete
public import Zcash.Circuits.Ecc.MulComplete
public import Zcash.Circuits.Ecc.MulOverflow
public import Zcash.Circuits.Ecc.Mul
public import Zcash.Circuits.Ecc.MulFixed
public import Zcash.Circuits.Ecc.MulFixed.BaseFieldElem
public import Zcash.Circuits.Ecc.MulFixed.FullWidth
public import Zcash.Circuits.Ecc.MulFixed.Short
public import Zcash.Circuits.Utilities.LookupRangeCheck
public import Zcash.Circuits.CommitIvk.Gate
public import Zcash.Circuits.CommitIvk.Bundle
public import Zcash.Circuits.CommitIvk.Composite
public import Zcash.Circuits.NoteCommit.Gates
public import Zcash.Circuits.NoteCommit.Decompose
public import Zcash.Circuits.NoteCommit.Canonicity
public import Zcash.Circuits.NoteCommit.Composites
public import Zcash.Circuits.NoteCommit.YComposite
public import Zcash.Circuits.NoteCommit.Main
public import Zcash.Circuits.NoteCommit.MainBundle
public import Zcash.Circuits.CommitIvk.Main
public import Zcash.Circuits.CommitIvk.MainBundle
public import Zcash.Circuits.Utilities.AddChip
public import Zcash.Circuits.Poseidon.Pow5
public import Zcash.Circuits.Poseidon.Rounds
public import Zcash.Circuits.Poseidon.Permute
public import Zcash.Circuits.Poseidon.Hash
public import Zcash.Circuits.Sinsemilla.Basic
public import Zcash.Circuits.Sinsemilla.HashPiece
public import Zcash.Circuits.Sinsemilla.Chain
public import Zcash.Circuits.Action.DeriveNullifier
public import Zcash.Circuits.Action.ValueCommit
public import Zcash.Circuits.Action.SpendAuthority
public import Zcash.Circuits.Action.AddressIntegrity
public import Zcash.Circuits.Ecc.Chip
public import Zcash.Circuits.Action.Circuit
public import Zcash.Circuits.Action.Bundle
public import Zcash.Circuits.Action.RealBases
public import Zcash.Circuits.Action.Spec
public import Zcash.Circuits.Action.Separation
public import Zcash.Circuits.Action.Shape
public import Zcash.Circuits.Integration

@[expose] public section

/-!
# Orchard-protocol circuits

Aggregator for the Orchard-protocol (halo2-native) circuit modules. These are kept
separate from the main `Clean` library export and can be built with `lake build Zcash`.
-/
