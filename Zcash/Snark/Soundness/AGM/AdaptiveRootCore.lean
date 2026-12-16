module

public import Zcash.Snark.Soundness.AGM.AdaptiveRootSurfaces

@[expose] public section

/-!
# Deterministic deployed-root core for adaptive online AGM

This module contains the root surfaces, canonical prefix normalization, structural coverage, and
final-proof fallback event consumed by the active chosen-statement decoder.  It carries no retired
fixed-statement finder or probability composition.
-/

namespace Zcash.Snark

open Classical
open scoped ENNReal

set_option maxRecDepth 10000

local instance vestaInhabitedAdaptiveRootCore : Inhabited VestaG := ⟨0⟩

variable {shape : Shape}

/-- Extend the answers at strictly earlier deployed prefixes by zero.  A surface at index `n`
may inspect only entries below `n`; the current and later entries are dummy values. -/
def adaptiveEarlierRecord (n : Fin 11) (earlier : Fin (n : Nat) → Fp) : Fin 11 → Fp :=
  fun i => if h : (i : Nat) < (n : Nat) then earlier ⟨i, h⟩ else 0

/-- Translate the pre-IPA squeeze index to the deployed six-root budget order
`(ξ,z,x₄,x₃,x₂,x₁)`. -/
def adaptiveRootEventIndex (n : Fin 11) : Fin 6 :=
  if (n : Nat) = 5 then 5
  else if (n : Nat) = 6 then 4
  else if (n : Nat) = 7 then 3
  else if (n : Nat) = 8 then 2
  else if (n : Nat) = 9 then 0
  else 1

/-- The adaptive index translation is inverse to the deployed six-root ordering. -/
@[simp] theorem adaptiveRootEventIndex_deployedRootChallengeIndex (i : Fin 6) :
    adaptiveRootEventIndex (deployedRootChallengeIndex i) = i := by
  fin_cases i <;> rfl

/-- Recover the strict pre-`x₁` representation source from an aligned stage source.  The staged
prover points occupy the prefix; verifier-fixed representations occupy the suffix. -/
def adaptiveRootMemberSource
    {basis : AugmentedIndex (2 ^ shape.k) → VestaG}
    (n : Fin 11) (ps : ProofString shape Fp VestaG)
    (source : List (AlgebraicPoint (F := Fp) basis)) :
    List (AlgebraicPoint (F := Fp) basis) :=
  source.take ps.preX1CommitmentPoints.length ++
    source.drop (ps.commitmentPointsBefore n).length

/-- The exact representation occupying the `q′` slot, isolated from possible equal-point
representations elsewhere in the source. -/
def adaptiveRootQSource
    {basis : AugmentedIndex (2 ^ shape.k) → VestaG}
    (ps : ProofString shape Fp VestaG)
    (source : List (AlgebraicPoint (F := Fp) basis)) :
    List (AlgebraicPoint (F := Fp) basis) :=
  (source[ps.preX1CommitmentPoints.length]?).toList

/-- The exact representation occupying the `S` slot. -/
def adaptiveRootSSource
    {basis : AugmentedIndex (2 ^ shape.k) → VestaG}
    (ps : ProofString shape Fp VestaG)
    (source : List (AlgebraicPoint (F := Fp) basis)) :
    List (AlgebraicPoint (F := Fp) basis) :=
  (source[ps.preX1CommitmentPoints.length + 1]?).toList

/-- One query-time deployed root surface.  Missing structural coverage yields the empty set;
the actual verifier prefix supplies coverage below, while the empty branch keeps the pointwise
price valid for every unrelated malicious query of the same length. -/
def adaptiveRootSurfaceAt
    {basis : AugmentedIndex (2 ^ shape.k) → VestaG}
    (vk : VerifyingKey shape Fp VestaG)
    (instanceCommitment : Fin shape.numProofs → Nat → VestaG)
    (n : Fin 11) (ps : ProofString shape Fp VestaG)
    (source : List (AlgebraicPoint (F := Fp) basis))
    (earlier : Fin (n : Nat) → Fp) : Set Fp :=
  let nu := adaptiveEarlierRecord n earlier
  let memberSource := adaptiveRootMemberSource n ps source
  let qSource := adaptiveRootQSource ps source
  let sSource := adaptiveRootSSource ps source
  if hmembers : AdaptiveMembersCovered vk instanceCommitment ps memberSource then
    if _h5 : (n : Nat) = 5 then
      adaptiveX1AllRootSet vk instanceCommitment ps memberSource hmembers nu
    else if _h6 : (n : Nat) = 6 then
      adaptiveX2RootSet vk instanceCommitment ps memberSource hmembers nu
    else if _h7 : (n : Nat) = 7 then
      if hq : CommitmentRefCovered qSource (.point ps.multiopenQPrime) then
        adaptiveX3RootSet vk instanceCommitment ps memberSource qSource hmembers hq nu
      else ∅
    else if _h8 : (n : Nat) = 8 then
      if hq : CommitmentRefCovered qSource (.point ps.multiopenQPrime) then
        adaptiveX4RootSet vk instanceCommitment ps memberSource qSource hmembers hq nu
      else ∅
    else if _h9 : (n : Nat) = 9 then
      if hq : CommitmentRefCovered qSource (.point ps.multiopenQPrime) then
        if hs : CommitmentRefCovered sSource (.point ps.ipaS) then
          adaptiveXiRootSet vk instanceCommitment ps memberSource qSource sSource
            hmembers hq hs nu
        else ∅
      else ∅
    else if _h10 : (n : Nat) = 10 then
      if hq : CommitmentRefCovered qSource (.point ps.multiopenQPrime) then
        if hs : CommitmentRefCovered sSource (.point ps.ipaS) then
          adaptiveZRootSet vk instanceCommitment ps memberSource qSource sSource
            hmembers hq hs nu
        else ∅
      else ∅
    else ∅
  else ∅

/-- Each query-local surface has exactly its existing direct-route budget. -/
theorem adaptiveRootSurfaceAt_measure_le
    {basis : AugmentedIndex (2 ^ shape.k) → VestaG}
    (vk : VerifyingKey shape Fp VestaG)
    (instanceCommitment : Fin shape.numProofs → Nat → VestaG)
    (n : Fin 11) (h5n : 5 ≤ (n : Nat))
    (ps : ProofString shape Fp VestaG)
    (source : List (AlgebraicPoint (F := Fp) basis))
    (earlier : Fin (n : Nat) → Fp) :
    uniformChallenge.toOuterMeasure
        (adaptiveRootSurfaceAt vk instanceCommitment n ps source earlier) ≤
      deployedRootEventBudget shape (adaptiveRootEventIndex n) := by
  fin_cases n
  · norm_num at h5n
  · norm_num at h5n
  · norm_num at h5n
  · norm_num at h5n
  · norm_num at h5n
  all_goals simp only at h5n ⊢
  · change uniformChallenge.toOuterMeasure
        (adaptiveRootSurfaceAt vk instanceCommitment 5 ps source earlier) ≤
      deployedRootEventBudget shape (adaptiveRootEventIndex 5)
    by_cases hm : AdaptiveMembersCovered vk instanceCommitment ps
        (adaptiveRootMemberSource 5 ps source)
    · rw [adaptiveRootSurfaceAt, dite_eq_left hm]
      simpa [adaptiveRootEventIndex, deployedRootEventBudget] using
        adaptiveX1AllRootSet_measure_le vk instanceCommitment ps
          (adaptiveRootMemberSource 5 ps source) hm (adaptiveEarlierRecord 5 earlier)
    · rw [adaptiveRootSurfaceAt, dite_eq_right hm]
      simp [adaptiveRootEventIndex, deployedRootEventBudget]
  · change uniformChallenge.toOuterMeasure
        (adaptiveRootSurfaceAt vk instanceCommitment 6 ps source earlier) ≤
      deployedRootEventBudget shape (adaptiveRootEventIndex 6)
    by_cases hm : AdaptiveMembersCovered vk instanceCommitment ps
        (adaptiveRootMemberSource 6 ps source)
    · rw [adaptiveRootSurfaceAt, dite_eq_left hm]
      simpa [adaptiveRootEventIndex, deployedRootEventBudget] using
        adaptiveX2RootSet_measure_le vk instanceCommitment ps
          (adaptiveRootMemberSource 6 ps source) hm (adaptiveEarlierRecord 6 earlier)
    · rw [adaptiveRootSurfaceAt, dite_eq_right hm]
      simp [adaptiveRootEventIndex, deployedRootEventBudget]
  · change uniformChallenge.toOuterMeasure
        (adaptiveRootSurfaceAt vk instanceCommitment 7 ps source earlier) ≤
      deployedRootEventBudget shape (adaptiveRootEventIndex 7)
    by_cases hm : AdaptiveMembersCovered vk instanceCommitment ps
        (adaptiveRootMemberSource 7 ps source)
    · by_cases hq : CommitmentRefCovered (adaptiveRootQSource ps source)
          (.point ps.multiopenQPrime)
      · rw [adaptiveRootSurfaceAt, dite_eq_left hm, dite_eq_left hq]
        simpa [adaptiveRootEventIndex, deployedRootEventBudget] using
          adaptiveX3RootSet_measure_le vk instanceCommitment ps
            (adaptiveRootMemberSource 7 ps source) (adaptiveRootQSource ps source)
            hm hq (adaptiveEarlierRecord 7 earlier)
      · rw [adaptiveRootSurfaceAt, dite_eq_left hm]
        norm_num
        rw [dite_eq_right hq]
        simp [adaptiveRootEventIndex, deployedRootEventBudget]
    · rw [adaptiveRootSurfaceAt, dite_eq_right hm]
      simp [adaptiveRootEventIndex, deployedRootEventBudget]
  · change uniformChallenge.toOuterMeasure
        (adaptiveRootSurfaceAt vk instanceCommitment 8 ps source earlier) ≤
      deployedRootEventBudget shape (adaptiveRootEventIndex 8)
    by_cases hm : AdaptiveMembersCovered vk instanceCommitment ps
        (adaptiveRootMemberSource 8 ps source)
    · by_cases hq : CommitmentRefCovered (adaptiveRootQSource ps source)
          (.point ps.multiopenQPrime)
      · rw [adaptiveRootSurfaceAt, dite_eq_left hm]
        norm_num
        rw [dite_eq_left hq]
        simpa [adaptiveRootEventIndex, deployedRootEventBudget] using
          adaptiveX4RootSet_measure_le vk instanceCommitment ps
            (adaptiveRootMemberSource 8 ps source) (adaptiveRootQSource ps source)
            hm hq (adaptiveEarlierRecord 8 earlier)
      · rw [adaptiveRootSurfaceAt, dite_eq_left hm]
        norm_num
        rw [dite_eq_right hq]
        simp [adaptiveRootEventIndex, deployedRootEventBudget]
    · rw [adaptiveRootSurfaceAt, dite_eq_right hm]
      simp [adaptiveRootEventIndex, deployedRootEventBudget]
  · change uniformChallenge.toOuterMeasure
        (adaptiveRootSurfaceAt vk instanceCommitment 9 ps source earlier) ≤
      deployedRootEventBudget shape (adaptiveRootEventIndex 9)
    by_cases hm : AdaptiveMembersCovered vk instanceCommitment ps
        (adaptiveRootMemberSource 9 ps source)
    · by_cases hq : CommitmentRefCovered (adaptiveRootQSource ps source)
          (.point ps.multiopenQPrime)
      · by_cases hs : CommitmentRefCovered (adaptiveRootSSource ps source)
            (.point ps.ipaS)
        · rw [adaptiveRootSurfaceAt, dite_eq_left hm]
          norm_num
          rw [dite_eq_left hq, dite_eq_left hs]
          simpa [adaptiveRootEventIndex, deployedRootEventBudget] using
            adaptiveXiRootSet_measure_le vk instanceCommitment ps
              (adaptiveRootMemberSource 9 ps source) (adaptiveRootQSource ps source)
              (adaptiveRootSSource ps source) hm hq hs (adaptiveEarlierRecord 9 earlier)
        · rw [adaptiveRootSurfaceAt, dite_eq_left hm]
          norm_num
          rw [dite_eq_left hq, dite_eq_right hs]
          simp [adaptiveRootEventIndex, deployedRootEventBudget]
      · rw [adaptiveRootSurfaceAt, dite_eq_left hm]
        norm_num
        rw [dite_eq_right hq]
        simp [adaptiveRootEventIndex, deployedRootEventBudget]
    · rw [adaptiveRootSurfaceAt, dite_eq_right hm]
      simp [adaptiveRootEventIndex, deployedRootEventBudget]
  · change uniformChallenge.toOuterMeasure
        (adaptiveRootSurfaceAt vk instanceCommitment 10 ps source earlier) ≤
      deployedRootEventBudget shape (adaptiveRootEventIndex 10)
    by_cases hm : AdaptiveMembersCovered vk instanceCommitment ps
        (adaptiveRootMemberSource 10 ps source)
    · by_cases hq : CommitmentRefCovered (adaptiveRootQSource ps source)
          (.point ps.multiopenQPrime)
      · by_cases hs : CommitmentRefCovered (adaptiveRootSSource ps source)
            (.point ps.ipaS)
        · rw [adaptiveRootSurfaceAt, dite_eq_left hm]
          norm_num
          rw [dite_eq_left hq, dite_eq_left hs]
          simpa [adaptiveRootEventIndex, deployedRootEventBudget] using
            adaptiveZRootSet_measure_le vk instanceCommitment ps
              (adaptiveRootMemberSource 10 ps source) (adaptiveRootQSource ps source)
              (adaptiveRootSSource ps source) hm hq hs (adaptiveEarlierRecord 10 earlier)
        · rw [adaptiveRootSurfaceAt, dite_eq_left hm]
          norm_num
          rw [dite_eq_left hq, dite_eq_right hs]
          simp [adaptiveRootEventIndex, deployedRootEventBudget]
      · rw [adaptiveRootSurfaceAt, dite_eq_left hm]
        norm_num
        rw [dite_eq_right hq]
        simp [adaptiveRootEventIndex, deployedRootEventBudget]
    · rw [adaptiveRootSurfaceAt, dite_eq_right hm]
      simp [adaptiveRootEventIndex, deployedRootEventBudget]

/-- Canonicalize proof fields emitted after a deployed squeeze.  Making this projection explicit
keeps query-time bad sets manifestly independent of a malicious continuation. -/
def adaptiveRootPrefixProof (n : Fin 11) (ps : ProofString shape Fp VestaG) :
    ProofString shape Fp VestaG :=
  if (n : Nat) < 7 then
    { ps with
      multiopenQPrime := 0
      multiopenU := 0
      ipaS := 0
      ipaRounds := 0
      ipaC := 0
      ipaF := 0 }
  else if (n : Nat) < 8 then
    { ps with
      multiopenU := 0
      ipaS := 0
      ipaRounds := 0
      ipaC := 0
      ipaF := 0 }
  else if (n : Nat) < 9 then
    { ps with
      ipaS := 0
      ipaRounds := 0
      ipaC := 0
      ipaF := 0 }
  else
    { ps with
      ipaRounds := 0
      ipaC := 0
      ipaF := 0 }

/-- Equal deployed prefixes have equal canonical ordinary proof data. -/
theorem adaptiveRootPrefixProof_congr
    (init : List (TranscriptElt Fp VestaG))
    (n : Fin 11) (h5n : 5 ≤ (n : Nat))
    (ps ps' : ProofString shape Fp VestaG)
    (hwf : PsWellFormed ps) (hwf' : PsWellFormed ps')
    (hprefix : preIpaSqueezePoints init ps n = preIpaSqueezePoints init ps' n) :
    adaptiveRootPrefixProof n ps = adaptiveRootPrefixProof n ps' := by
  fin_cases n
  · norm_num at h5n
  · norm_num at h5n
  · norm_num at h5n
  · norm_num at h5n
  · norm_num at h5n
  · have hps := preX1SqueezePoint_inj init hwf hwf' hprefix
    rw [hps]
    simp [adaptiveRootPrefixProof]
  · have hps := preX2SqueezePoint_inj init hwf hwf' hprefix
    rw [hps]
    simp [adaptiveRootPrefixProof]
  · have hps := preX3SqueezePoint_inj init hwf hwf' hprefix
    rw [hps]
    simp [adaptiveRootPrefixProof]
  · have hps := preX4SqueezePoint_inj init hwf hwf' hprefix
    rw [hps]
    simp [adaptiveRootPrefixProof]
  · have h9' := List.append_inj' hprefix rfl
    have h8pt := List.append_inj' h9'.1 rfl
    have hps := preX4SqueezePoint_inj init hwf hwf' h8pt.1
    have hs : ps.ipaS = ps'.ipaS := by
      simpa using congrArg List.head? h8pt.2
    rw [hps, hs]
    simp [adaptiveRootPrefixProof]
  · have h9 := (List.append_inj' hprefix rfl).1
    have h9' := List.append_inj' h9 rfl
    have h8pt := List.append_inj' h9'.1 rfl
    have hps := preX4SqueezePoint_inj init hwf hwf' h8pt.1
    have hs : ps.ipaS = ps'.ipaS := by
      simpa using congrArg List.head? h8pt.2
    rw [hps, hs]
    simp [adaptiveRootPrefixProof]

/-- Canonicalization preserves exactly the ordinary commitment list available at the current
squeeze. -/
@[simp] theorem adaptiveRootPrefixProof_commitmentPointsBefore
    (n : Fin 11) (ps : ProofString shape Fp VestaG) :
    (adaptiveRootPrefixProof n ps).commitmentPointsBefore n =
      ps.commitmentPointsBefore n := by
  fin_cases n <;>
    simp [adaptiveRootPrefixProof, ProofString.commitmentPointsBefore,
      ProofString.preX1CommitmentPoints]

@[simp] theorem adaptiveRootPrefixProof_preX1CommitmentPoints
    (n : Fin 11) (ps : ProofString shape Fp VestaG) :
    (adaptiveRootPrefixProof n ps).preX1CommitmentPoints =
      ps.preX1CommitmentPoints := by
  fin_cases n <;>
    simp [adaptiveRootPrefixProof, ProofString.preX1CommitmentPoints]

/-- Fresh-query fallback reconstructed from the final proof's own online representations. -/
def adaptiveFallbackRootSurface
    (family : ComputedAdaptiveOnlineAGMFSFamily shape)
    (basis : AugmentedIndex (2 ^ shape.k) → VestaG) (n : Fin 11)
    (data : OnlineMemberProofData (vk := family.vk basis)
      (instanceCommitment := family.instanceCommitment basis) basis
      (family.fixedRepresentations basis))
    (_t : BTranscript Fp VestaG
      (preIpaLen shape family.init.length 10 + 3 * shape.k))
    (earlier : Fin (n : Nat) → Fp) : Set Fp :=
  adaptiveRootSurfaceAt (family.vk basis) (family.instanceCommitment basis) n
    (adaptiveRootPrefixProof n data.algebraicProof.erase)
    (data.algebraicProof.representationsBefore n ++ family.fixedRepresentations basis) earlier

/-! ## Structural coverage of the actual fallback -/

/-- Coverage depends only on the represented group points, not on their coefficient vectors. -/
theorem CommitmentRefCovered.mono_points
    {basis : AugmentedIndex (2 ^ shape.k) → VestaG}
    {source₁ source₂ : List (AlgebraicPoint (F := Fp) basis)}
    (hmono : ∀ ap ∈ source₁, ∃ ap' ∈ source₂, ap'.point = ap.point)
    (c : CommitmentRef shape.k Fp VestaG)
    (hcovered : CommitmentRefCovered source₁ c) :
    CommitmentRefCovered source₂ c := by
  cases c with
  | point P =>
      obtain ⟨ap, hap, hP⟩ := hcovered
      obtain ⟨ap', hap', heq⟩ := hmono ap hap
      exact ⟨ap', hap', heq.trans hP⟩
  | msm m =>
      intro pr hpr
      obtain ⟨ap, hap, hP⟩ := hcovered pr hpr
      obtain ⟨ap', hap', heq⟩ := hmono ap hap
      exact ⟨ap', hap', heq.trans hP⟩

theorem AlgebraicProofString.preX1Points_mem_representationsBefore
    {basis : AugmentedIndex (2 ^ shape.k) → VestaG}
    (aps : AlgebraicProofString shape basis) (n : Fin 11)
    (ap : AlgebraicPoint (F := Fp) basis) (hap : ap ∈ aps.preX1Points) :
    ap ∈ aps.representationsBefore n := by
  unfold AlgebraicProofString.representationsBefore
  by_cases h7 : (n : Nat) < 7
  · simp [h7, hap]
  · by_cases h9 : (n : Nat) < 9 <;> simp [h7, h9, hap]

theorem AlgebraicProofString.multiopenQPrime_mem_representationsBefore
    {basis : AugmentedIndex (2 ^ shape.k) → VestaG}
    (aps : AlgebraicProofString shape basis) (n : Fin 11) (h7n : 7 ≤ (n : Nat)) :
    aps.multiopenQPrime ∈ aps.representationsBefore n := by
  unfold AlgebraicProofString.representationsBefore
  split
  · omega
  · split <;> simp

theorem AlgebraicProofString.ipaS_mem_representationsBefore
    {basis : AugmentedIndex (2 ^ shape.k) → VestaG}
    (aps : AlgebraicProofString shape basis) (n : Fin 11) (h9n : 9 ≤ (n : Nat)) :
    aps.ipaS ∈ aps.representationsBefore n := by
  unfold AlgebraicProofString.representationsBefore
  split
  · omega
  · split
    · omega
    · simp

/-- The final proof's member-coverage certificate remains valid after adding all representations
available at a later deployed prefix. -/
theorem OnlineMemberProofData.adaptiveFallbackMembersCovered
    {basis : AugmentedIndex (2 ^ shape.k) → VestaG}
    {vk : VerifyingKey shape Fp VestaG}
    {instanceCommitment : Fin shape.numProofs → Nat → VestaG}
    {fixed : List (AlgebraicPoint (F := Fp) basis)}
    (data : OnlineMemberProofData (vk := vk) (instanceCommitment := instanceCommitment)
      basis fixed) (n : Fin 11) :
    AdaptiveMembersCovered vk instanceCommitment data.algebraicProof.erase
      (data.algebraicProof.representationsBefore n ++ fixed) := by
  intro nu i hi m
  apply (data.membersCovered nu i hi m).mono_points
  intro ap hap
  rw [AlgebraicProofString.preX1AssemblySource] at hap
  rcases List.mem_append.mp hap with hpre | hfixed
  · exact ⟨ap, List.mem_append_left _
        (data.algebraicProof.preX1Points_mem_representationsBefore n ap hpre), rfl⟩
  · exact ⟨ap, List.mem_append_right _ hfixed, rfl⟩

theorem OnlineMemberProofData.adaptiveFallbackQPrimeCovered
    {basis : AugmentedIndex (2 ^ shape.k) → VestaG}
    {vk : VerifyingKey shape Fp VestaG}
    {instanceCommitment : Fin shape.numProofs → Nat → VestaG}
    {fixed : List (AlgebraicPoint (F := Fp) basis)}
    (data : OnlineMemberProofData (vk := vk) (instanceCommitment := instanceCommitment)
      basis fixed) (n : Fin 11) (h7n : 7 ≤ (n : Nat)) :
    CommitmentRefCovered (data.algebraicProof.representationsBefore n ++ fixed)
      (.point data.algebraicProof.erase.multiopenQPrime) :=
  ⟨data.algebraicProof.multiopenQPrime,
    List.mem_append_left _
      (data.algebraicProof.multiopenQPrime_mem_representationsBefore n h7n), rfl⟩

theorem OnlineMemberProofData.adaptiveFallbackSCovered
    {basis : AugmentedIndex (2 ^ shape.k) → VestaG}
    {vk : VerifyingKey shape Fp VestaG}
    {instanceCommitment : Fin shape.numProofs → Nat → VestaG}
    {fixed : List (AlgebraicPoint (F := Fp) basis)}
    (data : OnlineMemberProofData (vk := vk) (instanceCommitment := instanceCommitment)
      basis fixed) (n : Fin 11) (h9n : 9 ≤ (n : Nat)) :
    CommitmentRefCovered (data.algebraicProof.representationsBefore n ++ fixed)
      (.point data.algebraicProof.erase.ipaS) :=
  ⟨data.algebraicProof.ipaS,
    List.mem_append_left _ (data.algebraicProof.ipaS_mem_representationsBefore n h9n), rfl⟩

/-- On the actual proof prefix, normalization recovers exactly the strict pre-`x₁` source used by
the executable deployed unbatcher. -/
theorem OnlineMemberProofData.adaptiveRootMemberSource_eq_preX1
    {basis : AugmentedIndex (2 ^ shape.k) → VestaG}
    {vk : VerifyingKey shape Fp VestaG}
    {instanceCommitment : Fin shape.numProofs → Nat → VestaG}
    {fixed : List (AlgebraicPoint (F := Fp) basis)}
    (data : OnlineMemberProofData (vk := vk) (instanceCommitment := instanceCommitment)
      basis fixed) (n : Fin 11) (h5n : 5 ≤ (n : Nat)) :
    adaptiveRootMemberSource n (adaptiveRootPrefixProof n data.algebraicProof.erase)
        (data.algebraicProof.representationsBefore n ++ fixed) =
      data.algebraicProof.preX1AssemblySource fixed := by
  have hprelen : data.algebraicProof.erase.preX1CommitmentPoints.length =
      data.algebraicProof.preX1Points.length := by
    have hpoints := data.algebraicProof.representationsBefore_points (5 : Fin 11)
    have := congrArg List.length hpoints
    simpa [AlgebraicProofString.representationsBefore,
      ProofString.commitmentPointsBefore] using this.symm
  have hstagelen :
      (data.algebraicProof.erase.commitmentPointsBefore n).length =
        (data.algebraicProof.representationsBefore n).length := by
    have hpoints := data.algebraicProof.representationsBefore_points n
    have := congrArg List.length hpoints
    simpa only [List.length_map] using this.symm
  unfold adaptiveRootMemberSource
  rw [adaptiveRootPrefixProof_preX1CommitmentPoints,
    adaptiveRootPrefixProof_commitmentPointsBefore, hprelen, hstagelen]
  fin_cases n
  · norm_num at h5n
  · norm_num at h5n
  · norm_num at h5n
  · norm_num at h5n
  · norm_num at h5n
  all_goals simp [AlgebraicProofString.representationsBefore,
    AlgebraicProofString.preX1AssemblySource]

/-- At every stage where `q′` exists, the isolated slot is its exact algebraic representation. -/
theorem OnlineMemberProofData.adaptiveRootQSource_eq
    {basis : AugmentedIndex (2 ^ shape.k) → VestaG}
    {vk : VerifyingKey shape Fp VestaG}
    {instanceCommitment : Fin shape.numProofs → Nat → VestaG}
    {fixed : List (AlgebraicPoint (F := Fp) basis)}
    (data : OnlineMemberProofData (vk := vk) (instanceCommitment := instanceCommitment)
      basis fixed) (n : Fin 11) (h7n : 7 ≤ (n : Nat)) :
    adaptiveRootQSource (adaptiveRootPrefixProof n data.algebraicProof.erase)
        (data.algebraicProof.representationsBefore n ++ fixed) =
      [data.algebraicProof.multiopenQPrime] := by
  have hprelen : data.algebraicProof.erase.preX1CommitmentPoints.length =
      data.algebraicProof.preX1Points.length := by
    have hpoints := data.algebraicProof.representationsBefore_points (5 : Fin 11)
    have := congrArg List.length hpoints
    simpa [AlgebraicProofString.representationsBefore,
      ProofString.commitmentPointsBefore] using this.symm
  unfold adaptiveRootQSource
  rw [adaptiveRootPrefixProof_preX1CommitmentPoints]
  rw [hprelen]
  fin_cases n
  all_goals try norm_num at h7n
  all_goals simp [AlgebraicProofString.representationsBefore]

/-- At every stage where `S` exists, the isolated slot is its exact algebraic representation. -/
theorem OnlineMemberProofData.adaptiveRootSSource_eq
    {basis : AugmentedIndex (2 ^ shape.k) → VestaG}
    {vk : VerifyingKey shape Fp VestaG}
    {instanceCommitment : Fin shape.numProofs → Nat → VestaG}
    {fixed : List (AlgebraicPoint (F := Fp) basis)}
    (data : OnlineMemberProofData (vk := vk) (instanceCommitment := instanceCommitment)
      basis fixed) (n : Fin 11) (h9n : 9 ≤ (n : Nat)) :
    adaptiveRootSSource (adaptiveRootPrefixProof n data.algebraicProof.erase)
        (data.algebraicProof.representationsBefore n ++ fixed) =
      [data.algebraicProof.ipaS] := by
  have hprelen : data.algebraicProof.erase.preX1CommitmentPoints.length =
      data.algebraicProof.preX1Points.length := by
    have hpoints := data.algebraicProof.representationsBefore_points (5 : Fin 11)
    have := congrArg List.length hpoints
    simpa [AlgebraicProofString.representationsBefore,
      ProofString.commitmentPointsBefore] using this.symm
  unfold adaptiveRootSSource
  rw [adaptiveRootPrefixProof_preX1CommitmentPoints]
  rw [hprelen]
  fin_cases n
  all_goals try norm_num at h9n
  all_goals simp [AlgebraicProofString.representationsBefore]

/-! ## Final-proof fallback event -/

/-- The final-output root event, decoded through the same strict-prefix wrapper used by the
arbitrary adaptive squeeze theorem. -/
def adaptiveFinalRootBad
    (family : ComputedAdaptiveOnlineAGMFSFamily shape)
    (basis : AugmentedIndex (2 ^ shape.k) → VestaG) (n : Fin 11)
    (data : OnlineMemberProofData (vk := family.vk basis)
      (instanceCommitment := family.instanceCommitment basis) basis
      (family.fixedRepresentations basis))
    (t : BTranscript Fp VestaG
      (preIpaLen shape family.init.length 10 + 3 * shape.k))
    (O : BTranscript Fp VestaG
      (preIpaLen shape family.init.length 10 + 3 * shape.k) → Fp) : Set Fp :=
  adaptivePrefixBad (shape := shape) family.init n
    (adaptiveFallbackRootSurface family basis n data) t O

end Zcash.Snark
