/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/
import SpqrBridge.Transfer.PotentialTransfer
import SecureMessaging.SCKA.SPQR.Correctness

/-!
# Transfer of the SPQR correctness bound

## Main results

* `transferObligations_self`: every scheme meets `TransferObligations` against itself, with
  equality as the three relations;
* `spqr_correctness_error_le_of_transfer`: if the stream decoders are sound and a scheme meets
  `TransferObligations` against the SPQR scheme of secure-messaging, with the invariant
  `Braid.CorrectnessInv` on the translated state and `SPQR.Ct1AckInv`, then every adversary making
  at most `q` send queries breaks its correctness with probability at most `q · ε`, with `ε` the
  correctness error of the KEM.

## Proof

`correctness_error_le_of_transfer` applies with the invariant and potential of
`SPQR.correctness_error_le`, by `spqr_potential_ge_one`, `spqr_potential_init`,
`SPQR.correctnessImpl_preserves_correctnessInv` and `SPQR.wp_failurePotential_query_le`.
-/
open OracleSpec OracleComp ENNReal
open OracleComp.ProgramLogic OracleComp.ProgramLogic.Relational
open SCKAScheme

namespace SpqrBridge

variable {IK StA StB I Rho Rand : Type}

/-- Every scheme meets `TransferObligations` against itself, with equality as the three relations
and any invariant. -/
theorem transferObligations_self [DecidableEq I] (S : SCKAScheme ProbComp IK StA StB I Rho Rand)
    (Inv : IK → GameState StA StB I Rho → Prop) :
    TransferObligations S S Inv Eq Eq Eq where
  init := fun ik hik stA hA stB hB => ⟨ik, hik, stA, hA, stB, hB, rfl, rfl⟩
  sendA := fun _ s₁ s₂ _ h _ => by
    rw [← h.stA]
    refine relTriple_refl_of_mem_support _ fun o _ => ?_
    rcases o with _ | ⟨k, ρ, t, st⟩ <;> simp [SendRel]
  sendB := fun _ s₁ s₂ _ h _ => by
    rw [← h.stB]
    refine relTriple_refl_of_mem_support _ fun o _ => ?_
    rcases o with _ | ⟨k, ρ, t, st⟩ <;> simp [SendRel]
  recvA := fun _ s₁ s₂ _ _ _ _ _ h _ _ _ hρ => by
    subst hρ
    rw [← h.stA]
    rcases S.recvA s₁.stA _ with _ | ⟨k, t, st⟩ <;> simp [RecvRel]
  recvB := fun _ s₁ s₂ _ _ _ _ _ h _ _ _ hρ => by
    subst hρ
    rw [← h.stB]
    rcases S.recvB s₁.stB _ with _ | ⟨k, t, st⟩ <;> simp [RecvRel]

/-- If the correctness flag of the SPQR game state `s` is false, then
`1 ≤ Braid.failurePotential s.toBraid`. -/
theorem spqr_potential_ge_one (P : SPQR.Parameters ProbComp) [DecidableEq P.K]
    [DecidableEq P.EpochKey] {AuthState : Type}
    (s : SPQR.GameState P AuthState) (hs : s.correct = false) :
    1 ≤ Braid.failurePotential s.toBraid := by
  simp [Braid.failurePotential, SPQR.GameState.toBraid, hs]

/-- Every initial game state of `SPQR.scheme P auth sampleInitKey` satisfies `SPQR.Ct1AckInv`, and
its Braid translation satisfies `Braid.CorrectnessInv` for the initial key and has
`Braid.failurePotential` zero. -/
theorem spqr_potential_init (P : SPQR.Parameters ProbComp) [DecidableEq P.K]
    [DecidableEq P.EpochKey] {InitKey AuthState : Type}
    (auth : RatchetedAuthenticator InitKey P.EpochKey AuthState
      P.det.PKheader (P.det.C₁ × P.det.C₂) P.Mac)
    (sampleInitKey : ProbComp InitKey) :
    ∀ ik ∈ support (SPQR.scheme P auth sampleInitKey).initKeyGen,
      ∀ stA ∈ support ((SPQR.scheme P auth sampleInitKey).initA ik),
      ∀ stB ∈ support ((SPQR.scheme P auth sampleInitKey).initB ik),
        (Braid.CorrectnessInv auth ik (SPQR.GameState.toBraid (initGameState stA stB)) ∧
          SPQR.Ct1AckInv (initGameState stA stB)) ∧
        Braid.failurePotential (SPQR.GameState.toBraid (initGameState stA stB)) = 0 := by
  intro ik _ stA hA stB hB
  simp only [SPQR.scheme, mem_support_pure_iff] at hA hB
  subst hA hB
  refine ⟨⟨Or.inr ⟨_, Braid.transcriptConsistent_initGameState (P := P.toBraid) auth ik⟩,
    ?_⟩, ?_⟩
  · intro party n msg tsnd h
    cases party <;> simp [SCKAScheme.initGameState, SPQR.GameState.messagesAt] at h
  · change Braid.failurePotential
      (SCKAScheme.initGameState (Braid.initA P.toBraid auth ik)
        (Braid.initB P.toBraid auth ik)) = 0
    simp [Braid.failurePotential, Braid.currentEpochFailure,
      Braid.pairFailure, SCKAScheme.initGameState, Braid.initA, Braid.initB,
      Braid.State.controlPosition, Braid.State.epoch]

/-- Let `Π := SPQR.scheme P auth sampleInitKey` and let `ε` be the correctness error of
`P.det.toKEM`. Assume:

* The four stream decoders of `P` are sound.
* `S₁` meets `TransferObligations` against `Π` with the invariant that the translated state
  satisfies `Braid.CorrectnessInv` for the initial key and the SPQR state satisfies
  `SPQR.Ct1AckInv`.
* `adv` makes at most `q` send queries.

Then `1 - Pr[correctnessExp S₁ adv = true] ≤ q · ε`. -/
-- ANCHOR: spqr_correctness_error_le_of_transfer
theorem spqr_correctness_error_le_of_transfer
    (P : SPQR.Parameters ProbComp) [DecidableEq P.K] [DecidableEq P.EpochKey]
    {InitKey AuthState : Type}
    (auth : RatchetedAuthenticator InitKey P.EpochKey AuthState
      P.det.PKheader (P.det.C₁ × P.det.C₂) P.Mac)
    (sampleInitKey : ProbComp InitKey)
    (hHdrSound : P.decHdr.Sound P.ecpHdr)
    (hEkSound : P.decEk.Sound P.ecpEk)
    (hCt1Sound : P.decCt1.Sound P.ecpCt1)
    (hCt2Sound : P.decCt2.Sound P.ecpCt2)
    {IK₁ StA₁ StB₁ Rho₁ Rand₁ : Type}
    (S₁ : SCKAScheme ProbComp IK₁ StA₁ StB₁ P.EpochKey Rho₁ Rand₁)
    (RA : StA₁ → SPQR.Chunked.PartyState P AuthState → Prop)
    (RB : StB₁ → SPQR.Chunked.PartyState P AuthState → Prop)
    (RM : Rho₁ → SPQR.Chunked.Message P.Sym → Prop)
    (hob : TransferObligations S₁ (SPQR.scheme P auth sampleInitKey)
      (fun ik s => Braid.CorrectnessInv auth ik (SPQR.GameState.toBraid s) ∧
        SPQR.Ct1AckInv s) RA RB RM)
    (adv : SCKACorrectnessAdversary Rho₁) (q : ℕ) (hq : SendQueryBound adv q) :
    1 - Pr{let x ← correctnessExp S₁ adv}[x = true] ≤
      (q : ℝ≥0∞) * P.det.toKEM.correctnessError ProbCompRuntime.probComp
-- ANCHOR_END: spqr_correctness_error_le_of_transfer
    := by
  refine correctness_error_le_of_transfer S₁ (SPQR.scheme P auth sampleInitKey) _
    (fun s => Braid.failurePotential (SPQR.GameState.toBraid s)) _
    (spqr_potential_ge_one P) (spqr_potential_init P auth sampleInitKey)
    (SPQR.correctnessImpl_preserves_correctnessInv auth sampleInitKey
      hHdrSound hEkSound hCt1Sound hCt2Sound)
    (fun ik t s hs => SPQR.wp_failurePotential_query_le auth sampleInitKey
      hHdrSound hEkSound hCt1Sound hCt2Sound ik t s hs.1 hs.2) RA RB RM hob adv q hq

end SpqrBridge
