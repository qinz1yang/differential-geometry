module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Algebra.BigOperators.WithTop
public import Mathlib.Algebra.BigOperators.Fin
public import DifferentialGeometry.Geometry.Flow.RicciFlow.EventData.Defs
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.LGeometry.Action.Basic

@[expose] public section

noncomputable section

namespace DifferentialGeometry.RicciFlow.EventData.ObservedHistory
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

open Set Filter _root_.MeasureTheory
open scoped _root_.Manifold ContDiff _root_.Topology BigOperators Interval

universe u

def interleavedPieceEquiv (N : ℕ) :
    (Fin (N + 1) ⊕ (Fin N ⊕ Fin 1)) ≃ Fin (2 * N + 2) := by
  let f : (Fin (N + 1) ⊕ (Fin N ⊕ Fin 1)) → Fin (2 * N + 2)
    | .inl k => ⟨2 * k.val, by omega⟩
    | .inr (.inl k) => ⟨2 * k.val + 1, by omega⟩
    | .inr (.inr _) => ⟨2 * N + 1, by omega⟩
  apply Equiv.ofBijective f
  constructor
  · intro x y h
    have hv := congrArg Fin.val h
    rcases x with k | (k | k) <;> rcases y with l | (l | l)
    all_goals simp only [f] at hv
    all_goals simp only [Sum.inl.injEq, Sum.inr.injEq, Sum.inl_ne_inr, Sum.inr_ne_inl]
    all_goals first | apply Fin.ext; omega | omega
  · intro i
    by_cases hi : i.val = 2 * N + 1
    · exact ⟨.inr (.inr 0), Fin.ext hi.symm⟩
    · rcases Nat.mod_two_eq_zero_or_one i.val with h | h
      · refine ⟨.inl ⟨i.val / 2, by omega⟩, ?_⟩
        apply Fin.ext
        dsimp only [f]
        omega
      · refine ⟨.inr (.inl ⟨i.val / 2, by omega⟩), ?_⟩
        apply Fin.ext
        dsimp only [f]
        omega

section Carrier

variable (H : ObservedHistory.{u}) (first last : Fin (H.eventCount + 1)) {N : ℕ}
variable (j : Fin (N + 1) ≃ H.StageInterval first last)
variable (e : Fin N ≃ {i : Fin H.eventCount // first ≤ i.castSucc ∧ i.succ ≤ last})
variable (W : (k : Fin N) → TopologicalSpace.Opens (H.event (e k).val).incoming.terminalRegularOpen)

abbrev PieceCarrier : (Fin (N + 1) ⊕ (Fin N ⊕ Fin 1)) → Type u :=
  Sum.elim (fun k => (H.stage (j k).val).Carrier)
    (Sum.elim (fun k => W k) (fun _ => (H.stage first).Carrier))

instance actualPieceTop (k) : TopologicalSpace (PieceCarrier H first last j e W k) := by
  rcases k with k | (k | k) <;> dsimp only [PieceCarrier, Sum.elim] <;> infer_instance

instance actualPieceChart (k) : ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace
    (PieceCarrier H first last j e W k) := by
  rcases k with k | (k | k) <;> dsimp only [PieceCarrier, actualPieceTop, Sum.elim] <;>
    infer_instance

instance actualPieceManifold (k) : IsManifold DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞
    (PieceCarrier H first last j e W k) := by
  rcases k with k | (k | k) <;>
    dsimp only [PieceCarrier, actualPieceTop, actualPieceChart, Sum.elim] <;> infer_instance

instance actualPieceT2 (k) : T2Space (PieceCarrier H first last j e W k) := by
  rcases k with k | (k | k) <;> dsimp only [PieceCarrier, actualPieceTop, Sum.elim] <;>
    infer_instance

end Carrier

end DifferentialGeometry.RicciFlow.EventData.ObservedHistory
