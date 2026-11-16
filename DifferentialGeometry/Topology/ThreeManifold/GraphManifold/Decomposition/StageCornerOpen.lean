module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Junctions
public import DifferentialGeometry.Analysis.Asymptotics.LimsupDecay
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.SafeCircleTube

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Filter
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.Seifert DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open Manifold
open scoped Manifold ContDiff Topology

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

variable {W : CompactCarrier.{u}} {n : ℕ} {E : BoundaryTori W n}

namespace SlimPieces

variable {Z : ZeroDomains W} {C : CuspCores W E} {S : SlimPieces W Z C}

theorem vertexSide {F : S.ResidualFace} {x : W.Carrier} (hx : x ∈ S.residualNear F) :
    x ∈ S.rowSet (S.residualOwner F) ↔ S.residualFn F x ≤ 0 := by
  rcases F with ⟨F', hF'⟩ | e
  · rcases F' with F'' | F''
    · change x ∈ range (Z.piece F''.1).map ↔ Z.ratio F''.1 x ≤ 0
      rw [Z.range_eq]
      rfl
    · change x ∈ range (C.piece F''.1).map ↔ C.cuspFn F''.1 x ≤ 0
      have hx' : x ∈ C.near F''.1 := hx
      have h := Set.ext_iff.1 (C.near_eq F''.1) x
      exact ⟨fun hr => (h.1 ⟨hr, hx'⟩).2, fun hc => (h.2 ⟨hx', hc⟩).1⟩
  · change x ∈ range (S.piece e.1.1.1).map ↔ S.endFn e x ≤ 0
    have hx' : x ∈ S.endNear e := hx
    have h := Set.ext_iff.1 (S.endFn_eq e) x
    exact ⟨fun hr => (h.1 ⟨hr, hx'⟩).2, fun hc => (h.2 ⟨hx', hc⟩).1⟩

end SlimPieces

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition
