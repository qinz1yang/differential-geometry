module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.CutSystem
import all Mathlib.Analysis.Normed.Group.Constructions
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Data.Set.BooleanAlgebra
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
import all Mathlib.Order.Notation

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.Seifert DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open scoped Manifold ContDiff Topology

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold

theorem exists_torusPresentation_of_selfSeam_cutData {W : CompactCarrier.{u}}
    (D : RegularCutData W (BoundaryTori.empty W)) (h1 : D.count = 1) (hs : D.seamCount = 1)
    (hself : ∀ c, D.side c true = D.side c false) :
    ∃ T : TorusPresentation W, T.components.count = 1 ∧ T.pairing.count = 1 ∧
      T.externalCount = 0 ∧ (∀ c, T.leftPiece c = T.rightPiece c) ∧
      ∀ c, ∃ c', T.seam c' = (D.seam c).collar :=
  ⟨D.toTorusPresentation, h1, hs, rfl, hself, fun c => ⟨c, rfl⟩⟩

namespace RegularCutData

variable {W : CompactCarrier.{u}} {n : ℕ} {E : BoundaryTori W n} (D : RegularCutData W E)

theorem toTorusPresentation_torusMap (i : Fin n) (t : Torus) :
    D.toTorusPresentation.external.torusMap i t = E.torusMap i t :=
  D.toTorusPresentation_external_collar i (zero_mem_halfCollarSource t)

theorem cutMap_selfSeam (c : Fin D.seamCount) (t : Torus) :
    D.portPoint (.inl (c, true)) (t, halfZero) ≠ D.portPoint (.inl (c, false)) (t, halfZero) ∧
      D.cutMap (D.portPoint (.inl (c, true)) (t, halfZero)) =
        D.cutMap (D.portPoint (.inl (c, false)) (t, halfZero)) := by
  refine ⟨fun h => ?_, (cutMap_eq_cutMap_iff (D := D)).mpr (Or.inr ⟨c, t, Or.inl ⟨rfl, rfl⟩⟩)⟩
  have hd := D.portTarget_disjoint (x := .inl (c, true)) (x' := .inl (c, false))
    (fun h' => Bool.noConfusion (congrArg (fun x : D.Port => Sum.elim (fun p => p.2) (fun _ => true) x) h'))
  exact hd.le_bot ⟨⟨_, zero_mem_halfCollarSource t, rfl⟩, ⟨_, zero_mem_halfCollarSource t, h.symm⟩⟩

end RegularCutData

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold
