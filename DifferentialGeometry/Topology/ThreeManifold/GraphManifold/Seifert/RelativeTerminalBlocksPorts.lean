module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.MoveTerminal
public import DifferentialGeometry.Topology.PiecewiseLinear.LoopTheorem.BoundaryGeneration
import all Mathlib.Analysis.Normed.Group.Constructions
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Basic.FunLike.Equiv
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
import all Mathlib.Order.Notation

@[expose] public section

set_option autoImplicit false

noncomputable section

open Function DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open DifferentialGeometry.Topology (componentCarrier)
open scoped Manifold ContDiff Topology

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.PieceTransfer

variable {W W' : CompactCarrier.{u}} {T : TorusPresentation W} {U : TorusPresentation W'}
  {i : Fin T.components.count} {j : Fin U.components.count} (τ : PieceTransfer T i U j)

def carrierHomeomorph : (componentCarrier T.cutCarrier T.components i).Carrier ≃ₜ
    (componentCarrier U.cutCarrier U.components j).Carrier := τ.map.toHomeomorph

theorem carrierHomeomorph_apply (x : (componentCarrier T.cutCarrier T.components i).Carrier) :
    τ.carrierHomeomorph x = τ.map x := rfl

def portIndexEquiv : Fin (Fintype.card (T.OwnedSide i)) ≃
    Fin (Fintype.card (U.OwnedSide j)) :=
  ((Fintype.equivFin (T.OwnedSide i)).symm.trans τ.side).trans
    (Fintype.equivFin (U.OwnedSide j))

theorem boundaryMap_portIndexEquiv (a : Fin (Fintype.card (T.OwnedSide i))) :
    (U.pieceBoundaryTori j).boundaryMap (τ.portIndexEquiv a) =
      (τ.carrierHomeomorph : C((componentCarrier T.cutCarrier T.components i).Carrier,
        (componentCarrier U.cutCarrier U.components j).Carrier)).comp
        ((T.pieceBoundaryTori i).boundaryMap a) := by
  apply ContinuousMap.ext
  intro t
  change U.pieceCollar j ((Fintype.equivFin (U.OwnedSide j)).symm
    (Fintype.equivFin (U.OwnedSide j) (τ.side
      ((Fintype.equivFin (T.OwnedSide i)).symm a)))) (t, halfZero) = _
  rw [Equiv.symm_apply_apply]
  exact τ.collar_eq _ (t, halfZero) (zero_mem_halfCollarSource t)

include τ in
theorem incompressible (h : (T.pieceBoundaryTori i).incompressible) :
    (U.pieceBoundaryTori j).incompressible := by
  intro a t
  obtain ⟨b, rfl⟩ := τ.portIndexEquiv.surjective a
  rw [τ.boundaryMap_portIndexEquiv, DifferentialGeometry.Topology.fundamentalGroup_map_comp, MonoidHom.coe_comp]
  exact (bijective_fundamentalGroupMap_homeomorph τ.carrierHomeomorph
    ((T.pieceBoundaryTori i).boundaryMap b t)).1.comp (h b t)

include τ in
theorem incompressible_iff :
    (U.pieceBoundaryTori j).incompressible ↔ (T.pieceBoundaryTori i).incompressible := by
  refine ⟨?_, τ.incompressible⟩
  intro h a t
  have ht := h (τ.portIndexEquiv a) t
  rw [τ.boundaryMap_portIndexEquiv, DifferentialGeometry.Topology.fundamentalGroup_map_comp,
    MonoidHom.coe_comp] at ht
  exact ht.of_comp

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.PieceTransfer
