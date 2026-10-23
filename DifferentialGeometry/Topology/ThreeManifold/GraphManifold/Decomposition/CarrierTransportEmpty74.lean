import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.CarrierTransportRows74

set_option autoImplicit false

noncomputable section

open Set Function
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open Manifold TopologicalSpace
open scoped Manifold ContDiff Topology

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.FC39P0

variable {W₀ W₁ : CompactCarrier.{u}}

def CuspCores.ofBoundaryEmpty74 {W : CompactCarrier.{u}}
    (h : W.model.boundary W.Carrier = ∅) : CuspCores W (BoundaryTori.empty W) where
  ports := by rw [h, BoundaryTori.empty_image]
  piece b := b.elim0
  product b := b.elim0
  external_end b := b.elim0
  collar_owned b := b.elim0
  collar_closure_off b := b.elim0
  disjoint b := b.elim0
  cuspFn b := b.elim0
  near b := b.elim0
  near_interior b := b.elim0
  fn_smooth b := b.elim0
  fn_regular b := b.elim0
  internal_eq b := b.elim0
  near_eq b := b.elim0
  internalModelFace b := b.elim0
  internalModelFace_eq b := b.elim0
  externalModelFace b := b.elim0
  externalModelFace_eq b := b.elim0
  modelFace_cases b := b.elim0

theorem _root_.DifferentialGeometry.Topology.ThreeManifold.GraphManifold.BoundaryTori.transport74_empty
    (e : W₀.Carrier ≃ₘ⟮W₀.model, W₁.model⟯ W₁.Carrier) :
    (BoundaryTori.empty W₀).transport74 e = BoundaryTori.empty W₁ := by
  have h : ∀ a b : Fin 0 → PartialDiffeomorph halfCollarModel W₁.model
      (Torus × EuclideanHalfSpace 1) W₁.Carrier ∞, a = b := fun a b => funext fun i => i.elim0
  unfold BoundaryTori.transport74 BoundaryTori.empty
  congr 1
  exact h _ _

def FC39RowsV2.transportEmpty74 (e : W₀.Carrier ≃ₘ⟮W₀.model, W₁.model⟯ W₁.Carrier)
    (hk : W₀.kind = W₁.kind) (Rw : FC39RowsV2 W₀ (BoundaryTori.empty W₀)) :
    FC39RowsV2 W₁ (BoundaryTori.empty W₁) :=
  (BoundaryTori.transport74_empty e) ▸ Rw.transport74 e hk

theorem FC39RowsV2.cast_ports_fields {E₁ E₂ : BoundaryTori W₁ 0} (h : E₁ = E₂)
    (R : FC39RowsV2 W₁ E₁) :
    (h ▸ R).zero = R.zero ∧ (h ▸ R).edge = R.edge ∧ (h ▸ R).circle = R.circle := by
  subst h
  exact ⟨rfl, rfl, rfl⟩

theorem FC39RowsV2.transportEmpty74_fields (e : W₀.Carrier ≃ₘ⟮W₀.model, W₁.model⟯ W₁.Carrier)
    (hk : W₀.kind = W₁.kind) (Rw : FC39RowsV2 W₀ (BoundaryTori.empty W₀)) :
    (Rw.transportEmpty74 e hk).zero = Rw.zero.mapCarrier74 e ∧
      (Rw.transportEmpty74 e hk).edge = Rw.edge.mapCarrier74 e hk ∧
      (Rw.transportEmpty74 e hk).circle = Rw.circle.mapCarrier74 e :=
  FC39RowsV2.cast_ports_fields (BoundaryTori.transport74_empty e) (Rw.transport74 e hk)

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.FC39P0
