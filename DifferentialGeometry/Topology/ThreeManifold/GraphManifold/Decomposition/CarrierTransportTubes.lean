module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.CarrierTransportJunctions

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open Manifold TopologicalSpace
open scoped Manifold ContDiff Topology

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

attribute [local instance] diskChartsBase

variable {W₀ W₁ : CompactCarrier.{u}} {n : ℕ}

def LabelledCornerTubes.mapCarrier (e : W₀.Carrier ≃ₘ⟮W₀.model, W₁.model⟯ W₁.Carrier)
    (hk : W₀.kind = W₁.kind) {E : BoundaryTori W₀ n} {Z : ZeroDomains W₀} {C : CuspCores W₀ E}
    {S : SlimPieces W₀ Z C} {P : EdgeBundle W₀} {R : CircleBundle W₀}
    {J : Junctions W₀ E Z C S P R} (T : LabelledCornerTubes J) :
    LabelledCornerTubes (J.mapCarrier e hk) where
  base x := T.base x
  rimBase_mem x := T.rimBase_mem x
  chart x := T.chart x
  chart_source x := T.chart_source x
  chart_center x := T.chart_center x
  tube_source x :=
    (subset_of_eq (CircleBundle.mapCarrier_tube e R _)).trans (image_mono (T.tube_source x))
  tube_near x :=
    (subset_of_eq (CircleBundle.mapCarrier_tube e R _)).trans
      ((image_mono (T.tube_near x)).trans
        (subset_of_eq (residualNear_mapCarrier e S (J.horizontal x)).symm))
  height_eq x z hz := by
    obtain ⟨hx, h⟩ := T.height_eq x (e.restrictOpens R.domain z) hz
    exact ⟨⟨e.symm z.1, hx, e.apply_symm_apply _⟩, h⟩
  face_eq x z hz :=
    (T.face_eq x (e.restrictOpens R.domain z) hz).trans
      (congrFun (residualFn_mapCarrier e S (J.horizontal x)).symm z.1)
  descended x := T.descended x
  descended_smooth x := T.descended_smooth x
  descended_regular x := T.descended_regular x
  descended_eq x z hz := by
    obtain ⟨hx, h⟩ := T.descended_eq x (e.restrictOpens R.domain z) hz
    exact ⟨⟨e.symm z.1, hx, e.apply_symm_apply _⟩,
      (congrFun (residualFn_mapCarrier e S (J.horizontal x)) z.1).trans h⟩
  vertex_side {x} {z} hz := by
    refine Iff.trans ?_ (T.vertex_side (e := x) (x := e.restrictOpens R.domain z) hz)
    change (z : W₁.Carrier) ∈ (S.mapCarrier e).rowSet ((S.mapCarrier e).residualOwner
      (S.residualFaceToMap e (J.horizontal x))) ↔ _
    rw [residualOwner_mapCarrier, rowSet_mapCarrier]
    change (z : W₁.Carrier) ∈ e.toEquiv '' S.rowSet (S.residualOwner (J.horizontal x)) ↔
      e.toEquiv.symm (z : W₁.Carrier) ∈ S.rowSet (S.residualOwner (J.horizontal x))
    exact Set.mem_image_equiv
  edge_side {x} {z} hz := by
    refine Iff.trans ?_ (T.edge_side (e := x) (x := e.restrictOpens R.domain z) hz)
    exact (Iff.of_eq (congrArg (fun s => (z : W₁.Carrier) ∈ s)
      (EdgeBundle.mapCarrier_wholeComponent e hk P (show P.EdgeEnd from x).component))).trans
      (by
        change (z : W₁.Carrier) ∈ e.toEquiv '' P.wholeComponent x.component ↔
          e.toEquiv.symm (z : W₁.Carrier) ∈ P.wholeComponent x.component
        exact Set.mem_image_equiv)
  region_side {x} {z} hz := by
    refine Iff.trans ?_ (T.region_side (e := x) (x := e.restrictOpens R.domain z) hz)
    rw [CircleBundle.mapCarrier_region]
    change (z : W₁.Carrier) ∈ e.toEquiv '' R.region ↔
      e.toEquiv.symm (z : W₁.Carrier) ∈ R.region
    exact Set.mem_image_equiv

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition
