module

public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import DifferentialGeometry.Topology.Manifold.ULift
public import DifferentialGeometry.Topology.ThreeManifold.Geometrization.Carrier
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Piece

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Manifold DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold
open scoped Manifold ContDiff Topology

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.CompactCarrier

attribute [local instance] uliftChartedSpace isManifold_ulift

abbrev carrier (C : CompactCarrier.{0}) : CompactCarrier.{u} where
  kind := C.kind
  Carrier := ULift.{u} C.Carrier
  charts := uliftChartedSpace C.kind.Space C.Carrier
  secondCountable := Homeomorph.ulift.isEmbedding.secondCountableTopology
  orientation := uliftOrientation C.model C.Carrier C.orientation

instance carrierCharts (C : CompactCarrier.{0}) :
    ChartedSpace C.kind.Space (carrier.{u} C).Carrier :=
  (carrier C).charts

def up (C : CompactCarrier.{0}) : C.Carrier ≃ₘ⟮C.model, C.model⟯
    (carrier.{u} C).Carrier :=
  uliftDiffeomorph C.model C.Carrier

abbrev openLift (C : CompactCarrier.{0}) (U : TopologicalSpace.Opens C.Carrier) :
    TopologicalSpace.Opens (carrier.{u} C).Carrier :=
  ⟨ULift.down ⁻¹' U, U.isOpen.preimage continuous_uliftDown⟩

def setDown {X : Type} [TopologicalSpace X] (S : Set X) :
    (ULift.down ⁻¹' S : Set (ULift.{u} X)) ≃ₜ S where
  toFun x := ⟨x.val.down, x.property⟩
  invFun x := ⟨ULift.up x.val, x.property⟩
  left_inv x := by cases x; rfl
  right_inv x := by cases x; rfl
  continuous_toFun := (continuous_uliftDown.comp continuous_subtype_val).subtype_mk
    (fun x => x.property)
  continuous_invFun := (continuous_uliftUp.comp continuous_subtype_val).subtype_mk
    (fun x => x.property)

def openDown (C : CompactCarrier.{0}) (U : TopologicalSpace.Opens C.Carrier) :
    openLift.{u} C U ≃ₘ⟮C.model, C.model⟯ U where
  toEquiv := (setDown (U : Set C.Carrier)).toEquiv
  contMDiff_toFun := (ContMDiff.subtypeVal_comp_iff _ _).mp
    ((up.{u} C).symm.contMDiff.comp contMDiff_subtype_val)
  contMDiff_invFun := (ContMDiff.subtypeVal_comp_iff _ _).mp
    ((up.{u} C).contMDiff.comp contMDiff_subtype_val)

theorem interior_up {C : CompactCarrier.{0}} {x : C.Carrier} :
    (carrier.{u} C).model.IsInteriorPoint (ULift.up x : (carrier.{u} C).Carrier) ↔
      C.model.IsInteriorPoint x :=
  (((up.{u} C).isLocalDiffeomorph x).isInteriorPoint_iff (by simp)).symm

def interiorDown (C : CompactCarrier.{0}) :
    (carrier.{u} C).interior ≃ₘ⟮C.model, C.model⟯ C.interior where
  toFun x := ⟨x.val.down, (interior_up (C := C) (x := x.val.down)).mp x.property⟩
  invFun x := ⟨ULift.up x.val, (interior_up (C := C) (x := x.val)).mpr x.property⟩
  left_inv x := by cases x; rfl
  right_inv x := by cases x; rfl
  contMDiff_toFun := (ContMDiff.subtypeVal_comp_iff _ _).mp
    ((up.{u} C).symm.contMDiff.comp contMDiff_subtype_val)
  contMDiff_invFun := (ContMDiff.subtypeVal_comp_iff _ _).mp
    ((up.{u} C).contMDiff.comp contMDiff_subtype_val)

def pieceInteriorDown (C : CompactCarrier.{0}) (U : TopologicalSpace.Opens C.Carrier) :
    (carrier.{u} C).pieceInterior (openLift C U) ≃ₜ C.pieceInterior U where
  toFun x := ⟨x.val.down, x.property.1, (interior_up (C := C) (x := x.val.down)).mp x.property.2⟩
  invFun x := ⟨ULift.up x.val, x.property.1, (interior_up (C := C) (x := x.val)).mpr x.property.2⟩
  left_inv x := by cases x; rfl
  right_inv x := by cases x; rfl
  continuous_toFun := (continuous_uliftDown.comp continuous_subtype_val).subtype_mk
    (fun x => ⟨x.property.1, (interior_up (C := C) (x := x.val.down)).mp x.property.2⟩)
  continuous_invFun := (continuous_uliftUp.comp continuous_subtype_val).subtype_mk
    (fun x => ⟨x.property.1, (interior_up (C := C) (x := x.val)).mpr x.property.2⟩)

def components (C : CompactCarrier.{0}) (D : C.Components) : (carrier.{u} C).Components where
  count := D.count
  count_pos := D.count_pos
  piece i := openLift C (D.piece i)
  closed i := (D.closed i).preimage continuous_uliftDown
  connected i := (openDown C (D.piece i)).toHomeomorph.connectedSpace_iff.mpr (D.connected i)
  disjoint i j h := (D.disjoint h).preimage ULift.down
  covers := by
    ext x
    simp only [mem_iUnion, mem_univ]
    change (∃ i, x.down ∈ (D.piece i : Set C.Carrier)) ↔ True
    constructor
    · intro h
      trivial
    · intro h
      have hx : x.down ∈ ⋃ i, (D.piece i : Set C.Carrier) := by rw [D.covers]; trivial
      exact mem_iUnion.mp hx
  interior_connected i :=
    (pieceInteriorDown C (D.piece i)).connectedSpace_iff.mpr (D.interior_connected i)

end DifferentialGeometry.Topology.ThreeManifold.CompactCarrier

end

section CircleFibrationUniverseLift

set_option autoImplicit false

noncomputable section

open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold
open scoped Manifold ContDiff Topology

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.CompactCarrier
open DifferentialGeometry.Manifold (opensComapDiffeomorph)

attribute [local instance] uliftChartedSpace isManifold_ulift

abbrev surface (S : Geometrization.GraphPresentation.CompactSurface.{0}) : Geometrization.GraphPresentation.CompactSurface.{u} where
  kind := S.kind
  Carrier := ULift.{u} S.Carrier
  charts := uliftChartedSpace (S.kind.Space 2) S.Carrier
  secondCountable := Homeomorph.ulift.isEmbedding.secondCountableTopology
  connected := Homeomorph.ulift.connectedSpace_iff.mpr inferInstance

instance surfaceCharts (S : Geometrization.GraphPresentation.CompactSurface.{0}) :
    ChartedSpace (S.kind.Space 2) (surface.{u} S).Carrier :=
  (surface S).charts

def surfaceUp (S : Geometrization.GraphPresentation.CompactSurface.{0}) :
    S.Carrier ≃ₘ⟮S.kind.model 2, S.kind.model 2⟯ (surface.{u} S).Carrier :=
  uliftDiffeomorph (S.kind.model 2) S.Carrier

abbrev surfaceOpenLift (S : Geometrization.GraphPresentation.CompactSurface.{0}) (V : TopologicalSpace.Opens S.Carrier) :
    TopologicalSpace.Opens (surface.{u} S).Carrier :=
  ⟨ULift.down ⁻¹' V, V.isOpen.preimage continuous_uliftDown⟩

def surfaceOpenDown (S : Geometrization.GraphPresentation.CompactSurface.{0}) (V : TopologicalSpace.Opens S.Carrier) :
    surfaceOpenLift.{u} S V ≃ₘ⟮S.kind.model 2, S.kind.model 2⟯ V where
  toEquiv := (CompactCarrier.setDown (V : Set S.Carrier)).toEquiv
  contMDiff_toFun := (ContMDiff.subtypeVal_comp_iff _ _).mp
    ((surfaceUp S).symm.contMDiff.comp contMDiff_subtype_val)
  contMDiff_invFun := (ContMDiff.subtypeVal_comp_iff _ _).mp
    ((surfaceUp S).contMDiff.comp contMDiff_subtype_val)

def fibration (C : CompactCarrier.{0}) (U : TopologicalSpace.Opens C.Carrier)
    (F : Geometrization.GraphPresentation.CircleFibration C U) : Geometrization.GraphPresentation.CircleFibration (CompactCarrier.carrier.{u} C) (CompactCarrier.openLift C U) where
  base := surface F.base
  projection := ⟨fun x => ULift.up (F.projection (CompactCarrier.openDown C U x)),
    continuous_uliftUp.comp (F.projection.continuous.comp (CompactCarrier.openDown C U).continuous)⟩
  surjective := (surfaceUp F.base).surjective.comp
    (F.surjective.comp (CompactCarrier.openDown C U).surjective)
  smooth := (surfaceUp F.base).contMDiff.comp (F.smooth.comp (CompactCarrier.openDown C U).contMDiff)
  neighborhood b := surfaceOpenLift F.base (F.neighborhood b.down)
  mem_neighborhood b := F.mem_neighborhood b.down
  trivialization b :=
    ((opensComapDiffeomorph (CompactCarrier.openDown C U)
      (TopologicalSpace.Opens.comap F.projection (F.neighborhood b.down))).trans
        (F.trivialization b.down)).trans
      ((surfaceOpenDown F.base (F.neighborhood b.down)).symm.prodCongr
        (Diffeomorph.refl (𝓡 1) Circle ∞))
  projection_trivialization b x := by
    change ULift.up (((F.trivialization b.down
      (opensComapDiffeomorph (CompactCarrier.openDown C U)
        (TopologicalSpace.Opens.comap F.projection (F.neighborhood b.down)) x)).1).val) =
      ULift.up (F.projection (CompactCarrier.openDown C U x.val))
    congr 1
    exact F.projection_trivialization b.down
      (opensComapDiffeomorph (CompactCarrier.openDown C U)
        (TopologicalSpace.Opens.comap F.projection (F.neighborhood b.down)) x)

end DifferentialGeometry.Topology.ThreeManifold.CompactCarrier

end

end CircleFibrationUniverseLift
