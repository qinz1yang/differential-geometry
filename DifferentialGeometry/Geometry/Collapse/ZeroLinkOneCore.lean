module

public import DifferentialGeometry.Geometry.Collapse.ClosedZeroDomainExit
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.SphereOuterZeroDomains
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Closure.RowsLinkKernel

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Manifold
open scoped ContDiff Manifold Topology
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open DifferentialGeometry.Topology.ThreeManifold.GraphManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

attribute [local instance] secondCountableTopology_sphereCarrier

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

section Generic

variable {X : Type} [TopologicalSpace X] [ChartedSpace E3 X] [IsManifold (𝓡 3) ∞ X] [T2Space X]
  {W : CompactCarrier.{0}} {A : Set X}

def oneCoreZero (Q : SelectedSmoothCore.{0, 0} A) (e : X ≃ₘ⟮𝓡 3, W.model⟯ W.Carrier)
    (hW : W.model.boundary W.Carrier = ∅) (F : X → ℝ) (hFs : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ F)
    (hFr : ∀ x, F x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) F x ≠ 0) (hle : {x | F x ≤ 0} = A)
    (hfr : {x | F x = 0} = frontier A) : ZeroDomains W :=
  zeroDomainsOfExits (ι := Unit) (A := fun _ => A) e hW (fun _ => Q)
    (fun _ => Diffeomorph.refl (𝓡 3) X ∞) (fun _ => A) (fun _ => univ) (fun _ => F)
    (fun _ => Set.image_id _) (fun _ _ h => absurd (Subsingleton.elim _ _) h)
    (fun _ => isOpen_univ) (fun _ => hFs) (fun _ => hFr) (fun _ => hle) (fun _ => hfr)
    (fun _ _ _ => trivial)

theorem oneCoreZero_count (Q : SelectedSmoothCore.{0, 0} A)
    (e : X ≃ₘ⟮𝓡 3, W.model⟯ W.Carrier) (hW : W.model.boundary W.Carrier = ∅) (F : X → ℝ)
    (hFs : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ F) (hFr : ∀ x, F x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) F x ≠ 0)
    (hle : {x | F x ≤ 0} = A) (hfr : {x | F x = 0} = frontier A) :
    (oneCoreZero Q e hW F hFs hFr hle hfr).count = 1 :=
  rfl

theorem oneCoreZero_model (Q : SelectedSmoothCore.{0, 0} A)
    (e : X ≃ₘ⟮𝓡 3, W.model⟯ W.Carrier) (hW : W.model.boundary W.Carrier = ∅) (F : X → ℝ)
    (hFs : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ F) (hFr : ∀ x, F x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) F x ≠ 0)
    (hle : {x | F x ≤ 0} = A) (hfr : {x | F x = 0} = frontier A)
    (j : Fin (oneCoreZero Q e hW F hFs hFr hle hfr).count) :
    (oneCoreZero Q e hW F hFs hFr hle hfr).model j =
      Q.model (Diffeomorph.refl (𝓡 3) X ∞) e :=
  rfl

theorem zeroLink_oneCore (Q : SelectedSmoothCore.{0, 0} A)
    (e : X ≃ₘ⟮𝓡 3, W.model⟯ W.Carrier) (hW : W.model.boundary W.Carrier = ∅) (F : X → ℝ)
    (hFs : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ F) (hFr : ∀ x, F x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) F x ≠ 0)
    (hle : {x | F x ≤ 0} = A) (hfr : {x | F x = 0} = frontier A) :
    ZeroLink e.toEquiv (oneCoreZero Q e hW F hFs hFr hle hfr) (fun _ : Unit => A)
      (fun _ => interior A) (fun _ => A) (fun _ => F) := by
  refine DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Closure.zero_link_of_exits e.toEquiv
    (oneCoreZero Q e hW F hFs hFr hle hfr)
    (fun _ : Unit => A) (fun _ => interior A) (fun _ => A) (fun _ => F) (finEquivOfFintype Unit)
    (fun _ => F) (fun _ => univ) ?_ ?_ ?_ ?_ (fun _ _ => rfl) (fun _ => rfl)
    (fun _ => isOpen_univ) (fun _ => subset_univ _) (fun _ _ _ => rfl)
  · exact fun i => zeroDomainsOfExits_range (ι := Unit) (A := fun _ => A) e hW (fun _ => Q)
      (fun _ => Diffeomorph.refl (𝓡 3) X ∞) (fun _ => A) (fun _ => univ) (fun _ => F)
      (fun _ => Set.image_id _) (fun _ _ h => absurd (Subsingleton.elim _ _) h)
      (fun _ => isOpen_univ) (fun _ => hFs) (fun _ => hFr) (fun _ => hle) (fun _ => hfr)
      (fun _ _ _ => trivial) i
  · intro i
    refine (oneCoreZero Q e hW F hFs hFr hle hfr).boundary_eq i |>.trans ?_
    exact (e.image_eq_preimage_symm (F ⁻¹' {0})).symm.trans (congrArg (fun B => e '' B) hfr)
  · exact fun i => (e.toHomeomorph.image_interior A).subset
  · exact fun i => subset_rfl

end Generic

section Ball

theorem sphereOuter_zeroLink :
    ZeroLink sphereId.toEquiv
      (oneCoreZero (W := sphereW) sphereOuterCore sphereId
        (closedCarrier_boundary_eq_empty _) (sphereZeroRatio 1) (sphereZeroRatio_smooth 1)
        (fun x hx => sphereZeroRatio_mfderiv 1 x (sphereZeroRatio_zero 1 x hx))
        (sphereZeroPiece_range 1).symm sphereOuter_frontier)
      (fun _ : Unit => range (cycleBallPiece true).map)
      (fun _ => interior (range (cycleBallPiece true).map))
      (fun _ => range (cycleBallPiece true).map) (fun _ => sphereZeroRatio 1) :=
  zeroLink_oneCore (W := sphereW) sphereOuterCore sphereId
    (closedCarrier_boundary_eq_empty _) (sphereZeroRatio 1) (sphereZeroRatio_smooth 1)
    (fun x hx => sphereZeroRatio_mfderiv 1 x (sphereZeroRatio_zero 1 x hx))
    (sphereZeroPiece_range 1).symm sphereOuter_frontier

theorem sphereOuter_model (j : Fin (oneCoreZero (W := sphereW) sphereOuterCore sphereId
        (closedCarrier_boundary_eq_empty _) (sphereZeroRatio 1) (sphereZeroRatio_smooth 1)
        (fun x hx => sphereZeroRatio_mfderiv 1 x (sphereZeroRatio_zero 1 x hx))
        (sphereZeroPiece_range 1).symm sphereOuter_frontier).count) :
    ¬ sphereOuterCore.IsClosed ∧
      (oneCoreZero (W := sphereW) sphereOuterCore sphereId
        (closedCarrier_boundary_eq_empty _) (sphereZeroRatio 1) (sphereZeroRatio_smooth 1)
        (fun x hx => sphereZeroRatio_mfderiv 1 x (sphereZeroRatio_zero 1 x hx))
        (sphereZeroPiece_range 1).symm sphereOuter_frontier).model j =
        .inl sphereOuterModel :=
  ⟨fun h => h, rfl⟩

end Ball

section SolidTorus

def solidTorusParam : SolidModel.{0, 0} solidTorusSet.{0} where
  Piece := solidTorusSet.{0}
  param := Subtype.val
  embedding := solidTorusAtlas.isSmoothEmbedding_subtype_val
  range_eq := Subtype.range_coe

def solidTorusCore : SelectedSmoothCore.{0, 0} solidTorusSet.{0} :=
  .solidTorus solidTorusParam
    (Diffeomorph.refl solidTorusCarrier.{0}.model solidTorusCarrier.{0}.Carrier ∞)

theorem solidTorus_frontier :
    {x : SphereCarrier.{0} | cliffordHeight x = 0} = frontier solidTorusSet.{0} := by
  rw [← solidTorusParam.boundary_eq]
  ext x
  constructor
  · intro hx
    exact ⟨⟨x, le_of_eq hx⟩, (solidTorus_isBoundaryPoint_iff _).mpr hx, rfl⟩
  · rintro ⟨p, hp, rfl⟩
    exact (solidTorus_isBoundaryPoint_iff p).mp hp

theorem solidTorus_zeroLink :
    ZeroLink sphereId.toEquiv
      (oneCoreZero (W := sphereW) solidTorusCore sphereId
        (closedCarrier_boundary_eq_empty _) cliffordHeight contMDiff_cliffordHeight
        cliffordHeight_regular rfl solidTorus_frontier)
      (fun _ : Unit => solidTorusSet.{0}) (fun _ => interior solidTorusSet.{0})
      (fun _ => solidTorusSet.{0}) (fun _ => cliffordHeight) :=
  zeroLink_oneCore (W := sphereW) solidTorusCore sphereId
    (closedCarrier_boundary_eq_empty _) cliffordHeight contMDiff_cliffordHeight
    cliffordHeight_regular rfl solidTorus_frontier

theorem solidTorus_model (j : Fin (oneCoreZero (W := sphereW) solidTorusCore
        sphereId (closedCarrier_boundary_eq_empty _) cliffordHeight contMDiff_cliffordHeight
        cliffordHeight_regular rfl solidTorus_frontier).count) :
    ¬ solidTorusCore.IsClosed ∧
      (oneCoreZero (W := sphereW) solidTorusCore sphereId
        (closedCarrier_boundary_eq_empty _) cliffordHeight contMDiff_cliffordHeight
        cliffordHeight_regular rfl solidTorus_frontier).model j =
        .inl (.solidTorus (Diffeomorph.refl solidTorusCarrier.{0}.model
          solidTorusCarrier.{0}.Carrier ∞)) :=
  ⟨fun h => h, rfl⟩

end SolidTorus

section Mobius

open DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert

local instance mobiusBundleSet_connected : ConnectedSpace mobiusBundleSet.{0} :=
  mobiusBundleCarrier_connectedSpace.{0}

local instance mobiusBundleSet_compact : CompactSpace mobiusBundleSet.{0} :=
  isCompact_iff_compactSpace.mp
    (isClosed_le contMDiff_mobiusBundleFunction.continuous continuous_const).isCompact

def mobiusBundleParam : SolidModel.{0, 0} mobiusBundleSet.{0} where
  Piece := mobiusBundleSet.{0}
  param := Subtype.val
  embedding := mobiusBundleAtlas.isSmoothEmbedding_subtype_val
  range_eq := Subtype.range_coe

def mobiusCore : SelectedSmoothCore.{0, 0} mobiusBundleSet.{0} :=
  .twistedIBundle mobiusBundleParam
    (Diffeomorph.refl mobiusBundleCarrier.{0}.model mobiusBundleCarrier.{0}.Carrier ∞)

def mobiusId : mobiusLens.{0}.Carrier ≃ₘ⟮𝓡 3, (Geometrization.carrier mobiusLens.{0}).model⟯
    mobiusLens.{0}.Carrier :=
  Diffeomorph.refl (Geometrization.carrier mobiusLens.{0}).model mobiusLens.{0}.Carrier ∞

theorem mobius_frontier :
    {x : mobiusLens.{0}.Carrier | mobiusBundleFunction x = 0} = frontier mobiusBundleSet.{0} := by
  rw [← mobiusBundleParam.boundary_eq]
  ext x
  constructor
  · intro hx
    exact ⟨⟨x, le_of_eq hx⟩, (mobiusBundleSet_isBoundaryPoint_iff _).mpr hx, rfl⟩
  · rintro ⟨p, hp, rfl⟩
    exact (mobiusBundleSet_isBoundaryPoint_iff p).mp hp

theorem mobius_zeroLink :
    ZeroLink mobiusId.toEquiv
      (oneCoreZero (W := Geometrization.carrier mobiusLens.{0}) mobiusCore mobiusId
        (closedCarrier_boundary_eq_empty _) mobiusBundleFunction contMDiff_mobiusBundleFunction
        mobiusBundleFunction_regular rfl mobius_frontier)
      (fun _ : Unit => mobiusBundleSet.{0}) (fun _ => interior mobiusBundleSet.{0})
      (fun _ => mobiusBundleSet.{0}) (fun _ => mobiusBundleFunction) :=
  zeroLink_oneCore (W := Geometrization.carrier mobiusLens.{0}) mobiusCore mobiusId
    (closedCarrier_boundary_eq_empty _) mobiusBundleFunction contMDiff_mobiusBundleFunction
    mobiusBundleFunction_regular rfl mobius_frontier

theorem mobius_model (j : Fin (oneCoreZero (W := Geometrization.carrier mobiusLens.{0})
        mobiusCore mobiusId (closedCarrier_boundary_eq_empty _) mobiusBundleFunction
        contMDiff_mobiusBundleFunction mobiusBundleFunction_regular rfl
        mobius_frontier).count) :
    ¬ mobiusCore.IsClosed ∧
      (oneCoreZero (W := Geometrization.carrier mobiusLens.{0}) mobiusCore mobiusId
        (closedCarrier_boundary_eq_empty _) mobiusBundleFunction contMDiff_mobiusBundleFunction
        mobiusBundleFunction_regular rfl mobius_frontier).model j =
        .inl (.twistedIBundle (Diffeomorph.refl mobiusBundleCarrier.{0}.model
          mobiusBundleCarrier.{0}.Carrier ∞)) :=
  ⟨fun h => h, rfl⟩

end Mobius

end DifferentialGeometry.Geometry.Collapse
