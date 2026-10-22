import DifferentialGeometry.Geometry.Collapse.StaticRegisterV4ChainZeroExit74
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Closure.ZeroDomainsOfExits74Consumer
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Closure.CarrierDiffeomorphTransport

set_option autoImplicit false

noncomputable section

open Set Function Manifold
open scoped ContDiff Manifold Topology
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open DifferentialGeometry.Topology.ThreeManifold.GraphManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold.FC39P0

attribute [local instance] secondCountableTopology_sphereCarrier

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

section Generic

variable {X : Type} [TopologicalSpace X] [ChartedSpace E3 X] [IsManifold (𝓡 3) ∞ X] [T2Space X]
  {W : CompactCarrier.{0}} {A : Set X}

def oneCoreZero_FXR (Q : SelectedSmoothCore74.{0, 0} A) (e : X ≃ₘ⟮𝓡 3, W.model⟯ W.Carrier)
    (hW : W.model.boundary W.Carrier = ∅) (F : X → ℝ) (hFs : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ F)
    (hFr : ∀ x, F x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) F x ≠ 0) (hle : {x | F x ≤ 0} = A)
    (hfr : {x | F x = 0} = frontier A) : ZeroDomains W :=
  zeroDomainsOfExits74 (ι := Unit) (A := fun _ => A) e hW (fun _ => Q)
    (fun _ => Diffeomorph.refl (𝓡 3) X ∞) (fun _ => A) (fun _ => univ) (fun _ => F)
    (fun _ => Set.image_id _) (fun _ _ h => absurd (Subsingleton.elim _ _) h)
    (fun _ => isOpen_univ) (fun _ => hFs) (fun _ => hFr) (fun _ => hle) (fun _ => hfr)
    (fun _ _ _ => trivial)

theorem oneCoreZero_count_FXR (Q : SelectedSmoothCore74.{0, 0} A)
    (e : X ≃ₘ⟮𝓡 3, W.model⟯ W.Carrier) (hW : W.model.boundary W.Carrier = ∅) (F : X → ℝ)
    (hFs : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ F) (hFr : ∀ x, F x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) F x ≠ 0)
    (hle : {x | F x ≤ 0} = A) (hfr : {x | F x = 0} = frontier A) :
    (oneCoreZero_FXR Q e hW F hFs hFr hle hfr).count = 1 :=
  rfl

theorem oneCoreZero_model_FXR (Q : SelectedSmoothCore74.{0, 0} A)
    (e : X ≃ₘ⟮𝓡 3, W.model⟯ W.Carrier) (hW : W.model.boundary W.Carrier = ∅) (F : X → ℝ)
    (hFs : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ F) (hFr : ∀ x, F x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) F x ≠ 0)
    (hle : {x | F x ≤ 0} = A) (hfr : {x | F x = 0} = frontier A)
    (j : Fin (oneCoreZero_FXR Q e hW F hFs hFr hle hfr).count) :
    (oneCoreZero_FXR Q e hW F hFs hFr hle hfr).model j =
      Q.model (Diffeomorph.refl (𝓡 3) X ∞) e :=
  rfl

theorem zeroLink_oneCore_FXR (Q : SelectedSmoothCore74.{0, 0} A)
    (e : X ≃ₘ⟮𝓡 3, W.model⟯ W.Carrier) (hW : W.model.boundary W.Carrier = ∅) (F : X → ℝ)
    (hFs : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ F) (hFr : ∀ x, F x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) F x ≠ 0)
    (hle : {x | F x ≤ 0} = A) (hfr : {x | F x = 0} = frontier A) :
    ZeroLink_LND74 e.toEquiv (oneCoreZero_FXR Q e hW F hFs hFr hle hfr) (fun _ : Unit => A)
      (fun _ => interior A) (fun _ => A) (fun _ => F) := by
  refine zeroLink_of_exits74 e.toEquiv (oneCoreZero_FXR Q e hW F hFs hFr hle hfr)
    (fun _ : Unit => A) (fun _ => interior A) (fun _ => A) (fun _ => F) (idx74 Unit)
    (fun _ => F) (fun _ => univ) ?_ ?_ ?_ ?_ (fun _ _ => rfl) (fun _ => rfl)
    (fun _ => isOpen_univ) (fun _ => subset_univ _) (fun _ _ _ => rfl)
  · exact fun i => zeroDomainsOfExits74_range (ι := Unit) (A := fun _ => A) e hW (fun _ => Q)
      (fun _ => Diffeomorph.refl (𝓡 3) X ∞) (fun _ => A) (fun _ => univ) (fun _ => F)
      (fun _ => Set.image_id _) (fun _ _ h => absurd (Subsingleton.elim _ _) h)
      (fun _ => isOpen_univ) (fun _ => hFs) (fun _ => hFr) (fun _ => hle) (fun _ => hfr)
      (fun _ _ _ => trivial) i
  · intro i
    refine (oneCoreZero_FXR Q e hW F hFs hFr hle hfr).boundary_eq i |>.trans ?_
    exact (preimage_symm_R74 e F {0}).trans (congrArg (fun B => e '' B) hfr)
  · exact fun i => (e.toHomeomorph.image_interior A).subset
  · exact fun i => subset_rfl

end Generic

section Ball

theorem sphereOuter_zeroLink_FXR :
    ZeroLink_LND74 sphereId74.toEquiv
      (oneCoreZero_FXR (W := sphereW) sphereOuterCore74 sphereId74
        (closedCarrier_boundary_eq_empty _) (sphereZeroRatio 1) (sphereZeroRatio_smooth 1)
        (fun x hx => sphereZeroRatio_mfderiv 1 x (sphereZeroRatio_zero 1 x hx))
        (sphereZeroPiece_range 1).symm sphereOuter_frontier74)
      (fun _ : Unit => range (cycleBallPiece true).map)
      (fun _ => interior (range (cycleBallPiece true).map))
      (fun _ => range (cycleBallPiece true).map) (fun _ => sphereZeroRatio 1) :=
  zeroLink_oneCore_FXR (W := sphereW) sphereOuterCore74 sphereId74
    (closedCarrier_boundary_eq_empty _) (sphereZeroRatio 1) (sphereZeroRatio_smooth 1)
    (fun x hx => sphereZeroRatio_mfderiv 1 x (sphereZeroRatio_zero 1 x hx))
    (sphereZeroPiece_range 1).symm sphereOuter_frontier74

theorem sphereOuter_model_FXR (j : Fin (oneCoreZero_FXR (W := sphereW) sphereOuterCore74 sphereId74
        (closedCarrier_boundary_eq_empty _) (sphereZeroRatio 1) (sphereZeroRatio_smooth 1)
        (fun x hx => sphereZeroRatio_mfderiv 1 x (sphereZeroRatio_zero 1 x hx))
        (sphereZeroPiece_range 1).symm sphereOuter_frontier74).count) :
    ¬ sphereOuterCore74.IsClosed ∧
      (oneCoreZero_FXR (W := sphereW) sphereOuterCore74 sphereId74
        (closedCarrier_boundary_eq_empty _) (sphereZeroRatio 1) (sphereZeroRatio_smooth 1)
        (fun x hx => sphereZeroRatio_mfderiv 1 x (sphereZeroRatio_zero 1 x hx))
        (sphereZeroPiece_range 1).symm sphereOuter_frontier74).model j =
        .inl sphereOuterModel74 :=
  ⟨fun h => h, rfl⟩

end Ball

section SolidTorus

def solidTorusSolid74_FXR : SolidParam74.{0, 0} solidTorusSet.{0} where
  Piece := solidTorusSet.{0}
  param := Subtype.val
  embedding := solidTorusAtlas.isSmoothEmbedding_subtype_val
  range_eq := Subtype.range_coe

def solidTorusCore74_FXR : SelectedSmoothCore74.{0, 0} solidTorusSet.{0} :=
  .solidTorus solidTorusSolid74_FXR
    (Diffeomorph.refl solidTorusCarrier.{0}.model solidTorusCarrier.{0}.Carrier ∞)

theorem solidTorus_frontier_FXR :
    {x : SphereCarrier.{0} | cliffordHeight x = 0} = frontier solidTorusSet.{0} := by
  rw [← solidTorusSolid74_FXR.boundary_eq]
  ext x
  constructor
  · intro hx
    exact ⟨⟨x, le_of_eq hx⟩, (solidTorus_isBoundaryPoint_iff _).mpr hx, rfl⟩
  · rintro ⟨p, hp, rfl⟩
    exact (solidTorus_isBoundaryPoint_iff p).mp hp

theorem solidTorus_zeroLink_FXR :
    ZeroLink_LND74 sphereId74.toEquiv
      (oneCoreZero_FXR (W := sphereW) solidTorusCore74_FXR sphereId74
        (closedCarrier_boundary_eq_empty _) cliffordHeight contMDiff_cliffordHeight
        cliffordHeight_regular rfl solidTorus_frontier_FXR)
      (fun _ : Unit => solidTorusSet.{0}) (fun _ => interior solidTorusSet.{0})
      (fun _ => solidTorusSet.{0}) (fun _ => cliffordHeight) :=
  zeroLink_oneCore_FXR (W := sphereW) solidTorusCore74_FXR sphereId74
    (closedCarrier_boundary_eq_empty _) cliffordHeight contMDiff_cliffordHeight
    cliffordHeight_regular rfl solidTorus_frontier_FXR

theorem solidTorus_model_FXR (j : Fin (oneCoreZero_FXR (W := sphereW) solidTorusCore74_FXR
        sphereId74 (closedCarrier_boundary_eq_empty _) cliffordHeight contMDiff_cliffordHeight
        cliffordHeight_regular rfl solidTorus_frontier_FXR).count) :
    ¬ solidTorusCore74_FXR.IsClosed ∧
      (oneCoreZero_FXR (W := sphereW) solidTorusCore74_FXR sphereId74
        (closedCarrier_boundary_eq_empty _) cliffordHeight contMDiff_cliffordHeight
        cliffordHeight_regular rfl solidTorus_frontier_FXR).model j =
        .inl (.solidTorus (Diffeomorph.refl solidTorusCarrier.{0}.model
          solidTorusCarrier.{0}.Carrier ∞)) :=
  ⟨fun h => h, rfl⟩

end SolidTorus

section Mobius

open DifferentialGeometry.Topology.ThreeManifold.Seifert

private local instance mobiusBundleSet_connected_FXR : ConnectedSpace mobiusBundleSet.{0} :=
  mobiusBundleCarrier_connectedSpace.{0}

private local instance mobiusBundleSet_compact_FXR : CompactSpace mobiusBundleSet.{0} :=
  isCompact_iff_compactSpace.mp
    (isClosed_le contMDiff_mobiusBundleFunction.continuous continuous_const).isCompact

def mobiusSolid74_FXR : SolidParam74.{0, 0} mobiusBundleSet.{0} where
  Piece := mobiusBundleSet.{0}
  param := Subtype.val
  embedding := mobiusBundleAtlas.isSmoothEmbedding_subtype_val
  range_eq := Subtype.range_coe

def mobiusCore74_FXR : SelectedSmoothCore74.{0, 0} mobiusBundleSet.{0} :=
  .twistedIBundle mobiusSolid74_FXR
    (Diffeomorph.refl mobiusBundleCarrier.{0}.model mobiusBundleCarrier.{0}.Carrier ∞)

def mobiusId74_FXR : mobiusLens.{0}.Carrier ≃ₘ⟮𝓡 3, (NoCuts.carrier mobiusLens.{0}).model⟯
    mobiusLens.{0}.Carrier :=
  Diffeomorph.refl (NoCuts.carrier mobiusLens.{0}).model mobiusLens.{0}.Carrier ∞

theorem mobius_frontier_FXR :
    {x : mobiusLens.{0}.Carrier | mobiusBundleFunction x = 0} = frontier mobiusBundleSet.{0} := by
  rw [← mobiusSolid74_FXR.boundary_eq]
  ext x
  constructor
  · intro hx
    exact ⟨⟨x, le_of_eq hx⟩, (mobiusBundleSet_isBoundaryPoint_iff _).mpr hx, rfl⟩
  · rintro ⟨p, hp, rfl⟩
    exact (mobiusBundleSet_isBoundaryPoint_iff p).mp hp

theorem mobius_zeroLink_FXR :
    ZeroLink_LND74 mobiusId74_FXR.toEquiv
      (oneCoreZero_FXR (W := NoCuts.carrier mobiusLens.{0}) mobiusCore74_FXR mobiusId74_FXR
        (closedCarrier_boundary_eq_empty _) mobiusBundleFunction contMDiff_mobiusBundleFunction
        mobiusBundleFunction_regular rfl mobius_frontier_FXR)
      (fun _ : Unit => mobiusBundleSet.{0}) (fun _ => interior mobiusBundleSet.{0})
      (fun _ => mobiusBundleSet.{0}) (fun _ => mobiusBundleFunction) :=
  zeroLink_oneCore_FXR (W := NoCuts.carrier mobiusLens.{0}) mobiusCore74_FXR mobiusId74_FXR
    (closedCarrier_boundary_eq_empty _) mobiusBundleFunction contMDiff_mobiusBundleFunction
    mobiusBundleFunction_regular rfl mobius_frontier_FXR

theorem mobius_model_FXR (j : Fin (oneCoreZero_FXR (W := NoCuts.carrier mobiusLens.{0})
        mobiusCore74_FXR mobiusId74_FXR (closedCarrier_boundary_eq_empty _) mobiusBundleFunction
        contMDiff_mobiusBundleFunction mobiusBundleFunction_regular rfl
        mobius_frontier_FXR).count) :
    ¬ mobiusCore74_FXR.IsClosed ∧
      (oneCoreZero_FXR (W := NoCuts.carrier mobiusLens.{0}) mobiusCore74_FXR mobiusId74_FXR
        (closedCarrier_boundary_eq_empty _) mobiusBundleFunction contMDiff_mobiusBundleFunction
        mobiusBundleFunction_regular rfl mobius_frontier_FXR).model j =
        .inl (.twistedIBundle (Diffeomorph.refl mobiusBundleCarrier.{0}.model
          mobiusBundleCarrier.{0}.Carrier ∞)) :=
  ⟨fun h => h, rfl⟩

end Mobius

end DifferentialGeometry.Geometry.Collapse
