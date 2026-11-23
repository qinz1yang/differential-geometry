module

public import DifferentialGeometry.Geometry.Collapse.FiniteZeroCore.CompactNonnegativeTypeMetric
public import DifferentialGeometry.Analysis.Integration.ChangeOfVariables.Quadratic
public import DifferentialGeometry.Geometry.Thurston.FlatPrime
public import DifferentialGeometry.Geometry.Thurston.ProjectiveSumDihedral
public import DifferentialGeometry.Geometry.Thurston.SphericalProductUniversalCover
public import DifferentialGeometry.Geometry.Collapse.FiniteZeroCore.CompactnessData
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.MobiusRefibration
public import DifferentialGeometry.Topology.VectorBundle.DiscCoreTransport
public import DifferentialGeometry.Topology.Manifold.SmoothOrientationOpen
public import DifferentialGeometry.Geometry.Collapse.FiniteZeroCore.SublevelTypesCore
public import DifferentialGeometry.Topology.Embedding.CrossModelHalfSpace
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.SingletonBase
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.SelectedSmoothCore

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Manifold
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold

open DifferentialGeometry DifferentialGeometry.Topology
open DifferentialGeometry.Geometry.Collapse
open DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Configuration

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "I3" => 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))

theorem wholeCarrier_val_isSmoothEmbedding (P : ConnectedClosedOrientedManifold.{0} 3) :
    IsSmoothEmbedding (𝓡∂ 3) (𝓡 3) ∞ (Subtype.val : WholeCarrier P → P.Carrier) := by
  have hid : IsSmoothEmbedding (𝓡∂ 3) (𝓡∂ 3) ∞ (id : WholeCarrier P → WholeCarrier P) :=
    IsSmoothEmbedding.id
  let e : WholeCarrier P ≃ₘ⟮𝓡∂ 3, 𝓡 3⟯ P.Carrier := wholeDiffeomorph P
  have h := Manifold.IsSmoothEmbedding.diffeomorph_comp_fromHalfSpace hid e
  have hfun : (⇑e ∘ id) = (Subtype.val : WholeCarrier P → P.Carrier) := funext fun y =>
    (wholePiece P).diffeomorphOfRangeEqUniv_apply (wholePiece_range P) y
  rwa [hfun] at h

def SolidModel.ofClosedDiffeo {X : Type} [TopologicalSpace X] [ChartedSpace E3 X]
    [IsManifold I3 ∞ X] (P : ConnectedClosedOrientedManifold.{0} 3) (Φ : X ≃ₘ⟮I3, I3⟯ P.Carrier) :
    SolidModel.{0, 0} (univ : Set X) where
  Piece := WholeCarrier P
  param := fun y => Φ.symm y.1
  embedding := DifferentialGeometry.Topology.Manifold.isSmoothEmbedding_diffeomorph_comp
    (𝓡∂ 3) (𝓡 3) (Subtype.val : WholeCarrier P → P.Carrier)
    (wholeCarrier_val_isSmoothEmbedding P) Φ.symm
  range_eq := by
    refine eq_univ_of_forall fun x => ⟨(wholeHomeomorph P).symm (Φ x), ?_⟩
    change Φ.symm (Φ x) = x
    exact Φ.symm_apply_apply x

theorem nonempty_selectedSmoothCore_of_compactModelSublevel {X : Type} [TopologicalSpace X]
    [ChartedSpace E3 X] [IsManifold I3 ∞ X] {oM : ManifoldOrientation I3 X 3} {Nc : Type}
    [TopologicalSpace Nc] [ChartedSpace E3 Nc] {A : Set X} (h : CompactModelSublevel oM Nc A) :
    Nonempty (SelectedSmoothCore.{0, 0} A) := by
  obtain ⟨hA, -, -, P, hP, Φ, -⟩ := h
  subst hA
  obtain ⟨g, hg⟩ := exists_sectionalBoundedBelow_zero_of_isCompactNonnegativeType P hP
  exact ⟨.closed (SolidModel.ofClosedDiffeo P Φ) P g hg (wholeDiffeomorph P)
    (wholePiece_boundary P)⟩

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold
