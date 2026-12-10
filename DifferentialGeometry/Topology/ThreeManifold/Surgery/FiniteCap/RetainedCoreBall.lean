module

public import DifferentialGeometry.Topology.ThreeManifold.Surgery.FiniteCap.FiniteCapPatchSelection
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.CategoryTheory.ComposableArrows.Basic
public import Mathlib.CategoryTheory.Groupoid.Subgroupoid
public import Mathlib.Geometry.Manifold.Instances.Quotient
public import Mathlib.GroupTheory.PushoutI
public import Mathlib.Topology.Subpath
public import DifferentialGeometry.Topology.ThreeManifold.Surgery.SmoothCutCapTransition
public import DifferentialGeometry.Topology.Manifold.SmoothEmbeddingDiffeomorph
public import DifferentialGeometry.Topology.ThreeManifold.CutCap
public import DifferentialGeometry.Topology.Handle.ClosedCellBall

@[expose] public section

section RetainedCoreMaps

set_option autoImplicit false
noncomputable section
open Set Function TopologicalSpace
open DifferentialGeometry.Geometry.Neck
namespace DifferentialGeometry.Topology.ThreeManifold.Surgery
abbrev CoreMapE3 := EuclideanSpace ℝ (Fin 3)
abbrev CoreMapS2 := Metric.sphere (0 : CoreMapE3) 1
variable {ι M : Type*} [Finite ι] [TopologicalSpace M] [T2Space M] [LocallyPathConnectedSpace M]
variable {precision : ι → ℝ} {L B : ℝ}
variable (hL : 0 < L) (hδ : ∀ i, 0 < precision i)
variable (f : ∀ i : ι, bufferedCylinder (precision i) → M)
variable (hf : ∀ i, _root_.Topology.IsOpenEmbedding (f i))
variable (hdisj : Pairwise (fun i j => Disjoint (range (f i)) (range (f j))))
variable (R : Set (ConnectedComponents (cutCore f)))

def finiteRetainedCoreInclusion : retainedCore f R → finiteCapRetained hL hδ f hf hdisj R :=
  fun p => ⟨finiteCoreInclusion hL hδ f (fun i => (hf i).injective) hdisj p.val, p.property⟩

def retainedCoreDomainMap (U : Opens M)
    (hRet : MapsTo (Subtype.val : cutCore f → M) (retainedCore f R) U) : retainedCore f R → U :=
  fun p => ⟨p.val.val, hRet p.property⟩

def finiteRetainedCollarCoreMap (b : {b : ι × Bool // cuttingSphereComponent hδ f hf hdisj b ∈ R})
    (hfit : B ≤ cuttingCollarWidth (precision b.val.1)) :
    CoreMapS2 × Ico (0 : ℝ) B → retainedCore f R := fun q =>
  ⟨cuttingCollarMap hδ f (fun i => (hf i).injective) hdisj b.val
    (q.1, ⟨q.2.val, q.2.property.1, q.2.property.2.trans_le hfit⟩),
    (finiteCapRestrictedNeighborhood_subset_retained hL hδ f hf hdisj R b.val b.property B)
      ((finiteCapRestrictedNeighborhood_collar_iff hL hδ f hf hdisj b.val B _).mpr q.2.property.2)⟩

theorem finiteRetainedCollarCoreMap_zero
    (b : {b : ι × Bool // cuttingSphereComponent hδ f hf hdisj b ∈ R})
    (hfit : B ≤ cuttingCollarWidth (precision b.val.1)) (hB : 0 < B) (y : CoreMapS2) :
    (finiteRetainedCollarCoreMap hL hδ f hf hdisj R b hfit (y, ⟨0, le_rfl, hB⟩)).val =
      cuttingSphereAttachment hδ f (fun i => (hf i).injective) hdisj ⟨b.val, y⟩ :=
  cuttingCollarMap_zero hδ f (fun i => (hf i).injective) hdisj b.val y
end DifferentialGeometry.Topology.ThreeManifold.Surgery

end
end RetainedCoreMaps

section BallDiffeomorph

set_option autoImplicit false
noncomputable section
open Set Function Manifold
open scoped Manifold ContDiff Topology
open DifferentialGeometry.Topology

namespace DifferentialGeometry.Topology.ThreeManifold.Surgery.FiniteCap

local instance instChartedSpaceBallDiffeomorph (m : ℕ) :
    ChartedSpace (EuclideanHalfSpace (m + 1)) (DifferentialGeometry.Topology.ClosedCell (m + 1)) :=
  DifferentialGeometry.Topology.Handle.closedCellChartedSpaceSucc m

private local instance (m : ℕ) :
    IsManifold (𝓡∂ (m + 1)) (⊤ : ℕ∞) (DifferentialGeometry.Topology.ClosedCell (m + 1)) :=
  DifferentialGeometry.Topology.Handle.closedCellIsManifold m

namespace SmoothCutCapTransition

variable {P Q D N : EventData.OrientedThreeStage}

noncomputable def _root_.DifferentialGeometry.Topology.ThreeManifold.Surgery.SmoothCutCapTransition.closedCellBallDiffeomorph (X : SmoothCutCapTransition P Q D N) :
    letI : ChartedSpace (EuclideanHalfSpace 3) Manifold.ThreeBall := X.ballCharts
    letI : IsManifold (𝓡∂ 3) ∞ Manifold.ThreeBall := X.ballSmooth
    DifferentialGeometry.Topology.ClosedCell 3 ≃ₘ⟮𝓡∂ 3, 𝓡∂ 3⟯ Manifold.ThreeBall := by
  letI : ChartedSpace (EuclideanHalfSpace 3) Manifold.ThreeBall := X.ballCharts
  letI : IsManifold (𝓡∂ 3) ∞ Manifold.ThreeBall := X.ballSmooth
  exact DifferentialGeometry.Topology.Handle.closedCellDiffeomorphClosedBall 2 X.ball_induced

theorem _root_.DifferentialGeometry.Topology.ThreeManifold.Surgery.SmoothCutCapTransition.cap_isSmoothEmbedding_closedCell (X : SmoothCutCapTransition P Q D N)
    (b : X.trace.tubes.Boundary) :
    letI : ChartedSpace (EuclideanHalfSpace 3) Manifold.ThreeBall := X.ballCharts
    letI : IsManifold (𝓡∂ 3) ∞ Manifold.ThreeBall := X.ballSmooth
    IsSmoothEmbedding (𝓡∂ 3) DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞
      (fun z : DifferentialGeometry.Topology.ClosedCell 3 =>
        X.trace.capping.cap b (X.closedCellBallDiffeomorph z)) := by
  let thisBall : ChartedSpace (EuclideanHalfSpace 3) Manifold.ThreeBall := X.ballCharts
  let thisSmooth : IsManifold (𝓡∂ 3) ∞ Manifold.ThreeBall := X.ballSmooth
  exact DifferentialGeometry.Topology.Manifold.isSmoothEmbedding_diffeomorph_precomp
    (I := 𝓡∂ 3) (J := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (M := Manifold.ThreeBall) (N := N.Carrier)
    (P := DifferentialGeometry.Topology.ClosedCell 3)
    (X.trace.capping.cap b) (X.cap_smooth b) (X.closedCellBallDiffeomorph)

theorem _root_.DifferentialGeometry.Topology.ThreeManifold.Surgery.SmoothCutCapTransition.closedCellBallDiffeomorph_sphereToClosedCell (X : SmoothCutCapTransition P Q D N)
    (z : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2) :
    letI : ChartedSpace (EuclideanHalfSpace 3) Manifold.ThreeBall := X.ballCharts
    letI : IsManifold (𝓡∂ 3) ∞ Manifold.ThreeBall := X.ballSmooth
    X.closedCellBallDiffeomorph (DifferentialGeometry.Topology.sphereToClosedCell z) =
      Manifold.sphereToThreeBall z := by
  let thisBall : ChartedSpace (EuclideanHalfSpace 3) Manifold.ThreeBall := X.ballCharts
  let thisSmooth : IsManifold (𝓡∂ 3) ∞ Manifold.ThreeBall := X.ballSmooth
  apply Subtype.ext
  exact DifferentialGeometry.Topology.Handle.closedCellDiffeomorphClosedBall_apply 2 X.ball_induced
    (DifferentialGeometry.Topology.sphereToClosedCell z)

end SmoothCutCapTransition

end DifferentialGeometry.Topology.ThreeManifold.Surgery.FiniteCap

end
end BallDiffeomorph
