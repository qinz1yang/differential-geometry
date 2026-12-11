module

public import DifferentialGeometry.Topology.ThreeManifold.Surgery.CutCapTransitionSkeleton
public import DifferentialGeometry.Topology.Manifold.SmoothModelTransportSource
public import DifferentialGeometry.Topology.ThreeManifold.Surgery.FiniteCap.CutCoreIntrinsicBoundary
public import DifferentialGeometry.Topology.ThreeManifold.Surgery.FiniteCap.CutCoreSmoothEmbedding

@[expose] public section

set_option autoImplicit false
noncomputable section
open Set Function Manifold DifferentialGeometry.Geometry.Neck
open scoped Manifold ContDiff Topology
open DifferentialGeometry.Manifold

namespace DifferentialGeometry.Topology.ThreeManifold.Surgery

universe u

section TubeSystemSlots

variable {M : Type u} [TopologicalSpace M]

@[instance_reducible]
def _root_.DifferentialGeometry.Topology.ThreeManifold.TubeSystem.coreChartedSpace (T : TubeSystem M)
    [ChartedSpace EuclideanHalfSpaceProdModel T.core] :
    ChartedSpace (EuclideanHalfSpace 3) T.core :=
  euclideanHalfSpaceProdChartedSpace T.core

theorem _root_.DifferentialGeometry.Topology.ThreeManifold.TubeSystem.isManifold_core_of_euclideanHalfSpaceProd (T : TubeSystem M)
    [ChartedSpace EuclideanHalfSpaceProdModel T.core]
    [IsManifold ((𝓡 2).prod (𝓡∂ 1)) ∞ T.core] :
    letI := T.coreChartedSpace
    IsManifold (𝓡∂ 3) ∞ T.core :=
  euclideanHalfSpaceProd_isManifold T.core

theorem _root_.DifferentialGeometry.Topology.ThreeManifold.TubeSystem.isSmoothEmbedding_coreSubtype_of_euclideanHalfSpaceProd (T : TubeSystem M)
    [ChartedSpace EuclideanHalfSpaceProdModel T.core]
    [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace M]
    (h : IsSmoothEmbedding ((𝓡 2).prod (𝓡∂ 1)) (𝓡 3) ∞ (Subtype.val : T.core → M)) :
    letI := T.coreChartedSpace
    IsSmoothEmbedding (𝓡∂ 3) (𝓡 3) ∞ (Subtype.val : T.core → M) :=
  DifferentialGeometry.Manifold.isSmoothEmbedding_coreSubtype_of_euclideanHalfSpaceProd h

theorem _root_.DifferentialGeometry.Topology.ThreeManifold.TubeSystem.boundary_eq_iUnion_coreBoundarySphere_of_euclideanHalfSpaceProd (T : TubeSystem M)
    [ChartedSpace EuclideanHalfSpaceProdModel T.core]
    (h : ((𝓡 2).prod (𝓡∂ 1)).boundary T.core =
      ⋃ b : T.Boundary, Set.range (T.coreBoundarySphere b)) :
    letI := T.coreChartedSpace
    (𝓡∂ 3).boundary T.core = ⋃ b : T.Boundary, Set.range (T.coreBoundarySphere b) :=
  (euclideanHalfSpaceProd_boundary T.core).trans h

end TubeSystemSlots

section CutCoreWorld


variable {M : Type u} [TopologicalSpace M] [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace M]
  [IsManifold DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ M] [T2Space M]
variable {ι : Type u} [Finite ι] {precision : ι → ℝ}
variable (hdim : Module.finrank ℝ DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace = 3) (hδ : ∀ i, 0 < precision i)
variable (f : ∀ i : ι, bufferedCylinder (precision i) → M)
variable (hf : ∀ i, Topology.IsOpenEmbedding (f i))
variable (hdisj : Pairwise fun i j => Disjoint (range (f i)) (range (f j)))

theorem cutCore_isManifold_of_euclideanHalfSpaceProd
    (hs : ∀ i, IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ)) DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ (f i)) :
    letI : ChartedSpace EuclideanHalfSpaceProdModel (cutCore f) :=
      cutCoreBoundaryChartedSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel hdim hδ f hf hdisj
    IsManifold ((𝓡 2).prod (𝓡∂ 1)) ∞ (cutCore f) :=
  cutCore_isManifold DifferentialGeometry.Topology.Manifold.Background.ThreeModel hdim hδ f hf hdisj hs

theorem cutCore_isManifold_euclideanHalfSpace
    (hs : ∀ i, IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ)) DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ (f i)) :
    letI : ChartedSpace EuclideanHalfSpaceProdModel (cutCore f) :=
      cutCoreBoundaryChartedSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel hdim hδ f hf hdisj
    letI : IsManifold ((𝓡 2).prod (𝓡∂ 1)) ∞ (cutCore f) :=
      cutCore_isManifold DifferentialGeometry.Topology.Manifold.Background.ThreeModel hdim hδ f hf hdisj hs
    letI := euclideanHalfSpaceProdChartedSpace (cutCore f)
    IsManifold (𝓡∂ 3) ∞ (cutCore f) :=
  letI : ChartedSpace EuclideanHalfSpaceProdModel (cutCore f) :=
    cutCoreBoundaryChartedSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel hdim hδ f hf hdisj
  letI : IsManifold ((𝓡 2).prod (𝓡∂ 1)) ∞ (cutCore f) :=
    cutCore_isManifold DifferentialGeometry.Topology.Manifold.Background.ThreeModel hdim hδ f hf hdisj hs
  euclideanHalfSpaceProd_isManifold (cutCore f)

theorem cutCore_isSmoothEmbedding_subtypeVal_euclideanHalfSpace
    (hs : ∀ i, IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ)) DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ (f i)) :
    letI : ChartedSpace EuclideanHalfSpaceProdModel (cutCore f) :=
      cutCoreBoundaryChartedSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel hdim hδ f hf hdisj
    letI : IsManifold ((𝓡 2).prod (𝓡∂ 1)) ∞ (cutCore f) :=
      cutCore_isManifold DifferentialGeometry.Topology.Manifold.Background.ThreeModel hdim hδ f hf hdisj hs
    letI := euclideanHalfSpaceProdChartedSpace (cutCore f)
    IsSmoothEmbedding (𝓡∂ 3) DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ (Subtype.val : cutCore f → M) :=
  @DifferentialGeometry.Manifold.isSmoothEmbedding_coreSubtype_of_euclideanHalfSpaceProd M _ _
    (cutCore f)
    (cutCoreBoundaryChartedSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel hdim hδ f hf hdisj)
    (cutCore_ambientInclusion_isSmoothEmbedding DifferentialGeometry.Topology.Manifold.Background.ThreeModel hdim hδ f hf hdisj hs)

theorem cutCore_boundary_eq_iUnion_cuttingSphereAttachment_euclideanHalfSpace
    (hs : ∀ i, IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ)) DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ (f i)) :
    letI : ChartedSpace EuclideanHalfSpaceProdModel (cutCore f) :=
      cutCoreBoundaryChartedSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel hdim hδ f hf hdisj
    letI := euclideanHalfSpaceProdChartedSpace (cutCore f)
    (𝓡∂ 3).boundary (cutCore f) =
      ⋃ b : ι × Bool, Set.range (fun y : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2 =>
        cuttingSphereAttachment hδ f (fun i => (hf i).injective) hdisj ⟨b, y⟩) :=
  letI : ChartedSpace EuclideanHalfSpaceProdModel (cutCore f) :=
    cutCoreBoundaryChartedSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel hdim hδ f hf hdisj
  letI := euclideanHalfSpaceProdChartedSpace (cutCore f)
  (euclideanHalfSpaceProd_boundary (cutCore f)).trans
    ((cutCore_boundary_eq_cuttingSpheres DifferentialGeometry.Topology.Manifold.Background.ThreeModel hdim hδ f hf hdisj hs).trans (by
      ext x
      constructor
      · rintro ⟨⟨b, y⟩, rfl⟩
        exact Set.mem_iUnion.mpr ⟨b, Set.mem_range_self y⟩
      · intro hx
        obtain ⟨b, y, hy⟩ := Set.mem_iUnion.mp hx
        exact ⟨⟨b, y⟩, hy⟩))

end CutCoreWorld

section StandardNeck

private def sphereTwoPoint : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2 :=
  ⟨EuclideanSpace.single 0 1, by
    rw [Metric.mem_sphere, dist_eq_norm, sub_zero, PiLp.norm_single]
    norm_num⟩

theorem standardNeckTubeSystem_iUnion_range_coreBoundarySphere_nonempty :
    (⋃ b : standardNeckTubeSystem.Boundary,
      Set.range (standardNeckTubeSystem.coreBoundarySphere b)).Nonempty :=
  ⟨standardNeckTubeSystem.coreBoundarySphere (PUnit.unit, false) sphereTwoPoint,
    Set.mem_iUnion.mpr ⟨(PUnit.unit, false), Set.mem_range_self sphereTwoPoint⟩⟩

end StandardNeck

end DifferentialGeometry.Topology.ThreeManifold.Surgery
