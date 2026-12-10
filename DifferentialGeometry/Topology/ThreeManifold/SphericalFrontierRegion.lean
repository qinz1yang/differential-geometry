module

public import DifferentialGeometry.Topology.Manifold.FiniteCollarBoundaryAtlas
public import DifferentialGeometry.Topology.Manifold.SmoothBicollar
public import DifferentialGeometry.Topology.Manifold.SmoothBoundaryAtlas.Inclusion
public import DifferentialGeometry.Topology.SphereSeparation.HalfSpaceClosure
public import DifferentialGeometry.Topology.ThreeManifold.EventData.Defs
public import Mathlib.Geometry.Manifold.Instances.Real
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import Mathlib.Geometry.Manifold.SmoothEmbedding
public import DifferentialGeometry.Geometry.Curvature.Bochner.Tensor.Basic
public import Mathlib.Analysis.Normed.Module.Connected
public import DifferentialGeometry.Analysis.Matrix.Continuity

public section

set_option autoImplicit false
noncomputable section
open Set Manifold
open DifferentialGeometry.Topology.Homotopy.LoopModel
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.ThreeManifold

universe u

theorem exists_chartedSpace_isManifold_of_sphericalFrontier
    {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
      [IsManifold DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ M] [T2Space M]
    {ι : Type u} [Finite ι] (e : ι → C(Sphere 2, M))
    (he : ∀ i, IsSmoothEmbedding (𝓡 2) DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ (e i))
    (hdisj : Pairwise fun i j => Disjoint (Set.range (e i)) (Set.range (e j)))
    {V : Set M} (hVc : IsCompact V)
    (hVreg : closure (interior V) = V)
    (hfront : frontier V = ⋃ i, Set.range (e i)) :
    ∃ c : ChartedSpace (EuclideanHalfSpace 3) V,
      letI := c
      IsManifold (𝓡∂ 3) ∞ V ∧
      IsSmoothEmbedding (𝓡∂ 3) DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ (Subtype.val : V → M) ∧
      Subtype.val '' (𝓡∂ 3).boundary V = ⋃ i, Set.range (e i) := by
  let : ConnectedSpace (Sphere 2) := isConnected_iff_connectedSpace.mp
    (isConnected_sphere (E := EuclideanSpace ℝ (Fin 3))
      (Module.one_lt_rank_of_one_lt_finrank (by simp)) (0 : EuclideanSpace ℝ (Fin 3))
      zero_le_one)
  let d (i : ι) : SmoothTwoSidedCollar (𝓡 2) DifferentialGeometry.Topology.Manifold.Background.ThreeModel (e i) :=
    Classical.choice (exists_smoothTwoSidedCollar_of_smoothSphereEmbedding (e i) (he i))
  let e' : ι → PartialDiffeomorph ((𝓡 2).prod 𝓘(ℝ)) DifferentialGeometry.Topology.Manifold.Background.ThreeModel (Sphere 2 × ℝ) M ∞ :=
    fun i => (d i).toPartialDiffeomorph
  have hzero : ∀ i q, (q, (0 : ℝ)) ∈ (e' i).source := by
    intro i q
    rw [(d i).toPartialDiffeomorph_source]
    exact ⟨mem_univ _, neg_lt_zero.mpr (d i).radius_pos, (d i).radius_pos⟩
  have hvalue (i : ι) (q : Sphere 2) : e' i (q, 0) = e i q := by
    let t : symmetricOpenInterval (d i).radius :=
      ⟨0, neg_lt_zero.mpr (d i).radius_pos, (d i).radius_pos⟩
    exact ((d i).toPartialDiffeomorph_apply (q, t)).trans ((d i).toFun_zero q)
  have hrange (i : ι) : Set.range (fun q => e' i (q, 0)) = Set.range (e i) := by
    apply congrArg Set.range
    funext q
    exact hvalue i q
  have hdisjoint : Pairwise (fun i j => Disjoint
      (Set.range (fun q => e' i (q, 0))) (Set.range (fun q => e' j (q, 0)))) := by
    intro i j hij
    rw [hrange i, hrange j]
    exact hdisj hij
  have hfrontier : frontier V ⊆ ⋃ i, Set.range (fun q => e' i (q, 0)) := by
    rw [hfront]
    intro x hx
    obtain ⟨i, hxi⟩ := Set.mem_iUnion.mp hx
    exact Set.mem_iUnion.mpr ⟨i, by rw [hrange i]; exact hxi⟩
  obtain ⟨C, hzeroC⟩ := exists_smoothBoundaryAtlas_of_finite_disjoint_collars
    e' hzero hdisjoint hVreg hfrontier
  let c : ChartedSpace (EuclideanHalfSpace 3) V := C.toChartedSpace
  refine ⟨c, C.isManifold, C.isSmoothEmbedding_subtype_val, ?_⟩
  rw [C.image_boundary_subtype_val hVc.isClosed hzeroC, hfront]

end DifferentialGeometry.Topology.ThreeManifold
