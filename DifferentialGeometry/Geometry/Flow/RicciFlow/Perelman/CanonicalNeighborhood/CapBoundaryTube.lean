module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHornGeometry.Defs
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.CapCollarDepth
public import DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.CylinderBoundary
public import DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.CapCylinder
public import DifferentialGeometry.Topology.OpenPartialHomeomorph.Images

public section

noncomputable section

open Set
open scoped Manifold ContDiff

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

open DifferentialGeometry.Topology.Homotopy.LoopModel

local notation "E3" => EuclideanSpace ℝ (Fin 3)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ M] [T2Space M]
  {D : Analysis.TimeInterval.RealTimeInterval} {S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M)}
  {eps t : ℝ} {x : M} {U : Set M}

theorem LocalCap.exists_boundary_diffeomorph_of_core_ball_chart
    (cap : LocalCap S D eps x t U)
    (A : PartialDiffeomorph DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ThreeSpace M ∞)
    (hA : Metric.closedBall (0 : ThreeSpace) 1 ⊆ A.source)
    (hcore : A '' Metric.closedBall (0 : ThreeSpace) 1 = cap.core.carrier) :
    ∃ e : Sphere 2 ≃ₘ⟮DifferentialGeometry.Geometry.Neck.SphereModel, DifferentialGeometry.Geometry.Neck.SphereModel⟯ Sphere 2,
      (∀ q, A (e q) = cap.tubeMap (q, 0)) ∧
      (∀ q, cap.tubeMap (e.symm q, 0) = A q) := by
  let _ : Fact (Module.finrank ℝ ThreeSpace = 2 + 1) := ⟨by simp [ThreeSpace]⟩
  apply DifferentialGeometry.Topology.Manifold.exists_sphere_diffeomorph_of_sphere_chart_and_cylinder_boundary
    A cap.tubeMap (Metric.sphere_subset_closedBall.trans hA)
    (fun q => cap.tube_domain ⟨mem_univ q, le_rfl, zero_le_one⟩)
  have hclosed : IsClosed (A '' Metric.closedBall (0 : ThreeSpace) 1) :=
    hcore.symm ▸ cap.core.compact.isClosed
  have hfront := A.toOpenPartialHomeomorph.image_frontier_of_subset_source hA
    Metric.isClosed_closedBall hclosed
  rw [frontier_closedBall _ one_ne_zero] at hfront
  change A '' Metric.sphere (0 : ThreeSpace) 1 =
    frontier (A '' Metric.closedBall (0 : ThreeSpace) 1) at hfront
  rw [hcore] at hfront
  rw [hfront, ← cap.inner_boundary]
  ext y
  constructor
  · rintro ⟨⟨q, a⟩, ha, rfl⟩
    have ha0 : a = 0 := ha.2
    exact ⟨q, by rw [ha0]⟩
  · rintro ⟨q, rfl⟩
    exact ⟨(q, 0), ⟨mem_univ q, rfl⟩, rfl⟩

theorem LocalCap.exists_ball_chart_eqOn_tube_neighborhood_of_core_ball_chart
    (cap : LocalCap S D eps x t U)
    (A : PartialDiffeomorph DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ThreeSpace M ∞)
    (hA : Metric.closedBall (0 : ThreeSpace) 1 ⊆ A.source)
    (hcore : A '' Metric.closedBall (0 : ThreeSpace) 1 = cap.core.carrier) :
    ∃ B : PartialDiffeomorph DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ThreeSpace M ∞,
      Metric.closedBall (0 : ThreeSpace) 1 ⊆ B.source ∧
      B '' Metric.closedBall (0 : ThreeSpace) 1 = U ∧
      ∃ F : ThreeSpace ≃ₘ⟮DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel, DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel⟯ ThreeSpace,
        F '' Metric.closedBall (0 : ThreeSpace) 1 = Metric.closedBall (0 : ThreeSpace) 1 ∧
        (∀ z ∈ Metric.closedBall (0 : ThreeSpace) 1, B ((1 / 2 : ℝ) • z) = A (F z)) ∧
        (∀ q : Sphere 2, ∀ a ∈ Icc (0 : ℝ) 1,
          B (((a + 1) / 2) • (q : ThreeSpace)) = cap.tubeMap (q, a)) ∧
        ∃ V : Set (Sphere 2 × ℝ), IsOpen V ∧ univ ×ˢ Icc (0 : ℝ) 1 ⊆ V ∧
          EqOn (fun q => B (((q.2 + 1) / 2) • (q.1 : ThreeSpace))) cap.tubeMap V := by
  have hboundary : A '' Metric.sphere (0 : ThreeSpace) 1 =
      range (fun q : Sphere 2 => cap.tubeMap (q, 0)) := by
    obtain ⟨η, hη, hηi⟩ := cap.exists_boundary_diffeomorph_of_core_ball_chart A hA hcore
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨η.symm ⟨z, hz⟩, hηi ⟨z, hz⟩⟩
    · rintro ⟨q, rfl⟩
      exact ⟨η q, (η q).property, hη q⟩
  obtain ⟨B, hBs, hBU, F, hF, hcoreMap, htubeMap, hneighborhood⟩ :=
    DifferentialGeometry.Topology.Manifold.exists_ball_chart_of_ball_and_cylinder_eqOn_neighborhoods A cap.tubeMap
      hA cap.tube_domain hboundary (fun q a ha hm =>
        (cap.tube_map_mem_core_iff ha).mp (hcore ▸ hm))
  refine ⟨B, hBs, ?_, F, hF, hcoreMap, htubeMap, hneighborhood⟩
  rw [hBU, hcore, cap.tube_eq, ← cap.union_eq]

theorem LocalCap.exists_ball_chart_of_core_ball_chart
    (cap : LocalCap S D eps x t U)
    (A : PartialDiffeomorph DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ThreeSpace M ∞)
    (hA : Metric.closedBall (0 : ThreeSpace) 1 ⊆ A.source)
    (hcore : A '' Metric.closedBall (0 : ThreeSpace) 1 = cap.core.carrier) :
    ∃ B : PartialDiffeomorph DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ThreeSpace M ∞,
      Metric.closedBall (0 : ThreeSpace) 1 ⊆ B.source ∧
      B '' Metric.closedBall (0 : ThreeSpace) 1 = U ∧
      ∃ F : ThreeSpace ≃ₘ⟮DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel, DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel⟯ ThreeSpace,
        F '' Metric.closedBall (0 : ThreeSpace) 1 = Metric.closedBall (0 : ThreeSpace) 1 ∧
        (∀ z ∈ Metric.closedBall (0 : ThreeSpace) 1, B ((1 / 2 : ℝ) • z) = A (F z)) ∧
        ∀ q : Sphere 2, ∀ a ∈ Icc (0 : ℝ) 1,
          B (((a + 1) / 2) • (q : ThreeSpace)) = cap.tubeMap (q, a) := by
  obtain ⟨B, hBs, hBU, F, hF, hcoreMap, htubeMap, _⟩ :=
    cap.exists_ball_chart_eqOn_tube_neighborhood_of_core_ball_chart A hA hcore
  exact ⟨B, hBs, hBU, F, hF, hcoreMap, htubeMap⟩

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
