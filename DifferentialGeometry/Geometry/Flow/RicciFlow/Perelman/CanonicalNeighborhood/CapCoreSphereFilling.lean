module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHornGeometry
public import DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.BallSource
public import DifferentialGeometry.Topology.ThreeManifold.ProjectiveCapSphereFilling
public import DifferentialGeometry.Topology.ThreeManifold.SphereInsideBall

@[expose] public section

noncomputable section

open Set Metric Manifold
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

open DifferentialGeometry.RicciFlow.Surgery.Topology

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ThreeSpace M] [T2Space M]

theorem CapCore.exists_capCore_side_of_sphere_embedding
    {U : Set M} (cap : CapCore U)
    (e : Sphere 2 → M) (he : IsSmoothEmbedding SphereModel ThreeSpaceModel ∞ e)
    (hinside : range e ⊆ interior U) :
    ∃ K : Set M, Nonempty (CapCore K) ∧ IsCompact K ∧ closure (interior K) = K ∧
      frontier K = range e ∧ K ⊆ interior U := by
  cases cap with
  | ball C hC hcore =>
    have hCint : C '' Metric.ball (0 : ThreeSpace) 1 = interior U := by
      have h := C.toOpenPartialHomeomorph.image_interior_of_subset_source hC
      change C '' interior (closedBall (0 : ThreeSpace) 1) =
        interior (C '' closedBall (0 : ThreeSpace) 1) at h
      rw [interior_closedBall _ one_ne_zero, hcore] at h
      exact h
    obtain ⟨B, hB, hBs, hBin⟩ :=
      DifferentialGeometry.Topology.ThreeManifold.exists_ball_chart_inside_ball_of_sphere_embedding
        C hC e he (hinside.trans (le_of_eq hCint.symm))
    have hcompact : IsCompact (B '' closedBall (0 : ThreeSpace) 1) :=
      (isCompact_closedBall _ _).image_of_continuousOn (B.contMDiffOn_toFun.continuousOn.mono hB)
    refine ⟨B '' closedBall (0 : ThreeSpace) 1, ⟨CapCore.ball B hB rfl⟩, hcompact, ?_, ?_,
      hBin.trans (le_of_eq hCint)⟩
    · apply B.toOpenPartialHomeomorph.closure_interior_image_of_subset_source hB _ hcompact.isClosed
      rw [interior_closedBall _ one_ne_zero, closure_ball _ one_ne_zero]
    · rw [← B.image_frontier_of_isCompact (isCompact_closedBall _ _) hB,
        frontier_closedBall _ one_ne_zero, hBs]
  | projective Z pr C hC F hF hcore =>
    have hp : IsLocalDiffeomorph (𝓡 3) ThreeSpaceModel ∞ pr.quotient :=
      DifferentialGeometry.Topology.Manifold.isLocalDiffeomorph_of_injective_mfderiv
        pr.quotient pr.smooth (fun x => (pr.local_diffeo x).injective) rfl
    have hC1 : closedBall (0 : ThreeSpace) 1 ⊆ C.source :=
      (_root_.Metric.closedBall_subset_closedBall (show (1 : ℝ) ≤ 2 from one_le_two)).trans hC
    obtain ⟨K, B, hB, _, hmodel, hcompact, hreg, hfront, hsubset⟩ :=
      DifferentialGeometry.Topology.ThreeManifold.exists_compact_side_inside_projective_cap_of_sphere_embedding
        pr.quotient hp pr.onto pr.fibers C F hC1 hF e he
          (hinside.trans (le_of_eq (congrArg interior hcore.symm)))
    refine ⟨K, ?_, hcompact, hreg, hfront,
      hsubset.trans (le_of_eq (congrArg interior hcore))⟩
    rcases hmodel with ⟨hK, havoid⟩ | ⟨hK, havoid⟩
    · have hBF : B '' closedBall (0 : ThreeSpace) 1 ⊆ F.source := by
        intro x hx
        apply hF
        intro h
        exact havoid hx (image_mono ball_subset_closedBall h)
      let B' := B.trans F
      have hB' : closedBall (0 : ThreeSpace) 1 ⊆ B'.source :=
        fun x hx => ⟨hB hx, hBF (mem_image_of_mem B hx)⟩
      refine ⟨CapCore.ball B' hB' ?_⟩
      change (F ∘ B) '' closedBall (0 : ThreeSpace) 1 = K
      rw [Set.image_comp, ← hK]
    · obtain ⟨B', hB', _, hBo, _, _⟩ :=
        PartialDiffeomorph.exists_closedBall_subset_source_of_unit_closedBall B hB 2
      have hBF : (B' '' Metric.ball (0 : ThreeSpace) 1)ᶜ ⊆ F.source := by
        rw [hBo]
        intro x hx
        apply hF
        intro h
        exact havoid hx (image_mono ball_subset_closedBall h)
      refine ⟨CapCore.projective Z pr B' hB' F hBF ?_⟩
      rw [hBo, ← hK]

theorem CapCore.exists_compact_side_of_sphere_embedding
    {U : Set M} (cap : CapCore U)
    (e : Sphere 2 → M) (he : IsSmoothEmbedding SphereModel ThreeSpaceModel ∞ e)
    (hinside : range e ⊆ interior U) :
    ∃ K : Set M, IsCompact K ∧ closure (interior K) = K ∧
      frontier K = range e ∧ K ⊆ interior U := by
  obtain ⟨K, _, hcompact, hreg, hfront, hsubset⟩ :=
    cap.exists_capCore_side_of_sphere_embedding e he hinside
  exact ⟨K, hcompact, hreg, hfront, hsubset⟩

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
