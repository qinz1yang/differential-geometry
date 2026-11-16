module

public import DifferentialGeometry.Topology.Manifold.Background
public import DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.Boundary
public import DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.Opens
public import DifferentialGeometry.Topology.OpenPartialHomeomorph.Images
public import DifferentialGeometry.Topology.PuncturedConnected

@[expose] public section

noncomputable section

open Set
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.Neck

open DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.Topology.Manifold

universe u

abbrev _root_.DifferentialGeometry.Topology.Manifold.ThreeSpaceModel := ThreeModel

structure ProjectivePresentation
    (Z : Type*) [TopologicalSpace Z] [ChartedSpace ThreeSpace Z] where
  quotient : Sphere 3 → Z
  smooth : ContMDiff (𝓡 3) ThreeSpaceModel ∞ quotient
  onto : Function.Surjective quotient
  fibers : ∀ a b : Sphere 3,
    quotient a = quotient b ↔ a = b ∨ (a : EuclideanSpace ℝ (Fin 4)) = -(b : EuclideanSpace ℝ (Fin 4))
  local_diffeo : ∀ a, Function.Bijective (mfderiv (𝓡 3) ThreeSpaceModel quotient a)

variable {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]

inductive CapCore (X : Set M) : Type (u + 1)
  | ball (F : PartialDiffeomorph ThreeSpaceModel ThreeSpaceModel ThreeSpace M ∞)
      (contains : Metric.closedBall (0 : ThreeSpace) 1 ⊆ F.source)
      (image_eq : F '' Metric.closedBall (0 : ThreeSpace) 1 = X) : CapCore X
  | projective (Z : Type u) [TopologicalSpace Z] [ChartedSpace ThreeSpace Z]
      [IsManifold ThreeSpaceModel ∞ Z] [T2Space Z] [CompactSpace Z]
      (presentation : ProjectivePresentation Z)
      (ball : PartialDiffeomorph ThreeSpaceModel ThreeSpaceModel ThreeSpace Z ∞)
      (contains_ball : Metric.closedBall (0 : ThreeSpace) 2 ⊆ ball.source)
      (F : PartialDiffeomorph ThreeSpaceModel ThreeSpaceModel Z M ∞)
      (contains : (ball '' Metric.ball (0 : ThreeSpace) 1)ᶜ ⊆ F.source)
      (image_eq : F '' (ball '' Metric.ball (0 : ThreeSpace) 1)ᶜ = X) : CapCore X

theorem CapCore.isCompact_carrier {X : Set M} (c : CapCore X) : IsCompact X := by
  cases c with
  | ball F h hx =>
    rw [← hx]
    exact (isCompact_closedBall (0 : ThreeSpace) 1).image_of_continuousOn
      (F.contMDiffOn_toFun.continuousOn.mono h)
  | projective Z pr ball hb F hc hx =>
    rw [← hx]
    have hsub : Metric.ball (0 : ThreeSpace) 1 ⊆ ball.source :=
      ((Metric.ball_subset_closedBall :
          Metric.ball (0 : ThreeSpace) 1 ⊆ Metric.closedBall (0 : ThreeSpace) 1).trans
        (_root_.Metric.closedBall_subset_closedBall (by norm_num : (1 : ℝ) ≤ 2))).trans hb
    have hopen : IsOpen (ball '' Metric.ball (0 : ThreeSpace) 1) :=
      DifferentialGeometry.image_opens_isOpen ball
        (U := ⟨Metric.ball (0 : ThreeSpace) 1, Metric.isOpen_ball⟩) hsub
    exact (hopen.isClosed_compl.isCompact).image_of_continuousOn
      (F.contMDiffOn_toFun.continuousOn.mono hc)

open _root_.Metric in
theorem CapCore.closure_interior_carrier [T2Space M] {X : Set M} (cap : CapCore X) :
    closure (interior X) = X := by
  have hXclosed : IsClosed X := cap.isCompact_carrier.isClosed
  cases cap with
  | ball F hF hX =>
    rw [← hX] at hXclosed ⊢
    apply F.toOpenPartialHomeomorph.closure_interior_image_of_subset_source hF ?_ hXclosed
    rw [interior_closedBall _ one_ne_zero, closure_ball _ one_ne_zero]
  | projective Z pr b hb F hF hX =>
    have hb1 : closedBall (0 : ThreeSpace) 1 ⊆ b.source :=
      (_root_.Metric.closedBall_subset_closedBall (by norm_num : (1 : ℝ) ≤ 2)).trans hb
    have hbint : interior (b '' closedBall (0 : ThreeSpace) 1) =
        b '' Metric.ball (0 : ThreeSpace) 1 := by
      have h := b.toOpenPartialHomeomorph.image_interior_of_subset_source hb1
      change b '' interior (closedBall (0 : ThreeSpace) 1) =
        interior (b '' closedBall (0 : ThreeSpace) 1) at h
      rw [interior_closedBall _ one_ne_zero] at h
      exact h.symm
    have hbreg : closure (interior (b '' Metric.ball (0 : ThreeSpace) 1)ᶜ) =
        (b '' Metric.ball (0 : ThreeSpace) 1)ᶜ := by
      rw [interior_compl,
        DifferentialGeometry.Topology.Manifold.closure_image_ball_of_partialDiffeomorph b hb1,
        closure_compl, hbint]
    rw [← hX] at hXclosed ⊢
    exact F.toOpenPartialHomeomorph.closure_interior_image_of_subset_source hF hbreg hXclosed

theorem CapCore.nonempty_carrier {X : Set M} (c : CapCore X) : X.Nonempty := by
  cases c with
  | ball F h hx =>
    rw [← hx]
    exact Set.Nonempty.image F ⟨0, by simp⟩
  | projective Z pr ball hb F hc hx =>
    rw [← hx]
    have hsource : (EuclideanSpace.single 0 (2 : ℝ) : ThreeSpace) ∈ ball.source := by
      apply hb
      rw [Metric.mem_closedBall, dist_eq_norm]
      simp [PiLp.norm_single]
    have hdist : dist (EuclideanSpace.single 0 (2 : ℝ) : ThreeSpace) (0 : ThreeSpace) = 2 := by
      rw [dist_eq_norm]
      simp [PiLp.norm_single]
    have hnot : ball (EuclideanSpace.single 0 (2 : ℝ) : ThreeSpace) ∉
        ball '' Metric.ball (0 : ThreeSpace) 1 := by
      rintro ⟨y, hy, hzy⟩
      have hy1 : y ∈ Metric.closedBall (0 : ThreeSpace) 1 := Metric.ball_subset_closedBall hy
      have hy2 : y ∈ Metric.closedBall (0 : ThreeSpace) 2 :=
        _root_.Metric.closedBall_subset_closedBall (by norm_num : (1 : ℝ) ≤ 2) hy1
      have hys : y ∈ ball.source := hb hy2
      have hyz : y = (EuclideanSpace.single 0 (2 : ℝ) : ThreeSpace) := by
        calc y = ball.symm (ball y) := (ball.left_inv' hys).symm
          _ = ball.symm (ball (EuclideanSpace.single 0 (2 : ℝ) : ThreeSpace)) := by rw [hzy]
          _ = (EuclideanSpace.single 0 (2 : ℝ) : ThreeSpace) := ball.left_inv' hsource
      rw [hyz, Metric.mem_ball, hdist] at hy
      norm_num at hy
    exact ⟨F (ball (EuclideanSpace.single 0 (2 : ℝ) : ThreeSpace)), _,
      ⟨hnot, rfl⟩⟩

theorem CapCore.image_of_partialDiffeomorph
    {N : Type u} [TopologicalSpace N] [ChartedSpace ThreeSpace N]
    {X : Set M} (c : CapCore X) (e : PartialDiffeomorph ThreeSpaceModel ThreeSpaceModel M N ∞) (he : X ⊆ e.source) :
    Nonempty (CapCore (e '' X)) := by
  cases c with
  | ball F h hx =>
    rw [← hx]
    exact ⟨CapCore.ball (PartialDiffeomorph.trans F e)
      (fun y hy => ⟨h hy, he (hx ▸ ⟨y, hy, rfl⟩)⟩) (by rw [Set.image_image]; rfl)⟩
  | projective Z pr ball hb F hc hx =>
    rw [← hx]
    exact ⟨CapCore.projective Z pr ball hb (PartialDiffeomorph.trans F e)
      (fun y hy => ⟨hc hy, he (hx ▸ ⟨y, hy, rfl⟩)⟩) (by rw [Set.image_image]; rfl)⟩

theorem capCore_isConnected_image_closedBall
    (F : PartialDiffeomorph ThreeSpaceModel ThreeSpaceModel ThreeSpace M ∞)
    (h : Metric.closedBall (0 : ThreeSpace) 1 ⊆ F.source) :
    IsConnected (F '' Metric.closedBall (0 : ThreeSpace) 1) :=
  ((convex_closedBall (0 : ThreeSpace) 1).isConnected ⟨0, by simp⟩).image (F : ThreeSpace → M)
    (F.contMDiffOn_toFun.continuousOn.mono h)

theorem CapCore.isConnected_carrier {K : Set M} (cap : CapCore K) : IsConnected K := by
  cases cap with
  | ball F h hK =>
    rw [← hK]
    exact capCore_isConnected_image_closedBall F h
  | projective Z pr b hb F hF hK =>
    let _ : ConnectedSpace (Sphere 3) := isConnected_iff_connectedSpace.mp
      (isConnected_sphere (E := EuclideanSpace ℝ (Fin 4))
        (Module.one_lt_rank_of_one_lt_finrank (by simp)) 0 zero_le_one)
    let _ : ConnectedSpace Z := pr.onto.connectedSpace pr.smooth.continuous
    let _ : LocallyPathConnectedSpace Z := ChartedSpace.locallyPathConnectedSpace ThreeSpace Z
    have hb1 : Metric.closedBall (0 : ThreeSpace) 1 ⊆ b.source :=
      (_root_.Metric.closedBall_subset_closedBall (by norm_num : (1 : ℝ) ≤ 2)).trans hb
    have hconn := DifferentialGeometry.Topology.isPathConnected_compl_image_ball
      b.toOpenPartialHomeomorph
        (Module.one_lt_rank_of_one_lt_finrank (by simp [ThreeSpace])) hb1
    rw [← hK]
    exact hconn.isConnected.image F (F.contMDiffOn_toFun.continuousOn.mono hF)

end DifferentialGeometry.Geometry.Neck
