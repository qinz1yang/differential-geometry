module

public import DifferentialGeometry.Topology.Connected.InvolutionSeparation
public import DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.Boundary
public import DifferentialGeometry.Topology.ThreeManifold.SphereBallAvoidingPoint
public import DifferentialGeometry.Topology.Covering.AntipodalSphereLift

@[expose] public section

noncomputable section

open Set Metric Manifold
open scoped Manifold ContDiff
open scoped EuclideanSpace

namespace DifferentialGeometry.Topology.ThreeManifold

abbrev AntipodalQuotientBall.AntipodalSphereBall.E3 := EuclideanSpace ℝ (Fin 3)
abbrev AntipodalQuotientBall.AntipodalSphereBall.E4 := EuclideanSpace ℝ (Fin 4)
abbrev AntipodalQuotientBall.AntipodalSphereBall.S2 := Metric.sphere (0 : AntipodalSphereBall.E3) 1
abbrev AntipodalQuotientBall.AntipodalSphereBall.S3 := Metric.sphere (0 : AntipodalSphereBall.E4) 1

theorem exists_ball_chart_disjoint_antipodal_of_sphere_embedding
    (e : AntipodalQuotientBall.AntipodalSphereBall.S2 → AntipodalQuotientBall.AntipodalSphereBall.S3) (he : IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ e)
    (hdisj : Disjoint (range e) (range (fun x => -(e x)))) :
    ∃ B : PartialDiffeomorph (𝓡 3) (𝓡 3) AntipodalQuotientBall.AntipodalSphereBall.E3 AntipodalQuotientBall.AntipodalSphereBall.S3 ∞,
      closedBall (0 : AntipodalQuotientBall.AntipodalSphereBall.E3) 1 ⊆ B.source ∧ B '' sphere (0 : AntipodalQuotientBall.AntipodalSphereBall.E3) 1 = range e ∧
      Disjoint (B '' closedBall (0 : AntipodalQuotientBall.AntipodalSphereBall.E3) 1)
        ((Neg.neg : AntipodalQuotientBall.AntipodalSphereBall.S3 → AntipodalQuotientBall.AntipodalSphereBall.S3) '' (B '' closedBall (0 : AntipodalQuotientBall.AntipodalSphereBall.E3) 1)) := by
  let z : AntipodalQuotientBall.AntipodalSphereBall.S2 := DifferentialGeometry.Topology.sphereTwoNorth
  let p : AntipodalQuotientBall.AntipodalSphereBall.S3 := -(e z)
  have hp : p ∉ range e := fun hx => hdisj.le_bot ⟨hx, z, rfl⟩
  obtain ⟨B, hB, hBs, hpB⟩ := exists_ball_chart_of_sphere_embedding_avoiding_point e he p hp
  let K := B '' closedBall (0 : AntipodalQuotientBall.AntipodalSphereBall.E3) 1
  have hK : IsCompact K := (isCompact_closedBall _ _).image_of_continuousOn
    (B.contMDiffOn_toFun.continuousOn.mono hB)
  have hfront : frontier K = range e := by
    have hh := B.image_frontier_of_isCompact (isCompact_closedBall (0 : AntipodalQuotientBall.AntipodalSphereBall.E3) 1) hB
    rw [frontier_closedBall _ one_ne_zero] at hh
    exact hh.symm.trans hBs
  let h := (DifferentialGeometry.Topology.Manifold.sphereAntipodalDiffeomorph
    (E := AntipodalQuotientBall.AntipodalSphereBall.E4) (n := 3)).toHomeomorph
  have hother : IsPreconnected (range (fun x => -(e x))) := by
    let : PreconnectedSpace AntipodalQuotientBall.AntipodalSphereBall.S2 := Subtype.preconnectedSpace
      (isPreconnected_sphere (Module.one_lt_rank_of_one_lt_finrank (by simp [AntipodalQuotientBall.AntipodalSphereBall.E3])) 0 1)
    exact (isPreconnected_range (h.continuous.comp he.contMDiff.continuous))
  have hcover : range (fun x => -(e x)) ⊆ interior K ∪ Kᶜ := by
    intro y hy
    have hf : y ∈ (frontier K)ᶜ := by
      rw [hfront]
      exact fun hx => hdisj.le_bot ⟨hx, hy⟩
    rwa [compl_frontier_eq_union_interior, hK.isClosed.isOpen_compl.interior_eq] at hf
  have hout : range (fun x => -(e x)) ⊆ Kᶜ := by
    rcases hother.subset_or_subset isOpen_interior hK.isClosed.isOpen_compl
      (disjoint_compl_right.mono_left interior_subset) hcover with hi | ho
    · exact False.elim (hpB (interior_subset (hi (mem_range_self z))))
    · exact ho
  have havoid : Disjoint K (h '' frontier K) := by
    rw [hfront]
    apply disjoint_left.mpr
    rintro y hy ⟨v, ⟨x, rfl⟩, rfl⟩
    exact hout (mem_range_self x) hy
  have hconn : IsPreconnected K := (convex_closedBall (0 : AntipodalQuotientBall.AntipodalSphereBall.E3) 1).isPreconnected.image
    B (B.contMDiffOn_toFun.continuousOn.mono hB)
  refine ⟨B, hB, hBs, ?_⟩
  exact DifferentialGeometry.Topology.disjoint_image_of_involutive_of_disjoint_image_frontier
    h (fun x => neg_neg x) hK.isClosed hconn (hfront.symm ▸ range_nonempty e) havoid

end DifferentialGeometry.Topology.ThreeManifold

namespace DifferentialGeometry.Topology.ThreeManifold

abbrev AntipodalQuotientBall.E3 := EuclideanSpace ℝ (Fin 3)
abbrev AntipodalQuotientBall.E4 := EuclideanSpace ℝ (Fin 4)
abbrev AntipodalQuotientBall.S2 := Metric.sphere (0 : AntipodalQuotientBall.E3) 1
abbrev AntipodalQuotientBall.S3 := Metric.sphere (0 : AntipodalQuotientBall.E4) 1

variable {M : Type*} [TopologicalSpace M] [ChartedSpace AntipodalQuotientBall.E3 M] [T2Space M]

theorem exists_ball_chart_of_antipodal_quotient_sphere_embedding
    (p : AntipodalQuotientBall.S3 → M) (hp : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ p)
    (honto : Function.Surjective p)
    (hfib : ∀ x y : AntipodalQuotientBall.S3, p x = p y ↔ x = y ∨ (x : AntipodalQuotientBall.E4) = -(y : AntipodalQuotientBall.E4))
    (e : AntipodalQuotientBall.S2 → M) (he : IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ e) :
    ∃ G : PartialDiffeomorph (𝓡 3) (𝓡 3) AntipodalQuotientBall.E3 M ∞,
      closedBall (0 : AntipodalQuotientBall.E3) 1 ⊆ G.source ∧ G '' sphere (0 : AntipodalQuotientBall.E3) 1 = range e := by
  obtain ⟨f, hf, hpf, _, hdisj, _⟩ :=
    DifferentialGeometry.Topology.exists_smooth_sphere_lift_disjoint_antipodal
      p hp honto hfib e he
  obtain ⟨B, hB, hBs, hBB⟩ := exists_ball_chart_disjoint_antipodal_of_sphere_embedding f hf hdisj
  let K := B '' closedBall (0 : AntipodalQuotientBall.E3) 1
  have hK : IsCompact K := (isCompact_closedBall _ _).image_of_continuousOn
    (B.contMDiffOn_toFun.continuousOn.mono hB)
  have hne : K.Nonempty := (nonempty_closedBall.mpr zero_le_one).image B
  have hinj : InjOn p K := by
    intro x hx y hy hxy
    rcases (hfib x y).mp hxy with h | h
    · exact h
    · have heq : x = -y := Subtype.ext h
      exact False.elim (hBB.le_bot ⟨hx, y, hy, heq.symm⟩)
  obtain ⟨P, hP, hPeq⟩ :=
    DifferentialGeometry.Topology.Manifold.LocalDiffeomorph.IsLocalDiffeomorphOn.exists_partialDiffeomorph_of_isCompact
      (show IsLocalDiffeomorphOn (𝓡 3) (𝓡 3) ∞ p K from fun x => hp x.val)
      hK hne hinj
  let G := B.trans P
  have hGs : closedBall (0 : AntipodalQuotientBall.E3) 1 ⊆ G.source := by
    intro x hx
    exact ⟨hB hx, hP (mem_image_of_mem B hx)⟩
  refine ⟨G, hGs, ?_⟩
  change (P ∘ B) '' sphere (0 : AntipodalQuotientBall.E3) 1 = range e
  rw [image_comp, hBs]
  change P.toFun '' range f = range e
  rw [hPeq, ← range_comp]
  exact congrArg range (funext hpf)

end DifferentialGeometry.Topology.ThreeManifold
