module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Calculus.FDeriv.Pi
public import Mathlib.Analysis.Normed.Module.Ball.RadialEquiv
public import Mathlib.CategoryTheory.ComposableArrows.Basic
public import Mathlib.Data.Nat.Nth
public import Mathlib.Topology.Subpath
public import DifferentialGeometry.Topology.ThreeManifold.ConnectedSum.QuotientTransport
public import DifferentialGeometry.Topology.Manifold.SphereOrthogonalAction
public import DifferentialGeometry.Topology.ThreeManifold.SelfAttachment.Collar
public import DifferentialGeometry.Analysis.LinearAlgebra.FinrankIdentities

@[expose] public section

set_option autoImplicit false
noncomputable section
open Set Function
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.ThreeManifold.SelfAttachment

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  (c d c' d' : BallChart 3 (𝓡 3) M)
  (hcd : Disjoint (c.chart '' Metric.closedBall 0 2) (d.chart '' Metric.closedBall 0 2))
  (hcd' : Disjoint (c'.chart '' Metric.closedBall 0 2) (d'.chart '' Metric.closedBall 0 2))
  (B : (EuclideanSpace ℝ (Fin 3)) ≃ₗᵢ[ℝ] (EuclideanSpace ℝ (Fin 3)))
  (hc : ∀ x ∈ Metric.closedBall (0 : (EuclideanSpace ℝ (Fin 3))) 2, c'.chart x = c.chart (B x))
  (hd : ∀ x ∈ Metric.closedBall (0 : (EuclideanSpace ℝ (Fin 3))) 2, d'.chart x = d.chart (B x))

private theorem chart_ball_image_of_isometry
    (e e' : BallChart 3 (𝓡 3) M)
    (he : ∀ x ∈ Metric.closedBall (0 : (EuclideanSpace ℝ (Fin 3))) 2, e'.chart x = e.chart (B x)) :
    e'.chart '' Metric.ball 0 1 = e.chart '' Metric.ball 0 1 := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hx2 : x ∈ Metric.closedBall (0 : (EuclideanSpace ℝ (Fin 3))) 2 :=
      _root_.Metric.closedBall_subset_closedBall (by norm_num) (Metric.ball_subset_closedBall hx)
    exact ⟨B x, by simpa only [Metric.mem_ball, dist_zero_right, B.norm_map] using hx, (he x hx2).symm⟩
  · rintro ⟨x, hx, rfl⟩
    have hy : B.symm x ∈ Metric.ball (0 : (EuclideanSpace ℝ (Fin 3))) 1 := by
      simpa only [Metric.mem_ball, dist_zero_right, B.symm.norm_map] using hx
    refine ⟨B.symm x, hy, ?_⟩
    rw [he _ (_root_.Metric.closedBall_subset_closedBall (by norm_num) (Metric.ball_subset_closedBall hy)), B.apply_symm_apply]

def angularCoreHomeomorph : c'.DoublePunctured d' ≃ₜ c.DoublePunctured d :=
  Homeomorph.setCongr (by
    rw [chart_ball_image_of_isometry B c c' hc, chart_ball_image_of_isometry B d d' hd])

variable (a : Defs.Sphere (n := 3) ≃ₜ Defs.Sphere (n := 3))
  (ha : ∀ z : Defs.Sphere (n := 3),
    DifferentialGeometry.Topology.Manifold.SphereOrthogonalAction.sphereDiffeo (n := 2) B (a z) =
      a (DifferentialGeometry.Topology.Manifold.SphereOrthogonalAction.sphereDiffeo (n := 2) B z))

def homeomorphOfAngularTransport : Defs.Quotient c' d' hcd' a ≃ₜ Defs.Quotient c d hcd a := by
  let b := (DifferentialGeometry.Topology.Manifold.SphereOrthogonalAction.sphereDiffeo (n := 2) B).toHomeomorph
  apply adjunctionSpaceHomeomorphOfHomeomorph Defs.boundaryInclusion (Defs.attachingMap c' d' hcd' a)
    Defs.boundaryInclusion (Defs.attachingMap c d hcd a)
    ((Homeomorph.refl Bool).prodCongr b) (b.prodCongr (Homeomorph.refl (Icc (0 : ℝ) 1)))
    (angularCoreHomeomorph c d c' d' B hc hd)
  · rintro ⟨q, z⟩
    cases q <;> rfl
  · rintro ⟨q, z⟩
    cases q
    · apply Subtype.ext
      exact hc z (by rw [Metric.mem_closedBall, Metric.mem_sphere.mp z.property]; norm_num)
    · apply Subtype.ext
      change d'.chart (a z).val = d.chart (a (b z)).val
      rw [hd _ (by rw [Metric.mem_closedBall, Metric.mem_sphere.mp (a z).property]; norm_num)]
      exact congrArg d.chart (congrArg Subtype.val (ha z))

theorem homeomorphOfAngularTransport_core (x : c'.DoublePunctured d') :
    homeomorphOfAngularTransport c d c' d' hcd hcd' B hc hd a ha (Defs.coreInclusion c' d' hcd' a x) =
      Defs.coreInclusion c d hcd a (angularCoreHomeomorph c d c' d' B hc hd x) := rfl

theorem homeomorphOfAngularTransport_band (x : Defs.Band (n := 3)) :
    homeomorphOfAngularTransport c d c' d' hcd hcd' B hc hd a ha (Defs.bandInclusion c' d' hcd' a x) =
      Defs.bandInclusion c d hcd a (DifferentialGeometry.Topology.Manifold.SphereOrthogonalAction.sphereDiffeo (n := 2) B x.1, x.2) := rfl

private theorem angularCoreHomeomorph_firstRadial (z : Defs.Sphere (n := 3)) (r : ℝ) (hr : r ∈ Icc 1 2) :
    angularCoreHomeomorph c d c' d' B hc hd (c'.firstRadialMap d' hcd' z r hr) =
      c.firstRadialMap d hcd (DifferentialGeometry.Topology.Manifold.SphereOrthogonalAction.sphereDiffeo (n := 2) B z) r hr := by
  apply Subtype.ext
  change c'.chart (r • z.val) = c.chart (r • B z.val)
  rw [hc _ (by
    rw [Metric.mem_closedBall, dist_zero_right, BallChart.norm_radial z (by linarith [hr.1])]
    exact hr.2), map_smul]

def angularCollar (p : CollarDomain) : CollarDomain :=
  (DifferentialGeometry.Topology.Manifold.SphereOrthogonalAction.sphereDiffeo (n := 2) B p.1, p.2)

theorem homeomorphOfAngularTransport_lowerCollar (p : CollarDomain) :
    homeomorphOfAngularTransport c d c' d' hcd hcd' B hc hd a ha (lowerCollar c' d' hcd' a p) =
      lowerCollar c d hcd a (angularCollar B p) := by
  by_cases ht : p.2.val ≤ 0
  · rw [lowerCollar_of_nonpos c' d' hcd' a p ht,
      lowerCollar_of_nonpos c d hcd a (angularCollar B p) ht, homeomorphOfAngularTransport_core]
    exact congrArg (Defs.coreInclusion c d hcd a)
      (angularCoreHomeomorph_firstRadial c d c' d' hcd hcd' B hc hd p.1 (1 - p.2.val) _)
  · rw [lowerCollar_of_pos c' d' hcd' a p (not_le.mp ht),
      lowerCollar_of_pos c d hcd a (angularCollar B p) (not_le.mp ht), homeomorphOfAngularTransport_band]
    rfl

theorem homeomorphOfAngularTransport_upperCollar (p : CollarDomain) :
    homeomorphOfAngularTransport c d c' d' hcd hcd' B hc hd a ha (upperCollar c' d' hcd' a p) =
      upperCollar c d hcd a (angularCollar B p) := by
  by_cases ht : 0 ≤ p.2.val
  · rw [upperCollar_of_nonneg c' d' hcd' a p ht,
      upperCollar_of_nonneg c d hcd a (angularCollar B p) ht, homeomorphOfAngularTransport_core]
    apply congrArg (Defs.coreInclusion c d hcd a)
    apply Subtype.ext
    change d'.chart ((1 + p.2.val) • (a p.1).val) =
      d.chart ((1 + p.2.val) • (a (DifferentialGeometry.Topology.Manifold.SphereOrthogonalAction.sphereDiffeo (n := 2) B p.1)).val)
    rw [hd _ (by
      rw [Metric.mem_closedBall, dist_zero_right, BallChart.norm_radial (a p.1) (by linarith)]
      linarith [p.2.property.2]), map_smul]
    exact congrArg (fun z : Defs.Sphere (n := 3) => d.chart ((1 + p.2.val) • z.val)) (ha p.1)
  · rw [upperCollar_of_neg c' d' hcd' a p (not_le.mp ht),
      upperCollar_of_neg c d hcd a (angularCollar B p) (not_le.mp ht), homeomorphOfAngularTransport_band]
    rfl

end DifferentialGeometry.Topology.ThreeManifold.SelfAttachment
