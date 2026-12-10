module

public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import DifferentialGeometry.Geometry.Curvature.Metric.Scaling
public import DifferentialGeometry.Geometry.Curvature.RicciRestriction
public import DifferentialGeometry.Geometry.Metric.Convergence.Naturality.PullbackCross
public import DifferentialGeometry.Geometry.Curvature.Naturality.Pullback.LocalCross
public import DifferentialGeometry.Topology.Manifold.Background
public import DifferentialGeometry.Topology.Manifold.LocalDiffeomorph.OpenCodRestrict

public section

noncomputable section
open Filter
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.Geometry.Metric.Convergence.Naturality
open DifferentialGeometry.Topology.Manifold.Background

namespace DifferentialGeometry.Geometry.Curvature

theorem metricScalarAt_restrictOpenOfSubset {M : Type*} [TopologicalSpace M]
    [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace M] [IsManifold ThreeModel ∞ M] [T2Space M]
    {U V : TopologicalSpace.Opens M} (hUV : U ≤ V) (g : SmoothRiemannianMetric ThreeModel V)
    (x : U) :
    metricScalarAt (g.restrictOpenOfSubset hUV) x =
      metricScalarAt g (TopologicalSpace.Opens.inclusion hUV x) := by
  have hinc : IsLocalDiffeomorph ThreeModel ThreeModel ∞ (TopologicalSpace.Opens.inclusion hUV) :=
    fun y => isLocalDiffeomorphAt_subtypeCodRestrict
      (fun z : U => hUV z.property)
      (isLocalDiffeomorph_subtype_val U y)
  have heq : g.restrictOpenOfSubset hUV =
      localPullMetric g (TopologicalSpace.Opens.inclusion hUV) hinc := by
    apply SmoothRiemannianMetric.ext_inner
    intro y v w
    rw [localPullMetric_inner, mfderiv_opens_incl]
    rfl
  rw [heq, metricScalarAt_localPull]

theorem metricScalarAt_eq_of_eventuallyEq {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {X : Type*} [TopologicalSpace X]
    [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] [T3Space X]
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) X)
    {U : TopologicalSpace.Opens X} (G : SmoothRiemannianMetric 𝓘(ℝ, E) U) {y : U}
    (hloc : ∀ᶠ y' : U in 𝓝 y, G.inner y' = (g.restrictOpen U).inner y') :
    metricScalarAt G y = metricScalarAt g (y : X) := by
  obtain ⟨V, hVsub, hVo, hyV⟩ := mem_nhds_iff.mp hloc
  let V' : TopologicalSpace.Opens U := ⟨V, hVo⟩
  have hres : G.restrictOpen V' = (g.restrictOpen U).restrictOpen V' := by
    apply SmoothRiemannianMetric.ext_inner
    intro x v w
    rw [SmoothRiemannianMetric.restrictOpen_inner, SmoothRiemannianMetric.restrictOpen_inner]
    have h := hVsub x.2
    exact congrArg (fun B => B v w) h
  have h1 := DifferentialGeometry.Geometry.Curvature.RicciRestriction.metricScalarAt_restrictOpen G V'
    ⟨y, hyV⟩
  have h2 := DifferentialGeometry.Geometry.Curvature.RicciRestriction.metricScalarAt_restrictOpen
    (g.restrictOpen U) V' ⟨y, hyV⟩
  have h3 := DifferentialGeometry.Geometry.Curvature.RicciRestriction.metricScalarAt_restrictOpen g U y
  rw [hres] at h1
  exact h1.symm.trans (h2.trans h3)

variable {E F H H' M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F H'}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [BoundarylessManifold I M]
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N] [T2Space N]
  [BoundarylessManifold J N]

theorem metricScalarAt_pullback_scaleMetricCross
    (g : SmoothRiemannianMetric J N) (Φ : M ≃ₘ⟮I, J⟯ N)
    (c : ℝ) (hc : 0 < c) (x : M) :
    metricScalarAt (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (scaleMetric c hc g) Φ) x =
      metricScalarAt g (Φ x) / c := by
  let : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  let : CompleteSpace F := FiniteDimensional.completeSpace ℝ F
  let e := Φ.mfderivToContinuousLinearEquiv (by decide : (∞ : WithTop ℕ∞) ≠ 0) x
  have hdim : Module.finrank ℝ E = Module.finrank ℝ F := e.toLinearEquiv.finrank_eq
  let : NeZero (Module.finrank ℝ F) := ⟨by rw [← hdim]; exact NeZero.ne _⟩
  rw [metricScalar_cross, metricScalarAt_scaleMetric, div_eq_mul_inv, mul_comm]

theorem metricScalarAt_pullback_scaleMetric_restrictOpenCross [SigmaCompactSpace M]
    (g : SmoothRiemannianMetric J N) (V : TopologicalSpace.Opens N)
    (Φ : M ≃ₘ⟮I, J⟯ V) (c : ℝ) (hc : 0 < c) (x : M) :
    metricScalarAt
        (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (scaleMetric c hc (g.restrictOpen V)) Φ) x =
      metricScalarAt g (Φ x : N) / c := by
  let : CompleteSpace F := FiniteDimensional.completeSpace ℝ F
  have hrange : Set.range Φ = Set.univ := Φ.surjective.range_eq
  let : SigmaCompactSpace V := isSigmaCompact_univ_iff.mp
    (hrange ▸ isSigmaCompact_range Φ.continuous)
  rw [metricScalarAt_pullback_scaleMetricCross, RicciRestriction.metricScalarAt_restrictOpen]

end DifferentialGeometry.Geometry.Curvature
