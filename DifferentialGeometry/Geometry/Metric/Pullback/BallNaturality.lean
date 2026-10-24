import Mathlib
import DifferentialGeometry.Geometry.Connection.ParallelTransport.Naturality.PullbackLocalIso
import DifferentialGeometry.Geometry.Curvature.Curve
import DifferentialGeometry.Geometry.Metric.Pullback.CurveNaturality

set_option autoImplicit false
noncomputable section
open DifferentialGeometry DifferentialGeometry.Geometry
open Set TopologicalSpace
open scoped Manifold ContDiff
namespace DifferentialGeometry.RicciFlow.LongTime

section Generic

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [T2Space N]

omit [T2Space N] in
theorem riemannianCurveSpeed_comp_localPull (G : SmoothRiemannianMetric (𝓡 3) N) {f : M → N}
    (hld : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ f) {β : ℝ → M} (s : ℝ)
    (hβ : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 3) β s) :
    riemannianCurveSpeed G (f ∘ β) s =
      riemannianCurveSpeed (localPullMetric (I := 𝓡 3) (J := 𝓡 3) G f hld) β s := by
  have hdf : MDifferentiableAt (𝓡 3) (𝓡 3) f (β s) :=
    (hld.contMDiff).mdifferentiableAt (by simp)
  unfold riemannianCurveSpeed
  rw [mfderiv_comp s hdf hβ, localPullMetric_inner]
  rfl

variable [BoundarylessManifold (𝓡 3) M] [BoundarylessManifold (𝓡 3) N]

theorem riemannianCurveCurvature_comp_localPull (G : SmoothRiemannianMetric (𝓡 3) N)
    {f : M → N} (hld : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ f) {β : ℝ → M}
    (hβ : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ β) (hi : ∀ s, mfderiv 𝓘(ℝ, ℝ) (𝓡 3) β s 1 ≠ 0) (s : ℝ) :
    mfderiv (𝓡 3) (𝓡 3) f (β s)
        (riemannianCurveCurvature (localPullMetric (I := 𝓡 3) (J := 𝓡 3) G f hld) β s) =
      riemannianCurveCurvature G (f ∘ β) s := by
  simpa using DifferentialGeometry.Geometry.riemannianCurveCurvature_comp_localPullMetric
    (E := EuclideanSpace ℝ (Fin 3)) (F := EuclideanSpace ℝ (Fin 3)) G hld hβ hi s

omit [T2Space N] [BoundarylessManifold (𝓡 3) N] [BoundarylessManifold (𝓡 3) M] in
theorem sqrt_curvature_comp_localPull (G : SmoothRiemannianMetric (𝓡 3) N)
    {f : M → N} (hld : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ f) {β : ℝ → M} (s : ℝ)
    (hκ : mfderiv (𝓡 3) (𝓡 3) f (β s)
        (riemannianCurveCurvature (localPullMetric (I := 𝓡 3) (J := 𝓡 3) G f hld) β s) =
      riemannianCurveCurvature G (f ∘ β) s) :
    Real.sqrt (G.inner ((f ∘ β) s) (riemannianCurveCurvature G (f ∘ β) s)
        (riemannianCurveCurvature G (f ∘ β) s)) =
      Real.sqrt ((localPullMetric (I := 𝓡 3) (J := 𝓡 3) G f hld).inner (β s)
        (riemannianCurveCurvature (localPullMetric (I := 𝓡 3) (J := 𝓡 3) G f hld) β s)
        (riemannianCurveCurvature (localPullMetric (I := 𝓡 3) (J := 𝓡 3) G f hld) β s)) := by
  rw [← hκ, localPullMetric_inner]
  rfl

end Generic

end DifferentialGeometry.RicciFlow.LongTime
