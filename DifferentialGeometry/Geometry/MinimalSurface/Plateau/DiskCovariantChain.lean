module

public import DifferentialGeometry.Geometry.Connection.ParallelTransport.Construction.Existence
public import DifferentialGeometry.Geometry.Metric.SourceTangent
public import DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative.ChainRule
public import DifferentialGeometry.Geometry.MinimalSurface.Plateau.DiskDifferential

@[expose] public section

noncomputable section

open Set Function Bundle Manifold DifferentialGeometry Filter
open scoped Topology ContDiff Bundle Manifold

namespace DifferentialGeometry.Geometry

open DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong
open DifferentialGeometry.Geometry.Riemannian.AlongCurve
open DifferentialGeometry.Geometry.Connection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

theorem covDerivAlong_diskMapPartial
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {U : ℂ → M} {s : Set ℂ}
    (hs : IsOpen s) (hU : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ U s)
    {c v : ℝ → ℂ} {t : ℝ} (hc : DifferentiableAt ℝ c t)
    (hv : DifferentiableAt ℝ v t) (hz : c t ∈ s) :
    covDerivAlong g (U ∘ c) (fun r => diskMapPartial U (c r) (v r)) t =
      diskMapCovariantPartial g U (c t) (deriv c t) (v t) +
        diskMapPartial U (c t) (deriv v t) := by
  exact Connection.covDerivAlong_comp_apply (A := ℂ) g hs hU hc hv hz

theorem covDerivAlong_diskMapVelocity
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {U : ℂ → M} {s : Set ℂ}
    (hs : IsOpen s) (hU : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ U s)
    {c : ℝ → ℂ} (hc : ContDiff ℝ ∞ c) {t : ℝ} (hz : c t ∈ s) :
    covDerivAlong g (U ∘ c)
      (fun r => mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (U ∘ c) r (1 : ℝ)) t =
      diskMapCovariantPartial g U (c t) (deriv c t) (deriv c t) +
        diskMapPartial U (c t) (deriv (deriv c) t) := by
  have heq : ∀ᶠ r in 𝓝 t, mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (U ∘ c) r (1 : ℝ) =
      diskMapPartial U (c r) (deriv c r) := by
    filter_upwards [hc.continuous.continuousAt (hs.mem_nhds hz)] with r hr
    exact congrArg (fun p : TangentBundle 𝓘(ℝ, E) M => (p.2 : E))
      (tangent_velocity_comp (((hU _ hr).contMDiffAt (hs.mem_nhds hr)).mdifferentiableAt (by simp))
        (hc.differentiable (by simp) r))
  rw [DifferentialGeometry.Geometry.Riemannian.Variation.covDerivAlong_congr_of_eventuallyEq g (U ∘ c) heq]
  exact Connection.covDerivAlong_comp_apply (A := ℂ) g hs hU (hc.differentiable (by simp) t)
    ((contDiff_infty_iff_deriv.mp hc).2.differentiable (by simp) t) hz

end DifferentialGeometry.Geometry
