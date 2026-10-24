import DifferentialGeometry.Analysis.Calculus.LocalExtrema
import DifferentialGeometry.Geometry.Connection.Hessian.Scalar
import DifferentialGeometry.Geometry.Geodesic.Minimizing.MetricSegmentRegularity

set_option autoImplicit false

noncomputable section

open Manifold Filter Set
open scoped Manifold ContDiff Topology ENNReal
open DifferentialGeometry.Geometry.Connection

namespace DifferentialGeometry.Geometry.Boundary

theorem not_metric_segment_of_strictly_convex_boundary
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless] [instMetricSpace : MetricSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] [SigmaCompactSpace M] [T2Space M]
    (g : SmoothRiemannianMetric I M) (p : M) {u : M → ℝ}
    (hu : ContMDiff I 𝓘(ℝ) ∞ u) (hzero : u p = 0)
    (hmetric : ∀ x y : M, edist x y = riemannianEDistOf g x y)
    (hconv : ∀ v : TangentSpace I p, mfderiv I 𝓘(ℝ) u p v = 0 → v ≠ 0 →
      abstractHessian g u p v v < 0)
    {f : ℝ → M} {t R : ℝ} (hft : f t = p) (hR : 0 < R)
    (hmin : ∀ s ∈ Icc (-R) R, ∀ v ∈ Icc (-R) R,
      riemannianEDistOf g (f (t + s)) (f (t + v)) = ENNReal.ofReal |s - v|)
    (hdomain : ∀ s ∈ Icc (-R) R, 0 ≤ u (f (t + s))) : False := by
  subst p
  have hdist : ∀ s ∈ Icc (-R) R, ∀ v ∈ Icc (-R) R,
      dist (f (t + s)) (f (t + v)) = |s - v| := by
    intro s hs v hv
    rw [dist_edist, hmetric, hmin s hs v hv, ENNReal.toReal_ofReal (abs_nonneg _)]
  obtain ⟨hfsmooth, hgeo, hspeed⟩ :=
    DifferentialGeometry.Geometry.Riemannian.contMDiffAt_and_geodesicEquationAt_of_metric_segment
      (g := g) (hmetric := hmetric) (f := f) (t := t) (R := R) hR hdist
  have hlocal : IsLocalMin (u ∘ f) t := by
    filter_upwards [Metric.ball_mem_nhds t hR] with s hs
    have hst : s - t ∈ Icc (-R) R := by
      rw [Metric.mem_ball, Real.dist_eq] at hs
      exact ⟨(abs_lt.mp hs).1.le, (abs_lt.mp hs).2.le⟩
    have hnonneg := hdomain (s - t) hst
    rw [add_sub_cancel] at hnonneg
    have hvalue : (u ∘ f) t = 0 := by
      simp only [Function.comp_apply, hzero]
    rw [hvalue]
    exact hnonneg
  have hu2 : ContMDiffAt I 𝓘(ℝ, ℝ) 2 u (f t) := hu.contMDiffAt.of_le (by simp)
  have hf2 : ContMDiffAt 𝓘(ℝ) I 2 f t := hfsmooth.of_le (by simp)
  have hfmd : MDifferentiableAt 𝓘(ℝ) I f t := hfsmooth.mdifferentiableAt (by simp)
  have humd : MDifferentiableAt I 𝓘(ℝ) u (f t) := hu.contMDiffAt.mdifferentiableAt (by simp)
  have hcomp : HasMFDerivAt 𝓘(ℝ) 𝓘(ℝ) (u ∘ f) t
      ((mfderiv I 𝓘(ℝ) u (f t)).comp (mfderiv 𝓘(ℝ) I f t)) :=
    HasMFDerivAt.comp (x := t) humd.hasMFDerivAt hfmd.hasMFDerivAt
  have hderF : HasFDerivAt (u ∘ f)
      ((mfderiv I 𝓘(ℝ) u (f t)).comp (mfderiv 𝓘(ℝ) I f t)) t :=
    hcomp.hasFDerivAt
  have hder' : HasDerivAt (u ∘ f)
      ((mfderiv I 𝓘(ℝ) u (f t)).comp (mfderiv 𝓘(ℝ) I f t) 1) t :=
    hderF.comp_hasDerivAt t (hasDerivAt_id t)
  have hzero : ((mfderiv I 𝓘(ℝ) u (f t)).comp (mfderiv 𝓘(ℝ) I f t) 1) = 0 :=
    hlocal.hasDerivAt_eq_zero hder'
  have htangent : mfderiv I 𝓘(ℝ) u (f t) (mfderiv 𝓘(ℝ) I f t 1) = 0 := by
    simpa only [ContinuousLinearMap.comp_apply] using hzero
  have hvel : mfderiv 𝓘(ℝ) I f t 1 ≠ 0 := by
    intro hz
    have hspeed' : g.inner (f t) (mfderiv 𝓘(ℝ) I f t 1)
        (mfderiv 𝓘(ℝ) I f t 1) = 1 := hspeed
    rw [hz] at hspeed'
    simp at hspeed'
  have hH := abstractHessian_apply_velocity_of_hasGeodesicEquationAt g
    (f := u) (γ := f) (t := t) hu2 hf2
    BoundarylessManifold.isInteriorPoint hgeo
  dsimp only at hH
  have hsymm : (NormedSpace.fromTangentSpace (𝕜 := ℝ) (E := ℝ) (v := t)).symm (1 : ℝ) = 1 := by
    change (1 : ℝ) = 1
    rfl
  have hH' : abstractHessian g u (f t) (mfderiv 𝓘(ℝ) I f t 1)
      (mfderiv 𝓘(ℝ) I f t 1) = iteratedDeriv 2 (u ∘ f) t := by
    rw [hsymm] at hH
    exact hH
  have hsecond : deriv (deriv (u ∘ f)) t < 0 := by
    have hn := hconv (mfderiv 𝓘(ℝ) I f t 1) htangent hvel
    rw [hH'] at hn
    simpa only [iteratedDeriv_succ, iteratedDeriv_one, iteratedDeriv_zero] using hn
  have hcont : ContinuousAt (u ∘ f) t :=
    (hu.contMDiffAt (x := f t)).continuousAt.comp hfsmooth.continuousAt
  have hmax := hlocal.neg.deriv_deriv_nonpos hcont.neg
  have hinner : deriv (fun s => -(u ∘ f) s) = fun s => -deriv (u ∘ f) s := by
    funext s
    exact deriv.neg
  have houter : deriv (fun s => -deriv (u ∘ f) s) t =
      -deriv (deriv (u ∘ f)) t := deriv.neg
  rw [hinner, houter] at hmax
  linarith

end DifferentialGeometry.Geometry.Boundary
