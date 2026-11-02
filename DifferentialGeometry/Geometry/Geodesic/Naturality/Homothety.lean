import DifferentialGeometry.Geometry.Geodesic.Equation.Basic
import DifferentialGeometry.Geometry.Geodesic.Naturality.LocalIsometry.Geodesic
import DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative.CovariantDerivativeScaling
import DifferentialGeometry.Geometry.Metric.Scaling

set_option autoImplicit false

noncomputable section

open Bundle Filter Manifold Set TopologicalSpace
open DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.Riemannian.Geodesic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Module.Finite ℝ E] [NeZero (Module.finrank ℝ E)]
variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
  [Module.Finite ℝ G] [NeZero (Module.finrank ℝ G)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ G H'}
variable {X : Type*} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold J ∞ M]

omit [NeZero (Module.finrank ℝ E)] [NeZero (Module.finrank ℝ G)] in
theorem isGeodesic_map_of_pullbackMetric_eq_const_mul
    [I.Boundaryless] [J.Boundaryless] [T2Space X] [T2Space M]
    (F : X → M) (hF : IsLocalDiffeomorph I J ∞ F)
    (h : SmoothRiemannianMetric I X) (g : SmoothRiemannianMetric J M)
    {c : ℝ} (hc : 0 < c)
    (hmetric : ∀ (x : X) (v w : TangentSpace I x),
      g.inner (F x) (mfderiv I J F x v) (mfderiv I J F x w) =
        c * h.inner x v w)
    {γ : ℝ → X} (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ) (hgeo : IsGeodesic h γ) :
    IsGeodesic g (fun t : ℝ => F (γ (t / Real.sqrt c))) := by
  let h' : SmoothRiemannianMetric I X := scaleMetric c hc h
  have hpres : ∀ (x : X) (v w : TangentSpace I x),
      h'.inner x v w =
        g.inner (F x) (mfderiv I J F x v) (mfderiv I J F x w) := by
    intro x v w
    rw [scaleMetric_inner, hmetric]
  have hscale : IsGeodesic h' γ := by
    intro t
    apply (covDerivAlong_velocity_eq_zero_iff_hasGeodesicEquationAt h' γ t hγ).mp
    rw [covDerivAlong_scale]
    exact (covDerivAlong_velocity_eq_zero_iff_hasGeodesicEquationAt h γ t hγ).mpr
      (hgeo t)
  have hmap : IsGeodesic g (fun t : ℝ => F (γ t)) := by
    intro t
    exact geoEq_map_localIso h' g hF hpres γ t hγ.contMDiffAt (hscale t)
  intro t
  have hline : ∀ s : ℝ, (Real.sqrt c)⁻¹ * s + 0 = s / Real.sqrt c := by
    intro s
    ring
  have hstep := hasGeodesicEquationAt_comp_affine
    (g := g) (γ := fun s : ℝ => F (γ s))
    (c := (Real.sqrt c)⁻¹) (d := 0) (t := t)
    (by rw [hline t]; exact hmap (t / Real.sqrt c))
  have hfun : (fun s : ℝ => F (γ ((Real.sqrt c)⁻¹ * s + 0))) =
      (fun s : ℝ => F (γ (s / Real.sqrt c))) := by
    funext s
    rw [hline s]
  rw [hfun] at hstep
  exact hstep

end DifferentialGeometry.Geometry.Riemannian.Geodesic

end
