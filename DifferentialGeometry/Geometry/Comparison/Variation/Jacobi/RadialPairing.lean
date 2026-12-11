module

public import DifferentialGeometry.Geometry.Comparison.Variation.Jacobi.Orthogonality

public section

set_option autoImplicit false

noncomputable section

open Bundle Manifold Set
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.Comparison.Variation.Jacobi

open DifferentialGeometry.Geometry.Connection.ParallelTransport
open DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative.CovariantDerivativeAlong

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

theorem jacobi_radial_pairing
    (g : SmoothRiemannianMetric I M) (γ : ℝ → M)
    (J : ∀ t, TangentSpace I (γ t)) {w : TangentSpace I (γ 0)}
    {s : Set ℝ} (hs : Convex ℝ s)
    (hγ : ∀ t ∈ s, ContMDiffAt 𝓘(ℝ, ℝ) I 2 γ t)
    (hgeo : Geodesic.Equation.IsGeodesicOn g γ (interior s))
    (hJ : ∀ t ∈ s, MDifferentiableAt 𝓘(ℝ, ℝ) I.tangent
      (fun r => (TotalSpace.mk' E (γ r) (J r) : TangentBundle I M)) t)
    (hDJ : ∀ t ∈ s, MDifferentiableAt 𝓘(ℝ, ℝ) I.tangent
      (fun r => (TotalSpace.mk' E (γ r) (covDerivAlong g γ J r) :
        TangentBundle I M)) t)
    (hJac : ∀ t ∈ interior s, IsJacobiAt g γ J t)
    {t : ℝ} (h0 : 0 ∈ s) (ht : t ∈ s)
    (hJ0 : J 0 = 0) (hD0 : covDerivAlong g γ J 0 = w) :
    g.inner (γ t) (J t) (curveVelocity γ t) =
        t * g.inner (γ 0) w (curveVelocity γ 0) ∧
      g.inner (γ t) (covDerivAlong g γ J t) (curveVelocity γ t) =
        g.inner (γ 0) w (curveVelocity γ 0) := by
  have hlin := inner_curveVelocity_eq_add_mul_of_isJacobiAt g γ J hs hγ hgeo hJ hDJ hJac
    (a := 0) (t := t) h0 ht
  have hder := inner_covDerivAlong_curveVelocity_eq_of_isJacobiAt g γ J hs hγ hgeo hJ hDJ hJac
    (a := 0) (t := t) h0 ht
  refine ⟨?_, ?_⟩
  · simpa only [hJ0, hD0, map_zero, zero_apply, zero_add, sub_zero] using hlin
  · simpa only [hD0] using hder

end DifferentialGeometry.Geometry.Comparison.Variation.Jacobi
