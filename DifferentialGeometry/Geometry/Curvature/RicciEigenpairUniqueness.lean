import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Identities.Ricci
import DifferentialGeometry.Analysis.LinearAlgebra.OrientedUnitLine
import DifferentialGeometry.Analysis.Spectral.RayleighMinimizer

noncomputable section
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Analysis.Spectral DifferentialGeometry.Geometry.Curvature

namespace DifferentialGeometry.Geometry.Curvature

theorem least_ricci_eigenpair_eq_or_eq_neg
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
    [BoundarylessManifold I M]
    (g : SmoothRiemannianMetric I M) (x : M)
    (μ ν : ℝ) (v w : TangentSpace I x)
    (hv : g.inner x v v = 1) (hw : g.inner x w w = 1)
    (hev : ricciSharp g x v = μ • v) (hew : ricciSharp g x w = ν • w)
    (hminv : ∀ z : TangentSpace I x, g.inner x z z = 1 → μ ≤ ricciTensor g x z z)
    (hminw : ∀ z : TangentSpace I x, g.inner x z z = 1 → ν ≤ ricciTensor g x z z)
    (hsimple : Module.End.eigenspace (ricciSharp g x).toLinearMap ν = Submodule.span ℝ {w}) :
    μ = ν ∧ (v = w ∨ v = -w) := by
  exact rayleigh_minimizer_eq_or_eq_neg (V := TangentSpace I x)
    ((ricciSharp g x).toLinearMap) ((g.inner x).toBilinForm)
    hv hw hev hew
    (fun z hz => by
      change g.inner x z z = 1 at hz
      change μ ≤ g.inner x (ricciSharp g x z) z
      rw [inner_ricciSharp]
      exact hminv z hz)
    (fun z hz => by
      change g.inner x z z = 1 at hz
      change ν ≤ g.inner x (ricciSharp g x z) z
      rw [inner_ricciSharp]
      exact hminw z hz)
    hsimple

theorem least_ricci_eigenpair_eq_of_positive_functional
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
    [BoundarylessManifold I M]
    (g : SmoothRiemannianMetric I M) (x : M) (ℓ : TangentSpace I x →ₗ[ℝ] ℝ)
    (μ ν : ℝ) (v w : TangentSpace I x)
    (hv : g.inner x v v = 1) (hw : g.inner x w w = 1)
    (hev : ricciSharp g x v = μ • v) (hew : ricciSharp g x w = ν • w)
    (hminv : ∀ z : TangentSpace I x, g.inner x z z = 1 → μ ≤ ricciTensor g x z z)
    (hminw : ∀ z : TangentSpace I x, g.inner x z z = 1 → ν ≤ ricciTensor g x z z)
    (hsimple : Module.End.eigenspace (ricciSharp g x).toLinearMap ν = Submodule.span ℝ {w})
    (hvpos : 0 < ℓ v) (hwpos : 0 < ℓ w) : μ = ν ∧ v = w := by
  obtain ⟨hμ, h | h⟩ :=
    rayleigh_minimizer_eq_or_eq_neg (V := TangentSpace I x)
      ((ricciSharp g x).toLinearMap) ((g.inner x).toBilinForm)
      hv hw hev hew
      (fun z hz => by
        change g.inner x z z = 1 at hz
        change μ ≤ g.inner x (ricciSharp g x z) z
        rw [inner_ricciSharp]
        exact hminv z hz)
      (fun z hz => by
        change g.inner x z z = 1 at hz
        change ν ≤ g.inner x (ricciSharp g x z) z
        rw [inner_ricciSharp]
        exact hminw z hz)
      hsimple
  · exact ⟨hμ, h⟩
  · rw [h, map_neg] at hvpos
    linarith

end DifferentialGeometry.Geometry.Curvature
