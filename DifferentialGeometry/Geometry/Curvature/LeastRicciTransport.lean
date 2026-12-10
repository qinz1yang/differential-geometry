module

public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.Analysis.Convex.Cone.InnerDual
public import Mathlib.Analysis.Convex.Exposed
public import DifferentialGeometry.Geometry.Curvature.RicciPullback
public import DifferentialGeometry.Analysis.LinearAlgebra.EigenpairTransport

public section

noncomputable section
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Analysis.LinearAlgebra

namespace DifferentialGeometry.Geometry.Curvature

variable {E F H H' M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F H'}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N] [T2Space N]
  [BoundarylessManifold I M] [BoundarylessManifold J N]

theorem least_ricci_eigenpair_pullback
    (g : SmoothRiemannianMetric J N) (Φ : M ≃ₘ⟮I, J⟯ N)
    (x : M) (μ : ℝ) (w : TangentSpace I x)
    (hunit : (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross g Φ).inner x w w = 1)
    (heigen : ricciSharp (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross g Φ) x w = μ • w)
    (hmin : ∀ z, (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross g Φ).inner x z z = 1 →
      μ ≤ ricciTensor (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross g Φ) x z z)
    (hsimple : Module.End.eigenspace
      (ricciSharp (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross g Φ) x).toLinearMap μ =
        Submodule.span ℝ {w}) :
    let u := mfderiv I J Φ x w
    g.inner (Φ x) u u = 1 ∧ ricciSharp g (Φ x) u = μ • u ∧
      (∀ z, g.inner (Φ x) z z = 1 → μ ≤ ricciTensor g (Φ x) z z) ∧
      Module.End.eigenspace (ricciSharp g (Φ x)).toLinearMap μ = Submodule.span ℝ {u} := by
  let e0 : TangentSpace I x ≃ₗ[ℝ] TangentSpace J (Φ x) :=
    (Φ.mfderivToContinuousLinearEquiv (by decide : (∞ : WithTop ℕ∞) ≠ 0) x).toLinearEquiv
  have he0 (z : TangentSpace I x) : e0 z = mfderiv I J Φ x z :=
    congrArg (fun A : TangentSpace I x →L[ℝ] TangentSpace J (Φ x) ↦ A z)
      (Φ.mfderivToContinuousLinearEquiv_coe (by decide))
  let e : TangentSpace J (Φ x) ≃ₗ[ℝ] TangentSpace I x := e0.symm
  have he : ∀ v w : TangentSpace J (Φ x),
      ((DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross g Φ).inner x).toBilinForm (e v) (e w) =
        (g.inner (Φ x)).toBilinForm v w := by
    intro v w
    simp only [ContinuousLinearMap.toBilinForm_apply]
    rw [DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross_inner, ← he0 (e v), ← he0 (e w)]
    rw [e0.apply_symm_apply, e0.apply_symm_apply]
  have hB : ∀ v : TangentSpace J (Φ x),
      ((ricciSharp (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross g Φ) x).toLinearMap) (e v) =
        e ((1 : ℝ) • ((ricciSharp g (Φ x)).toLinearMap) v) := by
    intro v
    have h := ricciSharp_pullbackMetricCross g Φ x (e v)
    rw [← he0, ← he0] at h
    have h2 : e0 (e v) = v := by
      change e0 (e0.symm v) = v
      exact e0.apply_symm_apply v
    rw [h2] at h
    have h3 := congrArg e0.symm h
    rw [e0.symm_apply_apply] at h3
    simpa [e] using h3
  have h := leastEigenpair_map_linearIsometry_smul
    (V := TangentSpace J (Φ x)) (W := TangentSpace I x)
    (A := (ricciSharp g (Φ x)).toLinearMap) (c := 1) (by norm_num)
    e ((g.inner (Φ x)).toBilinForm) ((DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross g Φ).inner x).toBilinForm he
    ((ricciSharp (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross g Φ) x).toLinearMap) hB μ w (by simpa using hunit)
    heigen (by
      intro z hz
      change (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross g Φ).inner x z z = 1 at hz
      change μ ≤ (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross g Φ).inner x
        (ricciSharp (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross g Φ) x z) z
      rw [inner_ricciSharp]
      exact hmin z hz) hsimple
  obtain ⟨hunit', heigen', hmin', hsimple'⟩ := h
  dsimp only
  have hw' : e.symm w = mfderiv I J Φ x w := by
    change e0 w = mfderiv I J Φ x w
    exact he0 w
  refine ⟨?_, ?_, ?_, ?_⟩
  · change (g.inner (Φ x)).toBilinForm (e.symm w) (e.symm w) = 1 at hunit'
    rwa [hw'] at hunit'
  · change ((ricciSharp g (Φ x)).toLinearMap) (e.symm w) = (μ / 1) • e.symm w at heigen'
    rw [hw', div_one] at heigen'
    exact heigen'
  · intro z hz
    have hz' : ((g.inner (Φ x)).toBilinForm) z z = 1 := by simpa using hz
    have hz'' := hmin' z hz'
    rw [div_one] at hz''
    change μ ≤ (g.inner (Φ x)).toBilinForm ((ricciSharp g (Φ x)).toLinearMap z) z at hz''
    change μ ≤ g.inner (Φ x) (ricciSharp g (Φ x) z) z at hz''
    rwa [inner_ricciSharp] at hz''
  · rw [div_one] at hsimple'
    rwa [hw'] at hsimple'

end DifferentialGeometry.Geometry.Curvature
