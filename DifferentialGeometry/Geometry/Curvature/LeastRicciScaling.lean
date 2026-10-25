import Mathlib.LinearAlgebra.Eigenspace.Basic
import DifferentialGeometry.Geometry.Curvature.Metric.Scaling
import DifferentialGeometry.Analysis.Spectral.FiniteDimensional.EigenpairTransport
import DifferentialGeometry.Geometry.Metric.Variation.ParabolicScaling

noncomputable section
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Analysis.Spectral DifferentialGeometry.Geometry.Curvature

namespace DifferentialGeometry.Geometry.Curvature

theorem least_ricci_eigenpair_of_scaleMetric
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
    [BoundarylessManifold I M]
    (g : SmoothRiemannianMetric I M) (c : ℝ) (hc : 0 < c) (x : M)
    (μ : ℝ) (w : TangentSpace I x)
    (hunit : (scaleMetric c hc g).inner x w w = 1)
    (heigen : ricciSharp (scaleMetric c hc g) x w = μ • w)
    (hmin : ∀ z, (scaleMetric c hc g).inner x z z = 1 →
      μ ≤ ricciTensor (scaleMetric c hc g) x z z)
    (hsimple : Module.End.eigenspace (ricciSharp (scaleMetric c hc g) x).toLinearMap μ =
      Submodule.span ℝ {w}) :
    let u := Real.sqrt c • w
    g.inner x u u = 1 ∧ ricciSharp g x u = (c * μ) • u ∧
      (∀ z, g.inner x z z = 1 → c * μ ≤ ricciTensor g x z z) ∧
      Module.End.eigenspace (ricciSharp g x).toLinearMap (c * μ) = Submodule.span ℝ {u} := by
  let e0 : TangentSpace I x ≃ₗ[ℝ] TangentSpace I x :=
    { toFun := fun v => (Real.sqrt c)⁻¹ • v
      invFun := fun v => Real.sqrt c • v
      left_inv := by
        intro v
        change Real.sqrt c • ((Real.sqrt c)⁻¹ • v) = v
        rw [smul_smul]
        rw [mul_inv_cancel₀ (ne_of_gt (Real.sqrt_pos.mpr hc)), one_smul]
      right_inv := by
        intro v
        change (Real.sqrt c)⁻¹ • (Real.sqrt c • v) = v
        rw [smul_smul]
        rw [inv_mul_cancel₀ (ne_of_gt (Real.sqrt_pos.mpr hc)), one_smul]
      map_add' := by
        intro v w
        rw [smul_add]
      map_smul' := by
        intro a v
        rw [smul_comm (Real.sqrt c)⁻¹ a v]
        rfl }
  have he : ∀ v w : TangentSpace I x,
      ((scaleMetric c hc g).inner x).toBilinForm (e0 v) (e0 w) =
        (g.inner x).toBilinForm v w := by
    intro v w
    simpa [e0] using scaleMetric_inner_inv_sqrt_smul c hc g x v w
  have hB : ∀ v : TangentSpace I x,
      ((ricciSharp (scaleMetric c hc g) x).toLinearMap) (e0 v) =
        e0 ((c⁻¹ : ℝ) • ((ricciSharp g x).toLinearMap) v) := by
    intro v
    change ricciSharp (scaleMetric c hc g) x ((Real.sqrt c)⁻¹ • v) =
      (Real.sqrt c)⁻¹ • (c⁻¹ • ricciSharp g x v)
    rw [RicciFlow.Perelman.KappaSolutions.ricciSharp_scaleMetric]
    change c⁻¹ • ricciSharp g x ((Real.sqrt c)⁻¹ • v) =
      (Real.sqrt c)⁻¹ • (c⁻¹ • ricciSharp g x v)
    rw [map_smul, smul_smul, smul_smul]
    congr 1
    rw [mul_comm]
  have h := leastEigenpair_map_linearIsometry_smul
    (V := TangentSpace I x) (W := TangentSpace I x)
    (A := (ricciSharp g x).toLinearMap) (c := c⁻¹) (inv_pos.mpr hc)
    e0 ((g.inner x).toBilinForm) ((scaleMetric c hc g).inner x).toBilinForm he
    ((ricciSharp (scaleMetric c hc g) x).toLinearMap) hB μ w (by simpa using hunit)
    heigen (by
      intro z hz
      change (scaleMetric c hc g).inner x z z = 1 at hz
      change μ ≤ (scaleMetric c hc g).inner x
        (ricciSharp (scaleMetric c hc g) x z) z
      rw [inner_ricciSharp]
      exact hmin z hz) hsimple
  obtain ⟨hunit', heigen', hmin', hsimple'⟩ := h
  dsimp only
  have hw' : e0.symm w = Real.sqrt c • w := rfl
  have hval : μ / c⁻¹ = c * μ := by
    field_simp
  refine ⟨?_, ?_, ?_, ?_⟩
  · rwa [hw'] at hunit'
  · rw [hw'] at heigen'
    rw [hval] at heigen'
    exact heigen'
  · intro z hz
    have hz' : ((g.inner x).toBilinForm) z z = 1 := by simpa using hz
    have hz'' := hmin' z hz'
    rw [hval] at hz''
    change c * μ ≤ (g.inner x).toBilinForm ((ricciSharp g x).toLinearMap z) z at hz''
    change c * μ ≤ g.inner x (ricciSharp g x z) z at hz''
    rwa [inner_ricciSharp] at hz''
  · rw [hval] at hsimple'
    rwa [hw'] at hsimple'

end DifferentialGeometry.Geometry.Curvature
