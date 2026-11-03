module

public import DifferentialGeometry.Geometry.Curvature.RoundCylinderPerturbation
public import DifferentialGeometry.Geometry.Metric.AxisOperatorPerturbation
public import DifferentialGeometry.Geometry.Metric.NormalizedAxisPerturbation

@[expose] public section

noncomputable section
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Metric

namespace DifferentialGeometry.Geometry.Curvature

private theorem roundCylinder_axis_model_algebra (z : EuclideanSpace ℝ (Fin 2) × ℝ) :
    ((((2 : ℝ) - 1) / 2) • z.1, (0 : ℝ)) =
      (1 / 2 : ℝ) • (z - z.2 • ((0 : EuclideanSpace ℝ (Fin 2)), (1 : ℝ))) := by
  apply Prod.ext
  · change (((2 : ℝ) - 1) / 2) • z.1 = (1 / 2 : ℝ) •
      (z.1 - z.2 • (0 : EuclideanSpace ℝ (Fin 2)))
    rw [show ((2 : ℝ) - 1) / 2 = 1 / 2 by norm_num, smul_zero, sub_zero]
  · change (0 : ℝ) = (1 / 2 : ℝ) * (z.2 - z.2 * 1)
    rw [mul_one, sub_self, mul_zero]

private theorem roundCylinder_axis_bound_coefficient (ε : ℝ) :
    4 * (1441 * ε + 4 * |(1 / 2 : ℝ)| * ε) = 5772 * ε := by
  rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  ring

private theorem roundCylinder_error_bound_transport {V : Type*} [Sub V]
    (q : V → ℝ) (a b c : V) (r s : ℝ) (hbc : b = c) (hrs : r = s)
    (h : q (a - b) ≤ r) : q (a - c) ≤ s := by
  subst c
  subst s
  exact h

theorem ricciSharp_roundCylinder_normalized_axis_bound
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Fact (Module.finrank ℝ E = 2 + 1)]
    (g : SmoothRiemannianMetric ((𝓡 2).prod 𝓘(ℝ)) (Metric.sphere (0 : E) 1 × ℝ))
    (x : Metric.sphere (0 : E) 1 × ℝ) (ε : ℝ) (hε : ε ≤ 1 / 2)
    (hsmall : ∀ k : ℕ, k ≤ 2 →
      metricDerivNorm k g (roundCylinderMetric (E := E) (n := 2))
        (roundCylinderMetric (E := E) (n := 2)) x ≤ ε) :
    let e : TangentSpace ((𝓡 2).prod 𝓘(ℝ)) x :=
      (Real.sqrt (g.inner x (cylinderAxis x) (cylinderAxis x)))⁻¹ • cylinderAxis x
    g.inner x e e = 1 ∧ ∀ z : TangentSpace ((𝓡 2).prod 𝓘(ℝ)) x,
      let d := ricciSharp g x z - (1 / 2 : ℝ) • (z - (g.inner x e z) • e)
      Real.sqrt (g.inner x d d) ≤ 5772 * ε * Real.sqrt (g.inner x z z) := by
  let IC := (𝓡 2).prod 𝓘(ℝ)
  let gS := scaleMetric 2 (by norm_num) (roundMetric (E := E) (n := 2))
  let gRef := roundCylinderMetric (E := E) (n := 2)
  let v : TangentSpace IC x := cylinderAxis x
  have haxis (z : TangentSpace IC x) : gRef.inner x v z = z.2 := by
    change (cylinderMetric gS).inner x (cylinderAxis x) z = z.2
    rw [cylinderMetric_inner]
    change gS.inner x.1 0 z.1 + (1 : ℝ) * z.2 = z.2
    rw [map_zero]
    change (0 : ℝ) + 1 * z.2 = z.2
    rw [zero_add, one_mul]
  have hv := haxis v
  have hmodel (z : TangentSpace IC x) :
      ricciSharp gRef x z = (1 / 2 : ℝ) • (z - (gRef.inner x v z) • v) := by
    rw [haxis z]
    refine (ricciSharp_roundCylinder (E := E) (n := 2) x z).trans ?_
    exact roundCylinder_axis_model_algebra z
  have hreference (z : TangentSpace IC x) :
      let d := ricciSharp g x z - (1 / 2 : ℝ) • (z - (gRef.inner x v z) • v)
      Real.sqrt (gRef.inner x d d) ≤ 1441 * ε * Real.sqrt (gRef.inner x z z) := by
    exact roundCylinder_error_bound_transport
      (fun w => Real.sqrt (gRef.inner x w w)) (ricciSharp g x z) _ _ _ _
      (hmodel z) rfl (ricciSharp_roundCylinder_difference_bound g x ε hε hsmall z)
  obtain ⟨heunit, heproj, _⟩ :=
    normalized_axis_for_perturbed_metric g gRef x ε hε (hsmall 0 (by norm_num)) v hv
  refine ⟨heunit, ?_⟩
  intro z
  dsimp only
  have h := axis_operator_error_for_perturbed_metric g gRef x ε (1441 * ε) (1 / 2)
    hε (hsmall 0 (by norm_num)) v hv (ricciSharp g x).toLinearMap hreference z
  apply roundCylinder_error_bound_transport
    (fun w => Real.sqrt (g.inner x w w)) (ricciSharp g x z) _ _ _ _ ?_ ?_ h
  · rw [heproj]
  · rw [roundCylinder_axis_bound_coefficient]

end DifferentialGeometry.Geometry.Curvature
