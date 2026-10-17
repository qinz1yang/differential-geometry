import DifferentialGeometry.Geometry.Curvature.RoundCylinderRicciGap
import DifferentialGeometry.Geometry.Curvature.LeastRicciDirection
import DifferentialGeometry.Geometry.Metric.AxisOperatorPerturbation
import DifferentialGeometry.Geometry.Metric.NormalizedAxisPerturbation

open DifferentialGeometry.SmoothRiemannianMetric
  (abs_metric_inner_le_sqrt_metric_quadratic)

noncomputable section
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Analysis.Laplacian
open DifferentialGeometry.Geometry.Metric

namespace DifferentialGeometry.Geometry.Curvature

private theorem reference_length_bound_of_small_error
    {ε a b : ℝ} (hε : ε ≤ 1 / 2) (ha : 0 ≤ a)
    (hlen : Real.sqrt (1 - ε) * a ≤ b) (hb : b ≤ 46176 * ε) :
    a ≤ 92352 * ε := by
  have hhalf : 1 / 2 ≤ Real.sqrt (1 - ε) :=
    (Real.le_sqrt (by norm_num) (by linarith only [hε])).mpr
      (by nlinarith only [hε])
  have hmul := mul_le_mul_of_nonneg_right hhalf ha
  nlinarith only [hlen, hmul, hb]

private theorem axis_distance_bound_of_triangle
    {ε a b c : ℝ} (ht : a ≤ b + c) (hb : b ≤ 92352 * ε)
    (hc : c ≤ 2 * ε) : a ≤ 92354 * ε := by
  linarith only [ht, hb, hc]

private theorem axis_inner_pos_of_small_error
    {ε a : ℝ} (hε : ε < 1 / 200000) (hcs : |a - 1| ≤ 92354 * ε) :
    0 < a := by
  have hl := (abs_le.mp hcs).1
  linarith only [hl, hε]

private theorem axis_distance_bound_of_telescoping_triangle
    {V : Type*} [AddCommGroup V] {q : V → ℝ} {w e v : V} {ε : ℝ}
    (ht : q ((w - e) + (e - v)) ≤ q (w - e) + q (e - v))
    (hb : q (w - e) ≤ 92352 * ε) (hc : q (e - v) ≤ 2 * ε) :
    q (w - v) ≤ 92354 * ε := by
  rw [sub_add_sub_cancel] at ht
  exact axis_distance_bound_of_triangle ht hb hc

private theorem axis_inner_pos_of_unit_cauchy_schwarz
    {ε a b c d : ℝ} (hε : ε < 1 / 200000)
    (hcs : |b| ≤ Real.sqrt c * d) (hb : b = a - 1) (hc : c = 1)
    (hd : d ≤ 92354 * ε) : 0 < a := by
  rw [hb, hc, Real.sqrt_one, one_mul] at hcs
  exact axis_inner_pos_of_small_error hε (hcs.trans hd)

set_option backward.isDefEq.respectTransparency false in
theorem exists_least_ricci_direction_on_roundCylinder
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Fact (Module.finrank ℝ E = 2 + 1)]
    (g : SmoothRiemannianMetric ((𝓡 2).prod 𝓘(ℝ)) (Metric.sphere (0 : E) 1 × ℝ))
    (x : Metric.sphere (0 : E) 1 × ℝ) (ε : ℝ) (hε : ε < 1 / 200000)
    (hsmall : ∀ k : ℕ, k ≤ 2 →
      metricDerivNorm k g (roundCylinderMetric (E := E) (n := 2))
        (roundCylinderMetric (E := E) (n := 2)) x ≤ ε) :
    ∃ (μ : ℝ) (w : TangentSpace ((𝓡 2).prod 𝓘(ℝ)) x),
      g.inner x w w = 1 ∧ ricciSharp g x w = μ • w ∧
      (∀ z : TangentSpace ((𝓡 2).prod 𝓘(ℝ)) x,
        g.inner x z z = 1 → μ ≤ ricciTensor g x z z) ∧
      |μ| ≤ 5772 * ε ∧
      Module.End.eigenspace (ricciSharp g x).toLinearMap μ = Submodule.span ℝ {w} ∧
      0 < mvfderiv ((𝓡 2).prod 𝓘(ℝ)) Prod.snd x w ∧
      Real.sqrt ((roundCylinderMetric (E := E) (n := 2)).inner x
        (w - cylinderAxis x) (w - cylinderAxis x)) ≤ 92354 * ε := by
  letI : TopologicalSpace (Metric.sphere (0 : E) 1 × ℝ) := inferInstance
  letI : IsManifold ((𝓡 2).prod 𝓘(ℝ)) ∞ (Metric.sphere (0 : E) 1 × ℝ) := inferInstance
  letI : T2Space (Metric.sphere (0 : E) 1 × ℝ) := inferInstance
  letI : BoundarylessManifold ((𝓡 2).prod 𝓘(ℝ)) (Metric.sphere (0 : E) 1 × ℝ) := inferInstance
  let IC := (𝓡 2).prod 𝓘(ℝ)
  let gS := scaleMetric 2 (by norm_num) (roundMetric (E := E) (n := 2))
  let gRef := roundCylinderMetric (E := E) (n := 2)
  let v : TangentSpace IC x := cylinderAxis x
  have hv : gRef.inner x v v = 1 := cylinderMetric_axis_unit gS x
  have hεhalf : ε ≤ 1 / 2 := (le_of_lt hε).trans (by norm_num : (1 : ℝ) / 200000 ≤ 1 / 2)
  let e : TangentSpace IC x := (Real.sqrt (g.inner x v v))⁻¹ • v
  obtain ⟨heunit, _, heclose⟩ :=
    normalized_axis_for_perturbed_metric g gRef x ε hεhalf (hsmall 0 (Nat.zero_le 2)) v hv
  have hactual :=
    (ricciSharp_roundCylinder_normalized_axis_bound g x ε hεhalf hsmall).2
  obtain ⟨μ, w, hw, heig, hmin, hμ, _, hdist, hspace⟩ :=
    exists_least_ricci_direction_of_axis_error g x e heunit (1 / 2) (5772 * ε)
      (by norm_num) (by linarith only [hε]) hactual
  have hdist' : Real.sqrt (g.inner x (w - e) (w - e)) ≤ 46176 * ε :=
    hdist.trans_eq (by ring)
  have hrefdist : Real.sqrt (gRef.inner x (w - e) (w - e)) ≤ 92352 * ε :=
    reference_length_bound_of_small_error hεhalf
      (Real.sqrt_nonneg (gRef.inner x (w - e) (w - e)))
      (sqrt_inner_comparison_of_metric_difference g gRef x ε
        (hε.trans_le (by norm_num : (1 : ℝ) / 200000 ≤ 1))
        (hsmall 0 (Nat.zero_le 2)) (w - e)).1
      hdist'
  have hclose : Real.sqrt (gRef.inner x (w - v) (w - v)) ≤ 92354 * ε :=
    axis_distance_bound_of_telescoping_triangle
      (q := fun z : TangentSpace IC x => Real.sqrt (gRef.inner x z z))
      (sqrt_inner_add_le gRef x (w - e) (e - v)) hrefdist heclose
  have hpos : 0 < gRef.inner x v w :=
    axis_inner_pos_of_unit_cauchy_schwarz hε
      (abs_metric_inner_le_sqrt_metric_quadratic gRef x v (w - v))
      (by rw [map_sub (gRef.inner x v) w v, hv]) hv hclose
  refine ⟨μ, w, hw, heig, hmin, hμ, hspace, ?_, hclose⟩
  rw [← cylinderMetric_axis_inner gS x w]
  exact hpos

end DifferentialGeometry.Geometry.Curvature
