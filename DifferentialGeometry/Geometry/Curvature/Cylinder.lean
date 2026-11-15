module

public import DifferentialGeometry.Geometry.Curvature.Line
public import DifferentialGeometry.Geometry.Curvature.Product
public import DifferentialGeometry.Geometry.Metric.Cylinder
public import DifferentialGeometry.Geometry.Neck.CylinderReferenceModel

@[expose] public section

noncomputable section
open scoped Manifold ContDiff EuclideanSpace
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

namespace DifferentialGeometry.Geometry.Curvature

theorem ricciTensor_cylinderMetric
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
    [BoundarylessManifold I M]
    (g : SmoothRiemannianMetric I M) (x : M × ℝ)
    (v w : TangentSpace (I.prod 𝓘(ℝ)) x) :
    ricciTensor (cylinderMetric g) x v w = ricciTensor g x.1 v.1 w.1 := by
  unfold cylinderMetric
  refine (ricciTensor_productMetric g _ x v w).trans ?_
  exact (congrArg (fun a : ℝ ↦ ricciTensor g x.1 v.1 w.1 + a)
    (ricciTensor_line_eq_zero _ x.2 v.2 w.2)).trans (add_zero _)

theorem ricciSharp_cylinderReferenceMetric {s : ℝ} (hs : s ≤ 0) (y : Neck.Cylinder)
    (v : TangentSpace Neck.CylinderModel y) :
    ricciSharp (Neck.cylinderReferenceMetric s) y v = ((2 * (1 - s))⁻¹ • v.1, (0 : ℝ)) := by
  have hmax : max (2 * (1 - s)) 1 = 2 * (1 - s) := max_eq_left (by linarith)
  have hc : 0 < 2 * (1 - s) := by linarith
  have hpos : (0 : ℝ) < max (2 * (1 - s)) 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let h := scaleMetric (I := SphereModel) (max (2 * (1 - s)) 1) hpos
    (roundMetric (E := EuclideanSpace ℝ (Fin 3)) (n := 2))
  let g := Neck.cylinderReferenceMetric s
  apply DifferentialGeometry.Geometry.Connection.SmoothRiemannianMetric.eq_of_inner_eq g
  intro w
  rw [inner_ricciSharp]
  have hric : ricciTensor g y v w = (((2 : ℕ) : ℝ) - 1) *
      (roundMetric (E := EuclideanSpace ℝ (Fin 3)) (n := 2)).inner y.1 v.1 w.1 :=
    (ricciTensor_cylinderMetric h y v w).trans
      ((ricciTensor_scaleMetric _ hpos _ y.1 v.1 w.1).trans
        (roundMetric_ricciTensor y.1 v.1 w.1))
  rw [hric]
  have hi := cylinderMetric_inner h y (((2 * (1 - s))⁻¹ • v.1, (0 : ℝ))) w
  change _ = (cylinderMetric h).inner y (((2 * (1 - s))⁻¹ • v.1, (0 : ℝ))) w
  rw [hi]
  change (((2 : ℕ) : ℝ) - 1) *
      (roundMetric (E := EuclideanSpace ℝ (Fin 3)) (n := 2)).inner y.1 v.1 w.1 =
    max (2 * (1 - s)) 1 * (roundMetric (E := EuclideanSpace ℝ (Fin 3)) (n := 2)).inner y.1
      ((2 * (1 - s))⁻¹ • v.1) w.1 + 0 * w.2
  have hsmul := congrArg (fun L : TangentSpace SphereModel y.1 →L[ℝ] ℝ => L w.1)
    (((roundMetric (E := EuclideanSpace ℝ (Fin 3)) (n := 2)).inner y.1).map_smul
      (2 * (1 - s))⁻¹ v.1)
  change (roundMetric (E := EuclideanSpace ℝ (Fin 3)) (n := 2)).inner y.1
      ((2 * (1 - s))⁻¹ • v.1) w.1 =
    (2 * (1 - s))⁻¹ * (roundMetric (E := EuclideanSpace ℝ (Fin 3)) (n := 2)).inner y.1 v.1 w.1
    at hsmul
  rw [hsmul, hmax, ← mul_assoc, mul_inv_cancel₀ hc.ne']
  push_cast
  ring

end DifferentialGeometry.Geometry.Curvature
