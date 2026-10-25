import Mathlib.Topology.Sequences
import DifferentialGeometry.Geometry.Curvature.RoundCylinder
import DifferentialGeometry.Geometry.Flow.RicciFlow.Extension.Regularity
import DifferentialGeometry.Analysis.TimeInterval
import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Ricci.Basic
import DifferentialGeometry.Geometry.Curvature.Cylinder
import DifferentialGeometry.Geometry.Curvature.DimensionOne.Flat
import DifferentialGeometry.Geometry.Curvature.Metric.Defs
import DifferentialGeometry.Geometry.Curvature.Metric.Scaling
import DifferentialGeometry.Geometry.Curvature.Product
import DifferentialGeometry.Geometry.Curvature.RoundSphere
import DifferentialGeometry.Geometry.Flow.RicciFlow.Solution.Basic
import DifferentialGeometry.Geometry.Metric.Basic
import DifferentialGeometry.Geometry.Metric.Completeness
import DifferentialGeometry.Geometry.Metric.Coordinates.ChartGram
import DifferentialGeometry.Geometry.Metric.Cylinder
import DifferentialGeometry.Geometry.Metric.Distance.Basic
import DifferentialGeometry.Geometry.Metric.RoundCylinder
import DifferentialGeometry.Geometry.Metric.Scaling
import DifferentialGeometry.Geometry.Metric.Sphere.Round.Metric
import DifferentialGeometry.Geometry.Metric.Completeness.Cylinder

set_option autoImplicit false
noncomputable section
open Set Filter Bundle Manifold MeasureTheory
open scoped Manifold ContDiff Topology ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Integral.Measure
open DifferentialGeometry.RicciFlow
open DifferentialGeometry.Geometry.Metric DifferentialGeometry.Geometry.Curvature

namespace DifferentialGeometry.RicciFlow

section Completeness

variable {V H M : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V] [TopologicalSpace H] {I : ModelWithCorners ℝ V H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

private theorem cylinder_height_edist_le (g : SmoothRiemannianMetric I M)
    (x y : M × ℝ) :
    edist x.2 y.2 ≤ riemannianEDistOf (cylinderMetric g) x y :=
  DifferentialGeometry.Geometry.Metric.edist_snd_le_riemannianEDist_cylinderMetric g x y

variable [CompactSpace M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem cylinder_complete_of_compact (g : SmoothRiemannianMetric I M) :
    RiemannianMetricComplete (cylinderMetric g) :=
  RiemannianMetricComplete.cylinderMetric_of_compact g

end Completeness

section ShrinkingCylinder

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Fact (Module.finrank ℝ E = 2 + 1)]

private local instance : FiniteDimensional ℝ E :=
  FiniteDimensional.of_fact_finrank_eq_succ 2

def sphereScale (t : ℝ) : ℝ := if t < 1 then 2 * (1 - t) else 2

theorem sphereScale_pos (t : ℝ) : 0 < sphereScale t := by
  unfold sphereScale
  split_ifs with ht
  · exact mul_pos (by norm_num) (sub_pos.mpr ht)
  · norm_num

def shrinkingCylinderMetric (t : ℝ) :
    SmoothRiemannianMetric ((𝓡 2).prod 𝓘(ℝ)) (Metric.sphere (0 : E) 1 × ℝ) :=
  cylinderMetric (scaleMetric (sphereScale t) (sphereScale_pos t)
    (roundMetric (E := E) (n := 2)))

theorem shrinkingCylinderMetric_inner {t : ℝ} (ht : t < 1)
    (x : Metric.sphere (0 : E) 1 × ℝ)
    (v w : TangentSpace ((𝓡 2).prod 𝓘(ℝ)) x) :
    (shrinkingCylinderMetric (E := E) t).inner x v w =
      2 * (1 - t) * (roundMetric (E := E) (n := 2)).inner x.1 v.1 w.1 + v.2 * w.2 := by
  rw [shrinkingCylinderMetric, cylinderMetric_inner]
  have h := scaleMetric_inner (sphereScale t) (sphereScale_pos t)
    (roundMetric (E := E) (n := 2)) x.1
    (v.1 : TangentSpace (𝓡 2) x.1) (w.1 : TangentSpace (𝓡 2) x.1)
  calc
    _ = sphereScale t * (roundMetric (E := E) (n := 2)).inner x.1 v.1 w.1 +
        v.2 * w.2 := congrArg (fun a : ℝ => a + v.2 * w.2) h
    _ = _ := by rw [sphereScale, ite_eq_left ht]

@[simp] theorem shrinkingCylinderMetric_zero :
    shrinkingCylinderMetric (E := E) 0 = roundCylinderMetric (E := E) (n := 2) := by
  simp only [shrinkingCylinderMetric, sphereScale, show (0 : ℝ) < 1 by norm_num,
    ite_true, sub_zero, mul_one, roundCylinderMetric]

theorem ricciTensor_shrinkingCylinderMetric (t : ℝ)
    (x : Metric.sphere (0 : E) 1 × ℝ)
    (v w : TangentSpace ((𝓡 2).prod 𝓘(ℝ)) x) :
    ricciTensor (shrinkingCylinderMetric (E := E) t) x v w =
      (roundMetric (E := E) (n := 2)).inner x.1 v.1 w.1 := by
  unfold shrinkingCylinderMetric
  exact (ricciTensor_cylinderMetric _ x v w).trans
    ((ricciTensor_scaleMetric (sphereScale t) (sphereScale_pos t)
      (roundMetric (E := E) (n := 2)) x.1 v.1 w.1).trans
        (by
          have h := ricciTensor_roundSphere (n := 2) x.1 v.1 w.1
          norm_num at h ⊢
          exact h))

theorem shrinkingCylinderMetric_hasDerivAt {t : ℝ} (ht : t < 1)
    (x : Metric.sphere (0 : E) 1 × ℝ)
    (v w : TangentSpace ((𝓡 2).prod 𝓘(ℝ)) x) :
    HasDerivAt (fun s : ℝ => (shrinkingCylinderMetric (E := E) s).inner x v w)
      (-2 * ricciTensor (shrinkingCylinderMetric (E := E) t) x v w) t := by
  let a : ℝ := (roundMetric (E := E) (n := 2)).inner x.1 v.1 w.1
  have h : HasDerivAt (fun s : ℝ => 2 * (1 - s) * a + v.2 * w.2) (-2 * a) t := by
    have hbase := (((hasDerivAt_const t (1 : ℝ)).sub
      (hasDerivAt_id t)).const_mul 2).mul_const a
    have hsum := hbase.add_const (v.2 * w.2)
    simp only [Pi.sub_apply, zero_sub, mul_neg, mul_one, neg_mul, id_eq] at hsum
    rw [neg_mul]
    exact hsum
  rw [ricciTensor_shrinkingCylinderMetric]
  apply h.congr_of_eventuallyEq
  filter_upwards [isOpen_Iio.mem_nhds ht] with s hs
  exact shrinkingCylinderMetric_inner hs x v w

private theorem shrinkingCylinderMetric_interpolate {t : ℝ} (ht : t < 1)
    (x : Metric.sphere (0 : E) 1 × ℝ)
    (v w : TangentSpace ((𝓡 2).prod 𝓘(ℝ)) x) :
    (shrinkingCylinderMetric (E := E) t).inner x v w =
      (1 - 2 * t) * (roundCylinderMetric (E := E) (n := 2)).inner x v w +
        (2 * t) * (cylinderMetric (roundMetric (E := E) (n := 2))).inner x v w := by
  have hzero : (roundCylinderMetric (E := E) (n := 2)).inner x v w =
      2 * (roundMetric (E := E) (n := 2)).inner x.1 v.1 w.1 + v.2 * w.2 := by
    rw [roundCylinderMetric, cylinderMetric_inner]
    exact congrArg (fun a : ℝ => a + v.2 * w.2)
      (scaleMetric_inner 2 (by norm_num) (roundMetric (E := E) (n := 2)) x.1
        (v.1 : TangentSpace (𝓡 2) x.1) (w.1 : TangentSpace (𝓡 2) x.1))
  rw [shrinkingCylinderMetric_inner ht, hzero, cylinderMetric_inner]
  ring

private theorem shrinkingCylinderMetric_jointGram
    {a b : ℝ} (hbone : b ≤ 1)
    (x₀ : Metric.sphere (0 : E) 1 × ℝ)
    (i j : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2) × ℝ))) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod ((𝓡 2).prod 𝓘(ℝ))) 𝓘(ℝ) ∞
      (fun p : ℝ × (Metric.sphere (0 : E) 1 × ℝ) =>
        DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (shrinkingCylinderMetric (E := E) p.1) x₀ p.2 i j)
      (Ico a b ×ˢ
        (trivializationAt (EuclideanSpace ℝ (Fin 2) × ℝ)
          (TangentSpace ((𝓡 2).prod 𝓘(ℝ))) x₀).baseSet) := by
  let g₀ := roundCylinderMetric (E := E) (n := 2)
  let g₁ := cylinderMetric (roundMetric (E := E) (n := 2))
  let U := (trivializationAt (EuclideanSpace ℝ (Fin 2) × ℝ)
    (TangentSpace ((𝓡 2).prod 𝓘(ℝ))) x₀).baseSet
  have hstatic (g : SmoothRiemannianMetric ((𝓡 2).prod 𝓘(ℝ))
      (Metric.sphere (0 : E) 1 × ℝ)) :
      ContMDiffOn (𝓘(ℝ, ℝ).prod ((𝓡 2).prod 𝓘(ℝ))) 𝓘(ℝ) ∞
        (fun p : ℝ × (Metric.sphere (0 : E) 1 × ℝ) => DifferentialGeometry.Tensor.Coordinates.chartGramMatrix g x₀ p.2 i j)
        (Ico a b ×ˢ U) :=
    (DifferentialGeometry.Tensor.Coordinates.chartGramMatrix_entry_contMDiffOn g x₀ i j).comp contMDiffOn_snd
      (fun _ hp => hp.2)
  have ha : ContMDiffOn (𝓘(ℝ, ℝ).prod ((𝓡 2).prod 𝓘(ℝ))) 𝓘(ℝ) ∞
      (fun p : ℝ × (Metric.sphere (0 : E) 1 × ℝ) => 1 - 2 * p.1)
      (Ico a b ×ˢ U) :=
    contMDiffOn_const.sub (contMDiffOn_const.mul contMDiffOn_fst)
  have hb : ContMDiffOn (𝓘(ℝ, ℝ).prod ((𝓡 2).prod 𝓘(ℝ))) 𝓘(ℝ) ∞
      (fun p : ℝ × (Metric.sphere (0 : E) 1 × ℝ) => 2 * p.1)
      (Ico a b ×ˢ U) := contMDiffOn_const.mul contMDiffOn_fst
  apply ((ha.mul (hstatic g₀)).add (hb.mul (hstatic g₁))).congr
  intro p hp
  dsimp only [Pi.mul_apply, Pi.add_apply]
  simp only [DifferentialGeometry.Tensor.Coordinates.chartGramMatrix_apply]
  exact shrinkingCylinderMetric_interpolate (hp.1.2.trans_le hbone) p.2 _ _

theorem shrinkingCylinderMetric_isSolutionOn_interval {a b : ℝ} (hab : a < b) (hbone : b ≤ 1) :
    IsSolutionOn ({ base.metric := shrinkingCylinderMetric (E := E) } :
      SolutionOn (I := (𝓡 2).prod 𝓘(ℝ)) (M := Metric.sphere (0 : E) 1 × ℝ)
        (RealTimeInterval.closedOpen a b hab)) := by
  apply solutionOn_of_joint hab (shrinkingCylinderMetric (E := E))
    (shrinkingCylinderMetric_jointGram hbone)
  intro t ht x v w
  exact (shrinkingCylinderMetric_hasDerivAt (ht.2.trans_le hbone) x v w).hasDerivWithinAt

theorem shrinkingCylinderMetric_scalar {t : ℝ} (ht : t < 1)
    (x : Metric.sphere (0 : E) 1 × ℝ) :
    metricScalarAt (shrinkingCylinderMetric (E := E) t) x = (1 - t)⁻¹ := by
  have hpos : 0 < 2 * (1 - t) := by positivity
  have heq : shrinkingCylinderMetric (E := E) t =
      cylinderMetric (scaleMetric (2 * (1 - t)) hpos (roundMetric (E := E) (n := 2))) := by
    apply SmoothRiemannianMetric.ext_inner
    intro y v w
    rw [shrinkingCylinderMetric_inner ht, cylinderMetric_inner]
    exact congrArg (fun z : ℝ => z + v.2 * w.2)
      (scaleMetric_inner (2 * (1 - t)) hpos (roundMetric (E := E) (n := 2)) y.1
        (v.1 : TangentSpace (𝓡 2) y.1) (w.1 : TangentSpace (𝓡 2) y.1)).symm
  have hround : metricScalarAt (roundMetric (E := E) (n := 2)) x.1 = 2 := by
    have h := metricScalarAt_roundCylinder (E := E) (n := 2) x
    rw [roundCylinderMetric, cylinderMetric, metricScalarAt_productMetric,
      metricScalarAt_scaleMetric, metricScalarAt_eq_zero_of_finrank_le_one _ (by simp) x.2] at h
    norm_num at h
    linarith
  rw [heq, cylinderMetric, metricScalarAt_productMetric, metricScalarAt_scaleMetric,
    hround, metricScalarAt_eq_zero_of_finrank_le_one _ (by simp) x.2, add_zero]
  field_simp

end ShrinkingCylinder

end DifferentialGeometry.RicciFlow

end
