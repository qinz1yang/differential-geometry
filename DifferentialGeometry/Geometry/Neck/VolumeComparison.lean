module

public import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.Scaling
public import DifferentialGeometry.Geometry.Measure.LocalIsometry
public import DifferentialGeometry.Geometry.Measure.MetricComparison
public import DifferentialGeometry.Geometry.Neck.InsertionChart
public import DifferentialGeometry.Analysis.LinearAlgebra.FinrankIdentities
public import DifferentialGeometry.Geometry.Neck.NormalizedDatum

@[expose] public section

noncomputable section

open Set Function TopologicalSpace Manifold MeasureTheory
open DifferentialGeometry DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Metric
open scoped Manifold ContDiff ENNReal Topology

namespace DifferentialGeometry.Geometry.Neck

abbrev VolumeComparison.E3 := EuclideanSpace ℝ (Fin 3)
instance instMeasurableSpaceVolumeComparison {B : ℝ} : MeasurableSpace (openCylinder B) := borel (openCylinder B)
private instance {B : ℝ} : BorelSpace (openCylinder B) := ⟨rfl⟩
instance instMeasurableSpaceVolumeComparison2 {δ : ℝ} : MeasurableSpace (bufferedCylinder δ) := borel (bufferedCylinder δ)
private instance {δ : ℝ} : BorelSpace (bufferedCylinder δ) := ⟨rfl⟩
instance instSigmaCompactSpaceVolumeComparison {δ : ℝ} : SigmaCompactSpace (bufferedCylinder δ) :=
  isSigmaCompact_iff_sigmaCompactSpace.mp
    (DifferentialGeometry.Topology.Compactness.isSigmaCompact_of_isOpen DifferentialGeometry.Geometry.Neck.CylinderModel (bufferedCylinder δ).isOpen)
instance instSigmaCompactSpaceVolumeComparison2 {B : ℝ} : SigmaCompactSpace (openCylinder B) :=
  isSigmaCompact_iff_sigmaCompactSpace.mp
    (DifferentialGeometry.Topology.Compactness.isSigmaCompact_of_isOpen DifferentialGeometry.Geometry.Neck.CylinderModel (openCylinder B).isOpen)

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [Fact (Module.finrank ℝ E = 3)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [SigmaCompactSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance (U : Opens M) : MeasurableSpace U := borel U
private local instance (U : Opens M) : BorelSpace U := ⟨rfl⟩

namespace normalizedDatum

variable {g : SmoothRiemannianMetric I M} {x₀ : M} {δ : ℝ} {k : ℕ}

theorem volume_controlled_image_eq (d : normalizedDatum g x₀ δ k)
    {S : Set (openCylinder δ⁻¹)} (hS : MeasurableSet S) :
    riemannianVolumeMeasure I M g (d.controlledMap '' S) =
      ENNReal.ofReal (Real.sqrt (metricScalarAt g x₀)⁻¹) ^ 3 *
        riemannianVolumeMeasure DifferentialGeometry.Geometry.Neck.CylinderModel (openCylinder δ⁻¹) d.controlledMetric S := by
  let h := scaleMetric (metricScalarAt g x₀)⁻¹ (inv_pos.mpr d.scalar_pos) d.controlledMetric
  have hm (q : openCylinder δ⁻¹) (v w : TangentSpace DifferentialGeometry.Geometry.Neck.CylinderModel q) :
      h.inner q v w = g.inner (d.controlledMap q)
        (mfderiv DifferentialGeometry.Geometry.Neck.CylinderModel I d.controlledMap q v) (mfderiv DifferentialGeometry.Geometry.Neck.CylinderModel I d.controlledMap q w) := by
    change (metricScalarAt g x₀)⁻¹ * d.controlledMetric.inner q v w = _
    rw [d.controlledMetric_inner, ← mul_assoc, inv_mul_cancel₀ (ne_of_gt d.scalar_pos), one_mul]
  have heq := DifferentialGeometry.Geometry.Measure.riemannianVolumeMeasure_image_eq_of_injective_local_isometry
    h g d.controlledMap d.controlledMap_isLocalDiffeomorph d.controlledMap_isOpenEmbedding.injective hm hS
  rw [← heq, volume_scale_apply]
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2) × ℝ) = 3 := by simp
  rw [hdim]

theorem volume_image_eq (d : normalizedDatum g x₀ δ k)
    {S : Set (bufferedCylinder δ)} (hS : MeasurableSet S) :
    riemannianVolumeMeasure I M g (d.map '' S) =
      ENNReal.ofReal (Real.sqrt (metricScalarAt g x₀)⁻¹) ^ 3 *
        riemannianVolumeMeasure DifferentialGeometry.Geometry.Neck.CylinderModel (bufferedCylinder δ) d.normalizedMetric S := by
  let h := scaleMetric (metricScalarAt g x₀)⁻¹ (inv_pos.mpr d.scalar_pos) d.normalizedMetric
  have hm (q : bufferedCylinder δ) (v w : TangentSpace DifferentialGeometry.Geometry.Neck.CylinderModel q) :
      h.inner q v w = g.inner (d.map q)
        (mfderiv DifferentialGeometry.Geometry.Neck.CylinderModel I d.map q v) (mfderiv DifferentialGeometry.Geometry.Neck.CylinderModel I d.map q w) := by
    change (metricScalarAt g x₀)⁻¹ * d.normalizedMetric.inner q v w = _
    rw [d.normalizedMetric_inner, ← mul_assoc, inv_mul_cancel₀ (ne_of_gt d.scalar_pos), one_mul]
  have hlocal : IsLocalDiffeomorph DifferentialGeometry.Geometry.Neck.CylinderModel I ∞ d.map :=
    DifferentialGeometry.Topology.Manifold.isLocalDiffeomorph_of_injective_mfderiv d.map d.smooth d.immersion
      (by rw [show Module.finrank ℝ E = 3 from Fact.out]; simp)
  have heq := DifferentialGeometry.Geometry.Measure.riemannianVolumeMeasure_image_eq_of_injective_local_isometry
    h g d.map hlocal d.injective hm hS
  rw [← heq, volume_scale_apply]
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2) × ℝ) = 3 := by simp
  rw [hdim]

private theorem sqrt_cube_eq_rpow (c : ℝ) (hc : 0 ≤ c) :
    ENNReal.ofReal (Real.sqrt c) ^ 3 = ENNReal.ofReal (c ^ (3 / 2 : ℝ)) := by
  rw [← ENNReal.ofReal_pow (Real.sqrt_nonneg _) 3]
  congr 1
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast hc]
  congr 1
  ring

theorem volume_controlled_image_ge (d : normalizedDatum g x₀ δ k)
    {S : Set (openCylinder δ⁻¹)} (hS : MeasurableSet S) :
    ENNReal.ofReal ((metricScalarAt g x₀) ^ (-3 / 2 : ℝ)) *
      ENNReal.ofReal ((1 - δ) ^ (3 / 2 : ℝ)) *
        riemannianVolumeMeasure DifferentialGeometry.Geometry.Neck.CylinderModel (openCylinder δ⁻¹)
          ((roundCylinderMetric (E := VolumeComparison.E3) (n := 2)).restrictOpen (openCylinder δ⁻¹)) S ≤
      riemannianVolumeMeasure I M g (d.controlledMap '' S) := by
  let g₀ := (roundCylinderMetric (E := VolumeComparison.E3) (n := 2)).restrictOpen (openCylinder δ⁻¹)
  have hpos : 0 < 1 - δ := sub_pos.mpr d.precision_lt_one
  have hinner (q : openCylinder δ⁻¹) (_ : q ∈ S) (v : TangentSpace DifferentialGeometry.Geometry.Neck.CylinderModel q) :
      (scaleMetric (1 - δ) hpos g₀).inner q v v ≤ 1 * d.controlledMetric.inner q v v := by
    rw [scaleMetric_inner, one_mul]
    exact (inner_bounds_of_metricDerivENormSupOn_lt g₀ d.controlledMetric
      d.controlledMetric_error_lt (mem_univ q) v).1
  have hb := DifferentialGeometry.Geometry.Measure.riemannianVolumeMeasure_apply_le_of_inner_le
    d.controlledMetric (scaleMetric (1 - δ) hpos g₀) zero_lt_one hS hinner
  rw [volume_scale_apply] at hb
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2) × ℝ) = 3 := by simp
  rw [hdim, sqrt_cube_eq_rpow (1 - δ) hpos.le] at hb
  simp only [one_pow, Real.sqrt_one, _root_.ENNReal.ofReal_one, one_mul] at hb
  rw [volume_controlled_image_eq d hS, sqrt_cube_eq_rpow _ (inv_nonneg.mpr d.scalar_pos.le)]
  have hscale : (metricScalarAt g x₀)⁻¹ ^ (3 / 2 : ℝ) =
      (metricScalarAt g x₀) ^ (-3 / 2 : ℝ) := by
    rw [← Real.rpow_neg_eq_inv_rpow]
    congr 1
    ring
  rw [hscale, mul_assoc]
  exact mul_le_mul' le_rfl hb

theorem volume_image_ge (d : normalizedDatum g x₀ δ k)
    {S : Set (bufferedCylinder δ)} (hS : MeasurableSet S) (hcontrol : S ⊆ controlledCylinder δ) :
    ENNReal.ofReal ((metricScalarAt g x₀) ^ (-3 / 2 : ℝ)) *
      ENNReal.ofReal ((1 - δ) ^ (3 / 2 : ℝ)) *
        riemannianVolumeMeasure DifferentialGeometry.Geometry.Neck.CylinderModel (bufferedCylinder δ)
          ((roundCylinderMetric (E := VolumeComparison.E3) (n := 2)).restrictOpen (bufferedCylinder δ)) S ≤
      riemannianVolumeMeasure I M g (d.map '' S) := by
  let : IsManifold DifferentialGeometry.Geometry.Neck.CylinderModel ∞ (bufferedCylinder δ) := inferInstance
  let : T2Space (bufferedCylinder δ) := inferInstance
  let : IsManifold I 1 M := inferInstance
  let g₀ := (roundCylinderMetric (E := VolumeComparison.E3) (n := 2)).restrictOpen (bufferedCylinder δ)
  have hpos : 0 < 1 - δ := sub_pos.mpr d.precision_lt_one
  have hinner (q : bufferedCylinder δ) (hq : q ∈ S) (v : TangentSpace DifferentialGeometry.Geometry.Neck.CylinderModel q) :
      (scaleMetric (1 - δ) hpos g₀).inner q v v ≤ 1 * d.normalizedMetric.inner q v v := by
    rw [scaleMetric_inner, one_mul]
    exact (inner_bounds_of_metricDerivENormSupOn_lt g₀ d.normalizedMetric
      d.normalizedMetric_error_lt (hcontrol hq) v).1
  have hb := DifferentialGeometry.Geometry.Measure.riemannianVolumeMeasure_apply_le_of_inner_le
    d.normalizedMetric (scaleMetric (1 - δ) hpos g₀) zero_lt_one hS hinner
  rw [volume_scale_apply] at hb
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2) × ℝ) = 3 := by simp
  rw [hdim, sqrt_cube_eq_rpow (1 - δ) hpos.le] at hb
  simp only [one_pow, Real.sqrt_one, _root_.ENNReal.ofReal_one, one_mul] at hb
  rw [volume_image_eq d hS, sqrt_cube_eq_rpow _ (inv_nonneg.mpr d.scalar_pos.le)]
  have hscale : (metricScalarAt g x₀)⁻¹ ^ (3 / 2 : ℝ) =
      (metricScalarAt g x₀) ^ (-3 / 2 : ℝ) := by
    rw [← Real.rpow_neg_eq_inv_rpow]
    congr 1
    ring
  rw [hscale, mul_assoc]
  exact mul_le_mul' le_rfl hb

end normalizedDatum
end DifferentialGeometry.Geometry.Neck
