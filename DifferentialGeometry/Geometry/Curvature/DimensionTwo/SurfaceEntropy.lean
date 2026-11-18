module

public import Mathlib.Topology.Order.MonotoneConvergence
public import DifferentialGeometry.Analysis.Integration.MulLogMinimum
public import DifferentialGeometry.Geometry.Curvature.DimensionTwo.SurfaceEntropyBasic
public import DifferentialGeometry.Geometry.Curvature.Metric.Scaling

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Geometry.Curvature

open Filter MeasureTheory Set
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Integral.Measure
open scoped _root_.Manifold ContDiff ENNReal _root_.Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

def totalScalarCurvature (g : SmoothRiemannianMetric I M) : ℝ :=
  ∫ x, metricScalarAt (I := I) g x ∂(riemannianVolumeMeasure (I := I) (M := M) g)

def meanScalarCurvature (g : SmoothRiemannianMetric I M) : ℝ :=
  totalScalarCurvature g / surfaceArea g

theorem totalScalarCurvature_pos [Nonempty M] (g : SmoothRiemannianMetric I M)
    (hscal : ∀ x, 0 < metricScalarAt g x) : 0 < totalScalarCurvature g := by
  let μ := riemannianVolumeMeasure (I := I) (M := M) g
  let _ : IsFiniteMeasure μ :=
    riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace (I := I) (M := M) g
  have hcont : Continuous (metricScalarAt g) := (metricScalar_smooth g).continuous
  have hint : Integrable (metricScalarAt g) μ :=
    hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hsupp : Function.support (metricScalarAt g) = univ :=
    eq_univ_of_forall fun x => Function.mem_support.mpr (hscal x).ne'
  unfold totalScalarCurvature
  rw [integral_pos_iff_support_of_nonneg (fun x => (hscal x).le) hint, hsupp]
  have harea : 0 < surfaceArea (I := I) (M := M) g := by
    let ν := riemannianVolumeMeasure (I := I) (M := M) g
    let _ : IsFiniteMeasure ν :=
      riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace (I := I) (M := M) g
    let _ : ν.IsOpenPosMeasure :=
      riemannianVolumeMeasure_isOpenPosMeasure (I := I) (M := M) g
    exact measureReal_univ_pos
  unfold surfaceArea at harea
  rw [measureReal_def] at harea
  exact (ENNReal.toReal_pos_iff.mp harea).1

def surfaceEntropy (g : SmoothRiemannianMetric I M) : ℝ :=
  ∫ x, metricScalarAt (I := I) g x *
    Real.log (metricScalarAt (I := I) g x * surfaceArea g)
      ∂(riemannianVolumeMeasure (I := I) (M := M) g)

theorem exists_totalScalarCurvature_le_scalar_mul_area (g : SmoothRiemannianMetric I M)
    [Nonempty M] : ∃ x, totalScalarCurvature g ≤ metricScalarAt g x * surfaceArea g := by
  obtain ⟨x, -, hx⟩ := isCompact_univ.exists_isMaxOn (Set.univ_nonempty (α := M))
    (metricScalar_smooth g).continuous.continuousOn
  refine ⟨x, ?_⟩
  let μ := riemannianVolumeMeasure I M g
  let _ : IsFiniteMeasure μ :=
    riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace (I := I) (M := M) g
  have hint : Integrable (metricScalarAt g) μ :=
    (metricScalar_smooth g).continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  calc totalScalarCurvature g = ∫ y, metricScalarAt g y ∂μ := rfl
    _ ≤ ∫ _y, metricScalarAt g x ∂μ :=
        integral_mono hint (integrable_const _) fun y => hx (Set.mem_univ y)
    _ = metricScalarAt g x * surfaceArea g := by
        rw [integral_const, smul_eq_mul, mul_comm]
        rfl

theorem totalScalarCurvature_scaleMetric
    (g : SmoothRiemannianMetric I M) (hdim : Module.finrank ℝ E = 2)
    (c : ℝ) (hc : 0 < c) :
    totalScalarCurvature (scaleMetric c hc g) = totalScalarCurvature g := by
  unfold totalScalarCurvature
  simp_rw [metricScalarAt_scaleMetric]
  rw [surfaceVolume_scaleMetric g hdim c hc, integral_smul_measure,
    ENNReal.toReal_ofReal hc.le, smul_eq_mul, integral_const_mul,
    ← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul]

theorem surfaceEntropy_scaleMetric
    (g : SmoothRiemannianMetric I M) (hdim : Module.finrank ℝ E = 2)
    (c : ℝ) (hc : 0 < c) :
    surfaceEntropy (scaleMetric c hc g) = surfaceEntropy g := by
  have hproduct (x : M) :
      metricScalarAt (I := I) (scaleMetric c hc g) x * surfaceArea (scaleMetric c hc g) =
        metricScalarAt (I := I) g x * surfaceArea g := by
    rw [metricScalarAt_scaleMetric, surfaceArea_scaleMetric g hdim c hc]
    field_simp [hc.ne']
  unfold surfaceEntropy
  simp_rw [hproduct, metricScalarAt_scaleMetric]
  rw [surfaceVolume_scaleMetric g hdim c hc, integral_smul_measure,
    ENNReal.toReal_ofReal hc.le, smul_eq_mul]
  simp_rw [mul_assoc]
  rw [integral_const_mul, ← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul]

theorem surfaceEntropy_rigidity_of_backward_minimum [Nonempty M]
    (g : ℝ → SmoothRiemannianMetric I M) (C : ℝ)
    (hC : ∀ t : ℝ, t ≤ 0 → totalScalarCurvature (g t) = C)
    (hpositive : ∀ t : ℝ, t ≤ 0 → ∀ x : M, 0 < metricScalarAt (I := I) (g t) x)
    (hmono : AntitoneOn (fun t => surfaceEntropy (g t)) (Iic (0 : ℝ)))
    (tau : ℕ → ℝ) (htau : Tendsto tau atTop atTop)
    (hbackward : Tendsto (fun n => surfaceEntropy (g (-tau n)))
      atTop (𝓝 (C * Real.log C))) :
    ∀ t : ℝ, t ≤ 0 → surfaceEntropy (g t) = C * Real.log C ∧
      ∃ c : ℝ, ∀ x : M, metricScalarAt (I := I) (g t) x = c := by
  intro t ht
  have hminimum : totalScalarCurvature (g t) * Real.log (totalScalarCurvature (g t)) ≤
        surfaceEntropy (g t) ∧
      (surfaceEntropy (g t) = totalScalarCurvature (g t) * Real.log (totalScalarCurvature (g t)) ↔
        ∃ c : ℝ, ∀ x : M, metricScalarAt (I := I) (g t) x = c) :=
    DifferentialGeometry.Analysis.Integration.surfaceEntropy_minimum (g t) (hpositive t ht)
  rw [hC t ht] at hminimum
  have hupperEventually : ∀ᶠ n in atTop,
      surfaceEntropy (g t) ≤ surfaceEntropy (g (-tau n)) := by
    filter_upwards [htau (eventually_ge_atTop (-t))] with n hn
    change -t ≤ tau n at hn
    have hnt : -tau n ≤ t := by linarith
    exact hmono (hnt.trans ht) ht hnt
  have hupper : surfaceEntropy (g t) ≤ C * Real.log C :=
    le_of_tendsto_of_tendsto
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => surfaceEntropy (g t))
        atTop (𝓝 (surfaceEntropy (g t)))) hbackward hupperEventually
  have heq : surfaceEntropy (g t) = C * Real.log C :=
    le_antisymm hupper hminimum.1
  exact ⟨heq, hminimum.2.mp heq⟩

end DifferentialGeometry.Geometry.Curvature

end
