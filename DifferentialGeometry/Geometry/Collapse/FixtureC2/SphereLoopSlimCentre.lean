module

public import DifferentialGeometry.Geometry.Collapse.FixtureC2.SphereLoopRechart
public import DifferentialGeometry.Analysis.Integration.ChangeOfVariables.Quadratic
public import DifferentialGeometry.Geometry.Collapse.LocalExport.LocalChartFamily

@[expose] public section

set_option autoImplicit false
noncomputable section
open Bundle Manifold Set Metric MeasureTheory
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Geometry.Collapse
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.MetricGeometry
open scoped Manifold ContDiff ENNReal

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
attribute [local instance] sphereDimension cylinderDimension sphereCompact sphereConnected
  intrinsicMetric intrinsicUniform intrinsicEMetric intrinsicPseudoMetric intrinsicBundle
  cylinderRiemannian cylinderContinuous cylinderComplete
attribute [local instance] loop
attribute [local instance] nezero_finrank_euclideanThree_LC87

namespace DifferentialGeometry.Geometry.Collapse

local notation "S2" => Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
local notation "E3" => EuclideanSpace ℝ (Fin 3)

section Data

variable {R : ℝ} (hR : 0 < R) (z₀ : S2)

def slimVol : ℝ := Classical.choose (exists_loopMetric3_volume hR z₀) / R ^ 3

theorem slimVol_pos : 0 < slimVol hR z₀ :=
  div_pos (Classical.choose_spec (exists_loopMetric3_volume hR z₀)).1 (by positivity)

def slimCurvA (K : ℕ) : ℝ :=
  max 0 (Classical.choose (exists_loopMetric3_curvature_bounds K))

def slimA (K : ℕ) (R : ℝ) : ℝ → ℝ := fun _ => R ^ (K + 2) * slimCurvA K

end Data

theorem ballVolume_normalizedCenterMetric (ℓ : LoopLen) {R : ℝ} (hR : 0 < R) (j : LoopC ℓ) :
    ballVolume (normalizedCenterMetric (loopMetric3 ℓ) R hR) j 1 =
      ENNReal.ofReal R⁻¹ ^ 3 *
        Integral.Measure.riemannianVolumeMeasure (𝓡 3) (LoopC ℓ) (loopMetric3 ℓ)
          (riemannianBallOf (loopMetric3 ℓ) j R) := by
  unfold ballVolume
  rw [normalizedCenterMetric_ball, one_mul]
  unfold normalizedCenterMetric
  rw [Integral.Measure.volume_scale_apply]
  have hs : Real.sqrt ((R ^ 2)⁻¹) = R⁻¹ := by
    rw [Real.sqrt_inv, Real.sqrt_sq_eq_abs, abs_of_pos hR]
  rw [hs]
  have hfin : Module.finrank ℝ E3 = 3 := by simp
  rw [hfin]

theorem loopVolume_lt_top (ℓ : LoopLen) (S : Set (LoopC ℓ)) :
    Integral.Measure.riemannianVolumeMeasure (𝓡 3) (LoopC ℓ) (loopMetric3 ℓ) S < ⊤ := by
  let _ : MeasurableSpace (LoopC ℓ) := borel _
  have _ : BorelSpace (LoopC ℓ) := ⟨rfl⟩
  have := Integral.Measure.riemannianVolumeMeasure_isLocallyFiniteMeasure (I := 𝓡 3)
    (loopMetric3 ℓ)
  exact (measure_mono (subset_univ S)).trans_lt isCompact_univ.measure_lt_top

end DifferentialGeometry.Geometry.Collapse
