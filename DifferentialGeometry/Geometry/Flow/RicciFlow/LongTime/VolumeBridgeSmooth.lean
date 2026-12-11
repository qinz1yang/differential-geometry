module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Evolution.VolumeVariation
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Solution.VolumeContinuity
public import DifferentialGeometry.Topology.ThreeManifold.EventData.Defs
public import Mathlib.Geometry.Manifold.Instances.Real
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import Mathlib.Geometry.Manifold.SmoothEmbedding
public import DifferentialGeometry.Geometry.Curvature.Bochner.Tensor.Basic
public import Mathlib.Analysis.Normed.Module.Connected
public import DifferentialGeometry.Analysis.Matrix.Continuity
public import DifferentialGeometry.Analysis.ODE.PowerNormalized

@[expose] public section

set_option autoImplicit false
noncomputable section
open Set MeasureTheory DifferentialGeometry
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian DifferentialGeometry.RicciFlow
open DifferentialGeometry.Topology.Manifold.Background
open DifferentialGeometry.RicciFlow.Evolution
open scoped Manifold ContDiff ENNReal
universe u
namespace DifferentialGeometry.RicciFlow.LongTime

variable {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {D : Analysis.TimeInterval.RealTimeInterval}

def flowVolume (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := ThreeModel) (M := P.Carrier)) (t : ℝ) : ℝ :=
  (riemannianVolumeMeasure ThreeModel P.Carrier (S.metric t) univ).toReal

theorem flowVolume_hasDerivAt (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := ThreeModel) (M := P.Carrier))
    (hS : IsSolutionOn S D) {t : ℝ} (ht : t ∈ D.regular) :
    HasDerivAt (flowVolume S)
      (∫ x, - S.scalar t x ∂(riemannianVolumeMeasure ThreeModel P.Carrier (S.metric t))) t := by
  have h := compact_ricciFlow_volumeVariation_on_regular S hS (fun _ _ => (1 : ℝ))
    (contMDiffOn_const) ht
  convert h using 1
  · funext s
    simp [flowVolume, integral_const, Measure.real_def]
  · refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp

theorem integral_neg_scalar_le (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := ThreeModel) (M := P.Carrier))
    (t : ℝ) {k : ℝ} (hk0 : 0 ≤ k) (hk : ∀ x, -k ≤ S.scalar t x) :
    ∫ x, - S.scalar t x ∂(riemannianVolumeMeasure ThreeModel P.Carrier (S.metric t)) ≤
      k * flowVolume S t := by
  set μ := riemannianVolumeMeasure ThreeModel P.Carrier (S.metric t) with hμ
  have hV : 0 ≤ flowVolume S t := ENNReal.toReal_nonneg
  have : IsFiniteMeasure μ :=
    riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace (I := ThreeModel) (M := P.Carrier) _
  by_cases hint : Integrable (fun x => S.scalar t x) μ
  · have h1 : 0 ≤ ∫ x, (S.scalar t x + k) ∂μ :=
      integral_nonneg (fun x => by simp only [Pi.zero_apply]; linarith [hk x])
    rw [integral_add hint (integrable_const k)] at h1
    simp only [integral_const, smul_eq_mul, Measure.real_def] at h1
    rw [integral_neg]
    have : flowVolume S t = (μ univ).toReal := rfl
    rw [this]
    nlinarith
  · rw [integral_neg, integral_undef hint]
    simpa using mul_nonneg hk0 hV

theorem flowVolume_normalized_antitone (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := ThreeModel) (M := P.Carrier))
    (hS : IsSolutionOn S D) {c : ℝ} (hconv : Convex ℝ D.carrier)
    (hint : interior D.carrier ⊆ D.regular) (hpos : ∀ t ∈ D.carrier, 0 < t + c)
    (hR : ∀ t ∈ D.regular, ∀ x, -(3 / (2 * (t + c))) ≤ S.scalar t x) :
    AntitoneOn (fun t => flowVolume S t * (t + c) ^ (-(3 / 2 : ℝ))) D.carrier := by
  have hcont : ContinuousOn (flowVolume S) D.carrier := S.continuousOn_volume hS
  refine DifferentialGeometry.Analysis.ODE.antitoneOn_mul_rpow_neg_of_deriv_le
    hconv hcont hpos ?_ ?_
  · intro t ht
    have hd := flowVolume_hasDerivAt S hS (hint ht)
    simpa only [hd.deriv] using hd
  · intro t ht
    have hd := flowVolume_hasDerivAt S hS (hint ht)
    rw [hd.deriv]
    have hp : 0 < t + c := hpos t (interior_subset ht)
    have hk := integral_neg_scalar_le S t (k := 3 / (2 * (t + c))) (by positivity)
      (hR t (hint ht))
    calc
      (∫ x, -S.scalar t x ∂riemannianVolumeMeasure ThreeModel P.Carrier (S.metric t)) ≤
          3 / (2 * (t + c)) * flowVolume S t := hk
      _ = 3 * flowVolume S t / (2 * (t + c)) := by ring

end DifferentialGeometry.RicciFlow.LongTime
