module

public import DifferentialGeometry.Geometry.Collapse.RescaledLimits.PointedLimit
public import Mathlib.Algebra.Order.Archimedean.Real.Hom
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Analysis.Distribution.Distribution
public import Mathlib.Analysis.InnerProductSpace.Completion
public import Mathlib.Analysis.InnerProductSpace.ExteriorPower
public import Mathlib.Analysis.InnerProductSpace.LaxMilgram
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Normed.Lp.SmoothApprox
public import Mathlib.Combinatorics.Enumerative.IncidenceAlgebra
public import Mathlib.Data.Finset.Interval
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.MeasureTheory.SpecificCodomains.WithLp
public import Mathlib.Topology.Algebra.Order.LiminfLimsup
public import Mathlib.Topology.Metrizable.ContinuousMap
public import Mathlib.Topology.Order.IsLocallyClosed
public import Mathlib.Topology.UniformSpace.Ascoli
public import DifferentialGeometry.Geometry.Curvature.CurvatureRadius.Scaling
public import DifferentialGeometry.Geometry.Metric.Approximation.RiemannianConeScale
public import DifferentialGeometry.Geometry.Metric.Approximation.RiemannianExtraction
public import DifferentialGeometry.Geometry.Metric.Approximation.RiemannianSequenceVolume
public import DifferentialGeometry.Geometry.Metric.Distance.InducedMetricSpace

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Metric Filter MeasureTheory Bundle Manifold
open scoped Manifold ContDiff ENNReal NNReal Topology

namespace DifferentialGeometry.Geometry.Riemannian.VolumeComparison

open DifferentialGeometry
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Collapse
open DifferentialGeometry.Geometry.Comparison.Toponogov
open DifferentialGeometry.MetricGeometry

universe u v

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

theorem eventually_rescaled_ballVolume_lower_of_dimH_gt_two (hdim : Module.finrank ℝ E = 3)
    {X : ℕ → Type u} [mX : ∀ i, MetricSpace (X i)] [∀ i, ChartedSpace H (X i)]
    [∀ i, IsManifold I ∞ (X i)] [∀ i, SigmaCompactSpace (X i)] [∀ i, CompleteSpace (X i)]
    (g : ∀ i, SmoothRiemannianMetric I (X i))
    (hmetric : ∀ i a b, riemannianEDistOf (g i) a b = ENNReal.ofReal (dist a b))
    (p : ∀ i, X i) {ρ L : ℕ → ℝ} (hρ : ∀ i, 0 < ρ i) (hL : Tendsto L atTop atTop)
    (hsec : ∀ i, ∀ y ∈ riemannianBallOf (g i) (p i) (L i * ρ i),
      SectionalBoundedBelowAt (g i) y (-((L i * ρ i) ^ 2)⁻¹))
    {Y : Type v} [MetricSpace Y] {q : Y}
    (hconv : @PointedGHConverges X (fun i => (mX i).rescale (ρ i)⁻¹ (inv_pos.mpr (hρ i))) Y _
      p q)
    (hdimY : 2 < dimH (univ : Set Y)) :
    ∃ v : ℝ, 0 < v ∧ ∀ᶠ i in atTop, ENNReal.ofReal v ≤
      DifferentialGeometry.Geometry.Collapse.ballVolume
        (scaleMetric ((ρ i)⁻¹ ^ 2) (pow_pos (inv_pos.mpr (hρ i)) 2) (g i)) (p i) 2 := by
  let m' : ∀ i, MetricSpace (X i) := fun i =>
    (mX i).rescale (ρ i)⁻¹ (inv_pos.mpr (hρ i))
  have : ∀ i, CompleteSpace (X i) := fun i =>
    ((mX i).rescale_completeSpace_iff (ρ i)⁻¹ (inv_pos.mpr (hρ i))).mpr inferInstance
  have hκ : ∀ i, 0 ≤ (L i ^ 2)⁻¹ := fun i => inv_nonneg.mpr (sq_nonneg _)
  have hκzero : Tendsto (fun i => (L i ^ 2)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp ((tendsto_pow_atTop two_ne_zero).comp hL)
  exact eventually_volume_ball_two_lower_of_growing_sectional_bound
    (fun i => scaleMetric ((ρ i)⁻¹ ^ 2) (pow_pos (inv_pos.mpr (hρ i)) 2) (g i))
    (fun i => riemannianEDistOf_scaleMetric_inv_sq_eq_rescale (m := mX i)
      (g i) (hmetric i) (hρ i)) hdim hκ hκzero hL
    (fun i => sectionalBoundedBelowAt_rescaled_ball (m := mX i)
      (g i) (hmetric i) (p i) (hρ i) (hsec i)) hconv hdimY

theorem eventually_rescaled_ceil_nets
    {X : ℕ → Type u} [mX : ∀ i, MetricSpace (X i)] [∀ i, ChartedSpace H (X i)]
    [∀ i, IsManifold I ∞ (X i)] [∀ i, T2Space (TangentBundle I (X i))]
    [∀ i, SigmaCompactSpace (X i)] [∀ i, CompleteSpace (X i)]
    (g : ∀ i, SmoothRiemannianMetric I (X i))
    (hmetric : ∀ i a b, riemannianEDistOf (g i) a b = ENNReal.ofReal (dist a b))
    (p : ∀ i, X i) {ρ L : ℕ → ℝ} (hρ : ∀ i, 0 < ρ i) (hL : Tendsto L atTop atTop)
    (hsec : ∀ i, ∀ y ∈ riemannianBallOf (g i) (p i) (L i * ρ i),
      SectionalBoundedBelowAt (g i) y (-((L i * ρ i) ^ 2)⁻¹)) :
    letI : ∀ i, MetricSpace (X i) := fun i => (mX i).rescale (ρ i)⁻¹ (inv_pos.mpr (hρ i))
    ∀ R : ℝ, 0 < R → ∀ η : ℝ, 0 < η →
      ∀ᶠ i in atTop, ∃ F : Finset (X i),
        F.card ≤ (1 + ⌈4 * (2 : ℝ) ^ 2 * Real.sqrt (Module.finrank ℝ E) *
          Real.sinh (2 * R) / η⌉₊) ^ Module.finrank ℝ E ∧
        (∀ x ∈ F, dist x (p i) ≤ R) ∧
          ∀ x : X i, dist x (p i) ≤ R → ∃ y ∈ F, dist x y ≤ η := by
  intro R hR η hη
  let m' : ∀ i, MetricSpace (X i) := fun i => (mX i).rescale (ρ i)⁻¹ (inv_pos.mpr (hρ i))
  have hcomplete' : ∀ i, CompleteSpace (X i) := fun i =>
    ((mX i).rescale_completeSpace_iff (ρ i)⁻¹ (inv_pos.mpr (hρ i))).mpr inferInstance
  have hκzero : Tendsto (fun i => (L i ^ 2)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp ((tendsto_pow_atTop two_ne_zero).comp hL)
  filter_upwards [@eventual_internal_nets_of_growing_sectional_lower_bound E H _ _ _ _ _ I _ X
    m' _ _ _ _ hcomplete'
    (fun i => scaleMetric ((ρ i)⁻¹ ^ 2) (pow_pos (inv_pos.mpr (hρ i)) 2) (g i))
    (fun i => riemannianEDistOf_scaleMetric_inv_sq_eq_rescale (m := mX i) (g i) (hmetric i)
      (hρ i)) p
    (fun i => (L i ^ 2)⁻¹) L hκzero hL
    (fun i => sectionalBoundedBelowAt_rescaled_ball (m := mX i) (g i) (hmetric i) (p i) (hρ i)
      (hsec i)) R η hR hη] with i hi
  obtain ⟨T, hcard, hT, hnet⟩ := hi
  refine ⟨T, hcard, fun x hx => hT hx, fun x hx => ?_⟩
  obtain ⟨y, hy, hxy⟩ := hnet x hx
  exact ⟨y, hy, hxy.le⟩

end DifferentialGeometry.Geometry.Riemannian.VolumeComparison
