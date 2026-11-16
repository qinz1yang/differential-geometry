module

public import DifferentialGeometry.Geometry.Collapse.CurvatureScaleBalls
public import DifferentialGeometry.Geometry.Metric.Approximation.RiemannianConeScale
public import DifferentialGeometry.Geometry.Metric.Approximation.RiemannianExtraction
public import Mathlib.Algebra.Order.Archimedean.Real.Hom
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.Complex.ExponentialBounds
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

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Metric Filter
open scoped Manifold ContDiff ENNReal Topology
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Comparison.Toponogov
open DifferentialGeometry.MetricGeometry

namespace DifferentialGeometry.Geometry.Collapse

universe u

section Single

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [m : MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

theorem sectionalBoundedBelowAt_rescaled_ball (g : SmoothRiemannianMetric I M)
    (hmetric : ∀ a b, riemannianEDistOf g a b = ENNReal.ofReal (dist a b))
    (p : M) {ρ L : ℝ} (hρ : 0 < ρ)
    (hsec : ∀ y ∈ riemannianBallOf g p (L * ρ),
      SectionalBoundedBelowAt g y (-((L * ρ) ^ 2)⁻¹))
    (y : M)
    (hy : y ∈ @Metric.ball M (m.rescale ρ⁻¹ (inv_pos.mpr hρ)).toPseudoMetricSpace p L) :
    SectionalBoundedBelowAt (scaleMetric (ρ⁻¹ ^ 2) (pow_pos (inv_pos.mpr hρ) 2) g) y
      (-(L ^ 2)⁻¹) := by
  rw [sectionalBoundedBelowAt_scaleMetric_iff]
  have hy' : y ∈ riemannianBallOf g p (L * ρ) := by
    rw [@Metric.mem_ball, MetricSpace.rescale_dist] at hy
    change riemannianEDistOf g p y < ENNReal.ofReal (L * ρ)
    rw [hmetric, dist_comm]
    refine (ENNReal.ofReal_lt_ofReal_iff_of_nonneg dist_nonneg).mpr ?_
    rwa [inv_mul_lt_iff₀ hρ, mul_comm] at hy
  have h := hsec y hy'
  have heq : -(L ^ 2)⁻¹ * ρ⁻¹ ^ 2 = -((L * ρ) ^ 2)⁻¹ := by
    rw [mul_pow, mul_inv, inv_pow]
    ring
  rwa [heq]

end Single

section Sequence

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {X : ℕ → Type u} [mX : ∀ i, MetricSpace (X i)] [∀ i, ChartedSpace H (X i)]
  [∀ i, IsManifold I ∞ (X i)] [∀ i, T2Space (TangentBundle I (X i))]
  [∀ i, SigmaCompactSpace (X i)] [∀ i, CompleteSpace (X i)]

theorem exists_rescaled_pointed_limit_of_sectional_buffer
    (g : ∀ i, SmoothRiemannianMetric I (X i))
    (hmetric : ∀ i a b, riemannianEDistOf (g i) a b = ENNReal.ofReal (dist a b))
    (p : ∀ i, X i) {ρ L : ℕ → ℝ} (hρ : ∀ i, 0 < ρ i) (hL : Tendsto L atTop atTop)
    (hsec : ∀ i, ∀ y ∈ riemannianBallOf (g i) (p i) (L i * ρ i),
      SectionalBoundedBelowAt (g i) y (-((L i * ρ i) ^ 2)⁻¹)) :
    ∃ (Y : Type) (m : MetricSpace Y),
      letI := m
      ∃ (q : Y) (φ : ℕ → ℕ), StrictMono φ ∧ CompleteSpace Y ∧ ProperSpace Y ∧
        @PointedGHConverges (fun i => X (φ i))
          (fun i => (mX (φ i)).rescale (ρ (φ i))⁻¹ (inv_pos.mpr (hρ (φ i)))) Y m
          (fun i => p (φ i)) q ∧
        dimH (univ : Set Y) ≤ Module.finrank ℝ E ∧ fourPointComparison 0 (univ : Set Y) ∧
        (∀ a b : Y, ∃ f : Icc (0 : ℝ) 1 → Y, Continuous f ∧
          f ⟨0, by norm_num⟩ = a ∧ f ⟨1, by norm_num⟩ = b ∧
          ∀ s t, dist (f s) (f t) = dist a b * dist s t) ∧
        (∀ a b z v : Y, ∀ t ∈ Icc (0 : ℝ) 1,
          dist a z = t * dist a b → dist z b = (1 - t) * dist a b →
          (1 - t) * dist v a ^ 2 + t * dist v b ^ 2 -
            t * (1 - t) * dist a b ^ 2 ≤ dist v z ^ 2) ∧
        ∀ R : ℝ, 0 < R → ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∃ T : Finset Y,
          (T.card : ℝ) ≤
            (2 + 64 * Real.sqrt (Module.finrank ℝ E) * Real.sinh (2 * (R + 1))) ^
              Module.finrank ℝ E * δ ^ (-(Module.finrank ℝ E : ℝ)) ∧
          (∀ y ∈ T, dist y q ≤ R) ∧
          ∀ y : Y, dist y q ≤ R → ∃ z ∈ T, dist y z < δ := by
  let m' : ∀ i, MetricSpace (X i) := fun i => (mX i).rescale (ρ i)⁻¹ (inv_pos.mpr (hρ i))
  have hcomplete' : ∀ i, @CompleteSpace (X i) (m' i).toUniformSpace := fun i =>
    ((mX i).rescale_completeSpace_iff (ρ i)⁻¹ (inv_pos.mpr (hρ i))).mpr inferInstance
  have hκ : ∀ i, 0 ≤ (L i ^ 2)⁻¹ := fun i => inv_nonneg.mpr (sq_nonneg _)
  have hκzero : Tendsto (fun i => (L i ^ 2)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp ((tendsto_pow_atTop two_ne_zero).comp hL)
  exact @exists_pointed_limit_of_growing_sectional_lower_bound E H _ _ _ _ _ I _ X m'
    _ _ _ _ hcomplete'
    (fun i => scaleMetric ((ρ i)⁻¹ ^ 2) (pow_pos (inv_pos.mpr (hρ i)) 2) (g i))
    (fun i => riemannianEDistOf_scaleMetric_inv_sq_eq_rescale (m := mX i) (g i) (hmetric i)
      (hρ i)) p
    (fun i => (L i ^ 2)⁻¹) L hκ hκzero hL
    (fun i => sectionalBoundedBelowAt_rescaled_ball (m := mX i) (g i) (hmetric i) (p i) (hρ i)
      (hsec i))

omit [∀ i, T2Space (TangentBundle I (X i))] in
theorem eventually_fourPointComparison_rescaled_ball_buffer
    (g : ∀ i, SmoothRiemannianMetric I (X i))
    (hmetric : ∀ i a b, riemannianEDistOf (g i) a b = ENNReal.ofReal (dist a b))
    (p : ∀ i, X i) {ρ L : ℕ → ℝ} (hρ : ∀ i, 0 < ρ i) (hL : Tendsto L atTop atTop)
    (hsec : ∀ i, ∀ y ∈ riemannianBallOf (g i) (p i) (L i * ρ i),
      SectionalBoundedBelowAt (g i) y (-((L i * ρ i) ^ 2)⁻¹)) (R : ℝ) :
    ∀ᶠ i in atTop,
      @fourPointComparison (X i) ((mX i).rescale (ρ i)⁻¹ (inv_pos.mpr (hρ i))) (L i ^ 2)⁻¹
        (@Metric.ball (X i) ((mX i).rescale (ρ i)⁻¹ (inv_pos.mpr (hρ i))).toPseudoMetricSpace
          (p i) R) := by
  filter_upwards [hL.eventually (eventually_ge_atTop (8 * R))] with i hi
  let : MetricSpace (X i) := (mX i).rescale (ρ i)⁻¹ (inv_pos.mpr (hρ i))
  have : CompleteSpace (X i) :=
    ((mX i).rescale_completeSpace_iff (ρ i)⁻¹ (inv_pos.mpr (hρ i))).mpr inferInstance
  exact fourPointComparison_of_sectional_lower_bound_on_eight_ball
    (scaleMetric ((ρ i)⁻¹ ^ 2) (pow_pos (inv_pos.mpr (hρ i)) 2) (g i))
    (riemannianEDistOf_scaleMetric_inv_sq_eq_rescale (m := mX i) (g i) (hmetric i) (hρ i))
    (p i) (inv_nonneg.mpr (sq_nonneg _)) fun y hy =>
      sectionalBoundedBelowAt_rescaled_ball (m := mX i) (g i) (hmetric i) (p i) (hρ i) (hsec i)
        y (_root_.Metric.ball_subset_ball hi hy)

omit [∀ i, T2Space (TangentBundle I (X i))] in
theorem eventually_fourPointComparison_rescaled_ball
    (g : ∀ i, SmoothRiemannianMetric I (X i))
    (hmetric : ∀ i a b, riemannianEDistOf (g i) a b = ENNReal.ofReal (dist a b))
    (p : ∀ i, X i) {ρ L : ℕ → ℝ} (hρ : ∀ i, 0 < ρ i) (hL : Tendsto L atTop atTop)
    (hsec : ∀ i, ∀ y ∈ riemannianBallOf (g i) (p i) (L i * ρ i),
      SectionalBoundedBelowAt (g i) y (-((L i * ρ i) ^ 2)⁻¹)) (R : ℝ) :
    ∀ᶠ i in atTop,
      @fourPointComparison (X i) ((mX i).rescale (ρ i)⁻¹ (inv_pos.mpr (hρ i))) 1
        (@Metric.ball (X i) ((mX i).rescale (ρ i)⁻¹ (inv_pos.mpr (hρ i))).toPseudoMetricSpace
          (p i) R) := by
  filter_upwards [hL.eventually (eventually_ge_atTop (max 1 (8 * R)))] with i hi
  let : MetricSpace (X i) := (mX i).rescale (ρ i)⁻¹ (inv_pos.mpr (hρ i))
  have : CompleteSpace (X i) :=
    ((mX i).rescale_completeSpace_iff (ρ i)⁻¹ (inv_pos.mpr (hρ i))).mpr inferInstance
  have h1 : 1 ≤ L i := (le_max_left _ _).trans hi
  have hκ : -1 ≤ -(L i ^ 2)⁻¹ := neg_le_neg (inv_le_one_of_one_le₀ (one_le_pow₀ h1))
  exact fourPointComparison_of_sectional_lower_bound_on_eight_ball
    (scaleMetric ((ρ i)⁻¹ ^ 2) (pow_pos (inv_pos.mpr (hρ i)) 2) (g i))
    (riemannianEDistOf_scaleMetric_inv_sq_eq_rescale (m := mX i) (g i) (hmetric i) (hρ i))
    (p i) zero_le_one fun y hy =>
      (sectionalBoundedBelowAt_rescaled_ball (m := mX i) (g i) (hmetric i) (p i) (hρ i) (hsec i)
        y (_root_.Metric.ball_subset_ball ((le_max_right _ _).trans hi) hy)).mono hκ

theorem exists_arbitrarily_short_rescaled_curve
    (g : ∀ i, SmoothRiemannianMetric I (X i))
    (hmetric : ∀ i a b, riemannianEDistOf (g i) a b = ENNReal.ofReal (dist a b))
    {ρ : ℕ → ℝ} (hρ : ∀ i, 0 < ρ i) :
    letI : ∀ i, MetricSpace (X i) := fun i => (mX i).rescale (ρ i)⁻¹ (inv_pos.mpr (hρ i))
    ∀ i, ∀ a b : X i, ∀ η : ℝ, 0 < η → ∃ c : unitInterval → X i, Continuous c ∧
      c 0 = a ∧ c 1 = b ∧ eVariationOn c univ < ENNReal.ofReal (dist a b + η) := by
  intro i a b η hη
  let : MetricSpace (X i) := (mX i).rescale (ρ i)⁻¹ (inv_pos.mpr (hρ i))
  have : CompleteSpace (X i) :=
    ((mX i).rescale_completeSpace_iff (ρ i)⁻¹ (inv_pos.mpr (hρ i))).mpr inferInstance
  exact DifferentialGeometry.Geometry.Metric.exists_arbitrarily_short_riemannian_curve
    (scaleMetric ((ρ i)⁻¹ ^ 2) (pow_pos (inv_pos.mpr (hρ i)) 2) (g i))
    (riemannianEDistOf_scaleMetric_inv_sq_eq_rescale (m := mX i) (g i) (hmetric i) (hρ i))
    a b hη

theorem eventually_rescaled_ceil_nets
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

end Sequence

end DifferentialGeometry.Geometry.Collapse
