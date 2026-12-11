module

public import DifferentialGeometry.Geometry.Comparison.CurvatureRescaling
public import DifferentialGeometry.Geometry.Curvature.CurvatureRadius.Convergence
public import DifferentialGeometry.Geometry.Curvature.CurvatureRadius.NegativePlane
public import DifferentialGeometry.Geometry.Curvature.CurvatureRadius.VolumeScale
public import DifferentialGeometry.Geometry.Curvature.CurvatureRadius.Balls
public import DifferentialGeometry.Geometry.Metric.LocalAllOrdersScaled
public import DifferentialGeometry.Geometry.Metric.NoncollapseLocalization
public import DifferentialGeometry.Analysis.LinearAlgebra.FinrankIdentities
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
public import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
public import Mathlib.Topology.Metrizable.ContinuousMap
public import Mathlib.Topology.Order.IsLocallyClosed
public import Mathlib.Topology.UniformSpace.Ascoli
public import DifferentialGeometry.Geometry.Curvature.Metric.DerivativeNormScaling

@[expose] public section

set_option autoImplicit false

noncomputable section

section CurvatureBuffers

open DifferentialGeometry DifferentialGeometry.Geometry.Curvature.CurvatureRadius
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry.Geometry.Collapse

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

theorem curvatureRadius_le_add_three_of_negative_plane (g : SmoothRiemannianMetric I M)
    {p q : M} {D : ℝ} (hD : 0 ≤ D)
    (hq : riemannianEDistOf g p q ≤ ENNReal.ofReal (D + 101 / 100))
    (v w : TangentSpace I q)
    (hgram : 0 < g.inner q v v * g.inner q w w - g.inner q v w ^ 2)
    (hneg : metricRm04StandardAt g q v w w v ≤
      -(1 / 8) * (g.inner q v v * g.inner q w w - g.inner q v w ^ 2)) :
    curvatureRadius g p ≤ ENNReal.ofReal (D + 3) := by
  have hs : (0 : ℝ) < D + 3 := by linarith
  apply curvatureRadius_le_of_negative_plane g hs
    (hq.trans (ENNReal.ofReal_le_ofReal (by linarith))) v w hgram _ hneg
  have h9 : (9 : ℝ) ≤ (D + 3) ^ 2 := by nlinarith
  calc ((D + 3) ^ 2)⁻¹ ≤ (9 : ℝ)⁻¹ := inv_anti₀ (by norm_num) h9
    _ < 1 / 8 := by norm_num

theorem zeroBall_small_of_negative_plane (g : SmoothRiemannianMetric I M) {z x : M}
    {R₀ V ρ n : ℝ} (hx : x ∈ riemannianBallOf g z R₀) (hR₀ : R₀ ≤ V * ρ) (hρ : 0 < ρ)
    (hVn : V < n) (hscale : ENNReal.ofReal (n * ρ) < curvatureRadius g z)
    (v w : TangentSpace I x)
    (hgram : 0 < g.inner x v v * g.inner x w w - g.inner x v w ^ 2)
    (hneg : metricRm04StandardAt g x v w w v ≤
      -(1 / 8) * (g.inner x v v * g.inner x w w - g.inner x v w ^ 2)) :
    curvatureRadius g z < 3 ∧ ρ < 3 / n ∧ R₀ < 3 * V / n := by
  have hR₀pos : 0 < R₀ := by
    have h : riemannianEDistOf g z x < ENNReal.ofReal R₀ := hx
    exact ENNReal.ofReal_pos.mp (zero_le.trans_lt h)
  have hVpos : 0 < V := pos_of_mul_pos_left (hR₀pos.trans_le hR₀) hρ.le
  have hn : 0 < n := hVpos.trans hVn
  set s := max (V * ρ) (29 / 10) with hsdef
  have hs : 0 < s := lt_max_of_lt_right (by norm_num)
  have hzx : riemannianEDistOf g z x ≤ ENNReal.ofReal s :=
    (le_of_lt hx).trans (ENNReal.ofReal_le_ofReal (hR₀.trans (le_max_left _ _)))
  have hκ : (s ^ 2)⁻¹ < 1 / 8 := by
    have h : (29 / 10 : ℝ) ^ 2 ≤ s ^ 2 :=
      pow_le_pow_left₀ (by norm_num) (le_max_right _ _) 2
    calc (s ^ 2)⁻¹ ≤ ((29 / 10 : ℝ) ^ 2)⁻¹ := inv_anti₀ (by norm_num) h
      _ < 1 / 8 := by norm_num
  have hR := curvatureRadius_le_of_negative_plane g hs hzx v w hgram hκ hneg
  have hns : n * ρ < s :=
    (ENNReal.ofReal_lt_ofReal_iff hs).mp (hscale.trans_le hR)
  have hVρ : V * ρ < n * ρ := mul_lt_mul_of_pos_right hVn hρ
  have hs29 : s = 29 / 10 := by
    rcases max_choice (V * ρ) (29 / 10) with h | h
    · rw [hsdef, h] at hns
      exact absurd hns (not_lt.mpr hVρ.le)
    · exact h
  rw [hs29] at hR hns
  refine ⟨hR.trans_lt ?_, ?_, ?_⟩
  · rw [show (3 : ℝ≥0∞) = ENNReal.ofReal 3 by norm_num]
    exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by norm_num)
  · rw [lt_div_iff₀ hn]
    linarith
  · rw [lt_div_iff₀ hn]
    nlinarith

end DifferentialGeometry.Geometry.Collapse

end CurvatureBuffers

section NormalizedCenterData

open DifferentialGeometry DifferentialGeometry.Geometry.Curvature.CurvatureRadius
open DifferentialGeometry.Geometry.Curvature
open Set
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry.Geometry.Collapse

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

def normalizedCenterMetric (g : SmoothRiemannianMetric I M) (ρ : ℝ) (hρ : 0 < ρ) :
    SmoothRiemannianMetric I M :=
  scaleMetric (ρ ^ 2)⁻¹ (inv_pos.mpr (sq_pos_of_pos hρ)) g

theorem normalizedCenterMetric_ball (g : SmoothRiemannianMetric I M)
    {ρ : ℝ} (hρ : 0 < ρ) (p : M) (R : ℝ) :
    riemannianBallOf (normalizedCenterMetric g ρ hρ) p R = riemannianBallOf g p (R * ρ) := by
  have hs : Real.sqrt ((ρ ^ 2)⁻¹) = ρ⁻¹ := by
    rw [Real.sqrt_inv, Real.sqrt_sq_eq_abs, abs_of_pos hρ]
  have he : Real.sqrt ((ρ ^ 2)⁻¹) * (R * ρ) = R := by
    rw [hs]
    field_simp
  unfold normalizedCenterMetric
  simpa only [he] using
    riemannianBallOf_scaleMetric (ρ ^ 2)⁻¹ (inv_pos.mpr (sq_pos_of_pos hρ)) g p (R * ρ)

section Curvature

variable [FiniteDimensional ℝ E] [CompleteSpace E] [T2Space M]

omit [CompleteSpace E] in
theorem normalizedCenterMetric_sectional_buffer (g : SmoothRiemannianMetric I M)
    (p : M) {α u ρ : ℝ} (hα : 0 < α) (hu : 0 < u) (hρ : 0 < ρ)
    (hρu : ρ ≤ 2 * u) (hscale : ENNReal.ofReal (α * u) ≤ curvatureRadius g p) :
    ∀ y ∈ riemannianBallOf (normalizedCenterMetric g ρ hρ) p (α / 4),
      Comparison.SectionalBoundedBelowAt (normalizedCenterMetric g ρ hρ) y (-((α / 4) ^ 2)⁻¹) := by
  intro y hy
  rw [normalizedCenterMetric_ball] at hy
  have hstrict : α / 4 * ρ < α * u := by nlinarith
  have hlt : ENNReal.ofReal (α / 4 * ρ) < curvatureRadius g p :=
    ((ENNReal.ofReal_lt_ofReal_iff (mul_pos hα hu)).mpr hstrict).trans_le hscale
  have hsec := sectionalBoundedBelowAt_of_lt_curvatureRadius g hlt hy
  unfold normalizedCenterMetric
  apply (Comparison.SectionalBoundedBelowAt.scaleMetric_iff _).mpr
  have he : -((α / 4) ^ 2)⁻¹ * (ρ ^ 2)⁻¹ = -((α / 4 * ρ) ^ 2)⁻¹ := by
    rw [mul_pow, mul_inv]
    ring
  rwa [he]

theorem normalizedCenterMetric_derivative (g : SmoothRiemannianMetric I M)
    {ρ : ℝ} (hρ : 0 < ρ) (k : ℕ) (x : M) :
    curvatureDerivativeNorm (normalizedCenterMetric g ρ hρ) k x =
      ρ ^ (k + 2) * curvatureDerivativeNorm g k x := by
  unfold normalizedCenterMetric
  simpa only [Real.sqrt_sq_eq_abs, abs_of_pos hρ] using
    curvatureDerivativeNorm_scaleMetric_inv g (ρ ^ 2) (sq_pos_of_pos hρ) k x

theorem normalizedCenterMetric_derivative_bounds (g : SmoothRiemannianMetric I M)
    (p : M) (K : ℕ) (A : ℝ → ℝ) {α u ρ : ℝ}
    (hu : 0 < u) (hρ : 0 < ρ) (hρu : ρ ≤ 2 * u)
    (hA : ∀ C, 0 < C → 0 ≤ A C)
    (hcurv : ∀ C, 0 < C → C < α → ∀ k ≤ K,
      ∀ y ∈ riemannianBallOf g p (C * u),
        curvatureDerivativeNorm g k y ≤ A C * (u ^ (k + 2))⁻¹) :
    ∀ R, 0 < R → 2 * R + 2 < α → ∀ k ≤ K,
      ∀ y ∈ riemannianBallOf (normalizedCenterMetric g ρ hρ) p R,
        curvatureDerivativeNorm (normalizedCenterMetric g ρ hρ) k y ≤
          (2 : ℝ) ^ (K + 2) * A (2 * R + 2) := by
  intro R hR hRα k hk y hy
  rw [normalizedCenterMetric_ball] at hy
  have hC : 0 < 2 * R + 2 := by linarith
  have hbound := hcurv (2 * R + 2) hC hRα k hk y
    (riemannianBallOf_mono g p (by nlinarith : R * ρ ≤ (2 * R + 2) * u) hy)
  rw [normalizedCenterMetric_derivative]
  have hratio : 0 ≤ ρ / u := (div_pos hρ hu).le
  have hratio2 : ρ / u ≤ 2 := (div_le_iff₀ hu).mpr hρu
  have hpower : (ρ / u) ^ (k + 2) ≤ (2 : ℝ) ^ (K + 2) :=
    (pow_le_pow_left₀ hratio hratio2 _).trans (pow_le_pow_right₀ (by norm_num) (by omega))
  calc
    _ ≤ ρ ^ (k + 2) * (A (2 * R + 2) * (u ^ (k + 2))⁻¹) :=
      mul_le_mul_of_nonneg_left hbound (pow_nonneg hρ.le _)
    _ = (ρ / u) ^ (k + 2) * A (2 * R + 2) := by rw [div_pow, div_eq_mul_inv]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hpower (hA _ hC)

theorem normalizedCenterMetric_common_test_range (g : SmoothRiemannianMetric I M)
    (p : M) (K : ℕ) (A : ℝ → ℝ) {α u ρ B : ℝ}
    (hu : 0 < u) (hρ : 0 < ρ) (hρu : ρ ≤ 2 * u)
    (hA : ∀ C, 0 < C → 0 ≤ A C) (hα : 2 * B + 2 < α)
    (hcurv : ∀ C, 0 < C → C < α → ∀ k ≤ K,
      ∀ y ∈ riemannianBallOf g p (C * u),
        curvatureDerivativeNorm g k y ≤ A C * (u ^ (k + 2))⁻¹) :
    ∀ R, 0 < R → R < B → ∀ k ≤ K,
      ∀ y ∈ riemannianBallOf (normalizedCenterMetric g ρ hρ) p R,
        curvatureDerivativeNorm (normalizedCenterMetric g ρ hρ) k y ≤
          (2 : ℝ) ^ (K + 2) * A (2 * R + 2) := by
  intro R hR hRB
  exact normalizedCenterMetric_derivative_bounds g p K A hu hρ hρu hA hcurv R hR (by linarith)

end Curvature

end DifferentialGeometry.Geometry.Collapse

end NormalizedCenterData
