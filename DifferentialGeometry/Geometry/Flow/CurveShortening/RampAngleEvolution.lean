module

public import DifferentialGeometry.Analysis.Parabolic.MaximumPrinciple.PeriodicComparison
public import DifferentialGeometry.Geometry.Flow.CurveShortening.Ramps

@[expose] public section

noncomputable section

open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic

namespace DifferentialGeometry.RicciFlow.Extinction.CurveShortening

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [CompleteSpace E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

omit [FiniteDimensional ℝ E] [CompleteSpace E] in
theorem ProductCurve.speed_pos_of_immersed (c : ProductCurve M) (g : ℝ → SmoothRiemannianMetric I M)
    (lambda : ℝ) (hlambda : 0 < lambda) {J : Set ℝ} (hc : c.ImmersedOn (I := I) J)
    (x t : ℝ) (ht : t ∈ J) :
    0 < c.speed g lambda x t := by
  have hX : c.X (I := I) x t ≠ 0 := hc x t ht
  have hinner : 0 < c.inner g lambda x t (c.X (I := I) x t) (c.X (I := I) x t) := by
    rw [ProductCurve.inner]
    simp only [ProductCurve.X]
    rcases eq_or_ne (c.projection.X (I := I) x t) 0 with h | h
    · have h2 : deriv (fun z => c.y z t) x ≠ 0 := fun h2 => hX (Prod.ext h h2)
      have hzero : (g t).inner (c.projection.lift x t) 0 0 = 0 := by simp
      have h4 : 0 < lambda ^ 2 := by positivity
      have h3 : 0 < (deriv (fun z => c.y z t) x) ^ 2 := by positivity
      have h5 := mul_pos h4 h3
      rw [h, hzero, zero_add]
      simpa [pow_two, mul_assoc] using h5
    · have hpos : 0 < (g t).inner (c.projection.lift x t) (c.projection.X (I := I) x t)
          (c.projection.X (I := I) x t) := (g t).pos _ _ h
      nlinarith [sq_nonneg (deriv (fun z => c.y z t) x), sq_nonneg lambda]
  rw [ProductCurve.speed]
  exact Real.sqrt_pos.mpr hinner

omit [FiniteDimensional ℝ E] [CompleteSpace E] in
theorem le_zero_ds_ds_of_isLocalMin (c : ProductCurve M) (g : ℝ → SmoothRiemannianMetric I M)
    (lambda : ℝ) (f : ℝ → ℝ → ℝ) (x t : ℝ)
    (hs : DifferentiableAt ℝ (fun y => c.speed g lambda y t) x)
    (hspos : 0 < c.speed g lambda x t)
    (hw : DifferentiableAt ℝ (fun y => f y t) x)
    (hw2 : DifferentiableAt ℝ (fun y => deriv (fun z => f z t) y) x)
    (hmin : IsLocalMin (fun y => f y t) x) :
    0 ≤ c.ds g lambda (fun x t => c.ds g lambda f x t) x t := by
  have hd1 : HasDerivAt (fun z => deriv (fun y => f y t) z)
      (deriv (fun y => deriv (fun z => f z t) y) x) x := hw2.hasDerivAt
  have hd0 : HasDerivAt (fun z => (c.speed g lambda z t)⁻¹)
      (-deriv (fun z => c.speed g lambda z t) x / c.speed g lambda x t ^ 2) x :=
    hs.hasDerivAt.inv (ne_of_gt hspos)
  have hprod : HasDerivAt (fun z => (c.speed g lambda z t)⁻¹ * deriv (fun y => f y t) z)
      ((-deriv (fun z => c.speed g lambda z t) x / c.speed g lambda x t ^ 2) *
          deriv (fun y => f y t) x +
        (c.speed g lambda x t)⁻¹ * deriv (fun y => deriv (fun z => f z t) y) x) x :=
    hd0.mul hd1
  have hB : 0 ≤ deriv (fun y => deriv (fun z => f z t) y) x :=
    IsLocalMin.second_deriv_nonneg hmin hw.hasDerivAt hw2.hasDerivAt
  have h0 : deriv (fun y => f y t) x = 0 := hmin.deriv_eq_zero
  rw [ProductCurve.ds]
  simp only [ProductCurve.ds]
  rw [hprod.deriv, h0]
  simp only [mul_zero, zero_add]
  exact mul_nonneg (le_of_lt (inv_pos.mpr hspos))
    (mul_nonneg (le_of_lt (inv_pos.mpr hspos)) hB)

end DifferentialGeometry.RicciFlow.Extinction.CurveShortening
namespace DifferentialGeometry.RicciFlow.Extinction.CurveShortening

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [CompleteSpace E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [SigmaCompactSpace M] [T2Space M] [CompactSpace M] [Nonempty M] [I.Boundaryless]
    {D : RealTimeInterval} {a b s v : ℝ}

end DifferentialGeometry.RicciFlow.Extinction.CurveShortening
namespace DifferentialGeometry.RicciFlow.Extinction.CurveShortening

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [CompleteSpace E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [SigmaCompactSpace M] [T2Space M] [CompactSpace M] [Nonempty M] [I.Boundaryless]
    {D : RealTimeInterval} {a b : ℝ}

end DifferentialGeometry.RicciFlow.Extinction.CurveShortening
