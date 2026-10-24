import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass
import DifferentialGeometry.Geometry.Flow.RicciFlow.Extinction.Families.AffineComparison
import DifferentialGeometry.Analysis.Calculus.Comparison.DiniIntegral
import DifferentialGeometry.Analysis.Integration.IntervalUnion
import DifferentialGeometry.Analysis.Integration.WeightedBadSet
import DifferentialGeometry.Analysis.ODE.Comparison.GapComparison

noncomputable section
open Bundle Manifold Set MeasureTheory Filter intervalIntegral
open scoped Manifold ContDiff Topology
open DifferentialGeometry.Geometry.Curvature

namespace DifferentialGeometry.RicciFlow.Extinction.Families
open CurveShortening

variable {g' g phi : ℝ → ℝ} {a b : ℝ}

private theorem sub_le_integral_of_upperDini_of_le_Ico (hab : a ≤ b)
    (hcont : ContinuousOn g (Icc a b)) (hDini : ∀ x ∈ Ico a b, ∀ r : ℝ, g' x < r →
      ∀ᶠ z in 𝓝[>] x, slope g x z < r)
    (phiint : IntegrableOn phi (Icc a b)) (hphig : ∀ x ∈ Ico a b, g' x ≤ phi x) :
    g b - g a ≤ ∫ y in a..b, phi y := by
  exact DifferentialGeometry.Analysis.sub_le_integral_of_upperDini_le hab hcont hDini phiint hphig

private theorem missing_time_Ico_eq_Icc (intervals : Finset (ℝ × ℝ)) (a b : ℝ) :
    volume (Icc a b \ {t | ∃ uv ∈ intervals, t ∈ Ico uv.1 uv.2}) =
      volume (Icc a b \ {t | ∃ uv ∈ intervals, t ∈ Icc uv.1 uv.2}) := by
  exact DifferentialGeometry.Analysis.volume_sdiff_iUnion_Ico_eq_volume_sdiff_iUnion_Icc intervals a b

private theorem weighted_error_integral {F : ℝ → ℝ} {a b R error K mu : ℝ}
    {bad : Set ℝ} (hab : a ≤ b) (hF : ContinuousOn F (Icc a b))
    (hF0 : ∀ x ∈ Icc a b, 0 ≤ F x) (hFR : ∀ x ∈ Icc a b, F x ≤ R)
    (hR : 0 ≤ R) (he : 0 ≤ error) (hK : 0 ≤ K) (hmu : 0 ≤ mu)
    (hbad : MeasurableSet bad) (hsub : bad ⊆ Icc a b)
    (hm : volume bad ≤ ENNReal.ofReal mu) :
    IntegrableOn (fun x => error * F x + bad.indicator (fun y => K * F y) x) (Icc a b) ∧
    (∫ x in a..b, error * F x + bad.indicator (fun y => K * F y) x) ≤
      R * (error * (b - a) + K * mu) := by
  exact DifferentialGeometry.Analysis.integral_weighted_add_indicator_le hab hF hF0 hFR hR he hK hmu hbad hsub hm


variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [CompleteSpace E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {Q : Type*} [TopologicalSpace Q] [ChartedSpace H Q] [IsManifold I ∞ Q]
    [SigmaCompactSpace Q] [hT2 : T2Space Q] [hCompact : CompactSpace Q]
    [hConnected : ConnectedSpace Q] [hBoundary : I.Boundaryless]
    {D : RealTimeInterval} {a b : ℝ}

include hT2 hCompact hConnected hBoundary

omit [SigmaCompactSpace Q] hBoundary in
theorem rfs_width_gap_comparison (B : RicciBackground (I := I) (M := Q) D a b)
    (f : ℝ → ℝ) (Abar Cup mu error : ℝ)
    (hAbar : 0 ≤ Abar) (hCup : 0 ≤ Cup) (hmu : 0 ≤ mu) (herror : 0 ≤ error)
    (hcontinuous : ContinuousOn f (Icc a b))
    (hrange : ∀ t ∈ Icc a b, 0 ≤ f t ∧ f t ≤ Abar)
    (hup : ∀ s ∈ Icc a b, ∀ t ∈ Icc s b, f t - f s ≤ Cup * (t - s))
    (intervals : Finset (ℝ × ℝ))
    (hintervals : ∀ uv ∈ intervals, a < uv.1 ∧ uv.1 ≤ uv.2 ∧ uv.2 < b)
    (hgap : volume (Icc a b \ {t | ∃ uv ∈ intervals, t ∈ Icc uv.1 uv.2}) ≤
      ENNReal.ofReal mu)
    (hDini : ∀ uv ∈ intervals, ∀ v ∈ Ico uv.1 uv.2,
      ∀ epsilon > 0, ∃ delta > 0, ∀ h ∈ Ioo (0 : ℝ) delta, v + h ≤ uv.2 →
        (f (v + h) - f v) / h ≤
          -2 * Real.pi - halfScalarMinimum B.family v * f v + error + epsilon) :
    f b ≤ affineComparison B.family a b (f a) +
      Real.exp (2 * scalarComparisonBound B.family a b * (b - a)) *
        (error * (b - a) + (Cup + scalarComparisonBound B.family a b * Abar + 2 * Real.pi) * mu) := by
  let _ := hAbar
  obtain ⟨hrho, _, hM, hbound, _⟩ := rfs_width_flow_background B
  have hmain := DifferentialGeometry.Analysis.le_exp_integral_comparison_of_upperDini_on_good_windows
    (rho := halfScalarMinimum B.family) (A := Abar) (M := scalarComparisonBound B.family a b)
    B.lt.le hrho hbound hcontinuous (fun t ht => (hrange t ht).1)
    (fun t ht => (hrange t ht).2) hCup hmu herror hup intervals hintervals hgap hDini
  convert hmain using 2
  simp only [affineComparison, areaIntegratingFactor, halfScalarMinimum,
    intervalIntegral.integral_div]
  ring_nf


end DifferentialGeometry.RicciFlow.Extinction.Families
