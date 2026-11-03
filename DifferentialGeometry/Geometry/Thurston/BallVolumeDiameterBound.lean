module

public import DifferentialGeometry.Geometry.Curvature.DimensionTwo.SurfaceEntropyBasic
public import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.Properties
public import DifferentialGeometry.Geometry.Comparison.Distance.Continuity
public import DifferentialGeometry.Geometry.Metric.Distance.Finiteness
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Order.CompletePartialOrder
public import Mathlib.Algebra.Order.Field.Pi
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.Calculus.Rademacher
public import Mathlib.Analysis.Distribution.Distribution
public import Mathlib.Analysis.InnerProductSpace.Completion
public import Mathlib.Analysis.InnerProductSpace.LaxMilgram
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Normed.Lp.SmoothApprox
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Analysis.ODE.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Combinatorics.Enumerative.IncidenceAlgebra
public import Mathlib.Data.Finset.Interval
public import Mathlib.Geometry.Manifold.DerivationBundle
public import Mathlib.Geometry.Manifold.IntegralCurve.UniformTime
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric
public import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
public import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.MeasureTheory.SpecificCodomains.WithLp
public import Mathlib.RingTheory.Derivation.Lie
public import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.Topology.Metrizable.ContinuousMap
public import Mathlib.Topology.Order.IsLocallyClosed
public import Mathlib.Topology.UniformSpace.Ascoli

@[expose] public section

set_option autoImplicit false

noncomputable section

open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.RicciFlow.Perelman.KappaSolutions
open DifferentialGeometry.Integral.Measure
open MeasureTheory Filter Topology Set
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry.Geometry

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [CompactSpace M] [ConnectedSpace M]

private local instance packingMeasurable : MeasurableSpace M := borel M
private local instance packingBorel : BorelSpace M := ⟨rfl⟩

theorem riemannianEDistOf_toReal_lt_of_ball_volume (g : SmoothRiemannianMetric I M) {r v : ℝ}
    (hr : 0 < r) (hv : 0 < v)
    (hball : ∀ z, ENNReal.ofReal v ≤
      riemannianVolumeMeasure I M g {w | riemannianEDistOf g z w < ENNReal.ofReal r})
    (x y : M) : (riemannianEDistOf g x y).toReal < 2 * r * (surfaceArea g / v) := by
  let μ := riemannianVolumeMeasure I M g
  let _ : IsFiniteMeasure μ :=
    riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace (I := I) (M := M) g
  have hcont : ∀ z, Continuous (fun w => riemannianEDistOf g z w) := fun z =>
    DifferentialGeometry.Geometry.Riemannian.continuous_riemannianEDist g z
  have hfin : ∀ z w, riemannianEDistOf g z w ≠ ⊤ := fun z w => riemannianEDistOf_ne_top g z w
  set L := (riemannianEDistOf g x y).toReal with hL
  have hxy : riemannianEDistOf g x y = ENNReal.ofReal L := (ENNReal.ofReal_toReal (hfin x y)).symm
  have hL0 : 0 ≤ L := ENNReal.toReal_nonneg
  set m := ⌊L / (2 * r)⌋₊ with hm
  have hmle : (m : ℝ) ≤ L / (2 * r) := Nat.floor_le (by positivity)
  have hmlt : L / (2 * r) < m + 1 := Nat.lt_floor_add_one _
  have hz : ∀ i : Fin (m + 1), ∃ z, riemannianEDistOf g x z = ENNReal.ofReal (2 * r * i) := by
    intro i
    have hi : (i : ℝ) ≤ m := by exact_mod_cast Nat.lt_succ_iff.mp i.2
    have hle : 2 * r * i ≤ L := by
      rw [le_div_iff₀ (by positivity)] at hmle
      nlinarith
    have hmem : ENNReal.ofReal (2 * r * i) ∈
        Icc (riemannianEDistOf g x x) (riemannianEDistOf g x y) := by
      rw [riemannianEDistOf_self, hxy]
      exact ⟨zero_le, ENNReal.ofReal_le_ofReal hle⟩
    obtain ⟨z, hz⟩ := intermediate_value_univ x y (hcont x) hmem
    exact ⟨z, hz⟩
  choose z hzd using hz
  let B : Fin (m + 1) → Set M := fun i => {w | riemannianEDistOf g (z i) w < ENNReal.ofReal r}
  have hBmeas : ∀ i, MeasurableSet (B i) := fun i =>
    (isOpen_lt (hcont (z i)) continuous_const).measurableSet
  have hsep : ∀ i j : Fin (m + 1), (i : ℕ) < j → ∀ w, w ∈ B i → w ∈ B j → False := by
    intro i j hij w hwi hwj
    have hdi : (riemannianEDistOf g (z i) w).toReal < r :=
      (ENNReal.lt_ofReal_iff_toReal_lt (hfin _ _)).mp hwi
    have hdj : (riemannianEDistOf g w (z j)).toReal < r := by
      rw [riemannianEDistOf_comm]
      exact (ENNReal.lt_ofReal_iff_toReal_lt (hfin _ _)).mp hwj
    have h1 := riemannianEDistOf_toReal_triangle g x (z i) (z j) (hfin _ _) (hfin _ _)
    have h2 := riemannianEDistOf_toReal_triangle g (z i) w (z j) (hfin _ _) (hfin _ _)
    rw [hzd i, hzd j, ENNReal.toReal_ofReal (by positivity),
      ENNReal.toReal_ofReal (by positivity)] at h1
    have hij' : (i : ℝ) + 1 ≤ j := by exact_mod_cast hij
    nlinarith
  have hdisj : Pairwise (Function.onFun Disjoint B) := by
    intro i j hij
    rw [Function.onFun, Set.disjoint_left]
    intro w hwi hwj
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with h | h
    · exact hsep i j h w hwi hwj
    · exact hsep j i h w hwj hwi
  have hsum : ((m + 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal v ≤ μ univ := by
    calc ((m + 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal v = ∑ _i : Fin (m + 1), ENNReal.ofReal v := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ ∑ i, μ (B i) := Finset.sum_le_sum fun i _ => hball (z i)
      _ = μ (⋃ i, B i) := by rw [measure_iUnion hdisj hBmeas, tsum_fintype]
      _ ≤ μ univ := measure_mono (subset_univ _)
  have hreal : ((m : ℝ) + 1) * v ≤ surfaceArea g := by
    have h := ENNReal.toReal_mono (measure_ne_top μ univ) hsum
    rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal hv.le] at h
    simpa only [surfaceArea, measureReal_def, Nat.cast_add, Nat.cast_one] using h
  have h1 : L < 2 * r * (m + 1) := by
    rw [div_lt_iff₀ (by positivity)] at hmlt
    linarith
  have h2 : (m : ℝ) + 1 ≤ surfaceArea g / v := by
    rw [le_div_iff₀ hv]
    exact hreal
  calc L < 2 * r * (m + 1) := h1
    _ ≤ 2 * r * (surfaceArea g / v) := by gcongr

end DifferentialGeometry.Geometry
