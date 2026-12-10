module

public import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.Scaling
public import DifferentialGeometry.Geometry.Comparison.Volume.DiffeomorphVolume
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
public import Mathlib.Geometry.Manifold.Riemannian.Basic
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
public import DifferentialGeometry.Analysis.Integration.Entropy.MulLogMinimum

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Geometry.Curvature

open MeasureTheory
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open scoped _root_.Manifold ContDiff ENNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by decide)

def surfaceArea (g : SmoothRiemannianMetric I M) : ℝ :=
  (riemannianVolumeMeasure (I := I) (M := M) g).real Set.univ

omit [CompleteSpace E] in
theorem surfaceVolume_scaleMetric
    (g : SmoothRiemannianMetric I M) (hdim : Module.finrank ℝ E = 2)
    (c : ℝ) (hc : 0 < c) :
    riemannianVolumeMeasure (I := I) (M := M) (scaleMetric c hc g) =
      ENNReal.ofReal c • riemannianVolumeMeasure (I := I) (M := M) g := by
  have h := volume_scaleMetric (I := I) (M := M) c hc g
  rw [hdim, ← ENNReal.ofReal_pow (Real.sqrt_nonneg c), Real.sq_sqrt hc.le] at h
  exact h

omit [CompleteSpace E] in
theorem surfaceArea_scaleMetric
    (g : SmoothRiemannianMetric I M) (hdim : Module.finrank ℝ E = 2)
    (c : ℝ) (hc : 0 < c) :
    surfaceArea (scaleMetric c hc g) = c * surfaceArea g := by
  unfold surfaceArea
  rw [surfaceVolume_scaleMetric g hdim c hc, measureReal_ennreal_smul_apply,
    ENNReal.toReal_ofReal hc.le]


section Pullback

variable {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  [T2Space N] [CompactSpace N] [I.Boundaryless]

private local instance : MeasurableSpace N := borel N
private local instance : BorelSpace N := ⟨rfl⟩
private local instance : IsManifold I 1 N := IsManifold.of_le (n := ∞) (by decide)

omit [CompleteSpace E] in
theorem integral_pullbackMetric_comp
    (g : SmoothRiemannianMetric I N) (Phi : M ≃ₘ⟮I, I⟯ N) (f : N → ℝ) :
    (∫ x, f (Phi x)
      ∂(riemannianVolumeMeasure (I := I) (M := M) (DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric g Phi))) =
      ∫ y, f y ∂(riemannianVolumeMeasure (I := I) (M := N) g) :=
  (DifferentialGeometry.Geometry.Comparison.Volume.measurePreserving_riemannianVolume_pullback g Phi).integral_comp
    Phi.toHomeomorph.measurableEmbedding f

omit [CompleteSpace E] in
theorem surfaceArea_pullbackMetric
    (g : SmoothRiemannianMetric I N) (Phi : M ≃ₘ⟮I, I⟯ N) :
    surfaceArea (DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric g Phi) = surfaceArea g := by
  have h := integral_pullbackMetric_comp g Phi (fun _ => (1 : ℝ))
  simpa only [integral_const, smul_eq_mul, mul_one, surfaceArea] using h

end Pullback

end DifferentialGeometry.Geometry.Curvature

end
