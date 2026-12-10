module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.LGeometry.ReducedLength.LowerBound
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.LGeometry.ReducedVolume.Basic
public import DifferentialGeometry.Analysis.Calculus.ExpBounds

public section

set_option autoImplicit false


namespace DifferentialGeometry.RicciFlow.Perelman

open MeasureTheory Set
open scoped ContDiff ENNReal _root_.Manifold


variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M]
variable {D : Analysis.TimeInterval.RealTimeInterval}

theorem reduced_volume_density_le_exp_of_scalar_lower
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (hS : IsSolutionOn S D)
    {T : ℝ} {x : M} {Z : TangentSpace I x} {v C : ℝ}
    (hv : 0 < v) (hmin : (Z, v ^ 2) ∈ lMinDomain S D T x)
    (hscalar : ∀ s ∈ Icc (0 : ℝ) v,
      -C ≤ S.scalar (T - s ^ 2) (lRegularizedCurve S D T x Z s)) :
    redDensity S T x (lExp S D T x Z (v ^ 2)) (v ^ 2) ≤
      Real.exp (C * v ^ 2 / 3 - ((Module.finrank ℝ E : ℝ) / 2) * Real.log (v ^ 2) -
        ((Module.finrank ℝ E : ℝ) / 2) * Real.log (4 * Real.pi)) := by
  have hlen := redLength_lExp_ge_of_scalar_lower_bound S hS T x Z hmin C (by
    intro s hs
    rw [Real.sqrt_sq hv.le] at hs
    exact hscalar s hs)
  exact redDensity_le_of_redLength_ge S T x (lExp S D T x Z (v ^ 2)) (v ^ 2)
    (C * v ^ 2 / 3) hlen

theorem lRegularizedAction_lExp_ge_of_scalar_lower
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (hS : IsSolutionOn S D)
    {T : ℝ} {x : M} {Z : TangentSpace I x} {v C : ℝ}
    (hv : 0 < v) (hmin : (Z, v ^ 2) ∈ lMinDomain S D T x)
    (hscalar : ∀ s ∈ Icc (0 : ℝ) v,
      -C ≤ S.scalar (T - s ^ 2) (lRegularizedCurve S D T x Z s)) :
    -(2 * C * v ^ 3 / 3) ≤
      lRegularizedAction S T (lRegularizedCurve S D T x Z) 0 v := by
  have hred := redLength_lExp_ge_of_scalar_lower_bound S hS T x Z hmin C (by
    intro s hs
    rw [Real.sqrt_sq hv.le] at hs
    exact hscalar s hs)
  have hvec := (mem_lMinDomain S T x Z (v ^ 2)).1 hmin
  have hlen : lLength S T (fun r : ℝ => lExp S D T x Z r) 0 (v ^ 2) =
      lRegularizedAction S T (lRegularizedCurve S D T x Z) 0 v := by
    change lLength S T (squareRootReparametrization (lRegularizedCurve S D T x Z)) 0 (v ^ 2) = _
    rw [lLength_squareRootReparametrization_eq_lRegularizedAction S T
      (lRegularizedCurve S D T x Z) (v ^ 2) (sq_nonneg v), Real.sqrt_sq hv.le]
  have hred' : -(C * v ^ 2 / 3) ≤
      lCost S T x (lExp S D T x Z (v ^ 2)) (v ^ 2) / (2 * v) := by
    simpa only [redLength, Real.sqrt_sq hv.le] using hred
  have hmul : -(C * v ^ 2 / 3) * (2 * v) ≤
      lCost S T x (lExp S D T x Z (v ^ 2)) (v ^ 2) :=
    (le_div_iff₀ (by positivity : 0 < 2 * v)).mp hred'
  rw [← hlen, hvec.2]
  nlinarith

end DifferentialGeometry.RicciFlow.Perelman
