module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.LGeometry.ReducedLength.LowerBound
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.LGeometry.ReducedVolume.Basic

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.RicciFlow.Perelman

open MeasureTheory Set
open scoped ContDiff ENNReal _root_.Manifold

open DifferentialGeometry.Geometry.Curvature

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M]
variable {D : RealTimeInterval}

theorem reduced_volume_density_le_exp_of_scalar_lower
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {T : ℝ} {x : M} {Z : TangentSpace I x} {v C : ℝ}
    (hv : 0 < v) (hmin : (Z, v ^ 2) ∈ lMinDomain S T x)
    (hscalar : ∀ s ∈ Icc (0 : ℝ) v,
      -C ≤ S.scalar (T - s ^ 2) (lRegularizedCurve S T x Z s)) :
    redDensity S T x (lExp S T x Z (v ^ 2)) (v ^ 2) ≤
      Real.exp (C * v ^ 2 / 3 - ((Module.finrank ℝ E : ℝ) / 2) * Real.log (v ^ 2) -
        ((Module.finrank ℝ E : ℝ) / 2) * Real.log (4 * Real.pi)) := by
  have hlen := redLength_lExp_ge_of_scalar_lower_bound S hS T x Z hmin C (by
    intro s hs
    rw [Real.sqrt_sq hv.le] at hs
    exact hscalar s hs)
  exact redDensity_le_of_redLength_ge S T x (lExp S T x Z (v ^ 2)) (v ^ 2)
    (C * v ^ 2 / 3) hlen

theorem lRegularizedAction_lExp_ge_of_scalar_lower
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {T : ℝ} {x : M} {Z : TangentSpace I x} {v C : ℝ}
    (hv : 0 < v) (hmin : (Z, v ^ 2) ∈ lMinDomain S T x)
    (hscalar : ∀ s ∈ Icc (0 : ℝ) v,
      -C ≤ S.scalar (T - s ^ 2) (lRegularizedCurve S T x Z s)) :
    -(2 * C * v ^ 3 / 3) ≤
      lRegularizedAction S T (lRegularizedCurve S T x Z) 0 v := by
  have hred := redLength_lExp_ge_of_scalar_lower_bound S hS T x Z hmin C (by
    intro s hs
    rw [Real.sqrt_sq hv.le] at hs
    exact hscalar s hs)
  have hvec := (mem_lMinDomain S T x Z (v ^ 2)).1 hmin
  have hlen : lLength S T (fun r : ℝ => lExp S T x Z r) 0 (v ^ 2) =
      lRegularizedAction S T (lRegularizedCurve S T x Z) 0 v := by
    change lLength S T (squareRootReparametrization (lRegularizedCurve S T x Z)) 0 (v ^ 2) = _
    rw [lLength_squareRootReparametrization_eq_lRegularizedAction S T
      (lRegularizedCurve S T x Z) (v ^ 2) (sq_nonneg v), Real.sqrt_sq hv.le]
  have hred' : -(C * v ^ 2 / 3) ≤
      lCost S T x (lExp S T x Z (v ^ 2)) (v ^ 2) / (2 * v) := by
    simpa only [redLength, Real.sqrt_sq hv.le] using hred
  have hmul : -(C * v ^ 2 / 3) * (2 * v) ≤
      lCost S T x (lExp S T x Z (v ^ 2)) (v ^ 2) :=
    (le_div_iff₀ (by positivity : 0 < 2 * v)).mp hred'
  rw [← hlen, hvec.2]
  nlinarith

theorem exp_neg_div_two_mul_le_exp_of_lower_bound
    {A v C : ℝ} (hv : 0 < v)
    (hA : -(2 * C / 3) * v ^ 3 ≤ A) :
    ENNReal.ofReal (Real.exp (-A / (2 * v) - (3 / 2 : ℝ) * Real.log (v ^ 2) -
        (3 / 2 : ℝ) * Real.log (4 * Real.pi))) ≤
      ENNReal.ofReal (Real.exp (C * v ^ 2 / 3 - (3 / 2 : ℝ) * Real.log (v ^ 2) -
        (3 / 2 : ℝ) * Real.log (4 * Real.pi))) := by
  apply ENNReal.ofReal_le_ofReal
  apply Real.exp_le_exp.mpr
  have hdiv : -A / (2 * v) ≤ C * v ^ 2 / 3 := by
    rw [div_le_iff₀ (by positivity : 0 < 2 * v)]
    nlinarith
  linarith

theorem iSup₂_exp_neg_div_two_mul_le_exp_of_lower_bound
    {ι : Type*} {p : ι → Prop} (A : ι → ℝ) {v C : ℝ} (hv : 0 < v)
    (h : ∀ i, p i → -(2 * C / 3) * v ^ 3 ≤ A i) :
    (⨆ i, ⨆ (_ : p i), ENNReal.ofReal (Real.exp (-A i / (2 * v) -
        (3 / 2 : ℝ) * Real.log (v ^ 2) - (3 / 2 : ℝ) * Real.log (4 * Real.pi)))) ≤
      ENNReal.ofReal (Real.exp (C * v ^ 2 / 3 - (3 / 2 : ℝ) * Real.log (v ^ 2) -
        (3 / 2 : ℝ) * Real.log (4 * Real.pi))) := by
  refine iSup_le fun i => iSup_le fun hi => ?_
  exact exp_neg_div_two_mul_le_exp_of_lower_bound hv (h i hi)

end DifferentialGeometry.RicciFlow.Perelman
