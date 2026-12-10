module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.LGeometry.Cost.ChartRamp
public import DifferentialGeometry.Topology.Order.Interval

public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.RicciFlow.Perelman

open _root_.Bundle MeasureTheory Set
open scoped ContDiff _root_.Manifold _root_.Topology NNReal
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.RicciFlow

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners ℝ E H}
variable {M : Type u} [PseudoMetricSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M]
variable {D : Analysis.TimeInterval.RealTimeInterval}

theorem lRampAction_uniform_bound_on_compact
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (hS : IsSolutionOn (I := I) S D)
    {t₀ t₁ omega : ℝ} (ht₀omega : t₀ ≤ omega)
    (hreg : Icc t₀ t₁ ⊆ D.regular) (p : M)
    {K : Set E} (hKc : IsCompact K)
    (hKchart : K ⊆ interior (extChartAt I p).target) :
    ∃ Cg Cs : ℝ, 0 ≤ Cg ∧ 0 ≤ Cs ∧
      ∀ {T a L : ℝ} {y z : E}, T ≤ omega → ∀ (hL : 0 < L),
        (∀ r ∈ Icc (0 : ℝ) L, T - (a + r) ^ 2 ∈ Icc t₀ t₁) →
        MapsTo (lChartRamp y z hL.le).toFun (Icc (0 : ℝ) L) K →
        lChartAction S D T a p (lChartRamp y z hL.le) ≤
          (Cg / 2) * (‖z - y‖ ^ 2 / L) + Cs * L := by
  obtain ⟨Cg, hCg⟩ := DifferentialGeometry.Geometry.Operator.Family.Gram.chartGramOp_bound (I := I) hS.smoothMetric hreg
    isCompact_Icc p hKchart hKc
  let hSc : ScalarContinuousOn (I := I) (M := M) S D := ⟨hS.scalarCont⟩
  let Lm : Set M := (extChartAt I p).symm '' K
  have hLc : IsCompact Lm := hKc.image_of_continuousOn
    ((continuousOn_extChartAt_symm p).mono
      (fun x hx => interior_subset (hKchart hx)))
  have hscalar : ContinuousOn (fun q : ℝ × M => S.scalar q.1 q.2)
      (Icc t₀ t₁ ×ˢ Lm) := by
    apply hSc.scalar_continuousOn.mono
    intro q hq
    exact ⟨D.regular_subset (hreg hq.1), trivial⟩
  obtain ⟨C₀, hC₀⟩ :=
    (isCompact_Icc.prod hLc).exists_bound_of_continuousOn hscalar
  let C : ℝ := max C₀ 0
  let Cs : ℝ := 2 * (omega - t₀) * C
  have hC : 0 ≤ C := le_max_right _ _
  have homega : 0 ≤ omega - t₀ := sub_nonneg.mpr ht₀omega
  refine ⟨Cg, Cs, NNReal.coe_nonneg Cg,
    mul_nonneg (mul_nonneg (by norm_num) homega) hC, ?_⟩
  intro T a L y z hT hL htime hrange
  apply lRampAct_bound (I := I) S hS T a p hL
  · intro r hr
    exact hreg (htime r hr)
  · intro r hr
    exact hKchart (hrange hr)
  · intro r hr
    exact hCg (T - (a + r) ^ 2,
      (lChartRamp y z hL.le).toFun r) ⟨htime r hr, hrange hr⟩
  · intro r hr
    have hforward := htime r hr
    have hsquare : (a + r) ^ 2 ≤ omega - t₀ := by
      linarith [hforward.1, hT]
    have hscalar₀ := hC₀
      (T - (a + r) ^ 2,
        (extChartAt I p).symm ((lChartRamp y z hL.le).toFun r))
      ⟨hforward, ⟨(lChartRamp y z hL.le).toFun r, hrange hr, rfl⟩⟩
    rw [Real.norm_eq_abs] at hscalar₀
    have hscalarC :
        |S.scalar (T - (a + r) ^ 2)
          ((extChartAt I p).symm ((lChartRamp y z hL.le).toFun r))| ≤ C :=
      hscalar₀.trans (le_max_left C₀ 0)
    rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
      abs_of_nonneg (sq_nonneg (a + r))]
    dsimp only [Cs]
    exact mul_le_mul
      (mul_le_mul_of_nonneg_left hsquare (by norm_num)) hscalarC
      (abs_nonneg _) (mul_nonneg (by positivity) homega)

end DifferentialGeometry.RicciFlow.Perelman
