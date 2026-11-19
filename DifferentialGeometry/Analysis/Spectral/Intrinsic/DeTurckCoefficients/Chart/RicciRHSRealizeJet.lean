module

public import DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurckCoefficients.Chart.GramRealizeDifferenceJet
public import DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurckCoefficients.Jets.ChartRicciLieLipschitz
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.GroupWithZero.Nat
import all Mathlib.Algebra.Order.GroupWithZero.Basic
import all Mathlib.Algebra.Order.GroupWithZero.Defs
import all Mathlib.Algebra.Order.Monoid.Defs
import all Mathlib.Algebra.Order.Ring.Defs
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Data.Nat.Basic
import all Mathlib.Order.Notation
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common

@[expose] public section

open DifferentialGeometry.Analysis.Calculus
open DifferentialGeometry.Geometry.Curvature

noncomputable section

open Set
open scoped Manifold Topology ContDiff BigOperators

namespace DifferentialGeometry.Analysis.Spectral.DeTurckCoefficients

open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Analysis.Spectral.MetricRealization
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Laplacian.TensorRegularity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

omit [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] [T2Space M]
    [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem hasChartJetLip_chartDeTurckRicciRHS
    (g₁ g₂ g_bg : SmoothRiemannianMetric I M) (α : M)
    {K : Set E} (hK : IsCompact K)
    (hKsub : K ⊆ interior (extChartAt I α).target)
    (i k : Fin (Module.finrank ℝ E)) :
    HasChartJetLip g₁ g₂ α K
      (fun g => fun z => chartDeTurckRicciRHS (I := I) g g_bg α i k z) 2 := by
  have hcontRic := hasChartJetContDiff_chartRicciTensor (I := I) (M := M) g₁ g₂ α hK hKsub i k
  have hcontLie := hasChartJetContDiff_chartLieDeTurckComp (I := I) (M := M) g₁ g₂ g_bg α hK hKsub i k
  have hRic := HasChartJetLip.const_smul hKsub hcontRic
    (hasChartJetLip_chartRicciTensor (I := I) (M := M) g₁ g₂ α hK hKsub i k) (-2 : ℝ)
  have hLie := hasChartJetLip_chartLieDeTurckComp (I := I) (M := M) g₁ g₂ g_bg α hK hKsub i k
  have hcontRic' := HasChartJetContDiff.const_smul hcontRic (-2 : ℝ)
  have hAdd := HasChartJetLip.add hKsub hcontRic' hcontLie hRic hLie
  have hmax : max 2 2 = 2 := by norm_num
  rw [hmax] at hAdd
  refine hAdd.congr ?_
  intro g
  funext z
  rw [chartDeTurckRicciRHS_def]

omit [BoundarylessManifold I M] in
omit [CompactSpace M] in
omit [I.Boundaryless] in
omit [SigmaCompactSpace M] in
theorem chartDeTurckRicciRHS_realize_seminorm_le_chartComponentJetSeminormSum
    (g_bg : SmoothRiemannianMetric I M) (T T' : SmoothCcTensor g_bg 0 2)
    {δ : ℝ} (hδ_lt : δ < 1)
    (hδ : metricCauchySchwarzBound (I := I) (M := M) g_bg (ccTensorBilinSymm (I := I) g_bg T) δ)
    {δ' : ℝ} (hδ'_lt : δ' < 1)
    (hδ' : metricCauchySchwarzBound (I := I) (M := M) g_bg (ccTensorBilinSymm (I := I) g_bg T') δ')
    (α : M) {K : Set E} (hK : IsCompact K)
    (hKsub : K ⊆ interior (extChartAt I α).target)
    (i k : Fin (Module.finrank ℝ E)) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y ∈ K,
      iteratedFDerivSeminorm N
          (fun z => chartDeTurckRicciRHS (I := I)
              (tensorSectionRealizeMetric (I := I) g_bg T hδ_lt hδ) g_bg α i k z -
            chartDeTurckRicciRHS (I := I)
              (tensorSectionRealizeMetric (I := I) g_bg T' hδ'_lt hδ') g_bg α i k z)
          (interior (extChartAt I α).target) y ≤
        C * chartComponentJetSeminormSum (I := I) (M := M) g_bg (T - T') α (N + 2) y := by
  classical
  set g₁ := tensorSectionRealizeMetric (I := I) g_bg T hδ_lt hδ with hg₁_def
  set g₂ := tensorSectionRealizeMetric (I := I) g_bg T' hδ'_lt hδ' with hg₂_def
  obtain ⟨C, hC_pos, hC⟩ :=
    HasChartJetLip.seminorm_le
      (hasChartJetLip_chartDeTurckRicciRHS (I := I) (M := M) g₁ g₂ g_bg α hK hKsub i k) N
  refine ⟨C * ((Module.finrank ℝ E) : ℝ), by positivity, fun y hy => ?_⟩
  have hyint : y ∈ interior (extChartAt I α).target := hKsub hy
  refine (hC y hy).trans ?_
  have hgram := chartGramJetDiffSeminormSum_realize_le_chartComponentJetSeminormSum (I := I) (M := M)
    g_bg T T' hδ_lt hδ hδ'_lt hδ' α (N + 2) hyint
  rw [hg₁_def, hg₂_def]
  calc C * chartGramJetDiffSeminormSum (I := I) (M := M) (N + 2) g₁ g₂ α
        (interior (extChartAt I α).target) y
      ≤ C * (((Module.finrank ℝ E) : ℝ) *
          chartComponentJetSeminormSum (I := I) (M := M) g_bg (T - T') α (N + 2) y) :=
        mul_le_mul_of_nonneg_left hgram hC_pos.le
    _ = (C * ((Module.finrank ℝ E) : ℝ)) *
          chartComponentJetSeminormSum (I := I) (M := M) g_bg (T - T') α (N + 2) y := by ring

end DifferentialGeometry.Analysis.Spectral.DeTurckCoefficients
