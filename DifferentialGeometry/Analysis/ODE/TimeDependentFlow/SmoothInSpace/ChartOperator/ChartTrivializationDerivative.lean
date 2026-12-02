module

public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
public import Mathlib.Analysis.Calculus.DerivativeTest
public import Mathlib.Analysis.Calculus.FDeriv.ContinuousMultilinearMap
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.Calculus.Rademacher
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.InnerProductSpace.Trace
public import Mathlib.Analysis.Normed.Module.Alternating.Curry
public import Mathlib.Analysis.Normed.Module.ContinuousInverse
public import Mathlib.Analysis.ODE.Basic
public import Mathlib.Geometry.Manifold.DerivationBundle
public import Mathlib.Geometry.Manifold.IntegralCurve.UniformTime
public import Mathlib.Geometry.Manifold.Metrizable
public import Mathlib.Geometry.Manifold.SmoothApprox
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion
public import Mathlib.LinearAlgebra.Alternating.DomCoprod
public import Mathlib.LinearAlgebra.Alternating.Uncurry.Fin
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.LinearAlgebra.Multilinear.FiniteDimensional
public import Mathlib.MeasureTheory.Function.ContinuousMapDense
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
public import Mathlib.RingTheory.Derivation.Lie
public import Mathlib.Tactic
public import DifferentialGeometry.Geometry.Connection.ChartFrame.ChartSection
public import DifferentialGeometry.Geometry.Curvature.Riemann.RawFields

@[expose] public section

open DifferentialGeometry.Geometry.Connection

noncomputable section

namespace DifferentialGeometry.Analysis.ODE

open Set Function Bundle
open scoped Manifold Topology ContDiff

open DifferentialGeometry.Integral.Measure

section Bridge

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M]

def chartRawRepr (α : M) (X : Π y : M, TangentSpace I y) (z : E) : E :=
  (X ((extChartAt I α).symm z) : E)

def chartTrivRepr (α : M) (X : Π y : M, TangentSpace I y) (z : E) : E :=
  chartESectionRepr (I := I) α X ((extChartAt I α).symm z)

def chartMovingTriv (α : M) (z : E) : E →L[ℝ] E :=
  trivToE (I := I) α ((extChartAt I α).symm z)

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [T2Space M]
    [BoundarylessManifold I M] in
lemma chartTrivRepr_eq_movingTriv_rawRepr
    (α : M) (X : Π y : M, TangentSpace I y) (z : E) :
    chartTrivRepr (I := I) α X z
      = chartMovingTriv (I := I) α z (chartRawRepr (I := I) α X z) := by
  unfold chartTrivRepr chartMovingTriv chartRawRepr
  rfl

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [T2Space M]
    [BoundarylessManifold I M] in
lemma chartMovingTriv_basepoint
    (α : M) (v : E) :
    chartMovingTriv (I := I) α (extChartAt I α α) v = v := by
  unfold chartMovingTriv
  have hself : (extChartAt I α).symm (extChartAt I α α) = α :=
    (extChartAt I α).left_inv (mem_extChartAt_source (I := I) α)
  rw [hself]
  have hcore : trivToE (I := I) α α
      = (tangentBundleCore I M).coordChange (achart H α) (achart H α) α :=
    TangentBundle.continuousLinearMapAt_trivializationAt_eq_core (I := I) (M := M)
      (b₀ := α) (b := α) (mem_chart_source H α)
  rw [hcore]
  exact (tangentBundleCore I M).coordChange_self (achart H α) α
    (by rw [tangentBundleCore_baseSet]; exact mem_chart_source H α) v

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [T2Space M]
    [BoundarylessManifold I M] in
theorem chartTrivRepr_fderiv_eq
    (α : M) (X : Π y : M, TangentSpace I y) (h : E)
    (hR : DifferentiableAt ℝ (chartRawRepr (I := I) α X) (extChartAt I α α))
    (hC : DifferentiableAt ℝ (fun z => chartMovingTriv (I := I) α z) (extChartAt I α α)) :
    fderiv ℝ (chartTrivRepr (I := I) α X) (extChartAt I α α) h
      = fderiv ℝ (chartRawRepr (I := I) α X) (extChartAt I α α) h
        + (fderiv ℝ (fun z => chartMovingTriv (I := I) α z) (extChartAt I α α) h)
            (chartRawRepr (I := I) α X (extChartAt I α α)) := by
  classical
  set z₀ : E := extChartAt I α α with hz₀
  have hTeq : chartTrivRepr (I := I) α X
      = fun z => chartMovingTriv (I := I) α z (chartRawRepr (I := I) α X z) :=
    funext (fun z => chartTrivRepr_eq_movingTriv_rawRepr (I := I) α X z)
  rw [hTeq]
  rw [fderiv_clm_apply hC hR]
  rw [add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply]
  rw [chartMovingTriv_basepoint (I := I) α (fderiv ℝ (chartRawRepr (I := I) α X) z₀ h)]

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [T2Space M]
    [BoundarylessManifold I M] in
theorem chartLeviCivita_flat_summand_eq_rawRepr
    (α : M) (X : Π y : M, TangentSpace I y) (w : E)
    (hR : DifferentiableAt ℝ (chartRawRepr (I := I) α X) (extChartAt I α α))
    (hC : DifferentiableAt ℝ (fun z => chartMovingTriv (I := I) α z) (extChartAt I α α)) :
    fderiv ℝ (chartESectionRepr (I := I) α X ∘ (extChartAt I α).symm)
        (extChartAt I α α) w
      = fderiv ℝ (chartRawRepr (I := I) α X) (extChartAt I α α) w
        + (fderiv ℝ (fun z => chartMovingTriv (I := I) α z) (extChartAt I α α) w)
            (chartRawRepr (I := I) α X (extChartAt I α α)) := by
  have hcomp : (chartESectionRepr (I := I) α X ∘ (extChartAt I α).symm)
      = chartTrivRepr (I := I) α X := rfl
  rw [hcomp]
  exact chartTrivRepr_fderiv_eq (I := I) α X w hR hC

end Bridge

end DifferentialGeometry.Analysis.ODE

section

open DifferentialGeometry.Geometry.Curvature

namespace DifferentialGeometry.Analysis.ODE

open Set Function Bundle
open scoped Manifold _root_.Topology ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [CompactSpace M]
    [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
theorem field_time_clamp_extension
    (X_DT : ℝ → ∀ x : M, TangentSpace I x) (T : ℝ) (hT : 0 < T)
    (hcont0 : ContinuousOn (fun q : ℝ × M => (X_DT q.1 q.2 : TangentSpace I q.2))
      (Set.Icc (0 : ℝ) T ×ˢ Set.univ))
    (hgrad0 : ∀ α : M, ContinuousOn
      (fun q : ℝ × M => fderiv ℝ (fun z => chartTrivRepr (I := I) α (X_DT q.1) z)
      (extChartAt I α q.2)) (Set.Icc (0 : ℝ) T ×ˢ Set.univ)) :
    ∃ Xext : ℝ → ∀ x : M, TangentSpace I x,
      (∀ s ∈ Set.Icc (0 : ℝ) T, ∀ x : M, Xext s x = X_DT s x) ∧
      ContinuousOn (fun q : ℝ × M => (Xext q.1 q.2 : TangentSpace I q.2)) (Set.univ : Set (ℝ × M)) ∧
      (∀ α : M, ContinuousOn (fun q : ℝ × M => fderiv ℝ
        (fun z => chartTrivRepr (I := I) α (Xext q.1) z) (extChartAt I α q.2))
        (Set.univ : Set (ℝ × M))) := by
  classical
  set c : ℝ → ℝ := fun s => max 0 (min s T) with hc
  have hc_cont : Continuous c := continuous_const.max (continuous_id.min continuous_const)
  have hc_id : ∀ s ∈ Set.Icc (0 : ℝ) T, c s = s := by
    intro s hs
    rw [Set.mem_Icc] at hs
    change max 0 (min s T) = s
    rw [min_eq_left hs.2, max_eq_right hs.1]
  have hc_mem : ∀ s : ℝ, c s ∈ Set.Icc (0 : ℝ) T := by
    intro s
    rw [Set.mem_Icc]
    exact ⟨le_max_left _ _, max_le hT.le (min_le_right _ _)⟩
  refine ⟨fun s x => X_DT (c s) x, ?_, ?_, ?_⟩
  · intro s hs x
    change X_DT (c s) x = X_DT s x
    rw [hc_id s hs]
  · have hmaps : Continuous (fun q : ℝ × M => ((c q.1, q.2) : ℝ × M)) :=
      (hc_cont.comp continuous_fst).prodMk continuous_snd
    have hmem : ∀ q : ℝ × M, ((c q.1, q.2) : ℝ × M) ∈ Set.Icc (0 : ℝ) T ×ˢ Set.univ :=
      fun q => Set.mk_mem_prod (hc_mem q.1) (Set.mem_univ _)
    exact (hcont0.comp_continuous hmaps hmem).continuousOn
  · intro α
    have hmaps : Continuous (fun q : ℝ × M => ((c q.1, q.2) : ℝ × M)) :=
      (hc_cont.comp continuous_fst).prodMk continuous_snd
    have hmem : ∀ q : ℝ × M, ((c q.1, q.2) : ℝ × M) ∈ Set.Icc (0 : ℝ) T ×ˢ Set.univ :=
      fun q => Set.mk_mem_prod (hc_mem q.1) (Set.mem_univ _)
    exact ((hgrad0 α).comp_continuous hmaps hmem).continuousOn

end DifferentialGeometry.Analysis.ODE

end
