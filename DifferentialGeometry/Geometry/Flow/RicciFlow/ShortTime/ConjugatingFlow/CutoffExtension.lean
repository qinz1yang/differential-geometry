module

public import DifferentialGeometry.Analysis.ODE.Flow.LinearODE.Solution
public import DifferentialGeometry.Analysis.Parabolic.QuasiLinear.Semigroup.BoundedC0Semigroup
public import DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation.Semigroup.Basic
public import DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.Iterated.Linear
public import DifferentialGeometry.Geometry.Metric.DeTurck.ConnectionDifference.Basic
public import DifferentialGeometry.Geometry.Metric.LieDerivative.Cartan
public import DifferentialGeometry.Geometry.Metric.Perturbation.Pointwise
public import DifferentialGeometry.Geometry.TensorField.Multilinear.Bundle.Defs

@[expose] public section

open DifferentialGeometry.RicciFlow.Pullback

open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Geometry.Curvature

namespace DifferentialGeometry.RicciFlow

open Bundle
open scoped _root_.Manifold ContDiff NNReal ENNReal _root_.Topology BigOperators
open DifferentialGeometry.Analysis.ODE
open DifferentialGeometry.RicciFlow.DeTurck
open DifferentialGeometry.Analysis.Spectral.MetricRealization

open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Parabolic.QuasiLinear

variable
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
      [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
      [IsManifold I ∞ M] [CompactSpace M] [BoundarylessManifold I M]
      [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

namespace CutoffExtension

noncomputable def cutoffEta (a b δ : ℝ) (s : ℝ) : ℝ :=
  Real.smoothTransition ((s - (a - 2 * δ)) / δ) *
    Real.smoothTransition (((b + 2 * δ) - s) / δ)

theorem cutoffEta_contDiff (a b δ : ℝ) : ContDiff ℝ ∞ (cutoffEta a b δ) := by
  unfold cutoffEta
  exact (Real.smoothTransition.contDiff.comp (by fun_prop)).mul
    (Real.smoothTransition.contDiff.comp (by fun_prop))

theorem cutoffEta_eq_one (a b δ s : ℝ) (hδ : 0 < δ) (hs : s ∈ Set.Ioo (a - δ) (b + δ)) :
    cutoffEta a b δ s = 1 := by
  obtain ⟨hs1, hs2⟩ := hs
  unfold cutoffEta
  rw [Real.smoothTransition.one_of_one_le, Real.smoothTransition.one_of_one_le, mul_one]
  · rw [le_div_iff₀ hδ]; linarith
  · rw [le_div_iff₀ hδ]; linarith

theorem cutoffEta_mem_Icc_of_ne_zero (a b δ s : ℝ) (hδ : 0 < δ)
    (hs : cutoffEta a b δ s ≠ 0) : s ∈ Set.Icc (a - 2 * δ) (b + 2 * δ) := by
  unfold cutoffEta at hs
  refine ⟨?_, ?_⟩
  · by_contra h
    have hlt : s < a - 2 * δ := lt_of_not_ge h
    have hnum : s - (a - 2 * δ) < 0 := by linarith
    have hle : (s - (a - 2 * δ)) / δ ≤ 0 := (div_neg_of_neg_of_pos hnum hδ).le
    rw [Real.smoothTransition.zero_of_nonpos hle, zero_mul] at hs
    exact hs rfl
  · by_contra h
    have hlt : b + 2 * δ < s := lt_of_not_ge h
    have hnum : (b + 2 * δ) - s < 0 := by linarith
    have hle : ((b + 2 * δ) - s) / δ ≤ 0 := (div_neg_of_neg_of_pos hnum hδ).le
    rw [Real.smoothTransition.zero_of_nonpos hle, mul_zero] at hs
    exact hs rfl

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [CompactSpace M]
  [BoundarylessManifold I M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
omit [IsManifold I ∞ M] in
theorem cutoffEta_section_contMDiff (a b δ : ℝ) :
    ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (fun q : ℝ × M => cutoffEta a b δ q.1) :=
  (cutoffEta_contDiff a b δ).contMDiff.comp contMDiff_fst

end CutoffExtension

end DifferentialGeometry.RicciFlow
