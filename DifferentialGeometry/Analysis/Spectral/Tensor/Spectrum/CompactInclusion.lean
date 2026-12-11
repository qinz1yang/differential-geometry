module

public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.Topology.Sequences
public import DifferentialGeometry.Analysis.Spectral.Tensor.Variational.H1Compl
public import DifferentialGeometry.Analysis.Sobolev.Chart.Defs
public import DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.Chart

@[expose] public section

noncomputable section

open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold Topology ContDiff ENNReal NNReal BigOperators
  RealInnerProductSpace InnerProductSpace

namespace DifferentialGeometry.Analysis.Spectral.Tensor.Spectrum




open DifferentialGeometry.Analysis.Integration.L2.Hilbert

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

omit [CompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
lemma norm_TensorH1ComplToTensorL2_apply_le
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (v : Variational.H1Compl.TensorH1Compl g r s) :
    ‖Variational.H1Compl.TensorH1ComplToTensorL2 (I := I) (M := M) g r s v‖ ≤ ‖v‖ := by
  refine UniformSpace.Completion.induction_on (α := Variational.SmoothCcTensorH1 g r s) v ?_ ?_
  · have h_cont_lhs : Continuous (fun w : Variational.H1Compl.TensorH1Compl g r s =>
        ‖Variational.H1Compl.TensorH1ComplToTensorL2 (I := I) (M := M) g r s w‖) :=
      (Variational.H1Compl.TensorH1ComplToTensorL2 (I := I) (M := M) g r s).continuous.norm
    have h_cont_rhs : Continuous (fun w : Variational.H1Compl.TensorH1Compl g r s => ‖w‖) :=
      continuous_norm
    exact isClosed_le h_cont_lhs h_cont_rhs
  · intro a
    have h_eq : Variational.H1Compl.TensorH1ComplToTensorL2 (I := I) (M := M) g r s
          ((a : Variational.H1Compl.TensorH1Compl g r s)) =
        (a.toCcTensor : TensorL2 r s g) := by
      have h := Variational.TensorH1ComplToTensorL2_smoothToTensorH1Compl_eq_coe
        (I := I) (M := M) g r s a
      simpa using h
    have h_norm : ‖((a : Variational.H1Compl.TensorH1Compl g r s) : Variational.H1Compl.TensorH1Compl g r s)‖ = ‖a‖ :=
      UniformSpace.Completion.norm_coe a
    rw [h_eq, h_norm]
    have h_coe_norm :
        ‖(a.toCcTensor : TensorL2 r s g)‖ = ‖a.toCcTensor‖ :=
      UniformSpace.Completion.norm_coe _
    rw [h_coe_norm]
    exact Variational.SmoothCcTensorH1.l2Norm_le_h1Norm (I := I) (M := M) a

omit [CompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
lemma denseRange_smoothToTensorH1Compl
    (g : SmoothRiemannianMetric I M) (r s : ℕ) :
    DenseRange (Variational.H1Compl.smoothToTensorH1Compl (I := I) (M := M) g r s) := by
  change DenseRange (UniformSpace.Completion.toComplL :
      Variational.SmoothCcTensorH1 g r s →L[ℝ] Variational.H1Compl.TensorH1Compl g r s)
  rw [show (UniformSpace.Completion.toComplL :
        Variational.SmoothCcTensorH1 g r s → Variational.H1Compl.TensorH1Compl g r s) =
      ((↑) : Variational.SmoothCcTensorH1 g r s →
        UniformSpace.Completion (Variational.SmoothCcTensorH1 g r s)) from
      UniformSpace.Completion.coe_toComplL]
  exact UniformSpace.Completion.denseRange_coe

omit [CompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
lemma exists_smoothCcTensorH1_norm_sub_lt
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (v : Variational.H1Compl.TensorH1Compl g r s) {δ : ℝ} (hδ : 0 < δ) :
    ∃ S : Variational.SmoothCcTensorH1 g r s,
      ‖v - Variational.H1Compl.smoothToTensorH1Compl (I := I) (M := M) g r s S‖ < δ := by
  have h_dense : DenseRange (Variational.H1Compl.smoothToTensorH1Compl (I := I) (M := M) g r s) :=
    denseRange_smoothToTensorH1Compl (I := I) (M := M) g r s
  rw [denseRange_iff_closure_range, Set.eq_univ_iff_forall] at h_dense
  have hv_in : v ∈ closure
      (Set.range (Variational.H1Compl.smoothToTensorH1Compl (I := I) (M := M) g r s)) :=
    h_dense v
  rw [Metric.mem_closure_iff] at hv_in
  obtain ⟨q, ⟨S, hS_eq⟩, hS_close⟩ := hv_in δ hδ
  refine ⟨S, ?_⟩
  rw [show Variational.H1Compl.smoothToTensorH1Compl (I := I) (M := M) g r s S = q from hS_eq]
  rw [dist_eq_norm] at hS_close
  exact hS_close




end DifferentialGeometry.Analysis.Spectral.Tensor.Spectrum

end
