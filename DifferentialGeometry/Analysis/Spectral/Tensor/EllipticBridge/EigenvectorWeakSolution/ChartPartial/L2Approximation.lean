module

public import DifferentialGeometry.Analysis.Spectral.Intrinsic.CompactResolvent
public import DifferentialGeometry.Analysis.Integration.L2.Tensor.ChartRepresentation
public import DifferentialGeometry.Analysis.Spectral.Tensor.Spectrum.EigenBasis
public import DifferentialGeometry.Analysis.Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.UniformBound

@[expose] public section

open DifferentialGeometry.Analysis.Spectral

noncomputable section

open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold Topology ContDiff ENNReal BigOperators
  RealInnerProductSpace InnerProductSpace

namespace DifferentialGeometry.Analysis.Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial




variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Analysis.Integration.L2.Hilbert

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

abbrev TensorEigenIdx
    (g : SmoothRiemannianMetric I M) (r s : ℕ) : Type _ :=
  Σ μ : Spectrum.TensorNonzeroResolventEigenvalue (I := I) (M := M) g r s,
    Fin (Module.finrank ℝ
      (Spectrum.tensorResolventEigenspace (I := I) (M := M) g r s μ.val))

omit [CompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
private lemma inner_smoothToTensorH1Compl
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (S T : Variational.SmoothCcTensorH1 g r s) :
    ⟪Variational.H1Compl.smoothToTensorH1Compl (I := I) (M := M) g r s S,
        Variational.H1Compl.smoothToTensorH1Compl (I := I) (M := M) g r s T⟫_ℝ =
      Variational.tensorH1Inner (I := I) (M := M) g r s S.toCcTensor T.toCcTensor := by
  rw [Variational.smoothToTensorH1Compl_apply, Variational.smoothToTensorH1Compl_apply]
  rw [UniformSpace.Completion.inner_coe]
  exact Variational.SmoothCcTensorH1.inner_def S T

omit [CompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
private lemma inner_smoothToTensorH1Compl_eq_l2_add_dirichlet
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (S T : Variational.SmoothCcTensorH1 g r s) :
    ⟪Variational.H1Compl.smoothToTensorH1Compl (I := I) (M := M) g r s S,
        Variational.H1Compl.smoothToTensorH1Compl (I := I) (M := M) g r s T⟫_ℝ =
      ⟪(S.toCcTensor : TensorL2 r s g),
          (T.toCcTensor : TensorL2 r s g)⟫_ℝ +
        ∫ x, Variational.tensorCovDerivPointwiseInner (I := I) (M := M) g r s
            S.toCcTensor T.toCcTensor x
          ∂(riemannianVolumeMeasure (I := I) (M := M) g) := by
  rw [inner_smoothToTensorH1Compl (I := I) (M := M) g r s S T,
    Variational.tensorH1Inner_def]
  have h_l2 :
      Integration.L2.Pairing.tensorL2Inner (I := I) (M := M) g r s
          S.toCcTensor.toFun T.toCcTensor.toFun =
        ⟪(S.toCcTensor : TensorL2 r s g),
          (T.toCcTensor : TensorL2 r s g)⟫_ℝ := by
    rw [UniformSpace.Completion.inner_coe]
    exact (Integration.L2.SmoothSections.SmoothCcTensor.inner_def S.toCcTensor T.toCcTensor).symm
  rw [h_l2]

open DifferentialGeometry.Analysis.Spectral in
noncomputable def eigenvectorResolvent
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (i : TensorEigenIdx (I := I) (M := M) g r s) :
    Variational.H1Compl.TensorH1Compl g r s :=
  letI : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  Variational.tensorResolvent (I := I) (M := M) g r s
    (Spectrum.tensorResolventEigenbasisVec (I := I) (M := M)
      (tensorResolventL2_isCompactOperator (I := I) (M := M) g r s) i)

open DifferentialGeometry.Analysis.Spectral in
theorem eigenvector_eq_resolvent_smul
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (i : TensorEigenIdx (I := I) (M := M) g r s) :
    letI : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
    Spectrum.tensorResolventEigenbasisVec (I := I) (M := M)
        (tensorResolventL2_isCompactOperator (I := I) (M := M) g r s) i =
      (i.fst.val)⁻¹ •
        Variational.H1Compl.TensorH1ComplToTensorL2 (I := I) (M := M) g r s
          (eigenvectorResolvent (I := I) (M := M) g r s i) := by
  let : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  set hc := tensorResolventL2_isCompactOperator (I := I) (M := M) g r s
    with hc_def
  have h_mem :
      Spectrum.tensorResolventEigenbasisVec (I := I) (M := M) hc i ∈
        Spectrum.tensorResolventEigenspace (I := I) (M := M) g r s i.fst.val :=
    Spectrum.tensorResolventEigenbasisVec_mem (I := I) (M := M) hc i
  have h_eig :
      Spectrum.tensorResolventL2 (I := I) (M := M) g r s
          (Spectrum.tensorResolventEigenbasisVec (I := I) (M := M) hc i) =
        i.fst.val • Spectrum.tensorResolventEigenbasisVec (I := I) (M := M) hc i :=
    (Spectrum.mem_tensorResolventEigenspace_iff (I := I) (M := M) g r s i.fst.val
      (Spectrum.tensorResolventEigenbasisVec (I := I) (M := M) hc i)).mp h_mem
  have h_eig' :
      Variational.H1Compl.TensorH1ComplToTensorL2 (I := I) (M := M) g r s
          (eigenvectorResolvent (I := I) (M := M) g r s i) =
        i.fst.val • Spectrum.tensorResolventEigenbasisVec (I := I) (M := M) hc i := by
    rw [eigenvectorResolvent]
    rw [← Spectrum.tensorResolventL2_apply (I := I) (M := M) g r s
      (Spectrum.tensorResolventEigenbasisVec (I := I) (M := M) hc i)]
    exact h_eig
  have hμ_ne : i.fst.val ≠ 0 := i.fst.val_ne_zero
  rw [h_eig', smul_smul, inv_mul_cancel₀ hμ_ne, one_smul]

open DifferentialGeometry.Analysis.Spectral in
theorem eigenvector_chartComponent_eq
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (i : TensorEigenIdx (I := I) (M := M) g r s)
    (α : M) (P₀ : DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r s) :
    letI : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
    Integration.L2.Tensor.tensorL2ChartComponent (I := I) (M := M) g r s
        (Spectrum.tensorResolventEigenbasisVec (I := I) (M := M)
          (tensorResolventL2_isCompactOperator (I := I) (M := M) g r s) i)
        α P₀ =
      (i.fst.val)⁻¹ •
        Integration.L2.Tensor.tensorL2ChartComponent (I := I) (M := M) g r s
          (Variational.H1Compl.TensorH1ComplToTensorL2 (I := I) (M := M) g r s
            (eigenvectorResolvent (I := I) (M := M) g r s i)) α P₀ := by
  let : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  rw [eigenvector_eq_resolvent_smul (I := I) (M := M) g r s i]
  exact Integration.L2.Tensor.tensorL2ChartComponent_smul (I := I) (M := M) g r s (i.fst.val)⁻¹
    (Variational.H1Compl.TensorH1ComplToTensorL2 (I := I) (M := M) g r s
      (eigenvectorResolvent (I := I) (M := M) g r s i)) α P₀

open DifferentialGeometry.Analysis.Spectral in
theorem exists_smoothApprox
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (i : TensorEigenIdx (I := I) (M := M) g r s) :
    ∃ w : ℕ → Variational.SmoothCcTensorH1 g r s,
      Filter.Tendsto
        (fun n => Variational.H1Compl.smoothToTensorH1Compl (I := I) (M := M) g r s (w n))
        atTop
        (𝓝 (eigenvectorResolvent (I := I) (M := M) g r s i)) := by
  have h_dense :
      DenseRange
        ((↑) : Variational.SmoothCcTensorH1 g r s → Variational.H1Compl.TensorH1Compl g r s) :=
    UniformSpace.Completion.denseRange_coe
  have h_mem_closure :
      eigenvectorResolvent (I := I) (M := M) g r s i ∈
        closure (Set.range
          ((↑) : Variational.SmoothCcTensorH1 g r s → Variational.H1Compl.TensorH1Compl g r s)) :=
    h_dense (eigenvectorResolvent (I := I) (M := M) g r s i)
  rw [mem_closure_iff_seq_limit] at h_mem_closure
  obtain ⟨x, hx_range, hx_tendsto⟩ := h_mem_closure
  choose w hw using hx_range
  refine ⟨w, ?_⟩
  have h_eq : (fun n => Variational.H1Compl.smoothToTensorH1Compl (I := I) (M := M) g r s (w n)) = x := by
    funext n
    rw [Variational.smoothToTensorH1Compl_apply]
    exact hw n
  rw [h_eq]
  exact hx_tendsto

open DifferentialGeometry.Analysis.Spectral in
theorem eigenWeakEquation
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (i : TensorEigenIdx (I := I) (M := M) g r s)
    (S : Variational.SmoothCcTensorH1 g r s) :
    letI : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
    ⟪eigenvectorResolvent (I := I) (M := M) g r s i,
        (Variational.H1Compl.smoothToTensorH1Compl (I := I) (M := M) g r s S)⟫_ℝ =
      ⟪(S.toCcTensor : TensorL2 r s g),
        Spectrum.tensorResolventEigenbasisVec (I := I) (M := M)
          (tensorResolventL2_isCompactOperator (I := I) (M := M) g r s)
          i⟫_ℝ := by
  let : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have h_var := Variational.tensorResolvent_inner_eq_lpFunctional (I := I) (M := M) g r s
    (Spectrum.tensorResolventEigenbasisVec (I := I) (M := M)
      (tensorResolventL2_isCompactOperator (I := I) (M := M) g r s) i)
    (Variational.H1Compl.smoothToTensorH1Compl (I := I) (M := M) g r s S)
  rw [← eigenvectorResolvent] at h_var
  rw [Variational.TensorH1ComplToTensorL2_smoothToTensorH1Compl_eq_coe
    (I := I) (M := M) g r s S] at h_var
  exact h_var

open DifferentialGeometry.Analysis.Spectral in
theorem smoothApprox_dirichlet_tendsto
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (i : TensorEigenIdx (I := I) (M := M) g r s)
    (S : Variational.SmoothCcTensorH1 g r s)
    {w : ℕ → Variational.SmoothCcTensorH1 g r s}
    (hw : Filter.Tendsto
        (fun n => Variational.H1Compl.smoothToTensorH1Compl (I := I) (M := M) g r s (w n))
        atTop
        (𝓝 (eigenvectorResolvent (I := I) (M := M) g r s i))) :
    Filter.Tendsto
      (fun n => ∫ x, Variational.tensorCovDerivPointwiseInner (I := I) (M := M) g r s
          (w n).toCcTensor S.toCcTensor x
        ∂(riemannianVolumeMeasure (I := I) (M := M) g))
      atTop
      (𝓝 (⟪eigenvectorResolvent (I := I) (M := M) g r s i,
              Variational.H1Compl.smoothToTensorH1Compl (I := I) (M := M) g r s S⟫_ℝ -
            ⟪Variational.H1Compl.TensorH1ComplToTensorL2 (I := I) (M := M) g r s
                (eigenvectorResolvent (I := I) (M := M) g r s i),
              (S.toCcTensor : TensorL2 r s g)⟫_ℝ)) := by
  have h_dirichlet_eq :
      (fun n => ∫ x, Variational.tensorCovDerivPointwiseInner (I := I) (M := M) g r s
          (w n).toCcTensor S.toCcTensor x
        ∂(riemannianVolumeMeasure (I := I) (M := M) g)) =
        fun n => ⟪Variational.H1Compl.smoothToTensorH1Compl (I := I) (M := M) g r s (w n),
              Variational.H1Compl.smoothToTensorH1Compl (I := I) (M := M) g r s S⟫_ℝ -
            ⟪((w n).toCcTensor : TensorL2 r s g),
              (S.toCcTensor : TensorL2 r s g)⟫_ℝ := by
    funext n
    have h_decomp := inner_smoothToTensorH1Compl_eq_l2_add_dirichlet
      (I := I) (M := M) g r s (w n) S
    linarith [h_decomp]
  rw [h_dirichlet_eq]
  have h_h1 :
      Filter.Tendsto
        (fun n => ⟪Variational.H1Compl.smoothToTensorH1Compl (I := I) (M := M) g r s (w n),
            Variational.H1Compl.smoothToTensorH1Compl (I := I) (M := M) g r s S⟫_ℝ)
        atTop
        (𝓝 (⟪eigenvectorResolvent (I := I) (M := M) g r s i,
            Variational.H1Compl.smoothToTensorH1Compl (I := I) (M := M) g r s S⟫_ℝ)) := by
    have h_cont :
        Continuous (fun u : Variational.H1Compl.TensorH1Compl g r s =>
          ⟪u, Variational.H1Compl.smoothToTensorH1Compl (I := I) (M := M) g r s S⟫_ℝ) :=
      (innerSL ℝ).continuous₂.comp
        (continuous_id.prodMk continuous_const)
    exact (h_cont.tendsto _).comp hw
  have h_l2 :
      Filter.Tendsto
        (fun n => ⟪((w n).toCcTensor : TensorL2 r s g),
            (S.toCcTensor : TensorL2 r s g)⟫_ℝ)
        atTop
        (𝓝 (⟪Variational.H1Compl.TensorH1ComplToTensorL2 (I := I) (M := M) g r s
              (eigenvectorResolvent (I := I) (M := M) g r s i),
            (S.toCcTensor : TensorL2 r s g)⟫_ℝ)) := by
    have h_rewrite :
        (fun n => ⟪((w n).toCcTensor : TensorL2 r s g),
            (S.toCcTensor : TensorL2 r s g)⟫_ℝ) =
          fun n => ⟪Variational.H1Compl.TensorH1ComplToTensorL2 (I := I) (M := M) g r s
                (Variational.H1Compl.smoothToTensorH1Compl (I := I) (M := M) g r s (w n)),
              (S.toCcTensor : TensorL2 r s g)⟫_ℝ := by
      funext n
      rw [Variational.TensorH1ComplToTensorL2_smoothToTensorH1Compl_eq_coe
        (I := I) (M := M) g r s (w n)]
    rw [h_rewrite]
    have h_cont :
        Continuous (fun u : Variational.H1Compl.TensorH1Compl g r s =>
          ⟪Variational.H1Compl.TensorH1ComplToTensorL2 (I := I) (M := M) g r s u,
            (S.toCcTensor : TensorL2 r s g)⟫_ℝ) := by
      have h_cont_inner :
          Continuous (fun v : TensorL2 r s g =>
            ⟪v, (S.toCcTensor : TensorL2 r s g)⟫_ℝ) :=
        (innerSL ℝ).continuous₂.comp
          (continuous_id.prodMk continuous_const)
      exact h_cont_inner.comp
        (Variational.H1Compl.TensorH1ComplToTensorL2 (I := I) (M := M) g r s).continuous
    exact (h_cont.tendsto _).comp hw
  exact h_h1.sub h_l2




end DifferentialGeometry.Analysis.Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial

end

open DifferentialGeometry.Analysis.Spectral

noncomputable section

open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold Topology ContDiff ENNReal BigOperators
  RealInnerProductSpace InnerProductSpace

namespace DifferentialGeometry.Analysis.Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial




variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Analysis.Integration.L2.Hilbert
open DifferentialGeometry.Analysis.Sobolev.Chart

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

noncomputable def eigenvectorSmoothApprox
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (i : TensorEigenIdx (I := I) (M := M) g r s) :
    ℕ → Variational.SmoothCcTensorH1 g r s :=
  Classical.choose (exists_smoothApprox (I := I) (M := M) g r s i)

theorem eigenvectorSmoothApprox_tendsto
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (i : TensorEigenIdx (I := I) (M := M) g r s) :
    Filter.Tendsto
      (fun n => Variational.H1Compl.smoothToTensorH1Compl (I := I) (M := M) g r s
        (eigenvectorSmoothApprox (I := I) (M := M) g r s i n))
      atTop
      (𝓝 (eigenvectorResolvent (I := I) (M := M) g r s i)) :=
  Classical.choose_spec
    (exists_smoothApprox (I := I) (M := M) g r s i)

open DifferentialGeometry.Analysis.Spectral in
lemma resolventL2_eq_smul_eigenvector
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (i : TensorEigenIdx (I := I) (M := M) g r s) :
    letI : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
    Variational.H1Compl.TensorH1ComplToTensorL2 (I := I) (M := M) g r s
        (eigenvectorResolvent (I := I) (M := M) g r s i) =
      i.fst.val •
        Spectrum.tensorResolventEigenbasisVec (I := I) (M := M)
          (tensorResolventL2_isCompactOperator (I := I) (M := M) g r s)
          i := by
  let : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have h_eq := eigenvector_eq_resolvent_smul (I := I) (M := M) g r s i
  have hμ_ne : i.fst.val ≠ 0 := i.fst.val_ne_zero
  rw [h_eq, smul_smul, mul_inv_cancel₀ hμ_ne, one_smul]

open DifferentialGeometry.Analysis.Spectral in
private lemma smoothApprox_coe_tendsto
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (i : TensorEigenIdx (I := I) (M := M) g r s) :
    letI : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
    Filter.Tendsto
      (fun n => (((eigenvectorSmoothApprox (I := I) (M := M)
            g r s i n).toCcTensor) : TensorL2 r s g))
      atTop
      (𝓝 (i.fst.val •
        Spectrum.tensorResolventEigenbasisVec (I := I) (M := M)
          (tensorResolventL2_isCompactOperator (I := I) (M := M) g r s)
          i)) := by
  let : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have h_l2 :
      Filter.Tendsto
        (fun n => Variational.H1Compl.TensorH1ComplToTensorL2 (I := I) (M := M) g r s
          (Variational.H1Compl.smoothToTensorH1Compl (I := I) (M := M) g r s
            (eigenvectorSmoothApprox (I := I) (M := M) g r s i n)))
        atTop
        (𝓝 (Variational.H1Compl.TensorH1ComplToTensorL2 (I := I) (M := M) g r s
          (eigenvectorResolvent (I := I) (M := M) g r s i))) :=
    ((Variational.H1Compl.TensorH1ComplToTensorL2 (I := I) (M := M) g r s).continuous.tendsto _).comp
      (eigenvectorSmoothApprox_tendsto (I := I) (M := M) g r s i)
  have h_term :
      (fun n => Variational.H1Compl.TensorH1ComplToTensorL2 (I := I) (M := M) g r s
          (Variational.H1Compl.smoothToTensorH1Compl (I := I) (M := M) g r s
            (eigenvectorSmoothApprox (I := I) (M := M) g r s i n))) =
        fun n => (((eigenvectorSmoothApprox (I := I) (M := M)
          g r s i n).toCcTensor) : TensorL2 r s g) := by
    funext n
    exact Variational.TensorH1ComplToTensorL2_smoothToTensorH1Compl_eq_coe
      (I := I) (M := M) g r s
      (eigenvectorSmoothApprox (I := I) (M := M) g r s i n)
  rw [h_term, resolventL2_eq_smul_eigenvector (I := I) (M := M)
    g r s i] at h_l2
  exact h_l2

open DifferentialGeometry.Analysis.Spectral in
lemma eigenvectorSmoothApprox_inv_smul_tendsto
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (i : TensorEigenIdx (I := I) (M := M) g r s) :
    letI : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
    Filter.Tendsto
      (fun n => (i.fst.val)⁻¹ •
        (((eigenvectorSmoothApprox (I := I) (M := M)
            g r s i n).toCcTensor) : TensorL2 r s g))
      atTop
      (𝓝 (Spectrum.tensorResolventEigenbasisVec (I := I) (M := M)
        (tensorResolventL2_isCompactOperator (I := I) (M := M) g r s)
        i)) := by
  let : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have h_smul :=
    (smoothApprox_coe_tendsto (I := I) (M := M) g r s i).const_smul
      (i.fst.val)⁻¹
  have hμ_ne : i.fst.val ≠ 0 := i.fst.val_ne_zero
  rwa [smul_smul, inv_mul_cancel₀ hμ_ne, one_smul] at h_smul

theorem eigenvectorChartComponentL2_approx_eq
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (i : TensorEigenIdx (I := I) (M := M) g r s)
    (α : M) (P₀ : DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r s) (n : ℕ) :
    Integration.L2.Tensor.tensorL2ChartComponent (I := I) (M := M) g r s
        ((i.fst.val)⁻¹ •
          (((eigenvectorSmoothApprox (I := I) (M := M)
              g r s i n).toCcTensor) : TensorL2 r s g)) α P₀ =
      (i.fst.val)⁻¹ •
        (Integration.L2.Tensor.tensorChartComponent_memLp (I := I) (M := M) g r s
          (eigenvectorSmoothApprox (I := I) (M := M)
            g r s i n).toCcTensor α P₀.1 P₀.2).toLp
          (DifferentialGeometry.Geometry.Coordinates.Tensor.Components.tensorChartComponent (I := I) (M := M) g r s
            (eigenvectorSmoothApprox (I := I) (M := M)
              g r s i n).toCcTensor α P₀.1 P₀.2) := by
  rw [Integration.L2.Tensor.tensorL2ChartComponent_smul (I := I) (M := M) g r s (i.fst.val)⁻¹
    (((eigenvectorSmoothApprox (I := I) (M := M)
      g r s i n).toCcTensor) : TensorL2 r s g) α P₀]
  rw [Integration.L2.Tensor.tensorL2ChartComponent_smoothToTensorL2_eq (I := I) (M := M) g r s
    (eigenvectorSmoothApprox (I := I) (M := M) g r s i n).toCcTensor
    α P₀]

theorem eigenvectorChartComponentL2_approx_coeFn
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (i : TensorEigenIdx (I := I) (M := M) g r s)
    (α : M) (P₀ : DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r s) (n : ℕ) :
    ((Integration.L2.Tensor.tensorL2ChartComponent (I := I) (M := M) g r s
        ((i.fst.val)⁻¹ •
          (((eigenvectorSmoothApprox (I := I) (M := M)
              g r s i n).toCcTensor) : TensorL2 r s g)) α P₀ :
        Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) α)) :
        EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → ℝ) =ᵐ[
        chartLebesgueMeasure (I := I) (M := M) α]
      fun y => (i.fst.val)⁻¹ •
        DifferentialGeometry.Geometry.Coordinates.Tensor.Components.tensorChartComponent (I := I) (M := M) g r s
          (eigenvectorSmoothApprox (I := I) (M := M)
            g r s i n).toCcTensor α P₀.1 P₀.2 y := by
  rw [Integration.L2.Tensor.tensorL2ChartComponent_smul (I := I) (M := M) g r s (i.fst.val)⁻¹
    (((eigenvectorSmoothApprox (I := I) (M := M)
      g r s i n).toCcTensor) : TensorL2 r s g) α P₀]
  refine (Lp.coeFn_smul (i.fst.val)⁻¹
    (Integration.L2.Tensor.tensorL2ChartComponent (I := I) (M := M) g r s
      (((eigenvectorSmoothApprox (I := I) (M := M)
        g r s i n).toCcTensor) : TensorL2 r s g) α P₀)).trans ?_
  exact (Integration.L2.Tensor.tensorL2ChartComponent_smoothToTensorL2_coeFn (I := I) (M := M) g r s
    (eigenvectorSmoothApprox (I := I) (M := M) g r s i n).toCcTensor
    α P₀).const_smul (i.fst.val)⁻¹

open DifferentialGeometry.Analysis.Spectral in
theorem eigenvectorChartComponentL2_tendsto
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (i : TensorEigenIdx (I := I) (M := M) g r s)
    (α : M) (P₀ : DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r s) :
    letI : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
    Filter.Tendsto
      (fun n => Integration.L2.Tensor.tensorL2ChartComponent (I := I) (M := M) g r s
        ((i.fst.val)⁻¹ •
          (((eigenvectorSmoothApprox (I := I) (M := M)
              g r s i n).toCcTensor) : TensorL2 r s g)) α P₀)
      atTop
      (𝓝 (Integration.L2.Tensor.tensorL2ChartComponent (I := I) (M := M) g r s
        (Spectrum.tensorResolventEigenbasisVec (I := I) (M := M)
          (tensorResolventL2_isCompactOperator (I := I) (M := M) g r s)
          i) α P₀)) := by
  let : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have h_clm :=
    ((Integration.L2.Tensor.tensorL2ChartComponentCLM (I := I) (M := M) g r s α P₀).continuous.tendsto
      _).comp
      (eigenvectorSmoothApprox_inv_smul_tendsto (I := I) (M := M) g r s i)
  simp only [Function.comp_def, Integration.L2.Tensor.tensorL2ChartComponentCLM_apply] at h_clm
  exact h_clm




end DifferentialGeometry.Analysis.Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial

end


noncomputable section

open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold Topology ContDiff ENNReal NNReal BigOperators
  RealInnerProductSpace InnerProductSpace

namespace DifferentialGeometry.Analysis.Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial




variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Analysis.Integration.L2.Hilbert
open DifferentialGeometry.Analysis.Sobolev.Chart
open DifferentialGeometry.Analysis.Sobolev.Euclidean
open DifferentialGeometry.Analysis.Elliptic.Regularity.SmoothFChartResidual

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

local notation "EuclN" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

omit [NeZero (Module.finrank ℝ E)] in
private lemma tensorChartComponent_contDiff_top
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (S : Variational.SmoothCcTensorH1 g r s) (α : M)
    (Idx : Fin r → Fin (Module.finrank ℝ E))
    (Jdx : Fin s → Fin (Module.finrank ℝ E)) :
    ContDiff ℝ ∞
      (DifferentialGeometry.Geometry.Coordinates.Tensor.Components.tensorChartComponent (I := I) (M := M) g r s S.toCcTensor α Idx Jdx) := by
  classical
  rw [DifferentialGeometry.Geometry.Coordinates.Tensor.tensorChartComponent_def]
  refine
    Elliptic.Regularity.SmoothFChartResidual.chartPushedRaw_contDiff
    (I := I) (M := M) ?_ ?_
  · exact DifferentialGeometry.Geometry.Coordinates.Tensor.tensorChartComponentPou_contMDiff
      (I := I) (M := M) g r s S.toCcTensor α Idx Jdx
  · exact DifferentialGeometry.Geometry.Coordinates.Tensor.tensorChartComponentPou_support_subset_chart_source
      (I := I) (M := M) g r s S.toCcTensor α Idx Jdx

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
private lemma tensorChartComponent_hasCompactSupport''
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (S : Variational.SmoothCcTensorH1 g r s) (α : M)
    (Idx : Fin r → Fin (Module.finrank ℝ E))
    (Jdx : Fin s → Fin (Module.finrank ℝ E)) :
    HasCompactSupport
      (DifferentialGeometry.Geometry.Coordinates.Tensor.Components.tensorChartComponent (I := I) (M := M) g r s S.toCcTensor α Idx Jdx) := by
  rw [DifferentialGeometry.Geometry.Coordinates.Tensor.tensorChartComponent_def]
  exact
    Elliptic.Regularity.DiffChart.ResidualRegularity.hasCompactSupport_chartPushedRaw_of_tsupport_subset_source
    (I := I) (M := M)
    (DifferentialGeometry.Geometry.Coordinates.Tensor.tensorChartComponentPou_support_subset_chart_source
      (I := I) (M := M) g r s S.toCcTensor α Idx Jdx)

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
private lemma tensorChartComponent_tsupport_subset'
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (S : Variational.SmoothCcTensorH1 g r s) (α : M)
    (Idx : Fin r → Fin (Module.finrank ℝ E))
    (Jdx : Fin s → Fin (Module.finrank ℝ E)) :
    tsupport (DifferentialGeometry.Geometry.Coordinates.Tensor.Components.tensorChartComponent (I := I) (M := M) g r s S.toCcTensor α Idx Jdx)
      ⊆ chartTargetEuclid (I := I) (M := M) α := by
  rw [DifferentialGeometry.Geometry.Coordinates.Tensor.tensorChartComponent_def]
  exact
    tsupport_chartPushedRaw_subset_chartTargetEuclid
    (I := I) (M := M)
    (DifferentialGeometry.Geometry.Coordinates.Tensor.tensorChartComponentPou_support_subset_chart_source
      (I := I) (M := M) g r s S.toCcTensor α Idx Jdx)

omit [NeZero (Module.finrank ℝ E)] in
lemma tensorChartComponent_memW1p
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (S : Variational.SmoothCcTensorH1 g r s) (α : M)
    (Idx : Fin r → Fin (Module.finrank ℝ E))
    (Jdx : Fin s → Fin (Module.finrank ℝ E)) :
    DeGiorgi.MemW1p (d := Module.finrank ℝ E) 2
      (DifferentialGeometry.Geometry.Coordinates.Tensor.Components.tensorChartComponent (I := I) (M := M) g r s S.toCcTensor α Idx Jdx)
      (chartTargetEuclid (I := I) (M := M) α) := by
  classical
  have hΩ_open : IsOpen (chartTargetEuclid (I := I) (M := M) α) :=
    chartTargetEuclid_isOpen (I := I) (M := M) α
  have hp_one : (1 : ℝ≥0∞) ≤ 2 := by norm_num
  have h_W1 : MemWkp (d := Module.finrank ℝ E) 1 2
      (DifferentialGeometry.Geometry.Coordinates.Tensor.Components.tensorChartComponent (I := I) (M := M) g r s S.toCcTensor α Idx Jdx)
      (chartTargetEuclid (I := I) (M := M) α) :=
    MemWkp_of_smooth_compactSupport (d := Module.finrank ℝ E) hΩ_open
      (tensorChartComponent_contDiff_top (I := I) (M := M) g r s S α Idx Jdx)
      (tensorChartComponent_hasCompactSupport'' (I := I) (M := M) g r s S α Idx Jdx)
      (tensorChartComponent_tsupport_subset' (I := I) (M := M) g r s S α Idx Jdx)
      hp_one 1
  exact MemWkp.one_iff_memW1p.mp h_W1

omit [NeZero (Module.finrank ℝ E)] in
lemma chosenWeakPartialOrZero_tensorChartComponent_memLp
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (S : Variational.SmoothCcTensorH1 g r s) (α : M)
    (Idx : Fin r → Fin (Module.finrank ℝ E))
    (Jdx : Fin s → Fin (Module.finrank ℝ E))
    (k : Fin (Module.finrank ℝ E)) :
    MemLp
      (chosenWeakPartialOrZero (d := Module.finrank ℝ E) 2 k
        (DifferentialGeometry.Geometry.Coordinates.Tensor.Components.tensorChartComponent (I := I) (M := M) g r s S.toCcTensor α Idx Jdx)
        (chartTargetEuclid (I := I) (M := M) α)) 2
      (chartLebesgueMeasure (I := I) (M := M) α) := by
  have h := chosenWeakPartialOrZero_memLp_of_mem
    (tensorChartComponent_memW1p (I := I) (M := M) g r s S α Idx Jdx) k
  rwa [chartLebesgueMeasure]

def smoothChartPartialLp
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (S : Variational.SmoothCcTensorH1 g r s) (α : M)
    (P₀ : DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r s)
    (k : Fin (Module.finrank ℝ E)) :
    Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) α) :=
  (chosenWeakPartialOrZero_tensorChartComponent_memLp
    (I := I) (M := M) g r s S α P₀.1 P₀.2 k).toLp _

omit [NeZero (Module.finrank ℝ E)] in
private lemma smoothChartPartialLp_coeFn
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (S : Variational.SmoothCcTensorH1 g r s) (α : M)
    (P₀ : DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r s)
    (k : Fin (Module.finrank ℝ E)) :
    ((smoothChartPartialLp (I := I) (M := M) g r s S α P₀ k :
        Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) α)) : EuclN → ℝ) =ᵐ[
        chartLebesgueMeasure (I := I) (M := M) α]
      chosenWeakPartialOrZero (d := Module.finrank ℝ E) 2 k
        (DifferentialGeometry.Geometry.Coordinates.Tensor.Components.tensorChartComponent (I := I) (M := M) g r s S.toCcTensor α P₀.1 P₀.2)
        (chartTargetEuclid (I := I) (M := M) α) := by
  unfold smoothChartPartialLp
  exact MemLp.coeFn_toLp _

omit [NeZero (Module.finrank ℝ E)] in
lemma smoothChartPartialLp_add
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (S₁ S₂ : Variational.SmoothCcTensorH1 g r s) (α : M)
    (P₀ : DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r s)
    (k : Fin (Module.finrank ℝ E)) :
    smoothChartPartialLp (I := I) (M := M) g r s (S₁ + S₂) α P₀ k =
      smoothChartPartialLp (I := I) (M := M) g r s S₁ α P₀ k +
        smoothChartPartialLp (I := I) (M := M) g r s S₂ α P₀ k := by
  classical
  apply Lp.ext
  have h_fun :
      DifferentialGeometry.Geometry.Coordinates.Tensor.Components.tensorChartComponent (I := I) (M := M) g r s
          (S₁ + S₂).toCcTensor α P₀.1 P₀.2 =
        (fun y => DifferentialGeometry.Geometry.Coordinates.Tensor.Components.tensorChartComponent (I := I) (M := M)
            g r s S₁.toCcTensor α P₀.1 P₀.2 y +
          DifferentialGeometry.Geometry.Coordinates.Tensor.Components.tensorChartComponent (I := I) (M := M)
            g r s S₂.toCcTensor α P₀.1 P₀.2 y) := by
    rw [Variational.SmoothCcTensorH1.toCcTensor_add,
      DifferentialGeometry.Geometry.Coordinates.Tensor.tensorChartComponent_add (I := I) (M := M)
        g r s S₁.toCcTensor S₂.toCcTensor α P₀.1 P₀.2]
    rfl
  have hΩ_open : IsOpen (chartTargetEuclid (I := I) (M := M) α) :=
    chartTargetEuclid_isOpen (I := I) (M := M) α
  have hp_one : (1 : ℝ≥0∞) ≤ 2 := by norm_num
  have h_partial_ae :
      chosenWeakPartialOrZero (d := Module.finrank ℝ E) 2 k
          (DifferentialGeometry.Geometry.Coordinates.Tensor.Components.tensorChartComponent (I := I) (M := M) g r s
            (S₁ + S₂).toCcTensor α P₀.1 P₀.2)
          (chartTargetEuclid (I := I) (M := M) α)
        =ᵐ[chartLebesgueMeasure (I := I) (M := M) α]
      (fun y =>
        chosenWeakPartialOrZero (d := Module.finrank ℝ E) 2 k
            (DifferentialGeometry.Geometry.Coordinates.Tensor.Components.tensorChartComponent (I := I) (M := M)
              g r s S₁.toCcTensor α P₀.1 P₀.2)
            (chartTargetEuclid (I := I) (M := M) α) y +
          chosenWeakPartialOrZero (d := Module.finrank ℝ E) 2 k
            (DifferentialGeometry.Geometry.Coordinates.Tensor.Components.tensorChartComponent (I := I) (M := M)
              g r s S₂.toCcTensor α P₀.1 P₀.2)
            (chartTargetEuclid (I := I) (M := M) α) y) := by
    rw [chartLebesgueMeasure, h_fun]
    exact chosenWeakPartialOrZero_add_ae (d := Module.finrank ℝ E) hp_one hΩ_open
      (tensorChartComponent_memW1p (I := I) (M := M) g r s S₁ α P₀.1 P₀.2)
      (tensorChartComponent_memW1p (I := I) (M := M) g r s S₂ α P₀.1 P₀.2) k
  refine (smoothChartPartialLp_coeFn
    (I := I) (M := M) g r s (S₁ + S₂) α P₀ k).trans (h_partial_ae.trans ?_)
  have h_add :=
    Lp.coeFn_add (smoothChartPartialLp (I := I) (M := M) g r s S₁ α P₀ k)
      (smoothChartPartialLp (I := I) (M := M) g r s S₂ α P₀ k)
  refine (Filter.EventuallyEq.add
    (smoothChartPartialLp_coeFn (I := I) (M := M) g r s S₁ α P₀ k)
    (smoothChartPartialLp_coeFn (I := I) (M := M) g r s S₂ α P₀ k)).symm.trans
    h_add.symm

omit [NeZero (Module.finrank ℝ E)] in
lemma smoothChartPartialLp_smul
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (c : ℝ) (S : Variational.SmoothCcTensorH1 g r s) (α : M)
    (P₀ : DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r s)
    (k : Fin (Module.finrank ℝ E)) :
    smoothChartPartialLp (I := I) (M := M) g r s (c • S) α P₀ k =
      c • smoothChartPartialLp (I := I) (M := M) g r s S α P₀ k := by
  classical
  apply Lp.ext
  have h_fun :
      DifferentialGeometry.Geometry.Coordinates.Tensor.Components.tensorChartComponent (I := I) (M := M) g r s
          (c • S).toCcTensor α P₀.1 P₀.2 =
        (fun y => c * DifferentialGeometry.Geometry.Coordinates.Tensor.Components.tensorChartComponent (I := I) (M := M)
            g r s S.toCcTensor α P₀.1 P₀.2 y) := by
    rw [Variational.SmoothCcTensorH1.toCcTensor_smul,
      DifferentialGeometry.Geometry.Coordinates.Tensor.tensorChartComponent_smul (I := I) (M := M)
        g r s c S.toCcTensor α P₀.1 P₀.2]
    rfl
  have hΩ_open : IsOpen (chartTargetEuclid (I := I) (M := M) α) :=
    chartTargetEuclid_isOpen (I := I) (M := M) α
  have hp_one : (1 : ℝ≥0∞) ≤ 2 := by norm_num
  have h_partial_ae :
      chosenWeakPartialOrZero (d := Module.finrank ℝ E) 2 k
          (DifferentialGeometry.Geometry.Coordinates.Tensor.Components.tensorChartComponent (I := I) (M := M) g r s
            (c • S).toCcTensor α P₀.1 P₀.2)
          (chartTargetEuclid (I := I) (M := M) α)
        =ᵐ[chartLebesgueMeasure (I := I) (M := M) α]
      (fun y => c * chosenWeakPartialOrZero (d := Module.finrank ℝ E) 2 k
        (DifferentialGeometry.Geometry.Coordinates.Tensor.Components.tensorChartComponent (I := I) (M := M)
          g r s S.toCcTensor α P₀.1 P₀.2)
        (chartTargetEuclid (I := I) (M := M) α) y) := by
    rw [chartLebesgueMeasure, h_fun]
    exact chosenWeakPartialOrZero_const_smul_ae (d := Module.finrank ℝ E) hp_one hΩ_open
      (tensorChartComponent_memW1p (I := I) (M := M) g r s S α P₀.1 P₀.2) c k
  refine (smoothChartPartialLp_coeFn
    (I := I) (M := M) g r s (c • S) α P₀ k).trans (h_partial_ae.trans ?_)
  have h_smul :=
    Lp.coeFn_smul c (smoothChartPartialLp (I := I) (M := M) g r s S α P₀ k)
  refine Filter.EventuallyEq.trans ?_ h_smul.symm
  filter_upwards [smoothChartPartialLp_coeFn
    (I := I) (M := M) g r s S α P₀ k] with y hy
  rw [Pi.smul_apply, hy, smul_eq_mul]

def smoothChartPartialLpLin
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M)
    (P₀ : DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r s)
    (k : Fin (Module.finrank ℝ E)) :
    Variational.SmoothCcTensorH1 g r s →ₗ[ℝ] Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) α) where
  toFun S := smoothChartPartialLp (I := I) (M := M) g r s S α P₀ k
  map_add' S₁ S₂ :=
    smoothChartPartialLp_add (I := I) (M := M) g r s S₁ S₂ α P₀ k
  map_smul' c S :=
    smoothChartPartialLp_smul (I := I) (M := M) g r s c S α P₀ k

omit [NeZero (Module.finrank ℝ E)] in
@[simp] private lemma smoothChartPartialLpLin_apply
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M)
    (P₀ : DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r s)
    (k : Fin (Module.finrank ℝ E))
    (S : Variational.SmoothCcTensorH1 g r s) :
    smoothChartPartialLpLin (I := I) (M := M) g r s α P₀ k S =
      smoothChartPartialLp (I := I) (M := M) g r s S α P₀ k := rfl

lemma smoothChartPartialLpLin_norm_le
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M)
    (P₀ : DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r s)
    (k : Fin (Module.finrank ℝ E)) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ S : Variational.SmoothCcTensorH1 g r s,
        ‖smoothChartPartialLpLin (I := I) (M := M) g r s α P₀ k S‖ ≤ C * ‖S‖ := by
  classical
  obtain ⟨C, hC_nn, h_bound⟩ :=
    exists_const_sum_eLpNorm_chosenWeakPartialOrZero_tensorChartComponent_le_uniform
      (I := I) (M := M) g r s α
  refine ⟨C, hC_nn, ?_⟩
  intro S
  have h_sum := h_bound S P₀.1 P₀.2
  have h_single :
      eLpNorm (chosenWeakPartialOrZero (d := Module.finrank ℝ E) 2 k
          (DifferentialGeometry.Geometry.Coordinates.Tensor.Components.tensorChartComponent (I := I) (M := M)
            g r s S.toCcTensor α P₀.1 P₀.2)
          (chartTargetEuclid (I := I) (M := M) α)) 2
        ((volume : Measure EuclN).restrict
          (chartTargetEuclid (I := I) (M := M) α)) ≤
      ∑ j : Fin (Module.finrank ℝ E),
        eLpNorm (chosenWeakPartialOrZero (d := Module.finrank ℝ E) 2 j
            (DifferentialGeometry.Geometry.Coordinates.Tensor.Components.tensorChartComponent (I := I) (M := M)
              g r s S.toCcTensor α P₀.1 P₀.2)
            (chartTargetEuclid (I := I) (M := M) α)) 2
          ((volume : Measure EuclN).restrict
            (chartTargetEuclid (I := I) (M := M) α)) :=
    Finset.single_le_sum
      (f := fun j : Fin (Module.finrank ℝ E) =>
        eLpNorm (chosenWeakPartialOrZero (d := Module.finrank ℝ E) 2 j
            (DifferentialGeometry.Geometry.Coordinates.Tensor.Components.tensorChartComponent (I := I) (M := M)
              g r s S.toCcTensor α P₀.1 P₀.2)
            (chartTargetEuclid (I := I) (M := M) α)) 2
          ((volume : Measure EuclN).restrict
            (chartTargetEuclid (I := I) (M := M) α)))
      (fun j _ => zero_le) (Finset.mem_univ k)
  have h_eLp :
      eLpNorm (chosenWeakPartialOrZero (d := Module.finrank ℝ E) 2 k
          (DifferentialGeometry.Geometry.Coordinates.Tensor.Components.tensorChartComponent (I := I) (M := M)
            g r s S.toCcTensor α P₀.1 P₀.2)
          (chartTargetEuclid (I := I) (M := M) α)) 2
        (chartLebesgueMeasure (I := I) (M := M) α) ≤
      ENNReal.ofReal C * (‖S‖₊ : ℝ≥0∞) := by
    rw [chartLebesgueMeasure]
    exact h_single.trans h_sum
  have h_norm_eq :
      ‖smoothChartPartialLpLin (I := I) (M := M) g r s α P₀ k S‖ =
        (eLpNorm (chosenWeakPartialOrZero (d := Module.finrank ℝ E) 2 k
          (DifferentialGeometry.Geometry.Coordinates.Tensor.Components.tensorChartComponent (I := I) (M := M)
            g r s S.toCcTensor α P₀.1 P₀.2)
          (chartTargetEuclid (I := I) (M := M) α)) 2
          (chartLebesgueMeasure (I := I) (M := M) α)).toReal := by
    rw [smoothChartPartialLpLin_apply]
    unfold smoothChartPartialLp
    exact MeasureTheory.Lp.norm_toLp _ _
  rw [h_norm_eq]
  have h_rhs_lt_top :
      ENNReal.ofReal C * (‖S‖₊ : ℝ≥0∞) ≠ (⊤ : ℝ≥0∞) :=
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.coe_lt_top).ne
  have h_toReal_le :
      (eLpNorm (chosenWeakPartialOrZero (d := Module.finrank ℝ E) 2 k
        (DifferentialGeometry.Geometry.Coordinates.Tensor.Components.tensorChartComponent (I := I) (M := M)
          g r s S.toCcTensor α P₀.1 P₀.2)
        (chartTargetEuclid (I := I) (M := M) α)) 2
        (chartLebesgueMeasure (I := I) (M := M) α)).toReal ≤
        (ENNReal.ofReal C * (‖S‖₊ : ℝ≥0∞)).toReal :=
    ENNReal.toReal_mono h_rhs_lt_top h_eLp
  refine h_toReal_le.trans ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC_nn,
    ENNReal.coe_toReal, coe_nnNorm]

def smoothChartPartialLpCLM
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M)
    (P₀ : DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r s)
    (k : Fin (Module.finrank ℝ E)) :
    Variational.SmoothCcTensorH1 g r s →L[ℝ] Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) α) :=
  (smoothChartPartialLpLin (I := I) (M := M) g r s α P₀ k).mkContinuous
    (smoothChartPartialLpLin_norm_le (I := I) (M := M) g r s α P₀ k).choose
    (smoothChartPartialLpLin_norm_le (I := I) (M := M) g r s α P₀ k).choose_spec.2

@[simp] private lemma smoothChartPartialLpCLM_apply
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M)
    (P₀ : DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r s)
    (k : Fin (Module.finrank ℝ E))
    (S : Variational.SmoothCcTensorH1 g r s) :
    smoothChartPartialLpCLM (I := I) (M := M) g r s α P₀ k S =
      smoothChartPartialLp (I := I) (M := M) g r s S α P₀ k := rfl

omit [CompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
private lemma isUniformInducing_smoothToTensorH1Compl
    (g : SmoothRiemannianMetric I M) (r s : ℕ) :
    IsUniformInducing (Variational.H1Compl.smoothToTensorH1Compl (I := I) (M := M) g r s) := by
  rw [show (Variational.H1Compl.smoothToTensorH1Compl (I := I) (M := M) g r s :
        Variational.SmoothCcTensorH1 g r s → Variational.H1Compl.TensorH1Compl g r s) =
      ((↑) : Variational.SmoothCcTensorH1 g r s →
        UniformSpace.Completion (Variational.SmoothCcTensorH1 g r s)) from
      UniformSpace.Completion.coe_toComplL]
  exact UniformSpace.Completion.isUniformInducing_coe (Variational.SmoothCcTensorH1 g r s)

def eigenvectorChartPartialCLM
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M)
    (P₀ : DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r s)
    (k : Fin (Module.finrank ℝ E)) :
    Variational.H1Compl.TensorH1Compl g r s →L[ℝ] Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) α) :=
  ContinuousLinearMap.extend
    (smoothChartPartialLpCLM (I := I) (M := M) g r s α P₀ k)
    (Variational.H1Compl.smoothToTensorH1Compl (I := I) (M := M) g r s)

theorem eigenvectorChartPartialCLM_smoothToTensorH1Compl
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (S : Variational.SmoothCcTensorH1 g r s) (α : M)
    (P₀ : DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r s)
    (k : Fin (Module.finrank ℝ E)) :
    eigenvectorChartPartialCLM (I := I) (M := M) g r s α P₀ k
        (Variational.H1Compl.smoothToTensorH1Compl (I := I) (M := M) g r s S) =
      smoothChartPartialLp (I := I) (M := M) g r s S α P₀ k := by
  unfold eigenvectorChartPartialCLM
  rw [ContinuousLinearMap.extend_eq
    (smoothChartPartialLpCLM (I := I) (M := M) g r s α P₀ k)
    (Spectrum.denseRange_smoothToTensorH1Compl (I := I) (M := M) g r s)
    (isUniformInducing_smoothToTensorH1Compl (I := I) (M := M) g r s) S]
  rfl

def eigenvectorChartPartialLp
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (i : TensorEigenIdx (I := I) (M := M) g r s)
    (α : M) (P₀ : DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r s)
    (k : Fin (Module.finrank ℝ E)) :
    Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) α) :=
  (i.fst.val)⁻¹ •
    eigenvectorChartPartialCLM (I := I) (M := M) g r s α P₀ k
      (eigenvectorResolvent (I := I) (M := M) g r s i)

theorem eigenvectorChartPartialLp_approx_eq
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (i : TensorEigenIdx (I := I) (M := M) g r s)
    (α : M) (P₀ : DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r s)
    (k : Fin (Module.finrank ℝ E)) (n : ℕ) :
    (i.fst.val)⁻¹ •
        eigenvectorChartPartialCLM (I := I) (M := M) g r s α P₀ k
          (Variational.H1Compl.smoothToTensorH1Compl (I := I) (M := M) g r s
            (eigenvectorSmoothApprox (I := I) (M := M) g r s i n)) =
      (i.fst.val)⁻¹ •
        (chosenWeakPartialOrZero_tensorChartComponent_memLp (I := I) (M := M) g r s
          (eigenvectorSmoothApprox (I := I) (M := M) g r s i n)
          α P₀.1 P₀.2 k).toLp
          (chosenWeakPartialOrZero (d := Module.finrank ℝ E) 2 k
            (DifferentialGeometry.Geometry.Coordinates.Tensor.Components.tensorChartComponent (I := I) (M := M) g r s
              (eigenvectorSmoothApprox (I := I) (M := M)
                g r s i n).toCcTensor α P₀.1 P₀.2)
            (chartTargetEuclid (I := I) (M := M) α)) := by
  rw [eigenvectorChartPartialCLM_smoothToTensorH1Compl
    (I := I) (M := M) g r s
    (eigenvectorSmoothApprox (I := I) (M := M) g r s i n) α P₀ k]
  rfl

theorem eigenvectorChartPartialLp_tendsto
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (i : TensorEigenIdx (I := I) (M := M) g r s)
    (α : M) (P₀ : DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r s)
    (k : Fin (Module.finrank ℝ E)) :
    Filter.Tendsto
      (fun n => (i.fst.val)⁻¹ •
        eigenvectorChartPartialCLM (I := I) (M := M) g r s α P₀ k
          (Variational.H1Compl.smoothToTensorH1Compl (I := I) (M := M) g r s
            (eigenvectorSmoothApprox (I := I) (M := M) g r s i n)))
      atTop
      (𝓝 (eigenvectorChartPartialLp (I := I) (M := M)
        g r s i α P₀ k)) := by
  have h_clm :=
    ((eigenvectorChartPartialCLM (I := I) (M := M) g r s α P₀ k).continuous.tendsto
      _).comp
      (eigenvectorSmoothApprox_tendsto (I := I) (M := M) g r s i)
  have h_smul := h_clm.const_smul (i.fst.val)⁻¹
  simp only [Function.comp_def] at h_smul
  exact h_smul




end DifferentialGeometry.Analysis.Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial

end
