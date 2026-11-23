module

public import DifferentialGeometry.Geometry.Connection.ChartTensorNabla.Agreement.ChartTensor0SCovariantDerivativeAgreementSucc
public import DifferentialGeometry.Geometry.Connection.ChartTensorNabla.Tensor0S.ChartTensor0SLeviCivitaParallelExtend
public import DifferentialGeometry.Geometry.Connection.ChartTensorNabla.TensorRS.ChartTensorRSCurryFactor
public import DifferentialGeometry.Geometry.Connection.TensorNabla.TensorRS.Basic

@[expose] public section

open DifferentialGeometry.Geometry.Curvature

noncomputable section

open Bundle Manifold Set Filter
open scoped Manifold Topology ContDiff BigOperators
open DifferentialGeometry.Tensor0SBundle

namespace DifferentialGeometry
namespace Geometry
namespace Connection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M]

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] in
omit [CompleteSpace E] [SigmaCompactSpace M] [T2Space M] in
private lemma tensorSectionMDiffAt_tensorPartialEval
    (r s : ℕ) (α : M) (T : Π b' : M, TensorRSSpace r s I b')
    {b : M} (hb : b ∈ chartLeviCivitaGoodSet (I := I) α)
    (α_input : Tensor0SSpace r I b)
    (hT_at :
      letI _h_top : TopologicalSpace
          (TotalSpace (TensorRSModel r s ℝ E)
            (fun x : M => TensorRSSpace r s I x)) :=
        tensorRSBundleTopology r s
      MDifferentiableAt I (I.prod 𝓘(ℝ, TensorRSModel r s ℝ E))
        (fun y : M => TotalSpace.mk' (TensorRSModel r s ℝ E)
          (E := fun z : M => TensorRSSpace r s I z) y (T y)) b) :
    TensorSectionMDiffAt (I := I) s
      (tensorPartialEval (I := I) (M := M) r s T
        (chartTensor0SParallelExtend (I := I) r α b α_input)) b := by
  classical
  unfold TensorSectionMDiffAt
  let _h_top_s : TopologicalSpace
      (TotalSpace (Tensor0SModel s ℝ E) (fun x : M => Tensor0SSpace s I x)) :=
    tensor0SBundleTopology s
  have hW_at :
      MDifferentiableAt I (I.prod 𝓘(ℝ, Tensor0SModel r ℝ E))
        (fun y : M => TotalSpace.mk' (Tensor0SModel r ℝ E)
          (E := fun z : M => Tensor0SSpace r I z) y
          (chartTensor0SParallelExtend (I := I) r α b α_input y)) b :=
    chartTensor0SParallelExtend_mdifferentiableAt (I := I) r α hb α_input
  exact MDifferentiableAt.clm_bundle_apply (𝕜 := ℝ)
    (F₁ := Tensor0SModel r ℝ E) (F₂ := Tensor0SModel s ℝ E)
    (E₁ := fun x : M => Tensor0SSpace r I x)
    (E₂ := fun x : M => Tensor0SSpace s I x)
    (IM := I) (IB := I)
    (b := id) (ϕ := fun y : M => T y)
    (v := fun y : M => chartTensor0SParallelExtend (I := I) r α b α_input y)
    hT_at hW_at

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [T2Space M]
    [BoundarylessManifold I M] in
private lemma chartTensor0SSlotCorrection_chartTensor0SParallelExtend_eq
    (r : ℕ) (g : SmoothRiemannianMetric I M) (α : M)
    (X : Π b' : M, TangentSpace I b') {b : M}
    (hb_base : b ∈ (trivializationAt E (TangentSpace I) α).baseSet)
    (α_input : Tensor0SSpace r I b) (k : Fin r) :
    chartTensor0SSlotCorrection (I := I) r g α
        (chartTensor0SParallelExtend (I := I) r α b α_input) X b k =
      tensorSlotSubstCLM (I := I) r b
        (fun i : Fin r => if i = k
            then chartLeviCivitaParallelCLM (I := I) g α b X
            else ContinuousLinearMap.id ℝ (TangentSpace I b)) α_input := by
  classical
  apply tensor0SSpace_ext
  intro m
  change Tensor0SSpace.eval
      (chartTensor0SSlotCorrection (I := I) r g α
        (chartTensor0SParallelExtend (I := I) r α b α_input) X b k) m =
    Tensor0SSpace.eval
      (tensorSlotSubstCLM (I := I) r b
        (fun i : Fin r => if i = k
          then chartLeviCivitaParallelCLM (I := I) g α b X
          else ContinuousLinearMap.id ℝ (TangentSpace I b)) α_input) m
  rw [chartTensor0SSlotCorrection_apply (I := I) r g α
    (chartTensor0SParallelExtend (I := I) r α b α_input) X b k m]
  rw [show chartTensor0SParallelExtend (I := I) r α b α_input b = α_input from by
    have hbT : b ∈ (trivializationAt (Tensor0SModel r ℝ E)
        (fun y : M => Tensor0SSpace r I y) α).baseSet := by
      change b ∈ (trivializationAt E (TangentSpace I) α).baseSet
      exact hb_base
    change (trivializationAt (Tensor0SModel r ℝ E)
        (fun y : M => Tensor0SSpace r I y) α).symmL ℝ b
      ((trivializationAt (Tensor0SModel r ℝ E)
          (fun y : M => Tensor0SSpace r I y) α).continuousLinearMapAt ℝ b α_input) =
      α_input
    exact (trivializationAt (Tensor0SModel r ℝ E)
        (fun y : M => Tensor0SSpace r I y) α).symmL_continuousLinearMapAt
      (R := ℝ) hbT α_input]
  rw [tensorSlotSubstCLM_apply (I := I) r b
      (fun i : Fin r => if i = k
          then chartLeviCivitaParallelCLM (I := I) g α b X
          else ContinuousLinearMap.id ℝ (TangentSpace I b))
      α_input m]
  rfl

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [T2Space M]
    [BoundarylessManifold I M] in
private lemma tensorRSInputSlotCorrection_eq_compose_chartTensor0SSlotCorrection
    (r s : ℕ) (g : SmoothRiemannianMetric I M) (α : M)
    (T : Π b' : M, TensorRSSpace r s I b')
    (X : Π b' : M, TangentSpace I b') {b : M}
    (hb_base : b ∈ (trivializationAt E (TangentSpace I) α).baseSet)
    (α_input : Tensor0SSpace r I b) (k : Fin r) :
    (show Tensor0SSpace r I b →L[ℝ] Tensor0SSpace s I b from T b)
        (chartTensor0SSlotCorrection (I := I) r g α
          (chartTensor0SParallelExtend (I := I) r α b α_input) X b k) =
      (show Tensor0SSpace r I b →L[ℝ] Tensor0SSpace s I b from
        chartTensorRSInputSlotCorrection (I := I) r s g α T X b k) α_input := by
  classical
  rw [chartTensor0SSlotCorrection_chartTensor0SParallelExtend_eq
    (I := I) r g α X (b := b) hb_base α_input k]
  unfold chartTensorRSInputSlotCorrection
  rfl

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [T2Space M]
    [BoundarylessManifold I M] in
private lemma chartTensor0SSlotCorrection_partialEval_eq_chartTensorRSOutputSlotCorrection
    (r s : ℕ) (g : SmoothRiemannianMetric I M) (α : M)
    (T : Π b' : M, TensorRSSpace r s I b')
    (X : Π b' : M, TangentSpace I b') {b : M}
    (hb_base : b ∈ (trivializationAt E (TangentSpace I) α).baseSet)
    (α_input : Tensor0SSpace r I b) (l : Fin s)
    (m : Fin s → TangentSpace I b) :
    Tensor0SSpace.eval
      (chartTensor0SSlotCorrection (I := I) s g α
        (tensorPartialEval (I := I) (M := M) r s T
          (chartTensor0SParallelExtend (I := I) r α b α_input)) X b l) m =
      Tensor0SSpace.eval
        (chartTensorRSOutputSlotCorrection (I := I) r s g α T X b l α_input) m := by
  classical
  rw [chartTensor0SSlotCorrection_apply (I := I) s g α
    (tensorPartialEval (I := I) (M := M) r s T
      (chartTensor0SParallelExtend (I := I) r α b α_input)) X b l m]
  have hPE_at_b :
      chartTensor0SParallelExtend (I := I) r α b α_input b = α_input :=
    (by
      have hbT : b ∈ (trivializationAt (Tensor0SModel r ℝ E)
          (fun y : M => Tensor0SSpace r I y) α).baseSet := by
        change b ∈ (trivializationAt E (TangentSpace I) α).baseSet
        exact hb_base
      change (trivializationAt (Tensor0SModel r ℝ E)
          (fun y : M => Tensor0SSpace r I y) α).symmL ℝ b
        ((trivializationAt (Tensor0SModel r ℝ E)
            (fun y : M => Tensor0SSpace r I y) α).continuousLinearMapAt ℝ b α_input) =
        α_input
      exact (trivializationAt (Tensor0SModel r ℝ E)
          (fun y : M => Tensor0SSpace r I y) α).symmL_continuousLinearMapAt
        (R := ℝ) hbT α_input)
  change Tensor0SSpace.eval
      (T b (chartTensor0SParallelExtend (I := I) r α b α_input b))
        (fun i : Fin s => _) = _
  rw [hPE_at_b]
  rw [chartTensorRSOutputSlotCorrection_apply (I := I) r s g α T X b l
    α_input m]
  rfl

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M]
    [T2Space M] [BoundarylessManifold I M] in
private lemma tensorRSChartESectionRepr_pull_differentiableAt
    (r s : ℕ) (α : M) (T : Π b' : M, TensorRSSpace r s I b')
    {b : M} (hb : b ∈ chartLeviCivitaGoodSet (I := I) α)
    (hT_at :
      letI _h_top : TopologicalSpace
          (TotalSpace (TensorRSModel r s ℝ E)
            (fun x : M => TensorRSSpace r s I x)) :=
        tensorRSBundleTopology r s
      MDifferentiableAt I (I.prod 𝓘(ℝ, TensorRSModel r s ℝ E))
        (fun b' : M => TotalSpace.mk' (TensorRSModel r s ℝ E)
          (E := fun x : M => TensorRSSpace r s I x) b' (T b')) b) :
    DifferentiableAt ℝ
      (tensorRSChartESectionRepr (I := I) r s α T ∘ (extChartAt I α).symm)
      (extChartAt I α b) := by
  classical
  let _h_top : TopologicalSpace
      (TotalSpace (TensorRSModel r s ℝ E)
        (fun x : M => TensorRSSpace r s I x)) :=
    tensorRSBundleTopology r s
  let _h_fib : FiberBundle (TensorRSModel r s ℝ E)
      (fun x : M => TensorRSSpace r s I x) :=
    tensorRSBundleFiber r s
  set e := trivializationAt (TensorRSModel r s ℝ E)
    (fun y : M => TensorRSSpace r s I y) α with he_def
  have hb_base_rs : b ∈ e.baseSet := by
    change b ∈ ((trivializationAt (Tensor0SModel r ℝ E)
        (fun y : M => Tensor0SSpace r I y) α).baseSet) ∩
      ((trivializationAt (Tensor0SModel s ℝ E)
        (fun y : M => Tensor0SSpace s I y) α).baseSet)
    refine ⟨?_, ?_⟩
    · change b ∈ (trivializationAt E (TangentSpace I) α).baseSet
      exact chartLeviCivitaGoodSet_mem_baseSet (I := I) hb
    · change b ∈ (trivializationAt E (TangentSpace I) α).baseSet
      exact chartLeviCivitaGoodSet_mem_baseSet (I := I) hb
  have hα_repr_diff : MDifferentiableAt I 𝓘(ℝ, TensorRSModel r s ℝ E)
      (fun b' : M => (e ⟨b', T b'⟩).2) b :=
    (Trivialization.mdifferentiableAt_section_iff (IB := I)
      (e := e) T hb_base_rs).mp hT_at
  have hα_repr_eq : ∀ {b' : M}, b' ∈ e.baseSet →
      (e ⟨b', T b'⟩).2 =
        tensorRSChartESectionRepr (I := I) r s α T b' := by
    intro b' hb'
    unfold tensorRSChartESectionRepr
    have hcoe := e.coe_linearMapAt_of_mem (R := ℝ) (b := b') hb'
    have happ := congrFun hcoe (T b')
    exact happ.symm
  have hbase_open : IsOpen e.baseSet := e.open_baseSet
  have hbase_nhds : e.baseSet ∈ 𝓝 b := hbase_open.mem_nhds hb_base_rs
  have h_funeq :
      tensorRSChartESectionRepr (I := I) r s α T =ᶠ[𝓝 b]
      (fun b' : M => (e ⟨b', T b'⟩).2) := by
    filter_upwards [hbase_nhds] with b' hb' using (hα_repr_eq hb').symm
  have hrepr_α_diff : MDifferentiableAt I 𝓘(ℝ, TensorRSModel r s ℝ E)
      (tensorRSChartESectionRepr (I := I) r s α T) b :=
    hα_repr_diff.congr_of_eventuallyEq h_funeq
  have hb_source : b ∈ (chartAt H α).source :=
    chartLeviCivitaGoodSet_mem_chartAt_source (I := I) hb
  have hb_int : extChartAt I α b ∈ interior ((extChartAt I α).target : Set E) :=
    chartLeviCivitaGoodSet_extChartAt_mem_interior (I := I) hb
  have hpb := mdifferentiableAt_iff_source_of_mem_source (I := I)
    (E' := TensorRSModel r s ℝ E) (I' := 𝓘(ℝ, TensorRSModel r s ℝ E)) (x := α)
    (f := tensorRSChartESectionRepr (I := I) r s α T) hb_source
  have hwithin := hpb.mp hrepr_α_diff
  have htgt_subset : (extChartAt I α).target ⊆ range I :=
    extChartAt_target_subset_range α
  have hint_open : IsOpen (interior ((extChartAt I α).target : Set E)) :=
    isOpen_interior
  have hrange_nhds : range I ∈ 𝓝 (extChartAt I α b) :=
    Filter.mem_of_superset (hint_open.mem_nhds hb_int)
      (interior_subset.trans htgt_subset)
  rw [mdifferentiableWithinAt_iff_differentiableWithinAt] at hwithin
  exact hwithin.differentiableAt hrange_nhds

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M]
    [T2Space M] [BoundarylessManifold I M] in
private lemma chartTensor0SCovariantDerivative_partialEval_parallel_apply
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M)
    (T : Π b' : M, TensorRSSpace r s I b')
    (X : Π b' : M, TangentSpace I b')
    {b : M} (hb : b ∈ chartLeviCivitaGoodSet (I := I) α)
    (α_input : Tensor0SSpace r I b)
    (hT_pull : DifferentiableAt ℝ
      (tensorRSChartESectionRepr (I := I) r s α T ∘ (extChartAt I α).symm)
      (extChartAt I α b))
    (hPartialEval_at : TensorSectionMDiffAt (I := I) s
      (tensorPartialEval (I := I) (M := M) r s T
        (chartTensor0SParallelExtend (I := I) r α b α_input)) b)
    (m : Fin s → TangentSpace I b) :
    Tensor0SSpace.eval
      (chartTensor0SCovariantDerivative (I := I) s g α
        (tensorPartialEval (I := I) (M := M) r s T
          (chartTensor0SParallelExtend (I := I) r α b α_input)) X b) m =
    Tensor0SSpace.eval
      (tensorRSIntrinsicChartCLM (I := I) r s α T b (X b) α_input) m
    - ∑ l : Fin s,
        Tensor0SSpace.eval
          (chartTensorRSOutputSlotCorrection (I := I) r s g α T X b l
            α_input) m := by
  classical
  let w : Π b' : M, Tensor0SSpace r I b' :=
    chartTensor0SParallelExtend (I := I) r α b α_input
  have hb_base : b ∈ (trivializationAt E (TangentSpace I) α).baseSet :=
    chartLeviCivitaGoodSet_mem_baseSet (I := I) hb
  rcases s with _ | n
  · simp only [Finset.sum_empty, Finset.univ_eq_empty, sub_zero]
    have hm_empty : m = fun i : Fin 0 => Fin.elim0 i := by
      funext i; exact i.elim0
    rw [hm_empty]
    rw [chartTensor0SCovariantDerivative_zero_apply (I := I) g α
        (tensorPartialEval (I := I) (M := M) r 0 T w) X b
        (fun i : Fin 0 => Fin.elim0 i)]
    have hCurryFactor :=
      tensorRSIntrinsicChartCLM_factor
        (I := I) r 0 α T (b := b) hb α_input hT_pull X
    have hRank0_raw :=
      tensor0SIntrinsicChartCLM_zero_apply_empty_eq_mfderiv
        (I := I) α (tensorPartialEval (I := I) (M := M) r 0 T w)
        hb hPartialEval_at (X b)
    rw [← hRank0_raw]
    rw [hCurryFactor]
  · rw [chartTensor0SCovariantDerivative_succ_apply (I := I) n g α
        (tensorPartialEval (I := I) (M := M) r (n + 1) T w) X b m]
    have hCurryFactor :=
      tensorRSIntrinsicChartCLM_factor
        (I := I) r (n + 1) α T (b := b) hb α_input hT_pull X
    have hCurryFactor_at_m :
        Tensor0SSpace.eval
          (tensor0SIntrinsicChartCLM (I := I) (n + 1) α
            (tensorPartialEval (I := I) (M := M) r (n + 1) T w) b
            (X b)) m =
        Tensor0SSpace.eval
          (tensorRSIntrinsicChartCLM (I := I) r (n + 1) α T b (X b)
            α_input) m := by
      have hCurryFactor_w :
          tensorRSIntrinsicChartCLM (I := I) r (n + 1) α T b (X b)
              α_input =
            tensor0SIntrinsicChartCLM (I := I) (n + 1) α
              (tensorPartialEval (I := I) (M := M) r (n + 1) T w) b
              (X b) := by
        exact hCurryFactor
      exact congrArg (fun A : Tensor0SSpace (n + 1) I b =>
        Tensor0SSpace.eval A m) hCurryFactor_w.symm
    rw [hCurryFactor_at_m]
    have h_slot_l_id : ∀ l : Fin (n + 1),
        Tensor0SSpace.eval
          (chartTensor0SSlotCorrection (I := I) (n + 1) g α
            (tensorPartialEval (I := I) (M := M) r (n + 1) T w)
            X b l) m =
        Tensor0SSpace.eval
          (chartTensorRSOutputSlotCorrection (I := I) r (n + 1) g α T
            X b l α_input) m := fun l =>
      chartTensor0SSlotCorrection_partialEval_eq_chartTensorRSOutputSlotCorrection
        (I := I) (M := M) r (n + 1) g α T X (b := b) hb_base
        α_input l m
    have h_slot_sum :
        (∑ l : Fin (n + 1),
            Tensor0SSpace.eval
              (chartTensor0SSlotCorrection (I := I) (n + 1) g α
                (tensorPartialEval (I := I) (M := M) r (n + 1) T w)
                X b l) m) =
        ∑ l : Fin (n + 1),
          Tensor0SSpace.eval
            (chartTensorRSOutputSlotCorrection (I := I) r (n + 1) g α T
              X b l α_input) m :=
      Finset.sum_congr rfl (fun l _ => h_slot_l_id l)
    rw [h_slot_sum]

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
omit [BoundarylessManifold I M] in
private lemma chartTensorRSCovariantDerivative_eq_abstract_of_mdifferentiableAt
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M)
    (T : Π b' : M, TensorRSSpace r s I b')
    (X : Π b' : M, TangentSpace I b')
    {b : M} (hb : b ∈ chartLeviCivitaGoodSet (I := I) α)
    (hT_at :
      letI _h_top : TopologicalSpace
          (TotalSpace (TensorRSModel r s ℝ E)
            (fun x : M => TensorRSSpace r s I x)) :=
        tensorRSBundleTopology r s
      MDifferentiableAt I (I.prod 𝓘(ℝ, TensorRSModel r s ℝ E))
        (fun b' : M => TotalSpace.mk' (TensorRSModel r s ℝ E)
          (E := fun x : M => TensorRSSpace r s I x) b' (T b')) b)
    (hX_at : MDifferentiableAt I (I.prod 𝓘(ℝ, E))
      (fun b' : M => TotalSpace.mk' E
        (E := fun x : M => TangentSpace I x) b' (X b')) b) :
    chartTensorRSCovariantDerivative (I := I) r s g α T X b =
      TensorRSNabla.tensorRSCovariantDerivative I M r s
        (leviCivitaConnection (I := I) g) T b (X b) := by
  classical
  let _h_top : TopologicalSpace
      (TotalSpace (TensorRSModel r s ℝ E)
        (fun x : M => TensorRSSpace r s I x)) :=
    tensorRSBundleTopology r s
  let _h_fib : FiberBundle (TensorRSModel r s ℝ E)
      (fun x : M => TensorRSSpace r s I x) :=
    tensorRSBundleFiber r s
  have hT_pull :
      DifferentiableAt ℝ
        (tensorRSChartESectionRepr (I := I) r s α T ∘ (extChartAt I α).symm)
        (extChartAt I α b) :=
    tensorRSChartESectionRepr_pull_differentiableAt (I := I) r s α T hb hT_at
  have hb_base : b ∈ (trivializationAt E (TangentSpace I) α).baseSet :=
    chartLeviCivitaGoodSet_mem_baseSet (I := I) hb
  apply ContinuousLinearMap.ext
  intro α_input
  let w : Π b' : M, Tensor0SSpace r I b' :=
    chartTensor0SParallelExtend (I := I) r α b α_input
  have hw_at :
      MDifferentiableAt I (I.prod 𝓘(ℝ, Tensor0SModel r ℝ E))
        (fun y : M => TotalSpace.mk' (Tensor0SModel r ℝ E)
          (E := fun z : M => Tensor0SSpace r I z) y (w y)) b :=
    chartTensor0SParallelExtend_mdifferentiableAt (I := I) r α hb α_input
  have hwb_eq : w b = α_input :=
    (by
      have hbT : b ∈ (trivializationAt (Tensor0SModel r ℝ E)
          (fun y : M => Tensor0SSpace r I y) α).baseSet := by
        change b ∈ (trivializationAt E (TangentSpace I) α).baseSet
        exact hb_base
      change (trivializationAt (Tensor0SModel r ℝ E)
          (fun y : M => Tensor0SSpace r I y) α).symmL ℝ b
        ((trivializationAt (Tensor0SModel r ℝ E)
            (fun y : M => Tensor0SSpace r I y) α).continuousLinearMapAt ℝ b α_input) =
        α_input
      exact (trivializationAt (Tensor0SModel r ℝ E)
          (fun y : M => Tensor0SSpace r I y) α).symmL_continuousLinearMapAt
        (R := ℝ) hbT α_input)
  have hPartialEval_at : TensorSectionMDiffAt (I := I) s
      (tensorPartialEval (I := I) (M := M) r s T w) b :=
    tensorSectionMDiffAt_tensorPartialEval (I := I) r s α T hb α_input
      hT_at
  have hRHS_psi :=
    TensorRSNabla.tensorRSCovariantDerivative_apply_of_mdifferentiableAt
      (I := I) (M := M) r s (leviCivitaConnection (I := I) g) T w X
      (x := b) hT_at hw_at hX_at
  rw [hwb_eq] at hRHS_psi
  rw [hRHS_psi]
  have hpartialEval_def :
      (fun y : M =>
        (show Tensor0SSpace r I y →L[ℝ] Tensor0SSpace s I y from T y)
          (w y)) =
        tensorPartialEval (I := I) (M := M) r s T w := by
    funext y; rfl
  rw [hpartialEval_def]
  have hLayerB_first :
      Tensor0SNabla.tensor0SCovariantDerivative I M s (leviCivitaConnection (I := I) g)
        (tensorPartialEval (I := I) (M := M) r s T w) b (X b) =
      chartTensor0SCovariantDerivative (I := I) s g α
        (tensorPartialEval (I := I) (M := M) r s T w) X b := by
    rcases s with _ | n
    · exact (chartTensor0SCovariantDerivative_eq_abstract_zero (I := I) g α
            (tensorPartialEval (I := I) (M := M) r 0 T w) X (b := b)).symm
    · exact (chartTensor0SCovariantDerivative_eq_abstract_succ_of_mdifferentiableAt
            (I := I) (M := M) g α n
            (tensorPartialEval (I := I) (M := M) r (n + 1) T w)
            X hb hPartialEval_at hX_at).symm
  rw [hLayerB_first]
  have hLayerB_second :
      Tensor0SNabla.tensor0SCovariantDerivative I M r (leviCivitaConnection (I := I) g) w b
        (X b) =
      chartTensor0SCovariantDerivative (I := I) r g α w X b := by
    rcases r with _ | n
    · exact (chartTensor0SCovariantDerivative_eq_abstract_zero (I := I) g α
            w X (b := b)).symm
    · have hw_at_n : TensorSectionMDiffAt (I := I) (n + 1) w b := by
        unfold TensorSectionMDiffAt
        exact hw_at
      exact (chartTensor0SCovariantDerivative_eq_abstract_succ_of_mdifferentiableAt
            (I := I) (M := M) g α n w X hb hw_at_n hX_at).symm
  rw [hLayerB_second]
  rw [chartTensor0SCovariantDerivative_chartTensor0SParallelExtend
      (I := I) g r α hb α_input X]
  have h_T_neg_sum :
      (show Tensor0SSpace r I b →L[ℝ] Tensor0SSpace s I b from T b)
        (-(∑ k : Fin r,
          chartTensor0SSlotCorrection (I := I) r g α w X b k)) =
      - ∑ k : Fin r,
        (show Tensor0SSpace r I b →L[ℝ] Tensor0SSpace s I b from T b)
          (chartTensor0SSlotCorrection (I := I) r g α w X b k) := by
    rw [map_neg]
    rw [map_sum (show Tensor0SSpace r I b →L[ℝ] Tensor0SSpace s I b from
      T b)]
  rw [h_T_neg_sum]
  have h_input_id : ∀ k : Fin r,
      (show Tensor0SSpace r I b →L[ℝ] Tensor0SSpace s I b from T b)
        (chartTensor0SSlotCorrection (I := I) r g α w X b k) =
      (show Tensor0SSpace r I b →L[ℝ] Tensor0SSpace s I b from
        chartTensorRSInputSlotCorrection (I := I) r s g α T X b k)
        α_input := fun k =>
    tensorRSInputSlotCorrection_eq_compose_chartTensor0SSlotCorrection
      (I := I) r s g α T X (b := b) hb_base α_input k
  have h_input_sum :
      (∑ k : Fin r,
        (show Tensor0SSpace r I b →L[ℝ] Tensor0SSpace s I b from T b)
          (chartTensor0SSlotCorrection (I := I) r g α w X b k)) =
      ∑ k : Fin r,
        (show Tensor0SSpace r I b →L[ℝ] Tensor0SSpace s I b from
          chartTensorRSInputSlotCorrection (I := I) r s g α T X b k)
          α_input :=
    Finset.sum_congr rfl (fun k _ => h_input_id k)
  rw [h_input_sum]
  apply tensor0SSpace_ext
  intro m
  change Tensor0SSpace.eval
      (chartTensorRSCovariantDerivative (I := I) r s g α T X b α_input) m =
    Tensor0SSpace.eval
      (chartTensor0SCovariantDerivative (I := I) s g α
        (tensorPartialEval (I := I) (M := M) r s T w) X b
      - - ∑ k : Fin r,
        chartTensorRSInputSlotCorrection (I := I) r s g α T X b k
          α_input) m
  rw [chartTensorRSCovariantDerivative_apply (I := I) r s g α T X b
      α_input m]
  have hCMLM_subtract :
      Tensor0SSpace.eval
        (chartTensor0SCovariantDerivative (I := I) s g α
          (tensorPartialEval (I := I) (M := M) r s T w) X b
        - - ∑ k : Fin r,
          chartTensorRSInputSlotCorrection (I := I) r s g α T X b k
            α_input) m =
      Tensor0SSpace.eval
        (chartTensor0SCovariantDerivative (I := I) s g α
          (tensorPartialEval (I := I) (M := M) r s T w) X b) m
      + ∑ k : Fin r,
        Tensor0SSpace.eval
          (chartTensorRSInputSlotCorrection (I := I) r s g α T X b k
            α_input) m := by
    rw [sub_neg_eq_add]
    rw [Tensor0SSpace.eval_add, Tensor0SSpace.eval_sum]
  rw [hCMLM_subtract]
  have h_chart0S_decomp :
      Tensor0SSpace.eval
        (chartTensor0SCovariantDerivative (I := I) s g α
          (tensorPartialEval (I := I) (M := M) r s T w) X b) m =
      Tensor0SSpace.eval
        (tensorRSIntrinsicChartCLM (I := I) r s α T b (X b) α_input) m
      - ∑ l : Fin s,
          Tensor0SSpace.eval
            (chartTensorRSOutputSlotCorrection (I := I) r s g α T X b l
              α_input) m :=
    chartTensor0SCovariantDerivative_partialEval_parallel_apply
      (I := I) g r s α T X hb α_input hT_pull hPartialEval_at m
  rw [h_chart0S_decomp]
  exact add_sub_right_comm _ _ _

omit [CompleteSpace E] in
omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] [BoundarylessManifold I M] in
theorem chartTensorRSCovariantDerivative_eq_abstract_on_chartLeviCivitaGoodSet
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M)
    (T :
      letI _h_top : TopologicalSpace
          (TotalSpace (TensorRSModel r s ℝ E)
            (fun x : M => TensorRSSpace r s I x)) :=
        tensorRSBundleTopology r s
      letI _h_fib : FiberBundle (TensorRSModel r s ℝ E)
          (fun x : M => TensorRSSpace r s I x) :=
        tensorRSBundleFiber r s
      Cₛ^∞⟮I; TensorRSModel r s ℝ E,
        fun b => TensorRSSpace r s I b⟯)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    {b : M} (hb : b ∈ chartLeviCivitaGoodSet (I := I) α) :
    chartTensorRSCovariantDerivative (I := I) r s g α T.toFun X.toFun b =
      TensorRSNabla.tensorRSCovariantDerivative I M r s
          (leviCivitaConnection (I := I) g) T.toFun b (X.toFun b) := by
  classical
  let _h_top : TopologicalSpace
      (TotalSpace (TensorRSModel r s ℝ E)
        (fun x : M => TensorRSSpace r s I x)) :=
    tensorRSBundleTopology r s
  let _h_fib : FiberBundle (TensorRSModel r s ℝ E)
      (fun x : M => TensorRSSpace r s I x) :=
    tensorRSBundleFiber r s
  have hT_at :
      MDifferentiableAt I (I.prod 𝓘(ℝ, TensorRSModel r s ℝ E))
        (fun b' : M => TotalSpace.mk' (TensorRSModel r s ℝ E)
          (E := fun x : M => TensorRSSpace r s I x) b' (T.toFun b')) b :=
    T.contMDiff.contMDiffAt.mdifferentiableAt (by decide)
  have hX_at :
      MDifferentiableAt I (I.prod 𝓘(ℝ, E))
        (fun b' : M => TotalSpace.mk' E
          (E := fun x : M => TangentSpace I x) b' (X.toFun b')) b :=
    X.contMDiff.contMDiffAt.mdifferentiableAt (by decide)
  exact chartTensorRSCovariantDerivative_eq_abstract_of_mdifferentiableAt
    (I := I) g r s α T.toFun X.toFun hb hT_at hX_at

end Connection
end Geometry
end DifferentialGeometry

end
