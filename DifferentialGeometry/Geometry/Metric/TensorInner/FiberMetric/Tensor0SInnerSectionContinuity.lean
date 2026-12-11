module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
public import Mathlib.Geometry.Manifold.VectorBundle.Tangent
public import Mathlib.Topology.VectorBundle.Hom
public import Mathlib.Topology.VectorBundle.Riemannian
public import DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Bundle.Riemannian
public import DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Chart.ContinuousLinearMap
public import DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.CoordinateTensorInner
public import DifferentialGeometry.Geometry.TensorField.Coordinates.BundleBasis

@[expose] public section

noncomputable section

open Bundle Set IsManifold ContinuousLinearMap Bornology
open scoped Manifold Topology Bundle ContDiff BigOperators

namespace DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric



open DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Chart
open DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Bundle
open DifferentialGeometry.Geometry.TensorField

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Module.Finite ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

lemma continuousAt_clm_of_basis_continuousAt
    {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {N : Type*} [TopologicalSpace N]
    {ι : Type*} [Finite ι] (v : Module.Basis ι ℝ F)
    {u : N → F →L[ℝ] G} {x₀ : N}
    (h : ∀ i, ContinuousAt (fun b => u b (v i)) x₀) :
    ContinuousAt u x₀ := by
  classical
  obtain ⟨C, _hCpos, hC⟩ := v.exists_opNorm_le (E := F) (F := G)
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  have hC_pos : 0 < max C 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  set M_const : ℝ := ε / (2 * max C 1) with hM_def
  have hM_pos : 0 < M_const := by
    have h1 : 0 < 2 * max C 1 := by positivity
    exact div_pos hε h1
  have h_each : ∀ i, ∀ᶠ b in 𝓝 x₀,
      ‖(u b - u x₀) (v i)‖ < M_const := by
    intro i
    have hci := h i
    rw [ContinuousAt, Metric.tendsto_nhds] at hci
    have hci' := hci M_const hM_pos
    filter_upwards [hci'] with b hb
    have hdist : ‖u b (v i) - u x₀ (v i)‖ < M_const := by
      rw [← dist_eq_norm]; exact hb
    have heq : (u b - u x₀) (v i) = u b (v i) - u x₀ (v i) :=
      sub_apply _ _ _
    rw [heq]
    exact hdist
  have h_all : ∀ᶠ b in 𝓝 x₀, ∀ i, ‖(u b - u x₀) (v i)‖ ≤ M_const := by
    rw [Filter.eventually_all]
    intro i
    filter_upwards [h_each i] with b hb
    exact hb.le
  filter_upwards [h_all] with b hb
  have hM_const_nn : 0 ≤ M_const := le_of_lt hM_pos
  have hopBound : ‖u b - u x₀‖ ≤ C * M_const := hC hM_const_nn hb
  have hC_le : C ≤ max C 1 := le_max_left _ _
  have hM_eq : C * M_const ≤ max C 1 * M_const := by
    have : (0 : ℝ) ≤ M_const := hM_const_nn
    nlinarith
  have hChain : ‖u b - u x₀‖ ≤ max C 1 * M_const :=
    le_trans hopBound hM_eq
  have hsimp : max C 1 * M_const = ε / 2 := by
    rw [hM_def]
    have hne : max C 1 ≠ 0 := ne_of_gt hC_pos
    field_simp
  rw [hsimp] at hChain
  rw [dist_eq_norm]
  exact lt_of_le_of_lt hChain (by linarith)

lemma continuousAt_bilin_of_basis_continuousAt
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {N : Type*} [TopologicalSpace N]
    {ι : Type*} [Finite ι] (v : Module.Basis ι ℝ F)
    {u : N → F →L[ℝ] F →L[ℝ] ℝ} {x₀ : N}
    (h : ∀ i j, ContinuousAt (fun b => u b (v i) (v j)) x₀) :
    ContinuousAt u x₀ := by
  have h_inner_each : ∀ i, ContinuousAt (fun b => u b (v i)) x₀ := by
    intro i
    refine continuousAt_clm_of_basis_continuousAt (F := F) (G := ℝ) (N := N)
      (v := v) (u := fun b => u b (v i)) (x₀ := x₀) ?_
    intro j
    exact h i j
  exact continuousAt_clm_of_basis_continuousAt
    (F := F) (G := F →L[ℝ] ℝ) (N := N) (v := v)
    (u := u) (x₀ := x₀) h_inner_each

lemma chartTensorInnerPointwise_continuousAt_of_mem_baseSet
    (g : SmoothRiemannianMetric I M) (s : ℕ) (α : M)
    {b₀ : M} (hb₀ : b₀ ∈ (trivializationAt E (TangentSpace I) α).baseSet) :
    ContinuousAt
      (fun b : M => chartTensorInnerPointwise0sCLM g s α b) b₀ := by
  classical
  set basis := Module.finBasis ℝ (Tensor0SModel s ℝ E) with hbasis_def
  refine continuousAt_bilin_of_basis_continuousAt
    (F := Tensor0SModel s ℝ E) (N := M) (v := basis)
    (u := fun b => chartTensorInnerPointwise0sCLM g s α b)
    (x₀ := b₀) ?_
  intro i j
  have heq : (fun b : M =>
      chartTensorInnerPointwise0sCLM g s α b (basis i) (basis j))
      = (fun b : M =>
        chartTensorInnerPointwise0s (I := I) (M := M) s g α b (basis i) (basis j)) := by
    funext b
    rw [chartTensorInnerPointwise_continuousLinearMap_apply]
  rw [heq]
  have hSmooth := chartTensorInnerPointwise_0s_contMDiffOn (I := I) (M := M) g α s
    (basis i) (basis j)
  have hCont : ContinuousOn
      (fun b : M =>
        chartTensorInnerPointwise0s (I := I) (M := M) s g α b (basis i) (basis j))
      (trivializationAt E (TangentSpace I) α).baseSet := hSmooth.continuousOn
  have hOpen : IsOpen (trivializationAt E (TangentSpace I) α).baseSet :=
    (trivializationAt E (TangentSpace I) α).open_baseSet
  exact hCont.continuousAt (hOpen.mem_nhds hb₀)

lemma innerBundleCLM_inCoordinates_apply
    (g : SmoothRiemannianMetric I M) (s : ℕ) (α : M)
    {b : M} (hb : b ∈ (trivializationAt E (TangentSpace I) α).baseSet)
    (v w : Tensor0SModel s ℝ E) :
    ContinuousLinearMap.inCoordinates (Tensor0SModel s ℝ E)
        (fun b' : M => Tensor0SSpace s I b')
        (Tensor0SModel s ℝ E →L[ℝ] ℝ)
        (fun b' : M => Tensor0SSpace s I b' →L[ℝ] ℝ)
        α b α b
        (innerBundleCLM (I := I) (M := M) g s b) v w =
      chartTensorInnerPointwise0sCLM g s α b v w := by
  have hb' : b ∈ (trivializationAt (Tensor0SModel s ℝ E)
      (fun b' : M => Tensor0SSpace s I b') α).baseSet := hb
  have hb_trivR :
      b ∈ (trivializationAt ℝ (Bundle.Trivial M ℝ) α).baseSet := by
    exact mem_univ _
  have hb_dual :
      b ∈ (trivializationAt (Tensor0SModel s ℝ E →L[ℝ] ℝ)
        (fun b' : M => Tensor0SSpace s I b' →L[ℝ] ℝ) α).baseSet := by
    simp only [hom_trivializationAt_baseSet]
    exact ⟨hb, mem_univ _⟩
  rw [inCoordinates_apply_eq₂ (𝕜 := ℝ)
    (F₁ := Tensor0SModel s ℝ E) (F₂ := Tensor0SModel s ℝ E)
    (F₃ := ℝ)
    (E₁ := fun b' : M => Tensor0SSpace s I b')
    (E₂ := fun b' : M => Tensor0SSpace s I b')
    (E₃ := Bundle.Trivial M ℝ)
    (x₀ := α) (x := b)
    (ϕ := innerBundleCLM (I := I) (M := M) g s b)
    (v := v) (w := w) hb' hb' hb_trivR]
  have h_lm_id : ∀ y : ℝ,
      (trivializationAt ℝ (Bundle.Trivial M ℝ) α).linearMapAt ℝ b y = y := by
    intro y
    have hmem : b ∈ (trivializationAt ℝ (Bundle.Trivial M ℝ) α).baseSet := mem_univ _
    rw [(trivializationAt ℝ (Bundle.Trivial M ℝ) α).coe_linearMapAt_of_mem hmem]
    rfl
  rw [h_lm_id]
  have hsymm : ∀ (z : Tensor0SModel s ℝ E),
      (trivializationAt (Tensor0SModel s ℝ E)
        (fun b' : M => Tensor0SSpace s I b') α).symm b z =
      Tensor0SSpace.ofModel (I := I) (x := b)
        (z.compContinuousLinearMap
          (fun _ : Fin s => Tensor0S.Coordinates.InnerBridge.chartTrivializationLinearMap (I := I) (M := M) α b)) := by
    intro z
    have hsymmL_eq :
        ((trivializationAt (Tensor0SModel s ℝ E)
            (fun b' : M => Tensor0SSpace s I b') α).symmL ℝ b z :
              Tensor0SSpace s I b) =
          (trivializationAt (Tensor0SModel s ℝ E)
            (fun b' : M => Tensor0SSpace s I b') α).symm b z := by
      exact Bundle.Trivialization.symmL_apply
        (trivializationAt (Tensor0SModel s ℝ E)
          (fun b' : M => Tensor0SSpace s I b') α) hb' z
    rw [← hsymmL_eq]
    apply Tensor0SSpace.toModel_injective
    apply ContinuousMultilinearMap.ext
    intro m
    change Tensor0SSpace.toModel
        ((trivializationAt (Tensor0SModel s ℝ E)
          (fun b' : M => Tensor0SSpace s I b') α).symmL ℝ b z) m =
      Tensor0SSpace.toModel
        (Tensor0SSpace.ofModel (I := I) (x := b)
          (z.compContinuousLinearMap
            (fun _ : Fin s => Tensor0S.Coordinates.InnerBridge.chartTrivializationLinearMap (I := I) (M := M) α b))) m
    rw [Tensor0SSpace.toModel_ofModel,
      Tensor0SSpace.toModel_apply_model_vector,
      ContinuousMultilinearMap.compContinuousLinearMap_apply]
    have hround :=
      (trivializationAt (Tensor0SModel s ℝ E)
        (fun b' : M => Tensor0SSpace s I b') α).continuousLinearMapAt_symmL
          (R := ℝ) hb' z
    have hroundApply := congrArg
      (fun T : Tensor0SModel s ℝ E =>
        T (fun i => Tensor0S.Coordinates.InnerBridge.chartTrivializationLinearMap (I := I) (M := M) α b (m i)))
      hround
    rw [Tensor0SSpace.continuousLinearMapAt_apply
      (I := I) (M := M) (𝕜 := ℝ) (x₀ := α) (x := b) s hb] at hroundApply
    convert hroundApply using 1
    congr 1
    funext i
    unfold Tensor0S.Coordinates.InnerBridge.chartTrivializationLinearMap
    simp only [ContinuousLinearMap.comp_apply]
    rw [(trivializationAt E (TangentSpace I) α).symmL_continuousLinearMapAt hb]
    exact (ContinuousLinearEquiv.coe_apply _ _).symm
  rw [hsymm v, hsymm w]
  rw [innerBundleCLM_apply]
  rw [chartTensorInnerPointwise_continuousLinearMap_apply]
  rw [Tensor0SSpace.toModel_ofModel, Tensor0SSpace.toModel_ofModel]
  rw [Tensor0S.Coordinates.tensorInnerPointwise_0s_bridge_identity (I := I) (M := M) g α s hb]
  have hcomp : ∀ (z : Tensor0SModel s ℝ E),
      (z.compContinuousLinearMap
        (fun _ : Fin s => Tensor0S.Coordinates.InnerBridge.chartTrivializationLinearMap (I := I) (M := M) α
        b)).compContinuousLinearMap
        (fun _ : Fin s => Tensor0S.Coordinates.InnerBridge.chartTrivializationLinearMapSymm (I := I) (M := M) α b) = z := by
    intro z
    ext m
    simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply]
    congr 1
    funext i
    exact Tensor0S.Coordinates.chartJ_chartJinv (I := I) (M := M) α hb (m i)
  rw [hcomp v, hcomp w]

theorem innerBundleCLM_continuousOn (g : SmoothRiemannianMetric I M) (s : ℕ) (α : M) :
    ContinuousOn (fun b : M =>
      TotalSpace.mk' (Tensor0SModel s ℝ E →L[ℝ] Tensor0SModel s ℝ E →L[ℝ] ℝ) b
        (innerBundleCLM (I := I) (M := M) g s b))
      (chartAt H α).source := by
  have hOpen : IsOpen (trivializationAt E (TangentSpace I) α).baseSet :=
    (trivializationAt E (TangentSpace I) α).open_baseSet
  rw [show (chartAt H α).source =
    (trivializationAt E (TangentSpace I) α).baseSet from
    (TangentBundle.trivializationAt_baseSet (𝕜 := ℝ) (I := I) α).symm]
  rw [ContinuousOn]
  intro b₀ hb₀
  apply ContinuousAt.continuousWithinAt
  rw [continuousAt_hom_bundle]
  refine ⟨continuousAt_id, ?_⟩
  let HomBundle := fun b' : M =>
    Tensor0SSpace s I b' →L[ℝ] Tensor0SSpace s I b' →L[ℝ] ℝ
  have hb₀_self : b₀ ∈ (trivializationAt E (TangentSpace I) b₀).baseSet :=
    FiberBundle.mem_baseSet_trivializationAt (F := E)
      (E := (TangentSpace I : M → Type _)) b₀
  have hOpen_b₀ : IsOpen (trivializationAt E (TangentSpace I) b₀).baseSet :=
    (trivializationAt E (TangentSpace I) b₀).open_baseSet
  have hCont_clm := chartTensorInnerPointwise_continuousAt_of_mem_baseSet
    (I := I) (M := M) g s b₀ hb₀_self
  refine ContinuousAt.congr hCont_clm ?_
  have h_nhds : (trivializationAt E (TangentSpace I) b₀).baseSet ∈ 𝓝 b₀ :=
    hOpen_b₀.mem_nhds hb₀_self
  filter_upwards [h_nhds] with x hx
  refine ContinuousLinearMap.ext ?_
  intro v
  refine ContinuousLinearMap.ext ?_
  intro w
  exact (innerBundleCLM_inCoordinates_apply (I := I) (M := M) g s b₀ hx v w).symm

theorem innerBundleCLM_continuous (g : SmoothRiemannianMetric I M) (s : ℕ) :
    Continuous (fun b : M =>
      TotalSpace.mk' (Tensor0SModel s ℝ E →L[ℝ] Tensor0SModel s ℝ E →L[ℝ] ℝ) b
        (innerBundleCLM (I := I) (M := M) g s b)) := by
  rw [continuous_iff_continuousAt]
  intro b
  have hb_source : b ∈ (chartAt H b).source := mem_chart_source H b
  have hOpen : IsOpen (chartAt H b).source := (chartAt H b).open_source
  exact (innerBundleCLM_continuousOn (I := I) (M := M) g s b).continuousAt
    (hOpen.mem_nhds hb_source)

attribute [-instance] Bundle.continuousMultilinearMap.instNormedAddCommGroup
  Bundle.continuousMultilinearMap.instNormedSpace in
noncomputable def tensor0SContinuousRiemannianMetric
    (g : SmoothRiemannianMetric I M) (s : ℕ) :
    Bundle.ContinuousRiemannianMetric (Tensor0SModel s ℝ E)
      (fun b : M => Tensor0SSpace s I b) where
  inner := fun b => tensor0SRiemannianInnerCLM (I := I) (M := M) g s b
  symm := fun b T S =>
    tensor0SRiemannianInner_symm (I := I) (M := M) g s b T S
  pos := fun b T hT =>
    tensor0SRiemannianInner_pos (I := I) (M := M) g s b T hT
  isVonNBounded := fun b =>
    tensor0SRiemannianInner_isVonNBounded (I := I) (M := M) g s b
  continuous := by
    have h := innerBundleCLM_continuous (I := I) (M := M) g s
    simpa only [tensor0SRiemannianInnerCLM] using h

theorem exists_continuous_tensor0S_inner
    (g : SmoothRiemannianMetric I M) (s : ℕ) :
    ∃ (γ : Π b : M,
        Tensor0SSpace s I b →L[ℝ] Tensor0SSpace s I b →L[ℝ] ℝ),
      Continuous (fun b : M =>
        TotalSpace.mk' (Tensor0SModel s ℝ E →L[ℝ] Tensor0SModel s ℝ E →L[ℝ] ℝ) b (γ b))
      ∧ ∀ (b : M) (v w : Tensor0SSpace s I b),
        tensor0SRiemannianInnerCLM (I := I) (M := M) g s b v w = γ b v w := by
  refine ⟨fun b => tensor0SRiemannianInnerCLM (I := I) (M := M) g s b, ?_, ?_⟩
  · exact innerBundleCLM_continuous (I := I) (M := M) g s
  · intros; rfl

attribute [-instance] Bundle.continuousMultilinearMap.instNormedAddCommGroup
  Bundle.continuousMultilinearMap.instNormedSpace
  tensor0SSpaceNormedAddCommGroup tensor0SSpaceNormedSpace in
instance tensor0S_isContinuousRiemannianBundle
    (g : SmoothRiemannianMetric I M) (s : ℕ) :
    letI rb : Bundle.RiemannianBundle (fun b : M => Tensor0SSpace s I b) :=
      Tensor0S.Bundle.tensor0SRiemannianBundle (I := I) (M := M) g s
    letI nag : ∀ b : M, NormedAddCommGroup (Tensor0SSpace s I b) :=
      fun b
        => instNormedAddCommGroupOfRiemannianBundleOfIsTopologicalAddGroupOfContinuousConstSMulReal
        (E := fun b : M => Tensor0SSpace s I b) b
    letI : ∀ b : M, @InnerProductSpace ℝ (Tensor0SSpace s I b) _ (nag b).toSeminormedAddCommGroup :=
      fun b => @Bundle.instInnerProductSpaceReal M (fun b : M => Tensor0SSpace s I b)
        _ _ _ rb (fun _ => inferInstance) (fun _ => inferInstance) b
    IsContinuousRiemannianBundle (Tensor0SModel s ℝ E)
      (Tensor0SSpace s I (M := M)) := by
  let rb : Bundle.RiemannianBundle (fun b : M => Tensor0SSpace s I b) :=
    Tensor0S.Bundle.tensor0SRiemannianBundle (I := I) (M := M) g s
  let nag : ∀ b : M, NormedAddCommGroup (Tensor0SSpace s I b) :=
    fun b
      => instNormedAddCommGroupOfRiemannianBundleOfIsTopologicalAddGroupOfContinuousConstSMulReal
      (E := fun b : M => Tensor0SSpace s I b) b
  let : ∀ b : M, @InnerProductSpace ℝ (Tensor0SSpace s I b) _ (nag b).toSeminormedAddCommGroup :=
    fun b => @Bundle.instInnerProductSpaceReal M (fun b : M => Tensor0SSpace s I b)
      _ _ _ rb (fun _ => inferInstance) (fun _ => inferInstance) b
  exact ⟨exists_continuous_tensor0S_inner (I := I) (M := M) g s⟩



end DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
