module

public import DifferentialGeometry.Analysis.Spectral.Tensor.EllipticBridge.AbstractChartPull

@[expose] public section

open DifferentialGeometry.Geometry.Curvature

noncomputable section

open Bundle Manifold MeasureTheory Set Filter DifferentialGeometry.Geometry.TensorField
open scoped Manifold Topology ContDiff ENNReal NNReal BigOperators Matrix
  RealInnerProductSpace InnerProductSpace

namespace DifferentialGeometry.Analysis.Spectral.Tensor.EllipticBridge.Representation




open DifferentialGeometry.Analysis.Integration.Measure.Family
open DifferentialGeometry.Analysis.Integration.L2.SmoothSections
open DifferentialGeometry.Analysis.Sobolev.Chart
open DifferentialGeometry.Analysis.Elliptic.TensorRegularity.DirichletForm.CovChartMetricGramInv


variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

local notation "EuclN" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

private def smoothFnSmul
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (φ : M → ℝ) (hφ : ContMDiff I (𝓘(ℝ, ℝ)) ∞ φ)
    (S : SmoothCcTensor g r s) : SmoothCcTensor g r s where
  toSection :=
    { toFun := fun x : M => φ x • S.toSection x
      contMDiff_toFun := ContMDiff.smul_section hφ S.toSection.contMDiff }
  hasCompactSupport := by
    classical
    refine HasCompactSupport.of_support_subset_isCompact S.hasCompactSupport ?_
    intro x hx
    rw [Function.mem_support] at hx
    refine subset_tsupport S.toFun ?_
    rw [Function.mem_support]
    intro hS_zero
    apply hx
    change TensorRSSpace.toModel (φ x • S.toSection x) = 0
    rw [TensorRSSpace.toModel_smul,
      show TensorRSSpace.toModel (S.toSection x) = S.toFun x from rfl, hS_zero,
      smul_zero]

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [CompactSpace M]
    [I.Boundaryless] [SigmaCompactSpace M] in
private lemma smoothFnSmul_toSection_apply
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (φ : M → ℝ) (hφ : ContMDiff I (𝓘(ℝ, ℝ)) ∞ φ)
    (S : SmoothCcTensor g r s) (x : M) :
    (smoothFnSmul (I := I) (M := M) g r s φ hφ S).toSection x =
      φ x • S.toSection x := rfl

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
private lemma chartAtlasPOU_finset_sum_eq_one (x : M) :
    ∑ α ∈ chartAtlasPOUFinset (I := I) (M := M),
        ((Integration.Measure.Riemannian.chartAtlasPOU I M) α x) = 1 := by
  classical
  have h_finsum : ∑ᶠ α : M, ((Integration.Measure.Riemannian.chartAtlasPOU I M) α x) = 1 :=
    (Integration.Measure.Riemannian.chartAtlasPOU I M).sum_eq_one (Set.mem_univ x)
  have h_support : Function.support (fun α : M => ((Integration.Measure.Riemannian.chartAtlasPOU I M) α x)) ⊆
      (chartAtlasPOUFinset (I := I) (M := M) : Set M) := by
    intro α hα
    rw [Function.mem_support] at hα
    rw [Finset.mem_coe, chartAtlasPOU_finset_mem]
    exact ⟨x, hα⟩
  rw [← h_finsum, finsum_eq_sum_of_support_subset _ h_support]

private def pouSq (x : M) : ℝ :=
  ∑ α ∈ chartAtlasPOUFinset (I := I) (M := M),
    ((Integration.Measure.Riemannian.chartAtlasPOU I M) α x) * ((Integration.Measure.Riemannian.chartAtlasPOU I M) α x)

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
private lemma contMDiff_pouSq :
    ContMDiff I (𝓘(ℝ, ℝ)) ∞ (pouSq (I := I) (M := M)) := by
  classical
  refine contMDiff_finsetSum (fun α _ => ?_)
  exact ((Integration.Measure.Riemannian.chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯).contMDiff).mul
    ((Integration.Measure.Riemannian.chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯).contMDiff)

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
private lemma pouSq_pos (x : M) : 0 < pouSq (I := I) (M := M) x := by
  classical
  have h_sum := chartAtlasPOU_finset_sum_eq_one (I := I) (M := M) x
  have h_nonneg : ∀ α ∈ chartAtlasPOUFinset (I := I) (M := M),
      0 ≤ ((Integration.Measure.Riemannian.chartAtlasPOU I M) α x) := fun α _ => (Integration.Measure.Riemannian.chartAtlasPOU I M).nonneg α x
  have h_sum_lt :
      ∑ α ∈ chartAtlasPOUFinset (I := I) (M := M), (0 : ℝ) <
        ∑ α ∈ chartAtlasPOUFinset (I := I) (M := M), ((Integration.Measure.Riemannian.chartAtlasPOU I M) α x) := by
    rw [Finset.sum_const_zero, h_sum]
    exact zero_lt_one
  obtain ⟨α₀, hα₀_mem, hα₀_pos⟩ :=
    Finset.exists_lt_of_sum_lt h_sum_lt
  refine lt_of_lt_of_le (mul_pos hα₀_pos hα₀_pos) ?_
  refine Finset.single_le_sum (f := fun α : M =>
    ((Integration.Measure.Riemannian.chartAtlasPOU I M) α x) * ((Integration.Measure.Riemannian.chartAtlasPOU I M) α x))
    (fun α hα => mul_nonneg (h_nonneg α hα) (h_nonneg α hα)) hα₀_mem

private def pouSqRecip (x : M) : ℝ := (pouSq (I := I) (M := M) x)⁻¹

private def reconSeed
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (T : SmoothCcTensor g r s) :
    SmoothCcTensor g r s :=
  smoothFnSmul (I := I) (M := M) g r s
    (pouSqRecip (I := I) (M := M))
    (by change ContMDiff I (𝓘(ℝ, ℝ)) ∞ (fun x => (pouSq (I := I) (M := M) x)⁻¹); exact (contMDiff_pouSq (I := I) (M := M)).inv₀ (fun x => (pouSq_pos (I := I) (M := M) x).ne')) T

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
private lemma sum_pouSmul_pouSmul_reconSeed_eq
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (T : SmoothCcTensor g r s) :
    ∑ α ∈ chartAtlasPOUFinset (I := I) (M := M),
        EigenvectorWeakSolution.Component.pouSmul (I := I) (M := M) g r s α
          (EigenvectorWeakSolution.Component.pouSmul (I := I) (M := M) g r s α
            (reconSeed (I := I) (M := M) g r s T)) = T := by
  classical
  refine SmoothCcTensor.ext (ContMDiffSection.ext (fun x => ?_))
  have h_eval :
      (∑ α ∈ chartAtlasPOUFinset (I := I) (M := M),
          EigenvectorWeakSolution.Component.pouSmul (I := I) (M := M) g r s α
            (EigenvectorWeakSolution.Component.pouSmul (I := I) (M := M) g r s α
              (reconSeed (I := I) (M := M) g r s T))).toSection x =
        ∑ α ∈ chartAtlasPOUFinset (I := I) (M := M),
          (EigenvectorWeakSolution.Component.pouSmul (I := I) (M := M) g r s α
            (EigenvectorWeakSolution.Component.pouSmul (I := I) (M := M) g r s α
              (reconSeed (I := I) (M := M) g r s T))).toSection x := by
    have h_sum_section :
        (∑ α ∈ chartAtlasPOUFinset (I := I) (M := M),
            EigenvectorWeakSolution.Component.pouSmul (I := I) (M := M) g r s α
              (EigenvectorWeakSolution.Component.pouSmul (I := I) (M := M) g r s α
                (reconSeed (I := I) (M := M) g r s T))).toSection =
          ∑ α ∈ chartAtlasPOUFinset (I := I) (M := M),
            (EigenvectorWeakSolution.Component.pouSmul (I := I) (M := M) g r s α
              (EigenvectorWeakSolution.Component.pouSmul (I := I) (M := M) g r s α
                (reconSeed (I := I) (M := M) g r s T))).toSection :=
      map_sum (SmoothCcTensor.toSectionAddHom (I := I) (M := M) (g := g)
        (r := r) (s := s)) _ _
    rw [h_sum_section]
    have h_coe : ⇑(∑ α ∈ chartAtlasPOUFinset (I := I) (M := M),
          (EigenvectorWeakSolution.Component.pouSmul (I := I) (M := M) g r s α
            (EigenvectorWeakSolution.Component.pouSmul (I := I) (M := M) g r s α
              (reconSeed (I := I) (M := M) g r s T))).toSection) =
        ∑ α ∈ chartAtlasPOUFinset (I := I) (M := M),
          ⇑(EigenvectorWeakSolution.Component.pouSmul (I := I) (M := M) g r s α
            (EigenvectorWeakSolution.Component.pouSmul (I := I) (M := M) g r s α
              (reconSeed (I := I) (M := M) g r s T))).toSection :=
      map_sum (ContMDiffSection.coeAddHom I (TensorRSModel r s ℝ E) ∞
        (fun x : M => TensorRSSpace r s I x)) _ _
    have h_eval' := congrFun h_coe x
    rw [Finset.sum_apply] at h_eval'
    exact h_eval'
  rw [h_eval]
  have h_summand : ∀ α : M,
      (EigenvectorWeakSolution.Component.pouSmul (I := I) (M := M) g r s α
          (EigenvectorWeakSolution.Component.pouSmul (I := I) (M := M) g r s α
            (reconSeed (I := I) (M := M) g r s T))).toSection x =
        (((Integration.Measure.Riemannian.chartAtlasPOU I M) α x) * ((Integration.Measure.Riemannian.chartAtlasPOU I M) α x) *
            pouSqRecip (I := I) (M := M) x) • T.toSection x := by
    intro α
    rw [EigenvectorWeakSolution.Component.pouSmul_toSection_apply, EigenvectorWeakSolution.Component.pouSmul_toSection_apply]
    rw [show (reconSeed (I := I) (M := M) g r s T) =
        smoothFnSmul (I := I) (M := M) g r s
          (pouSqRecip (I := I) (M := M))
          (by change ContMDiff I (𝓘(ℝ, ℝ)) ∞ (fun x => (pouSq (I := I) (M := M) x)⁻¹); exact (contMDiff_pouSq (I := I) (M := M)).inv₀ (fun x => (pouSq_pos (I := I) (M := M) x).ne'))
          T from rfl,
      smoothFnSmul_toSection_apply, smul_smul, smul_smul]
  rw [Finset.sum_congr rfl (fun α _ => h_summand α), ← Finset.sum_smul]
  have h_weight :
      ∑ α ∈ chartAtlasPOUFinset (I := I) (M := M),
          ((Integration.Measure.Riemannian.chartAtlasPOU I M) α x) * ((Integration.Measure.Riemannian.chartAtlasPOU I M) α x) *
            pouSqRecip (I := I) (M := M) x = 1 := by
    rw [← Finset.sum_mul]
    change pouSq (I := I) (M := M) x * (pouSq (I := I) (M := M) x)⁻¹ = 1
    exact mul_inv_cancel₀ (pouSq_pos (I := I) (M := M) x).ne'
  rw [h_weight, one_smul]

omit [CompleteSpace E] in
omit [NeZero (Module.finrank ℝ E)] in
private lemma inner_pouSmul_eq_zero_of_chartComponent_eq_zero
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M)
    (Sg : SmoothCcTensor g r s)
    (hSg : tsupport Sg.toFun ⊆ (chartAt H α).source)
    (w : Integration.L2.Hilbert.TensorL2 r s g)
    (hw : ∀ Q : CompIdx E r s,
      Integration.L2.Tensor.tensorL2ChartComponent (I := I) (M := M) g r s w α Q = 0) :
    (⟪(EigenvectorWeakSolution.Component.pouSmul (I := I) (M := M) g r s α Sg : Integration.L2.Hilbert.TensorL2 r s g), w⟫_ℝ : ℝ) = 0 := by
  classical
  rw [tensorL2Inner_pouSmul_tensorL2ChartComponent_pull
    (I := I) (M := M) g r s α w Sg hSg]
  have h_each : ∀ Q : CompIdx E r s,
      ((Integration.L2.Tensor.tensorL2ChartComponent (I := I) (M := M) g r s w α Q :
          Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) α)) : EuclN → ℝ) =ᵐ[
        (volume : Measure EuclN).restrict
          (chartTargetEuclid (I := I) (M := M) α)] 0 := by
    intro Q
    have h0 : ((Integration.L2.Tensor.tensorL2ChartComponent (I := I) (M := M) g r s w α Q :
        Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) α)) : EuclN → ℝ) =ᵐ[
        chartLebesgueMeasure (I := I) (M := M) α] 0 := by
      rw [hw Q]
      exact Lp.coeFn_zero (E := ℝ) (p := 2)
        (μ := chartLebesgueMeasure (I := I) (M := M) α)
    exact h0
  have h_integrand_ae :
      (fun y : EuclN => Elliptic.densityOnEuclid (I := I) g α y *
          (∑ P : CompIdx E r s, ∑ Q : CompIdx E r s,
            Elliptic.TensorRegularity.CovDeriv.ChartForm.covChartMetricGram (I := I) (M := M) g r s α P Q y *
              Elliptic.TensorRegularity.WeakSolution.tensorComponentEuclid (I := I) (M := M) g r s Sg α P y *
              ((Integration.L2.Tensor.tensorL2ChartComponent (I := I) (M := M) g r s w α Q :
                  Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) α)) : EuclN → ℝ)
                y)) =ᵐ[
        (volume : Measure EuclN).restrict
          (chartTargetEuclid (I := I) (M := M) α)] 0 := by
    have h_all : ∀ᵐ y ∂((volume : Measure EuclN).restrict
          (chartTargetEuclid (I := I) (M := M) α)),
        ∀ Q : CompIdx E r s,
          ((Integration.L2.Tensor.tensorL2ChartComponent (I := I) (M := M) g r s w α Q :
              Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) α)) : EuclN → ℝ) y = 0 := by
      rw [MeasureTheory.ae_all_iff]
      intro Q
      filter_upwards [h_each Q] with y hy using hy
    filter_upwards [h_all] with y hy
    change Elliptic.densityOnEuclid (I := I) g α y *
        (∑ P : CompIdx E r s, ∑ Q : CompIdx E r s,
          Elliptic.TensorRegularity.CovDeriv.ChartForm.covChartMetricGram (I := I) (M := M) g r s α P Q y *
            Elliptic.TensorRegularity.WeakSolution.tensorComponentEuclid (I := I) (M := M) g r s Sg α P y *
            ((Integration.L2.Tensor.tensorL2ChartComponent (I := I) (M := M) g r s w α Q :
                Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) α)) : EuclN → ℝ)
              y) = 0
    have h_sum_zero :
        (∑ P : CompIdx E r s, ∑ Q : CompIdx E r s,
          Elliptic.TensorRegularity.CovDeriv.ChartForm.covChartMetricGram (I := I) (M := M) g r s α P Q y *
            Elliptic.TensorRegularity.WeakSolution.tensorComponentEuclid (I := I) (M := M) g r s Sg α P y *
            ((Integration.L2.Tensor.tensorL2ChartComponent (I := I) (M := M) g r s w α Q :
                Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) α)) : EuclN → ℝ)
              y) = 0 := by
      refine Finset.sum_eq_zero (fun P _ => Finset.sum_eq_zero (fun Q _ => ?_))
      rw [hy Q, mul_zero]
    rw [h_sum_zero, mul_zero]
  have hctE_meas : MeasurableSet (chartTargetEuclid (I := I) (M := M) α) :=
    (DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid_isOpen
      (I := I) (M := M) α).measurableSet
  rw [setIntegral_congr_ae hctE_meas
    ((ae_restrict_iff' hctE_meas).mp h_integrand_ae)]
  exact integral_zero EuclN ℝ

omit [CompleteSpace E] in
omit [NeZero (Module.finrank ℝ E)] in
private lemma tensorL2_eq_zero_of_chartComponent_eq_zero
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (w : Integration.L2.Hilbert.TensorL2 r s g)
    (hw : ∀ (α : M) (Q : CompIdx E r s),
      Integration.L2.Tensor.tensorL2ChartComponent (I := I) (M := M) g r s w α Q = 0) :
    w = 0 := by
  classical
  refine inner_self_eq_zero (𝕜 := ℝ) |>.mp ?_
  have h_dense : DenseRange ((↑) :
      SmoothCcTensor g r s → UniformSpace.Completion (SmoothCcTensor g r s)) :=
    UniformSpace.Completion.denseRange_coe
  have h_on_smooth : ∀ T : SmoothCcTensor g r s,
      (⟪w, (T : Integration.L2.Hilbert.TensorL2 r s g)⟫_ℝ : ℝ) = 0 := by
    intro T
    have h_recon :
        (T : Integration.L2.Hilbert.TensorL2 r s g) =
          ∑ α ∈ chartAtlasPOUFinset (I := I) (M := M),
            ((EigenvectorWeakSolution.Component.pouSmul (I := I) (M := M) g r s α
              (EigenvectorWeakSolution.Component.pouSmul (I := I) (M := M) g r s α
                (reconSeed (I := I) (M := M) g r s T))) : Integration.L2.Hilbert.TensorL2 r s g) := by
      have h_map := map_sum
        (UniformSpace.Completion.toComplL :
          SmoothCcTensor g r s →L[ℝ] Integration.L2.Hilbert.TensorL2 r s g)
        (fun α : M => EigenvectorWeakSolution.Component.pouSmul (I := I) (M := M) g r s α
          (EigenvectorWeakSolution.Component.pouSmul (I := I) (M := M) g r s α
            (reconSeed (I := I) (M := M) g r s T)))
        (chartAtlasPOUFinset (I := I) (M := M))
      rw [sum_pouSmul_pouSmul_reconSeed_eq (I := I) (M := M) g r s T] at h_map
      rw [show ((T : Integration.L2.Hilbert.TensorL2 r s g)) =
          (UniformSpace.Completion.toComplL :
            SmoothCcTensor g r s →L[ℝ] Integration.L2.Hilbert.TensorL2 r s g) T from rfl, h_map]
      rfl
    rw [h_recon, inner_sum]
    refine Finset.sum_eq_zero (fun α _ => ?_)
    have hSg : tsupport
        (EigenvectorWeakSolution.Component.pouSmul (I := I) (M := M) g r s α
          (reconSeed (I := I) (M := M) g r s T)).toFun ⊆ (chartAt H α).source :=
      EigenvectorWeakSolution.Component.pouSmul_tsupport_subset_chartSource (I := I) (M := M) g r s α
        (reconSeed (I := I) (M := M) g r s T)
    rw [real_inner_comm]
    exact inner_pouSmul_eq_zero_of_chartComponent_eq_zero
      (I := I) (M := M) g r s α
      (EigenvectorWeakSolution.Component.pouSmul (I := I) (M := M) g r s α (reconSeed (I := I) (M := M) g r s T))
      hSg w (fun Q => hw α Q)
  have h_zero : (fun x : Integration.L2.Hilbert.TensorL2 r s g => (⟪w, x⟫_ℝ : ℝ)) =
      (fun _ : Integration.L2.Hilbert.TensorL2 r s g => (0 : ℝ)) := by
    refine h_dense.equalizer ?_ continuous_const ?_
    · exact (innerSL ℝ w).continuous
    · funext T
      exact h_on_smooth T
  exact congrFun h_zero w

omit [CompleteSpace E] in
omit [NeZero (Module.finrank ℝ E)] in
theorem tensorL2_eq_of_chartComponent_eq
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (u v : Integration.L2.Hilbert.TensorL2 r s g)
    (h : ∀ (α : M) (P₀ : DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r s),
      Integration.L2.Tensor.tensorL2ChartComponent (I := I) (M := M) g r s u α P₀ =
      Integration.L2.Tensor.tensorL2ChartComponent (I := I) (M := M) g r s v α P₀) :
    u = v := by
  classical
  rw [← sub_eq_zero]
  refine tensorL2_eq_zero_of_chartComponent_eq_zero (I := I) (M := M)
    g r s (u - v) (fun α P₀ => ?_)
  rw [← Integration.L2.Tensor.tensorL2ChartComponentCLM_apply (I := I) (M := M) g r s α P₀,
    map_sub, Integration.L2.Tensor.tensorL2ChartComponentCLM_apply, Integration.L2.Tensor.tensorL2ChartComponentCLM_apply,
    h α P₀, sub_self]




end DifferentialGeometry.Analysis.Spectral.Tensor.EllipticBridge.Representation

end
