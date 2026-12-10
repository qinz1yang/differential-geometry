module

public import Mathlib.Analysis.Calculus.Rademacher
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.Geometry.Manifold.PartitionOfUnity
public import Mathlib.Topology.Algebra.Support
public import DifferentialGeometry.Analysis.Integration.DivergenceTheorem.Local.Formula
public import DifferentialGeometry.Analysis.Integration.Measure.Family.Decomposition
public import DifferentialGeometry.Analysis.Integration.Measure.Family.TimeDerivative
public import DifferentialGeometry.Analysis.Sobolev.Intrinsic.Lipschitz.IntegrationByParts

@[expose] public section

noncomputable section

open Bundle Manifold Set MeasureTheory
open scoped Manifold Topology ContDiff Matrix

namespace DifferentialGeometry.Analysis.Integration.DivergenceTheorem.Local



variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Module.Finite ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

open DifferentialGeometry.Analysis.Integration.Measure.Chart

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
local instance instMeasurableSpaceIntegrationByParts : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private def chartImageOfTsupport (α : M) (φ : M → ℝ) : Set E :=
  (extChartAt I α) '' tsupport φ

omit [Module.Finite ℝ E] [IsManifold I ∞ M] in
private lemma chartImageOfTsupport_isCompact
    (α : M) {φ : M → ℝ}
    (hφ_compactSupport : HasCompactSupport φ)
    (hφ_support : tsupport φ ⊆ (chartAt H α).source) :
    IsCompact (chartImageOfTsupport (I := I) α φ) := by
  unfold chartImageOfTsupport
  have hcontOn : ContinuousOn (extChartAt I α) (tsupport φ) := by
    refine (continuousOn_extChartAt (I := I) α).mono ?_
    intro x hx
    rw [DifferentialGeometry.Geometry.Coordinates.Frame.extChartAt_source_eq_chartAt_source (I := I)]
    exact hφ_support hx
  exact (hφ_compactSupport : IsCompact (tsupport φ)).image_of_continuousOn hcontOn

omit [Module.Finite ℝ E] [IsManifold I ∞ M] in
private lemma chartImageOfTsupport_subset_target
    (α : M) {φ : M → ℝ}
    (hφ_support : tsupport φ ⊆ (chartAt H α).source) :
    chartImageOfTsupport (I := I) α φ ⊆ (extChartAt I α).target := by
  intro y hy
  rcases hy with ⟨x, hxsupp, hxy⟩
  have hxsrc : x ∈ (extChartAt I α).source := by
    rw [DifferentialGeometry.Geometry.Coordinates.Frame.extChartAt_source_eq_chartAt_source (I := I)]
    exact hφ_support hxsupp
  have : (extChartAt I α) x ∈ (extChartAt I α).target :=
    (extChartAt I α).map_source hxsrc
  rwa [hxy] at this

omit [Module.Finite ℝ E] [IsManifold I ∞ M] in
private lemma chartImageOfTsupport_isClosed
    (α : M) {φ : M → ℝ}
    (hφ_compactSupport : HasCompactSupport φ)
    (hφ_support : tsupport φ ⊆ (chartAt H α).source) :
    IsClosed (chartImageOfTsupport (I := I) α φ) :=
  (chartImageOfTsupport_isCompact (I := I) α hφ_compactSupport hφ_support).isClosed

private def vwIntegrandOnE
    (g : SmoothRiemannianMetric I M) (α : M)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (i : Fin (Module.finrank ℝ E)) : E → ℝ :=
  fun y => (extChartAt I α).target.indicator
    (fun z => chartCoeffOnE (I := I) α X i z * chartDensityOnE (I := I) g α z) y

private lemma vwIntegrandOnE_contDiffOn_target
    (g : SmoothRiemannianMetric I M) (α : M)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (i : Fin (Module.finrank ℝ E)) :
    ContDiffOn ℝ ∞ (vwIntegrandOnE (I := I) g α X i) (extChartAt I α).target := by
  have hsmooth : ContDiffOn ℝ ∞
      (fun y : E => chartCoeffOnE (I := I) α X i y * chartDensityOnE (I := I) g α y)
      (extChartAt I α).target :=
    chartCoeffOnE_mul_chartDensityOnE_contDiffOn (I := I) g α X i
  refine hsmooth.congr ?_
  intro y hy
  rw [vwIntegrandOnE, Set.indicator_of_mem hy]

private abbrev phiOnE (α : M) (φ : M → ℝ) : E → ℝ :=
  DifferentialGeometry.Geometry.Operator.DirectionalDerivative.chartPullZero (I := I) α φ

omit [Module.Finite ℝ E] [IsManifold I ∞ M] in
private lemma phiOnE_apply_of_mem (α : M) (φ : M → ℝ) {y : E}
    (hy : y ∈ (extChartAt I α).target) :
    phiOnE (I := I) α φ y = φ ((extChartAt I α).symm y) :=
  Set.indicator_of_mem hy _

omit [Module.Finite ℝ E] [IsManifold I ∞ M] in
private lemma phiOnE_apply_of_notMem (α : M) (φ : M → ℝ) {y : E}
    (hy : y ∉ (extChartAt I α).target) :
    phiOnE (I := I) α φ y = 0 :=
  Set.indicator_of_notMem hy _

private noncomputable def coeffZero
    (α : M) (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (i : Fin (Module.finrank ℝ E)) : E → ℝ :=
  by
    classical
    exact (extChartAt I α).target.piecewise
      (chartCoeffOnE (I := I) α X i) (fun _ => 0)

private def chartActionE
    (α : M) (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (φ : M → ℝ) : E → ℝ := fun y =>
  ∑ i : Fin (Module.finrank ℝ E),
    coeffZero (I := I) α X i y *
      lineDeriv ℝ (phiOnE (I := I) α φ) y ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i)

private noncomputable def chartCoordZero (α : M) : M → E :=
  by
    classical
    exact (chartAt H α).source.piecewise (fun x => extChartAt I α x) (fun _ => 0)

private noncomputable def chartActionM
    (α : M) (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (φ : M → ℝ) : M → ℝ :=
  by
    classical
    exact (chartAt H α).source.indicator
      (fun x => chartActionE (I := I) α X φ (chartCoordZero (I := I) α x))

private lemma coeffZero_meas
    (α : M) (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (i : Fin (Module.finrank ℝ E)) :
    Measurable (coeffZero (I := I) α X i) := by
  classical
  unfold coeffZero
  exact ContinuousOn.measurable_piecewise
    (chartCoeffOnE_contDiffOn (I := I) α X i).continuousOn
    continuousOn_const (Integration.Measure.Riemannian.measurableSet_extChartAt_target (I := I) α)

private lemma chartActionE_meas
    (α : M) (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    {φ : M → ℝ} (hφ : Continuous (phiOnE (I := I) α φ)) :
    Measurable (chartActionE (I := I) α X φ) := by
  unfold chartActionE
  refine Finset.measurable_sum _ (fun i _ => ?_)
  exact (coeffZero_meas (I := I) α X i).mul (measurable_lineDeriv hφ)
omit [Module.Finite ℝ E] [IsManifold I ∞ M] in
private lemma chartCoordZero_meas (α : M) :
    Measurable (chartCoordZero (I := I) α) := by
  classical
  unfold chartCoordZero
  have hsource : MeasurableSet (chartAt H α).source :=
    (chartAt H α).open_source.measurableSet
  have hext : ContinuousOn (fun x : M => extChartAt I α x)
      (chartAt H α).source := by
    rw [← DifferentialGeometry.Geometry.Coordinates.Frame.extChartAt_source_eq_chartAt_source (I := I)]
    exact continuousOn_extChartAt α
  exact ContinuousOn.measurable_piecewise hext continuousOn_const hsource

private lemma chartActionM_meas
    (α : M) (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    {φ : M → ℝ} (hφ : Continuous (phiOnE (I := I) α φ)) :
    Measurable (chartActionM (I := I) α X φ) := by
  unfold chartActionM
  exact ((chartActionE_meas (I := I) α X hφ).comp
    (chartCoordZero_meas (I := I) α)).indicator
      (chartAt H α).open_source.measurableSet

private lemma tangent_ae_chart [I.Boundaryless]
    (g : SmoothRiemannianMetric I M) (α : M)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    {φ : M → ℝ} {C : NNReal}
    (hφ_lip : LipschitzWith C (phiOnE (I := I) α φ))
    (hφ_support : tsupport φ ⊆ (chartAt H α).source) :
    DifferentialGeometry.Geometry.Operator.DirectionalDerivative.tangentSectionAction (I := I) X φ =ᵐ[chartLocalMeasure (I := I) g α]
      chartActionM (I := I) α X φ := by
  classical
  have hdiff : ∀ᵐ y ∂(modelHaar (E := E)),
      DifferentiableAt ℝ (phiOnE (I := I) α φ) y :=
    hφ_lip.ae_differentiableAt
  have hchart : ∀ᵐ x ∂(chartLocalMeasure (I := I) g α),
      x ∈ (chartAt H α).source →
        DifferentiableAt ℝ (phiOnE (I := I) α φ) (extChartAt I α x) :=
    Integration.Measure.Family.ae_chart_of_haar (I := I) g α
      (measurableSet_of_differentiableAt ℝ (phiOnE (I := I) α φ)) hdiff
  filter_upwards [hchart] with x hx
  by_cases hxsrc : x ∈ (chartAt H α).source
  · have hxext : x ∈ (extChartAt I α).source := by
      rw [DifferentialGeometry.Geometry.Coordinates.Frame.extChartAt_source_eq_chartAt_source (I := I)]
      exact hxsrc
    have hxy : extChartAt I α x ∈ (extChartAt I α).target :=
      (extChartAt I α).map_source hxext
    rw [DifferentialGeometry.Geometry.Operator.tangent_chart_diff (I := I) α X hxsrc (hx hxsrc)]
    unfold chartActionM
    rw [Set.indicator_of_mem hxsrc]
    unfold chartCoordZero
    rw [Set.piecewise_eq_of_mem _ _ _ hxsrc]
    unfold chartActionE
    refine Finset.sum_congr rfl ?_
    intro i _
    unfold coeffZero
    rw [Set.piecewise_eq_of_mem _ _ _ hxy]
    unfold chartCoeffOnE
    rw [(extChartAt I α).left_inv hxext]
  · have hxsupp : x ∉ tsupport φ := fun h => hxsrc (hφ_support h)
    have hev : φ =ᶠ[𝓝 x] (fun _ : M => (0 : ℝ)) :=
      notMem_tsupport_iff_eventuallyEq.mp hxsupp
    have hmf : mfderiv I 𝓘(ℝ) φ x = 0 := by
      rw [hev.mfderiv_eq, mfderiv_const]
      rfl
    unfold DifferentialGeometry.Geometry.Operator.DirectionalDerivative.tangentSectionAction chartActionM
    rw [hmf, Set.indicator_of_notMem hxsrc]
    rfl

theorem tangent_aesm [I.Boundaryless]
    (g : SmoothRiemannianMetric I M) (α : M)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    {φ : M → ℝ} {C : NNReal}
    (hφ_lip : LipschitzWith C (DifferentialGeometry.Geometry.Operator.DirectionalDerivative.chartPullZero (I := I) α φ))
    (hφ_support : tsupport φ ⊆ (chartAt H α).source) :
    AEStronglyMeasurable (DifferentialGeometry.Geometry.Operator.DirectionalDerivative.tangentSectionAction (I := I) X φ)
      (chartLocalMeasure (I := I) g α) := by
  exact (chartActionM_meas (I := I) α X hφ_lip.continuous).aestronglyMeasurable.congr
    (tangent_ae_chart (I := I) g α X hφ_lip hφ_support).symm
omit [Module.Finite ℝ E] [IsManifold I ∞ M] in
private lemma phi_cont_of_lip
    (α : M) {φ : M → ℝ} {C : NNReal}
    (hφ_lip : LipschitzWith C (phiOnE (I := I) α φ))
    (hφ_support : tsupport φ ⊆ (chartAt H α).source) :
    Continuous φ := by
  have hext : ContinuousOn (extChartAt I α) (chartAt H α).source := by
    rw [← DifferentialGeometry.Geometry.Coordinates.Frame.extChartAt_source_eq_chartAt_source (I := I)]
    exact continuousOn_extChartAt α
  have hcomp : ContinuousOn
      (fun x => phiOnE (I := I) α φ (extChartAt I α x))
      (chartAt H α).source :=
    hφ_lip.continuous.comp_continuousOn hext
  have hφ_on : ContinuousOn φ (chartAt H α).source := by
    refine hcomp.congr ?_
    intro x hx
    have hxext : x ∈ (extChartAt I α).source := by
      rw [DifferentialGeometry.Geometry.Coordinates.Frame.extChartAt_source_eq_chartAt_source (I := I)]
      exact hx
    have hxy : extChartAt I α x ∈ (extChartAt I α).target :=
      (extChartAt I α).map_source hxext
    change φ x = phiOnE (I := I) α φ (extChartAt I α x)
    rw [phiOnE_apply_of_mem (I := I) α φ hxy,
      (extChartAt I α).left_inv hxext]
  exact hφ_on.continuous_of_tsupport_subset
    (chartAt H α).open_source hφ_support
omit [Module.Finite ℝ E] [IsManifold I ∞ M] in
private lemma phiOnE_eq_scalarOnE_on_target
    (α : M) (φ : M → ℝ) {y : E}
    (hy : y ∈ (extChartAt I α).target) :
    phiOnE (I := I) α φ y = DifferentialGeometry.Geometry.Coordinates.Fields.scalarOnE (I := I) α φ y := by
  rw [phiOnE_apply_of_mem (I := I) α φ hy]
  rfl

omit [Module.Finite ℝ E] in
private lemma phiOnE_contDiffOn_target
    (α : M) {φ : M → ℝ} (hφ : ContMDiff I 𝓘(ℝ) ∞ φ) :
    ContDiffOn ℝ ∞ (phiOnE (I := I) α φ) (extChartAt I α).target := by
  have hsmooth : ContDiffOn ℝ ∞
      (DifferentialGeometry.Geometry.Coordinates.Fields.scalarOnE (I := I) α φ) (extChartAt I α).target :=
    DifferentialGeometry.Geometry.Coordinates.Fields.scalarOnE_contDiffOn (I := I) α hφ
  refine hsmooth.congr ?_
  intro y hy
  exact phiOnE_eq_scalarOnE_on_target (I := I) α φ hy

omit [Module.Finite ℝ E] in
private lemma contDiff_of_smooth_on_open_zero_outside
    {U : Set E} (hU : IsOpen U) {K : Set E} (hK : IsClosed K)
    (hKU : K ⊆ U) {f : E → ℝ}
    (hf_smooth : ContDiffOn ℝ ∞ f U)
    (hf_zero : ∀ y, y ∉ K → f y = 0) :
    ContDiff ℝ ∞ f := by
  rw [contDiff_iff_contDiffAt]
  intro y
  by_cases hy : y ∈ U
  · exact (hf_smooth.contDiffWithinAt hy).contDiffAt (hU.mem_nhds hy)
  · have hyK : y ∉ K := fun h => hy (hKU h)
    have hKc_open : IsOpen Kᶜ := hK.isOpen_compl
    have hf_zero_on : Kᶜ ∈ 𝓝 y := hKc_open.mem_nhds hyK
    have hzero_at : ContDiffAt ℝ ∞ (fun _ : E => (0 : ℝ)) y :=
      (contDiff_const).contDiffAt
    refine hzero_at.congr_of_eventuallyEq ?_
    filter_upwards [hf_zero_on] with z hz
    exact hf_zero z hz

omit [Module.Finite ℝ E] [IsManifold I ∞ M] in
private lemma phiOnE_support_subset_chartImage
    (α : M) (φ : M → ℝ) :
    Function.support (phiOnE (I := I) α φ) ⊆ chartImageOfTsupport (I := I) α φ := by
  intro y hy
  rw [Function.mem_support] at hy
  by_cases hyT : y ∈ (extChartAt I α).target
  · rw [phiOnE_apply_of_mem (I := I) α φ hyT] at hy
    refine ⟨(extChartAt I α).symm y, ?_, ?_⟩
    · exact subset_tsupport _ hy
    · exact (extChartAt I α).right_inv hyT
  · rw [phiOnE_apply_of_notMem (I := I) α φ hyT] at hy
    exact (hy rfl).elim

omit [Module.Finite ℝ E] [IsManifold I ∞ M] in
private lemma phiOnE_tsupport_subset_chartImage
    (α : M) {φ : M → ℝ}
    (hφ_compactSupport : HasCompactSupport φ)
    (hφ_support : tsupport φ ⊆ (chartAt H α).source) :
    tsupport (phiOnE (I := I) α φ) ⊆ chartImageOfTsupport (I := I) α φ := by
  refine closure_minimal (phiOnE_support_subset_chartImage (I := I) α φ) ?_
  exact chartImageOfTsupport_isClosed (I := I) α hφ_compactSupport hφ_support

omit [Module.Finite ℝ E] [IsManifold I ∞ M] in
private lemma phiOnE_hasCompactSupport
    (α : M) {φ : M → ℝ}
    (hφ_compactSupport : HasCompactSupport φ)
    (hφ_support : tsupport φ ⊆ (chartAt H α).source) :
    HasCompactSupport (phiOnE (I := I) α φ) := by
  refine HasCompactSupport.intro
    (chartImageOfTsupport_isCompact (I := I) α hφ_compactSupport hφ_support) ?_
  intro y hy
  by_cases hyT : y ∈ (extChartAt I α).target
  · rw [phiOnE_apply_of_mem (I := I) α φ hyT]
    by_contra hne
    have : (extChartAt I α).symm y ∈ tsupport φ := subset_tsupport _ hne
    have : y ∈ chartImageOfTsupport (I := I) α φ :=
      ⟨(extChartAt I α).symm y, this, (extChartAt I α).right_inv hyT⟩
    exact hy this
  · exact phiOnE_apply_of_notMem (I := I) α φ hyT

omit [Module.Finite ℝ E] in
private lemma phiOnE_contDiff [I.Boundaryless]
    (α : M) {φ : M → ℝ} (hφ : ContMDiff I 𝓘(ℝ) ∞ φ)
    (hφ_compactSupport : HasCompactSupport φ)
    (hφ_support : tsupport φ ⊆ (chartAt H α).source) :
    ContDiff ℝ ∞ (phiOnE (I := I) α φ) := by
  refine contDiff_of_smooth_on_open_zero_outside (U := (extChartAt I α).target)
    (isOpen_extChartAt_target (I := I) α)
    (K := chartImageOfTsupport (I := I) α φ)
    (chartImageOfTsupport_isClosed (I := I) α hφ_compactSupport hφ_support)
    (chartImageOfTsupport_subset_target (I := I) α hφ_support) ?_ ?_
  · exact phiOnE_contDiffOn_target (I := I) α hφ
  · intro y hy
    by_cases hyT : y ∈ (extChartAt I α).target
    · rw [phiOnE_apply_of_mem (I := I) α φ hyT]
      by_contra hne
      have : (extChartAt I α).symm y ∈ tsupport φ := subset_tsupport _ hne
      have : y ∈ chartImageOfTsupport (I := I) α φ :=
        ⟨(extChartAt I α).symm y, this, (extChartAt I α).right_inv hyT⟩
      exact hy this
    · exact phiOnE_apply_of_notMem (I := I) α φ hyT

private lemma vwIntegrandOnE_differentiableOn_target [I.Boundaryless]
    (g : SmoothRiemannianMetric I M) (α : M)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (i : Fin (Module.finrank ℝ E)) :
    ∀ y ∈ (extChartAt I α).target,
      DifferentiableAt ℝ (vwIntegrandOnE (I := I) g α X i) y := by
  intro y hy
  have hOpen := isOpen_extChartAt_target (I := I) α
  have h_at : ContDiffWithinAt ℝ ∞
      (vwIntegrandOnE (I := I) g α X i) (extChartAt I α).target y :=
    vwIntegrandOnE_contDiffOn_target (I := I) g α X i y hy
  exact ((h_at.contDiffAt (hOpen.mem_nhds hy)).differentiableAt (by simp))

omit [Module.Finite ℝ E] [IsManifold I ∞ M] in
private lemma fderiv_phiOnE_eq_fderiv_scalarOnE [I.Boundaryless]
    (α : M) (φ : M → ℝ)
    {y : E} (hy : y ∈ (extChartAt I α).target) :
    fderiv ℝ (phiOnE (I := I) α φ) y =
      fderiv ℝ (DifferentialGeometry.Geometry.Coordinates.Fields.scalarOnE (I := I) α φ) y := by
  have hOpen : IsOpen (extChartAt I α).target := isOpen_extChartAt_target (I := I) α
  have h_eq : phiOnE (I := I) α φ =ᶠ[𝓝 y] DifferentialGeometry.Geometry.Coordinates.Fields.scalarOnE (I := I) α φ := by
    filter_upwards [hOpen.mem_nhds hy] with z hz
    exact phiOnE_eq_scalarOnE_on_target (I := I) α φ hz
  exact Filter.EventuallyEq.fderiv_eq h_eq

private theorem ibp_per_index [I.Boundaryless]
    (g : SmoothRiemannianMetric I M) (α : M)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    {φ : M → ℝ} (hφ : ContMDiff I 𝓘(ℝ) ∞ φ)
    (hφ_compactSupport : HasCompactSupport φ)
    (hφ_support : tsupport φ ⊆ (chartAt H α).source)
    (i : Fin (Module.finrank ℝ E)) :
    ∫ y, vwIntegrandOnE (I := I) g α X i y *
        fderiv ℝ (phiOnE (I := I) α φ) y ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i)
        ∂(modelHaar (E := E)) =
      -∫ y, fderiv ℝ (vwIntegrandOnE (I := I) g α X i) y
            ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i) *
          phiOnE (I := I) α φ y
        ∂(modelHaar (E := E)) := by
  have hphi_smooth : ContDiff ℝ ∞ (phiOnE (I := I) α φ) :=
    phiOnE_contDiff (I := I) α hφ hφ_compactSupport hφ_support
  have hphi_compactSupport : HasCompactSupport (phiOnE (I := I) α φ) :=
    phiOnE_hasCompactSupport (I := I) α hφ_compactSupport hφ_support
  have hvw_diff_on_target := vwIntegrandOnE_differentiableOn_target (I := I) g α X i
  have hphi_tsupp_in_target : tsupport (phiOnE (I := I) α φ) ⊆
      (extChartAt I α).target := by
    refine (phiOnE_tsupport_subset_chartImage (I := I) α hφ_compactSupport hφ_support).trans ?_
    exact chartImageOfTsupport_subset_target (I := I) α hφ_support
  have hvw_diff_tsupp_phi : ∀ y ∈ tsupport (phiOnE (I := I) α φ),
      DifferentiableAt ℝ (vwIntegrandOnE (I := I) g α X i) y :=
    fun y hy => hvw_diff_on_target y (hphi_tsupp_in_target hy)
  have hphi_diff : ∀ y, DifferentiableAt ℝ (phiOnE (I := I) α φ) y :=
    fun y => hphi_smooth.differentiable (by simp) |>.differentiableAt
  have hphi_diff_tsupp_vw : ∀ y ∈ tsupport (vwIntegrandOnE (I := I) g α X i),
      DifferentiableAt ℝ (phiOnE (I := I) α φ) y :=
    fun y _ => hphi_diff y
  have hvw_cont : ContinuousOn (vwIntegrandOnE (I := I) g α X i)
      (extChartAt I α).target :=
    (vwIntegrandOnE_contDiffOn_target (I := I) g α X i).continuousOn
  have hphi_cont : Continuous (phiOnE (I := I) α φ) := hphi_smooth.continuous
  have hvw_cont_on_tsupp : ContinuousOn (vwIntegrandOnE (I := I) g α X i)
      (tsupport (phiOnE (I := I) α φ)) :=
    hvw_cont.mono hphi_tsupp_in_target
  have : IsFiniteMeasureOnCompacts (modelHaar (E := E)) := by infer_instance
  have hI1_smooth : ContDiff ℝ ∞
      (fun y => vwIntegrandOnE (I := I) g α X i y * phiOnE (I := I) α φ y) := by
    refine contDiff_of_smooth_on_open_zero_outside (U := (extChartAt I α).target)
      (isOpen_extChartAt_target (I := I) α)
      (K := chartImageOfTsupport (I := I) α φ)
      (chartImageOfTsupport_isClosed (I := I) α hφ_compactSupport hφ_support)
      (chartImageOfTsupport_subset_target (I := I) α hφ_support) ?_ ?_
    · exact (vwIntegrandOnE_contDiffOn_target (I := I) g α X i).mul
        ((phiOnE_contDiff (I := I) α hφ hφ_compactSupport hφ_support).contDiffOn)
    · intro y hy
      have hphi_zero : phiOnE (I := I) α φ y = 0 := by
        by_cases hyT : y ∈ (extChartAt I α).target
        · rw [phiOnE_apply_of_mem (I := I) α φ hyT]
          by_contra hne
          have : (extChartAt I α).symm y ∈ tsupport φ := subset_tsupport _ hne
          exact hy ⟨(extChartAt I α).symm y, this, (extChartAt I α).right_inv hyT⟩
        · exact phiOnE_apply_of_notMem (I := I) α φ hyT
      rw [hphi_zero, mul_zero]
  have hI1_compactSupport : HasCompactSupport
      (fun y => vwIntegrandOnE (I := I) g α X i y * phiOnE (I := I) α φ y) :=
    hphi_compactSupport.mul_left
  have hfg_int : Integrable
      (fun y => vwIntegrandOnE (I := I) g α X i y * phiOnE (I := I) α φ y)
      (modelHaar (E := E)) :=
    hI1_smooth.continuous.integrable_of_hasCompactSupport hI1_compactSupport
  have hI2_smooth : ContDiff ℝ ∞
      (fun y => fderiv ℝ (vwIntegrandOnE (I := I) g α X i) y
            ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i) * phiOnE (I := I) α φ y) := by
    refine contDiff_of_smooth_on_open_zero_outside (U := (extChartAt I α).target)
      (isOpen_extChartAt_target (I := I) α)
      (K := chartImageOfTsupport (I := I) α φ)
      (chartImageOfTsupport_isClosed (I := I) α hφ_compactSupport hφ_support)
      (chartImageOfTsupport_subset_target (I := I) α hφ_support) ?_ ?_
    · have hvw_fderiv : ContDiffOn ℝ ∞
          (fderiv ℝ (vwIntegrandOnE (I := I) g α X i))
          (extChartAt I α).target :=
        (vwIntegrandOnE_contDiffOn_target (I := I) g α X i).fderiv_of_isOpen
          (isOpen_extChartAt_target (I := I) α) (by rw [ENat.coe_top_add_one])
      have hbasis_const : ContDiffOn ℝ ∞ (fun _ : E => (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i)
          (extChartAt I α).target := contDiffOn_const
      have hpartial : ContDiffOn ℝ ∞
          (fun y => fderiv ℝ (vwIntegrandOnE (I := I) g α X i) y
              ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i)) (extChartAt I α).target :=
        hvw_fderiv.clm_apply hbasis_const
      exact hpartial.mul ((phiOnE_contDiff (I := I) α hφ hφ_compactSupport hφ_support).contDiffOn)
    · intro y hy
      have hphi_zero : phiOnE (I := I) α φ y = 0 := by
        by_cases hyT : y ∈ (extChartAt I α).target
        · rw [phiOnE_apply_of_mem (I := I) α φ hyT]
          by_contra hne
          have : (extChartAt I α).symm y ∈ tsupport φ := subset_tsupport _ hne
          exact hy ⟨(extChartAt I α).symm y, this, (extChartAt I α).right_inv hyT⟩
        · exact phiOnE_apply_of_notMem (I := I) α φ hyT
      rw [hphi_zero, mul_zero]
  have hI2_compactSupport : HasCompactSupport
      (fun y => fderiv ℝ (vwIntegrandOnE (I := I) g α X i) y
            ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i) * phiOnE (I := I) α φ y) :=
    hphi_compactSupport.mul_left
  have hf'g_int : Integrable
      (fun y => fderiv ℝ (vwIntegrandOnE (I := I) g α X i) y
            ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i) * phiOnE (I := I) α φ y)
      (modelHaar (E := E)) :=
    hI2_smooth.continuous.integrable_of_hasCompactSupport hI2_compactSupport
  have hI3_smooth : ContDiff ℝ ∞
      (fun y => vwIntegrandOnE (I := I) g α X i y *
          fderiv ℝ (phiOnE (I := I) α φ) y ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i)) := by
    refine contDiff_of_smooth_on_open_zero_outside (U := (extChartAt I α).target)
      (isOpen_extChartAt_target (I := I) α)
      (K := chartImageOfTsupport (I := I) α φ)
      (chartImageOfTsupport_isClosed (I := I) α hφ_compactSupport hφ_support)
      (chartImageOfTsupport_subset_target (I := I) α hφ_support) ?_ ?_
    · have hphi_smooth_total : ContDiff ℝ ∞ (phiOnE (I := I) α φ) := hphi_smooth
      have hphi_fderiv_total : ContDiff ℝ ∞ (fderiv ℝ (phiOnE (I := I) α φ)) := by
        have := hphi_smooth_total.fderiv_right (m := ∞) (by rw [ENat.coe_top_add_one])
        exact this
      have hphi_fderiv : ContDiffOn ℝ ∞ (fderiv ℝ (phiOnE (I := I) α φ))
          (extChartAt I α).target := hphi_fderiv_total.contDiffOn
      have hbasis_const : ContDiffOn ℝ ∞ (fun _ : E => (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i)
          (extChartAt I α).target := contDiffOn_const
      have hpartial : ContDiffOn ℝ ∞
          (fun y => fderiv ℝ (phiOnE (I := I) α φ) y ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i))
          (extChartAt I α).target :=
        hphi_fderiv.clm_apply hbasis_const
      exact (vwIntegrandOnE_contDiffOn_target (I := I) g α X i).mul hpartial
    · intro y hy
      have hKc_open : IsOpen (chartImageOfTsupport (I := I) α φ)ᶜ :=
        (chartImageOfTsupport_isClosed (I := I) α hφ_compactSupport hφ_support).isOpen_compl
      have hphi_zero_on_nhd : phiOnE (I := I) α φ =ᶠ[𝓝 y] (fun _ => (0 : ℝ)) := by
        filter_upwards [hKc_open.mem_nhds hy] with z hz
        by_cases hzT : z ∈ (extChartAt I α).target
        · rw [phiOnE_apply_of_mem (I := I) α φ hzT]
          by_contra hne
          have : (extChartAt I α).symm z ∈ tsupport φ := subset_tsupport _ hne
          exact hz ⟨(extChartAt I α).symm z, this, (extChartAt I α).right_inv hzT⟩
        · exact phiOnE_apply_of_notMem (I := I) α φ hzT
      have hfderiv_zero : fderiv ℝ (phiOnE (I := I) α φ) y =
          fderiv ℝ (fun _ : E => (0 : ℝ)) y :=
        hphi_zero_on_nhd.fderiv_eq
      rw [hfderiv_zero]
      have hfderiv_const_zero : fderiv ℝ (fun _ : E => (0 : ℝ)) y = 0 := by
        rw [show (fun _ : E => (0 : ℝ)) = Function.const E (0 : ℝ) from rfl]
        rw [fderiv_const]
        rfl
      rw [hfderiv_const_zero]
      simp
  have hI3_compactSupport : HasCompactSupport
      (fun y => vwIntegrandOnE (I := I) g α X i y *
          fderiv ℝ (phiOnE (I := I) α φ) y ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i)) := by
    refine HasCompactSupport.intro
      (chartImageOfTsupport_isCompact (I := I) α hφ_compactSupport hφ_support) ?_
    intro y hy
    have hKc_open : IsOpen (chartImageOfTsupport (I := I) α φ)ᶜ :=
      (chartImageOfTsupport_isClosed (I := I) α hφ_compactSupport hφ_support).isOpen_compl
    have hphi_zero_on_nhd : phiOnE (I := I) α φ =ᶠ[𝓝 y] (fun _ => (0 : ℝ)) := by
      filter_upwards [hKc_open.mem_nhds hy] with z hz
      by_cases hzT : z ∈ (extChartAt I α).target
      · rw [phiOnE_apply_of_mem (I := I) α φ hzT]
        by_contra hne
        have : (extChartAt I α).symm z ∈ tsupport φ := subset_tsupport _ hne
        exact hz ⟨(extChartAt I α).symm z, this, (extChartAt I α).right_inv hzT⟩
      · exact phiOnE_apply_of_notMem (I := I) α φ hzT
    have hfderiv_zero : fderiv ℝ (phiOnE (I := I) α φ) y =
        fderiv ℝ (fun _ : E => (0 : ℝ)) y :=
      hphi_zero_on_nhd.fderiv_eq
    rw [hfderiv_zero]
    have hfderiv_const_zero : fderiv ℝ (fun _ : E => (0 : ℝ)) y = 0 := by
      rw [show (fun _ : E => (0 : ℝ)) = Function.const E (0 : ℝ) from rfl]
      rw [fderiv_const]
      rfl
    rw [hfderiv_const_zero]
    simp
  have hfg'_int : Integrable
      (fun y => vwIntegrandOnE (I := I) g α X i y *
          fderiv ℝ (phiOnE (I := I) α φ) y ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i))
      (modelHaar (E := E)) :=
    hI3_smooth.continuous.integrable_of_hasCompactSupport hI3_compactSupport
  exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable hf'g_int hfg'_int hfg_int
    hvw_diff_tsupp_phi hphi_diff_tsupp_vw

private lemma partialDeriv_vwIntegrandOnE_eq_on_target [I.Boundaryless]
    (g : SmoothRiemannianMetric I M) (α : M)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (i : Fin (Module.finrank ℝ E)) {y : E}
    (hy : y ∈ (extChartAt I α).target) :
    DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) i (vwIntegrandOnE (I := I) g α X i) y =
      DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) i
        (fun z : E => chartCoeffOnE (I := I) α X i z * chartDensityOnE (I := I) g α z) y := by
  unfold DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv
  have hOpen : IsOpen (extChartAt I α).target := isOpen_extChartAt_target (I := I) α
  have h_eq : vwIntegrandOnE (I := I) g α X i =ᶠ[𝓝 y]
      (fun z : E => chartCoeffOnE (I := I) α X i z * chartDensityOnE (I := I) g α z) := by
    filter_upwards [hOpen.mem_nhds hy] with z hz
    exact Set.indicator_of_mem hz _
  rw [h_eq.fderiv_eq]

omit [IsManifold I ∞ M] in
private lemma partialDeriv_phiOnE_eq_on_target [I.Boundaryless]
    (α : M) (φ : M → ℝ) (i : Fin (Module.finrank ℝ E)) {y : E}
    (hy : y ∈ (extChartAt I α).target) :
    DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) i (phiOnE (I := I) α φ) y =
      DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) i (DifferentialGeometry.Geometry.Coordinates.Fields.scalarOnE (I := I) α φ) y := by
  unfold DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv
  rw [fderiv_phiOnE_eq_fderiv_scalarOnE (I := I) α φ hy]

private lemma localDivergence_mul_chartDensity_chart_target_apply [I.Boundaryless]
    (g : SmoothRiemannianMetric I M) (α : M)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) {y : E}
    (hy : y ∈ (extChartAt I α).target) :
    chartDensity (I := I) g α ((extChartAt I α).symm y) *
      Formula.localDivergence (I := I) g α X ((extChartAt I α).symm y) =
      ∑ i : Fin (Module.finrank ℝ E),
        DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) i (vwIntegrandOnE (I := I) g α X i) y := by
  classical
  have hsymm : (extChartAt I α) ((extChartAt I α).symm y) = y :=
    (extChartAt I α).right_inv hy
  have hsymmsrc : (extChartAt I α).symm y ∈ (extChartAt I α).source :=
    (extChartAt I α).map_target hy
  have hsymmbase : (extChartAt I α).symm y ∈
      (trivializationAt E (TangentSpace I) α).baseSet := by
    rw [DifferentialGeometry.Geometry.Coordinates.Frame.trivializationAt_baseSet_eq_chartAt_source]
    rw [DifferentialGeometry.Geometry.Coordinates.Frame.extChartAt_source_eq_chartAt_source (I := I)] at hsymmsrc
    exact hsymmsrc
  have hρ_pos : 0 < chartDensity (I := I) g α ((extChartAt I α).symm y) :=
    chartDensity_pos (I := I) g α hsymmbase
  rw [localDivergence_def]
  field_simp
  rw [hsymm]
  refine Finset.sum_congr rfl ?_
  intro i _
  exact (partialDeriv_vwIntegrandOnE_eq_on_target (I := I) g α X i hy).symm

private lemma tangentSectionAction_chart_target_apply [I.Boundaryless]
    (α : M) (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    {φ : M → ℝ} (hφ : ContMDiff I 𝓘(ℝ) ∞ φ)
    {y : E} (hy : y ∈ (extChartAt I α).target) :
    DifferentialGeometry.Geometry.Operator.DirectionalDerivative.tangentSectionAction (I := I) X φ ((extChartAt I α).symm y) =
      ∑ i : Fin (Module.finrank ℝ E),
        chartCoeff (I := I) α X i ((extChartAt I α).symm y) *
          DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) i (DifferentialGeometry.Geometry.Coordinates.Fields.scalarOnE (I := I) α φ) y := by
  classical
  have hsymmsrc : (extChartAt I α).symm y ∈ (extChartAt I α).source :=
    (extChartAt I α).map_target hy
  have hsymmchart : (extChartAt I α).symm y ∈ (chartAt H α).source := by
    rw [DifferentialGeometry.Geometry.Coordinates.Frame.extChartAt_source_eq_chartAt_source (I := I)] at hsymmsrc
    exact hsymmsrc
  have htsa := DifferentialGeometry.Geometry.Operator.tangentSectionAction_chartLocal_of_boundaryless (I := I) α X hφ hsymmchart
  rw [htsa]
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [(extChartAt I α).right_inv hy]

lemma localDivergence_continuousOn_baseSet [I.Boundaryless]
    (g : SmoothRiemannianMetric I M) (α : M)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    ContinuousOn (Formula.localDivergence (I := I) g α X) (chartAt H α).source := by
  have hsmooth : ContMDiffOn I 𝓘(ℝ) ∞ (Formula.localDivergence (I := I) g α X)
      ((extChartAt I α).source ∩
        (extChartAt I α) ⁻¹' interior (extChartAt I α).target) :=
    localDivergence_contMDiffOn (I := I) g α X
  have hdomain_eq : (extChartAt I α).source ∩
      (extChartAt I α) ⁻¹' interior (extChartAt I α).target = (chartAt H α).source := by
    ext x
    constructor
    · intro hx
      have h1 : x ∈ (extChartAt I α).source := hx.1
      rw [DifferentialGeometry.Geometry.Coordinates.Frame.extChartAt_source_eq_chartAt_source (I := I)] at h1
      exact h1
    · intro hx
      refine ⟨?_, ?_⟩
      · rw [DifferentialGeometry.Geometry.Coordinates.Frame.extChartAt_source_eq_chartAt_source (I := I)]; exact hx
      · rw [(isOpen_extChartAt_target (I := I) α).interior_eq]
        have : x ∈ (extChartAt I α).source := by
          rw [DifferentialGeometry.Geometry.Coordinates.Frame.extChartAt_source_eq_chartAt_source (I := I)]; exact hx
        exact (extChartAt I α).map_source this
  rw [← hdomain_eq]
  exact hsmooth.continuousOn

lemma localDivergence_mul_phi_measurable [I.Boundaryless]
    (g : SmoothRiemannianMetric I M) (α : M)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    {φ : M → ℝ} (hφ_cont : Continuous φ)
    (hφ_support : tsupport φ ⊆ (chartAt H α).source) :
    Measurable (fun x => Formula.localDivergence (I := I) g α X x * φ x) := by
  set s : Set M := (chartAt H α).source
  have hs_open : IsOpen s := (chartAt H α).open_source
  have hs_meas : MeasurableSet s := hs_open.measurableSet
  have hldiv_cont_s : ContinuousOn (Formula.localDivergence (I := I) g α X) s :=
    localDivergence_continuousOn_baseSet (I := I) g α X
  have hφ_cont_s : ContinuousOn φ s := hφ_cont.continuousOn
  have hprod_cont_s : ContinuousOn
      (fun x => Formula.localDivergence (I := I) g α X x * φ x) s :=
    hldiv_cont_s.mul hφ_cont_s
  have h_zero_off : ∀ x ∉ s, Formula.localDivergence (I := I) g α X x * φ x = 0 := by
    intro x hx
    have hxsupp : x ∉ tsupport φ := fun h => hx (hφ_support h)
    have : φ x = 0 := by
      by_contra hne
      exact hxsupp (subset_tsupport _ hne)
    rw [this, mul_zero]
  classical
  have hzero_cont : ContinuousOn (fun _ : M => (0 : ℝ)) sᶜ := continuousOn_const
  have hpiecewise_meas : Measurable (s.piecewise
      (fun x => Formula.localDivergence (I := I) g α X x * φ x)
      (fun _ : M => (0 : ℝ))) :=
    hprod_cont_s.measurable_piecewise hzero_cont hs_meas
  have h_eq : (fun x => Formula.localDivergence (I := I) g α X x * φ x) =
      s.piecewise (fun x => Formula.localDivergence (I := I) g α X x * φ x)
        (fun _ : M => (0 : ℝ)) := by
    funext x
    by_cases hx : x ∈ s
    · rw [Set.piecewise_eq_of_mem _ _ _ hx]
    · rw [Set.piecewise_eq_of_notMem _ _ _ hx, h_zero_off x hx]
  rw [h_eq]
  exact hpiecewise_meas

private lemma lhs_chart_target [I.Boundaryless]
    (g : SmoothRiemannianMetric I M) (α : M)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    {φ : M → ℝ} (hφ_cont : Continuous φ)
    (hφ_support : tsupport φ ⊆ (chartAt H α).source) :
    ∫ x, Formula.localDivergence (I := I) g α X x * φ x ∂(chartLocalMeasure (I := I) g α) =
      ∫ y in (extChartAt I α).target,
        (∑ i : Fin (Module.finrank ℝ E),
          DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) i (vwIntegrandOnE (I := I) g α X i) y) *
            phiOnE (I := I) α φ y
        ∂(modelHaar (E := E)) := by
  classical
  set h : M → ℝ := fun x => Formula.localDivergence (I := I) g α X x * φ x with hh_def
  have hh_meas : Measurable h :=
    localDivergence_mul_phi_measurable (I := I) g α X hφ_cont hφ_support
  rw [Integration.Measure.Family.integral_chartLocalMeasure (I := I) g α h hh_meas]
  refine setIntegral_congr_fun (Integration.Measure.Riemannian.measurableSet_extChartAt_target (I := I) α) ?_
  intro y hy
  have hρ_localDiv :=
    localDivergence_mul_chartDensity_chart_target_apply (I := I) g α X hy
  change chartDensity (I := I) g α ((extChartAt I α).symm y) *
        (Formula.localDivergence (I := I) g α X ((extChartAt I α).symm y)
          * φ ((extChartAt I α).symm y)) = _
  rw [show chartDensity (I := I) g α ((extChartAt I α).symm y) *
          (Formula.localDivergence (I := I) g α X ((extChartAt I α).symm y) *
            φ ((extChartAt I α).symm y)) =
        (chartDensity (I := I) g α ((extChartAt I α).symm y) *
          Formula.localDivergence (I := I) g α X ((extChartAt I α).symm y)) *
            φ ((extChartAt I α).symm y) from by ring]
  rw [hρ_localDiv]
  rw [← phiOnE_apply_of_mem (I := I) α φ hy]

private lemma rhs_chart_target [I.Boundaryless]
    (g : SmoothRiemannianMetric I M) (α : M)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    {φ : M → ℝ} (hφ : ContMDiff I 𝓘(ℝ) ∞ φ) :
    ∫ x, DifferentialGeometry.Geometry.Operator.DirectionalDerivative.tangentSectionAction (I := I) X φ x ∂(chartLocalMeasure (I := I) g α) =
      ∫ y in (extChartAt I α).target,
        chartDensityOnE (I := I) g α y *
          (∑ i : Fin (Module.finrank ℝ E),
            chartCoeffOnE (I := I) α X i y *
              DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) i (DifferentialGeometry.Geometry.Coordinates.Fields.scalarOnE (I := I) α φ) y)
        ∂(modelHaar (E := E)) := by
  classical
  have htsa_cont : Continuous (DifferentialGeometry.Geometry.Operator.DirectionalDerivative.tangentSectionAction (I := I) X φ) :=
    (DifferentialGeometry.Geometry.Operator.tangentSectionAction_contMDiff (I := I) X hφ).continuous
  rw [Integration.Measure.Family.integral_chartLocalMeasure (I := I) g α (DifferentialGeometry.Geometry.Operator.DirectionalDerivative.tangentSectionAction (I := I) X φ)
      htsa_cont.measurable]
  refine setIntegral_congr_fun (Integration.Measure.Riemannian.measurableSet_extChartAt_target (I := I) α) ?_
  intro y hy
  have htsa_eq := tangentSectionAction_chart_target_apply (I := I) α X hφ hy
  change chartDensity (I := I) g α ((extChartAt I α).symm y) *
      DifferentialGeometry.Geometry.Operator.DirectionalDerivative.tangentSectionAction (I := I) X φ ((extChartAt I α).symm y) = _
  rw [htsa_eq]
  rfl

private lemma rhs_lip_target [I.Boundaryless]
    (g : SmoothRiemannianMetric I M) (α : M)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    {φ : M → ℝ} {C : NNReal}
    (hφ_lip : LipschitzWith C (phiOnE (I := I) α φ))
    (hφ_support : tsupport φ ⊆ (chartAt H α).source) :
    ∫ x, DifferentialGeometry.Geometry.Operator.DirectionalDerivative.tangentSectionAction (I := I) X φ x ∂(chartLocalMeasure (I := I) g α) =
      ∫ y in (extChartAt I α).target,
        ∑ i : Fin (Module.finrank ℝ E),
          vwIntegrandOnE (I := I) g α X i y *
            lineDeriv ℝ (phiOnE (I := I) α φ) y ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i)
        ∂(modelHaar (E := E)) := by
  classical
  calc
    ∫ x, DifferentialGeometry.Geometry.Operator.DirectionalDerivative.tangentSectionAction (I := I) X φ x
          ∂(chartLocalMeasure (I := I) g α) =
        ∫ x, chartActionM (I := I) α X φ x
          ∂(chartLocalMeasure (I := I) g α) :=
      integral_congr_ae (tangent_ae_chart (I := I) g α X hφ_lip hφ_support)
    _ = _ := by
      rw [Integration.Measure.Family.integral_chartLocalMeasure (I := I) g α
        (chartActionM (I := I) α X φ)
        (chartActionM_meas (I := I) α X hφ_lip.continuous)]
      refine setIntegral_congr_fun
        (Integration.Measure.Riemannian.measurableSet_extChartAt_target (I := I) α) ?_
      intro y hy
      have hsymmsrc : (extChartAt I α).symm y ∈ (extChartAt I α).source :=
        (extChartAt I α).map_target hy
      have hsymmchart : (extChartAt I α).symm y ∈ (chartAt H α).source := by
        rw [← DifferentialGeometry.Geometry.Coordinates.Frame.extChartAt_source_eq_chartAt_source (I := I)]
        exact hsymmsrc
      have hcoord : chartCoordZero (I := I) α ((extChartAt I α).symm y) = y := by
        unfold chartCoordZero
        rw [Set.piecewise_eq_of_mem _ _ _ hsymmchart,
          (extChartAt I α).right_inv hy]
      change chartDensity (I := I) g α ((extChartAt I α).symm y) *
          chartActionM (I := I) α X φ ((extChartAt I α).symm y) = _
      unfold chartActionM
      rw [Set.indicator_of_mem hsymmchart, hcoord]
      unfold chartActionE
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro i _
      unfold coeffZero
      rw [Set.piecewise_eq_of_mem _ _ _ hy,
        vwIntegrandOnE, Set.indicator_of_mem hy]
      unfold chartDensityOnE
      ring


theorem tangent_lip_int [I.Boundaryless]
    (g : SmoothRiemannianMetric I M) (α : M)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    {φ : M → ℝ} {C : NNReal}
    (hφ_lip : LipschitzWith C (DifferentialGeometry.Geometry.Operator.DirectionalDerivative.chartPullZero (I := I) α φ))
    (hφ_compactSupport : HasCompactSupport φ)
    (hφ_support : tsupport φ ⊆ (chartAt H α).source) :
    Integrable (DifferentialGeometry.Geometry.Operator.DirectionalDerivative.tangentSectionAction (I := I) X φ)
      (chartLocalMeasure (I := I) g α) := by
  classical
  let μ₀ : Measure E :=
    (modelHaar (E := E)).restrict (extChartAt I α).target
  let w : E → ENNReal := fun y =>
    ENNReal.ofReal (chartDensity g α ((extChartAt I α).symm y))
  let μ₁ : Measure E := μ₀.withDensity w
  have htarget : MeasurableSet (extChartAt I α).target :=
    Integration.Measure.Riemannian.measurableSet_extChartAt_target (I := I) α
  have hsymm : AEMeasurable (extChartAt I α).symm μ₁ := by
    have hbase : AEMeasurable (extChartAt I α).symm μ₀ := by
      simpa only [μ₀] using
        Integration.Measure.Riemannian.aemeasurable_extChartAt_symm_restrict_target (I := I) (E := E) α
    exact hbase.mono_ac (withDensity_absolutelyContinuous μ₀ w)
  have hw : AEMeasurable w μ₀ := by
    simpa only [w, μ₀] using
      Integration.Measure.Riemannian.aemeasurable_chartDensity_symm_pullback (I := I) g α
  have hw_top : ∀ᵐ y ∂μ₀, w y < (⊤ : ENNReal) :=
    Filter.Eventually.of_forall fun _ => by simp only [w, ENNReal.ofReal_lt_top]
  let b := DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E
  let U : Set E := (extChartAt I α).target
  let Xe : E → E := fun y =>
    ∑ i : Fin (Module.finrank ℝ E), chartCoeffOnE (I := I) α X i y • b i
  have hU : IsOpen U := isOpen_extChartAt_target (I := I) α
  have hcoord : ∀ (i : Fin (Module.finrank ℝ E)) (y : E),
      b.coord i (Xe y) = chartCoeffOnE (I := I) α X i y := by
    intro i y
    calc
      b.coord i (Xe y) =
          b.coord i (∑ j : Fin (Module.finrank ℝ E),
            chartCoeffOnE (I := I) α X j y • b j) := rfl
      _ = ∑ j : Fin (Module.finrank ℝ E),
            chartCoeffOnE (I := I) α X j y * b.coord i (b j) := by
        simp only [map_sum, map_smul, smul_eq_mul]
      _ = chartCoeffOnE (I := I) α X i y := by
        rw [Finset.sum_eq_single i]
        · simp
        · intro j _ hji
          simp [Module.Basis.coord_apply, hji]
        · intro hi
          simp at hi
  have hXe_smooth : ContDiffOn ℝ 1 Xe U := by
    refine ContDiffOn.sum ?_
    intro i _
    exact (chartCoeffOnE_contDiffOn (I := I) α X i).of_le (by simp) |>.smul
      contDiffOn_const
  have hρ_pos : ∀ y ∈ U, 0 < chartDensityOnE (I := I) g α y := by
    intro y hy
    change 0 < chartDensity (I := I) g α ((extChartAt I α).symm y)
    refine chartDensity_pos (I := I) g α ?_
    rw [DifferentialGeometry.Geometry.Coordinates.Frame.trivializationAt_baseSet_eq_chartAt_source]
    rw [← DifferentialGeometry.Geometry.Coordinates.Frame.extChartAt_source_eq_chartAt_source (I := I)]
    exact (extChartAt I α).map_target hy
  have hρ_smooth : ContDiffOn ℝ 1 (chartDensityOnE (I := I) g α) U :=
    (chartDensityOnE_contDiffOn (I := I) g α).of_le (by simp)
  have hφcE : HasCompactSupport (phiOnE (I := I) α φ) :=
    phiOnE_hasCompactSupport (I := I) α hφ_compactSupport hφ_support
  have hφsE : tsupport (phiOnE (I := I) α φ) ⊆ U :=
    (phiOnE_tsupport_subset_chartImage (I := I) α hφ_compactSupport hφ_support).trans
      (chartImageOfTsupport_subset_target (I := I) α hφ_support)
  have hsum_general :=
    DifferentialGeometry.Analysis.integrable_sum_density_coord_mul_lineDeriv_of_lipschitz
      (μ := modelHaar (E := E)) hU hρ_smooth hφ_lip hφcE hφsE hXe_smooth
  have hsum_on : Integrable
      (fun y => ∑ i : Fin (Module.finrank ℝ E),
        vwIntegrandOnE (I := I) g α X i y *
          lineDeriv ℝ (phiOnE (I := I) α φ) y (b i)) μ₀ := by
    change IntegrableOn
      (fun y => ∑ i : Fin (Module.finrank ℝ E),
        vwIntegrandOnE (I := I) g α X i y *
          lineDeriv ℝ (phiOnE (I := I) α φ) y (b i)) U (modelHaar (E := E))
    refine hsum_general.integrableOn.congr_fun ?_ hU.measurableSet
    intro y hy
    refine Finset.sum_congr rfl (fun i _ => ?_)
    change (chartDensityOnE (I := I) g α y * b.coord i (Xe y)) *
        lineDeriv ℝ (phiOnE (I := I) α φ) y (b i) =
      vwIntegrandOnE (I := I) g α X i y *
        lineDeriv ℝ (phiOnE (I := I) α φ) y (b i)
    rw [vwIntegrandOnE, Set.indicator_of_mem hy, hcoord i y]
    ring
  have hweighted : Integrable
      (fun y => (w y).toReal •
        chartActionM (I := I) α X φ ((extChartAt I α).symm y)) μ₀ := by
    refine hsum_on.congr ?_
    filter_upwards [ae_restrict_mem htarget] with y hy
    have hsymmsrc : (extChartAt I α).symm y ∈ (extChartAt I α).source :=
      (extChartAt I α).map_target hy
    have hsymmchart : (extChartAt I α).symm y ∈ (chartAt H α).source := by
      rw [← DifferentialGeometry.Geometry.Coordinates.Frame.extChartAt_source_eq_chartAt_source (I := I)]
      exact hsymmsrc
    have hcoord : chartCoordZero (I := I) α ((extChartAt I α).symm y) = y := by
      unfold chartCoordZero
      rw [Set.piecewise_eq_of_mem _ _ _ hsymmchart,
        (extChartAt I α).right_inv hy]
    have hdens : (w y).toReal =
        chartDensity g α ((extChartAt I α).symm y) := by
      have hbase : (extChartAt I α).symm y ∈
          (trivializationAt E (TangentSpace I) α).baseSet := hsymmchart
      exact ENNReal.toReal_ofReal
        (chartDensity_pos (I := I) g α hbase).le
    symm
    change (w y).toReal *
        chartActionM (I := I) α X φ ((extChartAt I α).symm y) = _
    rw [hdens]
    unfold chartActionM
    rw [Set.indicator_of_mem hsymmchart, hcoord]
    unfold chartActionE
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro i _
    unfold coeffZero
    rw [Set.piecewise_eq_of_mem _ _ _ hy,
      vwIntegrandOnE, Set.indicator_of_mem hy]
    unfold chartDensityOnE
    ring
  have hrep : Integrable (chartActionM (I := I) α X φ)
      (chartLocalMeasure (I := I) g α) := by
    have hact := chartActionM_meas (I := I) α X hφ_lip.continuous
    have hmap : Integrable (chartActionM (I := I) α X φ)
        (Measure.map (extChartAt I α).symm μ₁) :=
      (integrable_map_measure hact.aestronglyMeasurable hsymm).2
        ((integrable_withDensity_iff_integrable_smul₀' hw hw_top).2 hweighted)
    simpa only [chartLocalMeasure, μ₁, μ₀, w] using hmap
  exact hrep.congr
    (tangent_ae_chart (I := I) g α X hφ_lip hφ_support).symm

private lemma summand_int [I.Boundaryless]
    (g : SmoothRiemannianMetric I M) (α : M)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    {φ : M → ℝ} (hφ : ContMDiff I 𝓘(ℝ) ∞ φ)
    (hφ_compactSupport : HasCompactSupport φ)
    (hφ_support : tsupport φ ⊆ (chartAt H α).source)
    (i : Fin (Module.finrank ℝ E)) :
    Integrable (fun y =>
      DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) i (vwIntegrandOnE (I := I) g α X i) y *
        phiOnE (I := I) α φ y) (modelHaar (E := E)) := by
  have hphi_smooth : ContDiff ℝ ∞ (phiOnE (I := I) α φ) :=
    phiOnE_contDiff (I := I) α hφ hφ_compactSupport hφ_support
  have hphi_compactSupport : HasCompactSupport (phiOnE (I := I) α φ) :=
    phiOnE_hasCompactSupport (I := I) α hφ_compactSupport hφ_support
  have hI_smooth : ContDiff ℝ ∞
      (fun y => DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) i (vwIntegrandOnE (I := I) g α X i) y *
        phiOnE (I := I) α φ y) := by
    refine contDiff_of_smooth_on_open_zero_outside (U := (extChartAt I α).target)
      (isOpen_extChartAt_target (I := I) α)
      (K := chartImageOfTsupport (I := I) α φ)
      (chartImageOfTsupport_isClosed (I := I) α hφ_compactSupport hφ_support)
      (chartImageOfTsupport_subset_target (I := I) α hφ_support) ?_ ?_
    · have hvw_fderiv : ContDiffOn ℝ ∞
          (fderiv ℝ (vwIntegrandOnE (I := I) g α X i))
          (extChartAt I α).target :=
        (vwIntegrandOnE_contDiffOn_target (I := I) g α X i).fderiv_of_isOpen
          (isOpen_extChartAt_target (I := I) α) (by rw [ENat.coe_top_add_one])
      have hbasis_const : ContDiffOn ℝ ∞ (fun _ : E => (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i)
          (extChartAt I α).target := contDiffOn_const
      have hpartial : ContDiffOn ℝ ∞
          (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) i (vwIntegrandOnE (I := I) g α X i))
          (extChartAt I α).target := hvw_fderiv.clm_apply hbasis_const
      exact hpartial.mul hphi_smooth.contDiffOn
    · intro y hy
      have hphi_zero : phiOnE (I := I) α φ y = 0 := by
        by_cases hyT : y ∈ (extChartAt I α).target
        · rw [phiOnE_apply_of_mem (I := I) α φ hyT]
          by_contra hne
          have : (extChartAt I α).symm y ∈ tsupport φ := subset_tsupport _ hne
          exact hy ⟨(extChartAt I α).symm y, this, (extChartAt I α).right_inv hyT⟩
        · exact phiOnE_apply_of_notMem (I := I) α φ hyT
      rw [hphi_zero, mul_zero]
  have hI_compactSupport : HasCompactSupport
      (fun y => DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) i (vwIntegrandOnE (I := I) g α X i) y *
          phiOnE (I := I) α φ y) :=
    hphi_compactSupport.mul_left
  exact hI_smooth.continuous.integrable_of_hasCompactSupport hI_compactSupport

private lemma summand_int' [I.Boundaryless]
    (g : SmoothRiemannianMetric I M) (α : M)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    {φ : M → ℝ} (hφ : ContMDiff I 𝓘(ℝ) ∞ φ)
    (hφ_compactSupport : HasCompactSupport φ)
    (hφ_support : tsupport φ ⊆ (chartAt H α).source)
    (i : Fin (Module.finrank ℝ E)) :
    Integrable (fun y =>
      vwIntegrandOnE (I := I) g α X i y *
        DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) i (phiOnE (I := I) α φ) y) (modelHaar (E := E)) := by
  have hphi_smooth : ContDiff ℝ ∞ (phiOnE (I := I) α φ) :=
    phiOnE_contDiff (I := I) α hφ hφ_compactSupport hφ_support
  have hI_smooth : ContDiff ℝ ∞
      (fun y => vwIntegrandOnE (I := I) g α X i y *
          DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) i (phiOnE (I := I) α φ) y) := by
    refine contDiff_of_smooth_on_open_zero_outside (U := (extChartAt I α).target)
      (isOpen_extChartAt_target (I := I) α)
      (K := chartImageOfTsupport (I := I) α φ)
      (chartImageOfTsupport_isClosed (I := I) α hφ_compactSupport hφ_support)
      (chartImageOfTsupport_subset_target (I := I) α hφ_support) ?_ ?_
    · have hphi_fderiv : ContDiffOn ℝ ∞ (fderiv ℝ (phiOnE (I := I) α φ))
          (extChartAt I α).target :=
        (hphi_smooth.fderiv_right (m := ∞) (by rw [ENat.coe_top_add_one])).contDiffOn
      have hbasis_const : ContDiffOn ℝ ∞ (fun _ : E => (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i)
          (extChartAt I α).target := contDiffOn_const
      have hpartial : ContDiffOn ℝ ∞
          (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) i (phiOnE (I := I) α φ))
          (extChartAt I α).target := hphi_fderiv.clm_apply hbasis_const
      exact (vwIntegrandOnE_contDiffOn_target (I := I) g α X i).mul hpartial
    · intro y hy
      have hKc_open : IsOpen (chartImageOfTsupport (I := I) α φ)ᶜ :=
        (chartImageOfTsupport_isClosed (I := I) α hφ_compactSupport hφ_support).isOpen_compl
      have hphi_zero_on_nhd : phiOnE (I := I) α φ =ᶠ[𝓝 y] (fun _ => (0 : ℝ)) := by
        filter_upwards [hKc_open.mem_nhds hy] with z hz
        by_cases hzT : z ∈ (extChartAt I α).target
        · rw [phiOnE_apply_of_mem (I := I) α φ hzT]
          by_contra hne
          have : (extChartAt I α).symm z ∈ tsupport φ := subset_tsupport _ hne
          exact hz ⟨(extChartAt I α).symm z, this, (extChartAt I α).right_inv hzT⟩
        · exact phiOnE_apply_of_notMem (I := I) α φ hzT
      have hpartial_zero : DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) i (phiOnE (I := I) α φ) y = 0 := by
        unfold DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv
        have hfderiv_eq : fderiv ℝ (phiOnE (I := I) α φ) y =
            fderiv ℝ (fun _ : E => (0 : ℝ)) y :=
          hphi_zero_on_nhd.fderiv_eq
        rw [hfderiv_eq]
        rw [show (fun _ : E => (0 : ℝ)) = Function.const E (0 : ℝ) from rfl, fderiv_const]
        rfl
      rw [hpartial_zero, mul_zero]
  have hI_compactSupport : HasCompactSupport
      (fun y => vwIntegrandOnE (I := I) g α X i y *
          DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) i (phiOnE (I := I) α φ) y) := by
    refine HasCompactSupport.intro
      (chartImageOfTsupport_isCompact (I := I) α hφ_compactSupport hφ_support) ?_
    intro y hy
    have hKc_open : IsOpen (chartImageOfTsupport (I := I) α φ)ᶜ :=
      (chartImageOfTsupport_isClosed (I := I) α hφ_compactSupport hφ_support).isOpen_compl
    have hphi_zero_on_nhd : phiOnE (I := I) α φ =ᶠ[𝓝 y] (fun _ => (0 : ℝ)) := by
      filter_upwards [hKc_open.mem_nhds hy] with z hz
      by_cases hzT : z ∈ (extChartAt I α).target
      · rw [phiOnE_apply_of_mem (I := I) α φ hzT]
        by_contra hne
        have : (extChartAt I α).symm z ∈ tsupport φ := subset_tsupport _ hne
        exact hz ⟨(extChartAt I α).symm z, this, (extChartAt I α).right_inv hzT⟩
      · exact phiOnE_apply_of_notMem (I := I) α φ hzT
    have hpartial_zero : DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) i (phiOnE (I := I) α φ) y = 0 := by
      unfold DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv
      have hfderiv_eq : fderiv ℝ (phiOnE (I := I) α φ) y =
          fderiv ℝ (fun _ : E => (0 : ℝ)) y :=
        hphi_zero_on_nhd.fderiv_eq
      rw [hfderiv_eq]
      rw [show (fun _ : E => (0 : ℝ)) = Function.const E (0 : ℝ) from rfl, fderiv_const]
      rfl
    rw [hpartial_zero, mul_zero]
  exact hI_smooth.continuous.integrable_of_hasCompactSupport hI_compactSupport

theorem chart_local_ibp_lip [I.Boundaryless]
    (g : SmoothRiemannianMetric I M) (α : M)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    {φ : M → ℝ} {C : NNReal}
    (hφ_lip : LipschitzWith C (DifferentialGeometry.Geometry.Operator.DirectionalDerivative.chartPullZero (I := I) α φ))
    (hφ_compactSupport : HasCompactSupport φ)
    (hφ_support : tsupport φ ⊆ (chartAt H α).source) :
    ∫ x, Formula.localDivergence (I := I) g α X x * φ x
        ∂(chartLocalMeasure (I := I) g α) =
      -∫ x, DifferentialGeometry.Geometry.Operator.DirectionalDerivative.tangentSectionAction (I := I) X φ x
        ∂(chartLocalMeasure (I := I) g α) := by
  classical
  let b := DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E
  let U : Set E := (extChartAt I α).target
  let Xe : E → E := fun y =>
    ∑ i : Fin (Module.finrank ℝ E), chartCoeffOnE (I := I) α X i y • b i
  have hU : IsOpen U := isOpen_extChartAt_target (I := I) α
  have hcoord : ∀ (i : Fin (Module.finrank ℝ E)) (y : E),
      b.coord i (Xe y) = chartCoeffOnE (I := I) α X i y := by
    intro i y
    calc
      b.coord i (Xe y) =
          b.coord i (∑ j : Fin (Module.finrank ℝ E),
            chartCoeffOnE (I := I) α X j y • b j) := rfl
      _ = ∑ j : Fin (Module.finrank ℝ E),
            chartCoeffOnE (I := I) α X j y * b.coord i (b j) := by
        simp only [map_sum, map_smul, smul_eq_mul]
      _ = chartCoeffOnE (I := I) α X i y := by
        rw [Finset.sum_eq_single i]
        · simp
        · intro j _ hji
          simp [Module.Basis.coord_apply, hji]
        · intro hi
          simp at hi
  have hXe_smooth : ContDiffOn ℝ 1 Xe U := by
    refine ContDiffOn.sum ?_
    intro i _
    exact (chartCoeffOnE_contDiffOn (I := I) α X i).of_le (by simp) |>.smul
      contDiffOn_const
  have hρ_pos : ∀ y ∈ U, 0 < chartDensityOnE (I := I) g α y := by
    intro y hy
    change 0 < chartDensity (I := I) g α ((extChartAt I α).symm y)
    refine chartDensity_pos (I := I) g α ?_
    rw [DifferentialGeometry.Geometry.Coordinates.Frame.trivializationAt_baseSet_eq_chartAt_source]
    rw [← DifferentialGeometry.Geometry.Coordinates.Frame.extChartAt_source_eq_chartAt_source (I := I)]
    exact (extChartAt I α).map_target hy
  have hρ_smooth : ContDiffOn ℝ 1 (chartDensityOnE (I := I) g α) U :=
    (chartDensityOnE_contDiffOn (I := I) g α).of_le (by simp)
  have hφc : HasCompactSupport (phiOnE (I := I) α φ) :=
    phiOnE_hasCompactSupport (I := I) α hφ_compactSupport hφ_support
  have hφs : tsupport (phiOnE (I := I) α φ) ⊆ U :=
    (phiOnE_tsupport_subset_chartImage (I := I) α hφ_compactSupport hφ_support).trans
      (chartImageOfTsupport_subset_target (I := I) α hφ_support)
  have hmain :=
    DifferentialGeometry.Analysis.integral_sum_partialDeriv_mul_eq_neg_integral_density_mul_lineDeriv
      (μ := modelHaar (E := E)) hU hρ_pos hρ_smooth hφ_lip hφc hφs hXe_smooth
  have hφ_cont : Continuous φ := phi_cont_of_lip (I := I) α hφ_lip hφ_support
  rw [lhs_chart_target (I := I) g α X hφ_cont hφ_support]
  rw [rhs_lip_target (I := I) g α X hφ_lip hφ_support]
  have hleft :
      ∫ y in U, (∑ i : Fin (Module.finrank ℝ E),
        DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv i
          (vwIntegrandOnE (I := I) g α X i) y) * phiOnE (I := I) α φ y
        ∂(modelHaar (E := E)) =
      ∫ y in U, (∑ i : Fin (Module.finrank ℝ E),
        DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv i
          (fun z => chartDensityOnE (I := I) g α z * b.coord i (Xe z)) y) *
          phiOnE (I := I) α φ y ∂(modelHaar (E := E)) := by
    apply setIntegral_congr_fun hU.measurableSet
    intro y hy
    refine congrArg (fun t => t * phiOnE (I := I) α φ y) ?_
    refine Finset.sum_congr rfl ?_
    intro i _
    have hfun : (fun z => chartDensityOnE (I := I) g α z * b.coord i (Xe z)) =ᶠ[𝓝 y]
        (fun z => vwIntegrandOnE (I := I) g α X i z) := by
      filter_upwards [hU.mem_nhds hy] with z hz
      rw [vwIntegrandOnE, Set.indicator_of_mem hz, hcoord i z]
      ring
    simp only [DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv, hfun.fderiv_eq]
  have hright :
      ∫ y in U, (∑ i : Fin (Module.finrank ℝ E),
        vwIntegrandOnE (I := I) g α X i y *
          lineDeriv ℝ (phiOnE (I := I) α φ) y (b i)) ∂(modelHaar (E := E)) =
      ∫ y in U, chartDensityOnE (I := I) g α y *
        lineDeriv ℝ (phiOnE (I := I) α φ) y (Xe y) ∂(modelHaar (E := E)) := by
    apply setIntegral_congr_ae hU.measurableSet
    filter_upwards [hφ_lip.ae_differentiableAt (μ := modelHaar (E := E))]
      with y hdiff hy
    calc
      (∑ i : Fin (Module.finrank ℝ E), vwIntegrandOnE (I := I) g α X i y *
          lineDeriv ℝ (phiOnE (I := I) α φ) y (b i)) =
          ∑ i : Fin (Module.finrank ℝ E),
            (chartDensityOnE (I := I) g α y * chartCoeffOnE (I := I) α X i y) *
              lineDeriv ℝ (phiOnE (I := I) α φ) y (b i) := by
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [vwIntegrandOnE, Set.indicator_of_mem hy]
        ring
      _ = chartDensityOnE (I := I) g α y *
            (∑ i : Fin (Module.finrank ℝ E),
              chartCoeffOnE (I := I) α X i y *
                lineDeriv ℝ (phiOnE (I := I) α φ) y (b i)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        ring
      _ = chartDensityOnE (I := I) g α y *
            lineDeriv ℝ (phiOnE (I := I) α φ) y (Xe y) := by
        congr 1
        calc
          (∑ i : Fin (Module.finrank ℝ E),
              chartCoeffOnE (I := I) α X i y *
                lineDeriv ℝ (phiOnE (I := I) α φ) y (b i)) =
              ∑ i : Fin (Module.finrank ℝ E),
                chartCoeffOnE (I := I) α X i y *
                  fderiv ℝ (phiOnE (I := I) α φ) y (b i) := by
            refine Finset.sum_congr rfl (fun i _ => ?_)
            rw [hdiff.lineDeriv_eq_fderiv]
          _ = fderiv ℝ (phiOnE (I := I) α φ) y
                (∑ i : Fin (Module.finrank ℝ E),
                  chartCoeffOnE (I := I) α X i y • b i) := by
            rw [map_sum]
            simp only [ContinuousLinearMap.map_smul, smul_eq_mul]
          _ = fderiv ℝ (phiOnE (I := I) α φ) y (Xe y) := rfl
          _ = lineDeriv ℝ (phiOnE (I := I) α φ) y (Xe y) := by
            rw [hdiff.lineDeriv_eq_fderiv]
  rw [hleft, hright]
  exact hmain

theorem chart_local_ibp [I.Boundaryless]
    (g : SmoothRiemannianMetric I M) (α : M)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    {φ : M → ℝ} (hφ : ContMDiff I 𝓘(ℝ) ∞ φ)
    (hφ_compactSupport : HasCompactSupport φ)
    (hφ_support : tsupport φ ⊆ (chartAt H α).source) :
    ∫ x, Formula.localDivergence (I := I) g α X x * φ x ∂(chartLocalMeasure (I := I) g α) =
      -∫ x, DifferentialGeometry.Geometry.Operator.DirectionalDerivative.tangentSectionAction (I := I) X φ x ∂(chartLocalMeasure (I := I) g α) := by
  classical
  have hφ_cd : ContDiff ℝ ∞ (DifferentialGeometry.Geometry.Operator.DirectionalDerivative.chartPullZero (I := I) α φ) := by
    rw [← contDiffOn_univ]
    simpa only [ModelWithCorners.Boundaryless.range_eq_univ (I := I)] using
      DifferentialGeometry.Geometry.Operator.chartPullZero_contDiffOn_range (I := I) α hφ hφ_compactSupport hφ_support
  have hφcE : HasCompactSupport (DifferentialGeometry.Geometry.Operator.DirectionalDerivative.chartPullZero (I := I) α φ) :=
    DifferentialGeometry.Geometry.Operator.hasCompactSupport_chartPullZero (I := I) α hφ_compactSupport hφ_support
  obtain ⟨C, hC⟩ :=
    ContDiff.lipschitzWith_of_hasCompactSupport hφcE hφ_cd (by simp)
  exact chart_local_ibp_lip (I := I) g α X hC hφ_compactSupport hφ_support



end DifferentialGeometry.Analysis.Integration.DivergenceTheorem.Local
