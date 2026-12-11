module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import DifferentialGeometry.Analysis.Integration.DivergenceTheorem.WithBoundary.BoundaryContribution.SurfaceIntegralIdentification
public import DifferentialGeometry.Geometry.Operator.Gradient.NormSquared
public import DifferentialGeometry.Geometry.Operator.WithBoundary.GradientGlobalSection

@[expose] public section

noncomputable section

open Bundle Manifold MeasureTheory Set
open scoped Manifold ContDiff ENNReal

open DifferentialGeometry.Geometry.Operator
namespace DifferentialGeometry.Analysis.Integration.DivergenceTheorem.WithBoundary.BoundaryContribution




open DifferentialGeometry.Geometry.Operator.WithBoundary

open DifferentialGeometry.Analysis.Integration.Measure.Chart

private local instance instMeasurableSpaceM
    {M : Type*} [TopologicalSpace M] : MeasurableSpace M := borel M

private local instance instBorelSpaceM
    {M : Type*} [TopologicalSpace M] :
    @BorelSpace M _ (borel M) := letI : MeasurableSpace M := borel M; ⟨rfl⟩

section ClassicalLaplacian

variable {n : ℕ} [NeZero n]
variable {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M]
  [IsManifold (modelWithCornersEuclideanHalfSpace n) ∞ M]

noncomputable def ΔGClassical
    (g : SmoothRiemannianMetric (modelWithCornersEuclideanHalfSpace n) M)
    {h : M → ℝ} (hh : ContMDiff (modelWithCornersEuclideanHalfSpace n) 𝓘(ℝ, ℝ) ∞ h) :
    M → ℝ :=
  Divergence.divergenceGWithBoundary
    (I := modelWithCornersEuclideanHalfSpace n) g
    (gradFunSection (M := M) (n := n) g hh)

@[simp] lemma Δ_g_classical_def
    (g : SmoothRiemannianMetric (modelWithCornersEuclideanHalfSpace n) M)
    {h : M → ℝ} (hh : ContMDiff (modelWithCornersEuclideanHalfSpace n) 𝓘(ℝ, ℝ) ∞ h)
    (x : M) :
    ΔGClassical (M := M) (n := n) g hh x =
      Divergence.divergenceGWithBoundary
        (I := modelWithCornersEuclideanHalfSpace n) g
        (gradFunSection (M := M) (n := n) g hh) x := rfl

end ClassicalLaplacian

section IntegrabilityHelpers

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Module.Finite ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private local instance instMeasurableSpaceE : MeasurableSpace E := borel E
private local instance instBorelSpaceE : @BorelSpace E _ (borel E) := ⟨rfl⟩

private lemma integrable_divergence_g_with_boundary
    [hI : DifferentialGeometry.Geometry.Boundary.Model.HasSmoothBoundary E H I]
    [T2Space M] [CompactSpace M]
    (g : SmoothRiemannianMetric I M)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    Integrable (Divergence.divergenceGWithBoundary (I := I) g X)
      (Integration.Measure.Riemannian.riemannianVolumeMeasure (I := I) (M := M) g) := by
  classical
  set ρ : SmoothPartitionOfUnity M I M (univ : Set M) := Integration.Measure.Riemannian.chartAtlasPOU I M with hρ_def
  set S : Finset M := Integration.Measure.Family.chartAtlasPOUFinset (I := I) (M := M) with hS_def
  have hρsub : ρ.IsSubordinate (fun α : M => (chartAt H α).source) :=
    Integration.Measure.Riemannian.chartAtlasPOU_isSubordinate I M
  have hsupp_each : ∀ α : M, tsupport ((ρ α : M → ℝ)) ⊆ (chartAt H α).source := by
    intro α; exact hρsub α
  have hsummand_cont : ∀ α : M,
      Continuous (fun x : M => Divergence.localDivergenceWithin (I := I) g α X x *
        (ρ α : M → ℝ) x) := by
    intro α
    have hα_cont_on_source : ContinuousOn (Divergence.localDivergenceWithin (I := I) g α X)
        (chartAt H α).source :=
      Divergence.localDivergenceWithin_continuousOn (I := I) g α X
    have hρα_cont : Continuous ((ρ α : M → ℝ)) := (ρ α).contMDiff.continuous
    rw [continuous_iff_continuousAt]
    intro x
    by_cases hx : x ∈ (chartAt H α).source
    · have h_localDiv_at : ContinuousAt (Divergence.localDivergenceWithin (I := I) g α X) x :=
        (hα_cont_on_source x hx).continuousAt
          ((chartAt H α).open_source.mem_nhds hx)
      exact h_localDiv_at.mul hρα_cont.continuousAt
    · have hx_nots : x ∉ tsupport ((ρ α : M → ℝ)) :=
        fun h => hx (hsupp_each α h)
      have h_open : IsOpen (tsupport ((ρ α : M → ℝ)))ᶜ :=
        (isClosed_tsupport _).isOpen_compl
      have hev : (fun y : M => Divergence.localDivergenceWithin (I := I) g α X y *
            (ρ α : M → ℝ) y) =ᶠ[nhds x] (fun _ : M => (0 : ℝ)) := by
        filter_upwards [h_open.mem_nhds hx_nots] with y hy
        have hρy : (ρ α : M → ℝ) y = 0 := by
          by_contra hne
          exact hy (subset_tsupport _ hne)
        change Divergence.localDivergenceWithin (I := I) g α X y * (ρ α : M → ℝ) y = 0
        rw [hρy, mul_zero]
      exact (continuousAt_const (y := (0 : ℝ))).congr hev.symm
  have hsumm_support : ∀ α : M,
      tsupport (fun x : M => Divergence.localDivergenceWithin (I := I) g α X x *
        (ρ α : M → ℝ) x) ⊆ (chartAt H α).source := by
    intro α
    have htss : tsupport (fun x : M => Divergence.localDivergenceWithin (I := I) g α X x *
          (ρ α : M → ℝ) x) ⊆ tsupport (ρ α : M → ℝ) := by
      apply closure_mono
      intro x hx
      rw [Function.mem_support] at hx
      have hρne : (ρ α : M → ℝ) x ≠ 0 := by
        intro h
        apply hx
        rw [h, mul_zero]
      exact hρne
    exact htss.trans (hsupp_each α)
  have hloc_int : ∀ α : M,
      Integrable
        (fun x : M => Divergence.localDivergenceWithin (I := I) g α X x *
          (ρ α : M → ℝ) x) (chartLocalMeasure (I := I) g α) := by
    intro α
    have hsupp_compact : IsCompact (tsupport (fun x : M =>
        Divergence.localDivergenceWithin (I := I) g α X x * (ρ α : M → ℝ) x)) :=
      .of_isClosed_subset isCompact_univ (isClosed_tsupport _) (Set.subset_univ _)
    have hμ_support : chartLocalMeasure (I := I) g α
        (tsupport (fun x : M =>
          Divergence.localDivergenceWithin (I := I) g α X x * (ρ α : M → ℝ) x)) < ⊤ :=
      Integration.Measure.Riemannian.chartLocalMeasure_compact_lt_top (I := I) g α hsupp_compact (hsumm_support α)
    obtain ⟨C, hC⟩ : ∃ C, ∀ x, ‖Divergence.localDivergenceWithin (I := I) g α X x *
          (ρ α : M → ℝ) x‖ ≤ C := by
      have hCpt := (isCompact_univ (X := M)).image (hsummand_cont α).norm
      obtain ⟨C, hCmem⟩ := hCpt.bddAbove
      exact ⟨C, fun x => hCmem ⟨x, Set.mem_univ _, rfl⟩⟩
    have hbnd : ∀ᵐ x ∂(chartLocalMeasure (I := I) g α),
        ENNReal.ofReal ‖Divergence.localDivergenceWithin (I := I) g α X x *
            (ρ α : M → ℝ) x‖ ≤
          ENNReal.ofReal C *
            (tsupport (fun y : M => Divergence.localDivergenceWithin (I := I) g α X y *
              (ρ α : M → ℝ) y)).indicator (fun _ => (1 : ℝ≥0∞)) x := by
      refine Filter.Eventually.of_forall (fun x => ?_)
      by_cases hx : x ∈ tsupport (fun y : M =>
          Divergence.localDivergenceWithin (I := I) g α X y * (ρ α : M → ℝ) y)
      · rw [Set.indicator_of_mem hx, mul_one]
        exact ENNReal.ofReal_le_ofReal (hC x)
      · rw [Set.indicator_of_notMem hx, mul_zero]
        have hf_zero : Divergence.localDivergenceWithin (I := I) g α X x *
            (ρ α : M → ℝ) x = 0 := by
          by_contra hne
          exact hx (subset_tsupport _ hne)
        rw [hf_zero]; simp
    refine ⟨(hsummand_cont α).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_norm]
    calc ∫⁻ x, ENNReal.ofReal ‖Divergence.localDivergenceWithin (I := I) g α X x *
              (ρ α : M → ℝ) x‖ ∂(chartLocalMeasure (I := I) g α)
        ≤ ∫⁻ x, ENNReal.ofReal C *
              (tsupport (fun y : M => Divergence.localDivergenceWithin (I := I) g α X y *
                (ρ α : M → ℝ) y)).indicator (fun _ => (1 : ℝ≥0∞)) x
              ∂(chartLocalMeasure (I := I) g α) :=
          MeasureTheory.lintegral_mono_ae hbnd
      _ = ENNReal.ofReal C * chartLocalMeasure (I := I) g α
            (tsupport (fun y : M => Divergence.localDivergenceWithin (I := I) g α X y *
              (ρ α : M → ℝ) y)) := by
            rw [MeasureTheory.lintegral_const_mul _ ((measurable_const).indicator
              (isClosed_tsupport _).measurableSet)]
            rw [MeasureTheory.lintegral_indicator (isClosed_tsupport _).measurableSet]
            simp
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hμ_support
  have hae_eq : ∀ α : M,
      (fun x : M => Divergence.divergenceGWithBoundary (I := I) g X x * (ρ α : M → ℝ) x)
        =ᵐ[chartLocalMeasure (I := I) g α]
      (fun x : M => Divergence.localDivergenceWithin (I := I) g α X x * (ρ α : M → ℝ) x) := by
    intro α
    have h_open : IsOpen (tsupport (ρ α : M → ℝ))ᶜ :=
      (isClosed_tsupport _).isOpen_compl
    set bad : Set M := (chartAt H α).source ∩ I.boundary M with hbad_def
    have h_bad_measzero :
        chartLocalMeasure (I := I) g α bad = 0 :=
      chartLocalMeasure_chart_boundary_zero (I := I) g α
    refine MeasureTheory.ae_iff.mpr ?_
    apply MeasureTheory.measure_mono_null _ h_bad_measzero
    intro x hx
    simp only [Set.mem_ofPred_eq] at hx
    by_cases hx_chart : x ∈ (chartAt H α).source
    · by_cases hx_int : x ∈ I.interior M
      · exfalso; apply hx
        have hd_eq : Divergence.divergenceGWithBoundary (I := I) g X x =
            Divergence.localDivergenceWithin (I := I) g α X x :=
          Divergence.voss_weyl_divergence_with_boundary_formula (I := I) g α X hx_chart
        rw [hd_eq]
      · refine ⟨hx_chart, ?_⟩
        rw [← I.compl_interior]
        exact hx_int
    · exfalso; apply hx
      have hx_nots : x ∉ tsupport (ρ α : M → ℝ) :=
        fun h => hx_chart (hsupp_each α h)
      have hρ_zero : (ρ α : M → ℝ) x = 0 := by
        by_contra hne
        exact hx_nots (subset_tsupport _ hne)
      rw [hρ_zero, mul_zero, mul_zero]
  have hglob_int : ∀ α : M,
      Integrable
        (fun x : M => Divergence.divergenceGWithBoundary (I := I) g X x *
          (ρ α : M → ℝ) x) (chartLocalMeasure (I := I) g α) :=
    fun α => (hloc_int α).congr (hae_eq α).symm
  have hVol_eq :=
    Integration.Measure.Family.riemannianVolumeMeasure_eq_finset_sum (I := I) (M := M) g
  rw [hVol_eq]
  rw [integrable_finsetSum_measure]
  intro α _hα
  have hρα_meas : Measurable (fun y : M => ENNReal.ofReal ((ρ α : M → ℝ) y)) :=
    ENNReal.measurable_ofReal.comp (ρ α).contMDiff.continuous.measurable
  have hρα_aemeas : AEMeasurable (fun y : M => ENNReal.ofReal ((ρ α : M → ℝ) y))
      (chartLocalMeasure (I := I) g α) := hρα_meas.aemeasurable
  have hρα_lt_top : ∀ᵐ y ∂(chartLocalMeasure (I := I) g α),
      ENNReal.ofReal ((ρ α : M → ℝ) y) < ⊤ :=
    Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top)
  have hρα_nonneg : ∀ x : M, 0 ≤ (ρ α : M → ℝ) x :=
    fun x => ρ.nonneg α x
  have hsmul_eq : (fun x : M => (ENNReal.ofReal ((ρ α : M → ℝ) x)).toReal •
              Divergence.divergenceGWithBoundary (I := I) g X x)
        = fun x : M => Divergence.divergenceGWithBoundary (I := I) g X x *
            (ρ α : M → ℝ) x := by
    funext x
    rw [ENNReal.toReal_ofReal (hρα_nonneg x), smul_eq_mul, mul_comm]
  refine (integrable_withDensity_iff_integrable_smul₀'
    hρα_aemeas hρα_lt_top
    (g := fun x : M => Divergence.divergenceGWithBoundary (I := I) g X x)).mpr ?_
  rw [hsmul_eq]
  exact hglob_int α

end IntegrabilityHelpers

section GreenBoundaryIntegral

variable {n : ℕ} [NeZero n]
variable {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M]
  [IsManifold (modelWithCornersEuclideanHalfSpace n) ∞ M]
  [T2Space M] [SigmaCompactSpace M] [CompactSpace M]

theorem green_first_eq_boundary_surface_integral
    (g : SmoothRiemannianMetric (modelWithCornersEuclideanHalfSpace n) M)
    {f h : M → ℝ}
    (hf : ContMDiff (modelWithCornersEuclideanHalfSpace n) 𝓘(ℝ, ℝ) ∞ f)
    (hh : ContMDiff (modelWithCornersEuclideanHalfSpace n) 𝓘(ℝ, ℝ) ∞ h) :
    ∫ x, g.inner x
        (gradFun (I := modelWithCornersEuclideanHalfSpace n) g f x)
        (gradFun (I := modelWithCornersEuclideanHalfSpace n) g h x)
        ∂(Integration.Measure.Riemannian.riemannianVolumeMeasure
          (I := modelWithCornersEuclideanHalfSpace n) (M := M) g) +
      ∫ x, f x * ΔGClassical (M := M) (n := n) g hh x
        ∂(Integration.Measure.Riemannian.riemannianVolumeMeasure
          (I := modelWithCornersEuclideanHalfSpace n) (M := M) g) =
      ∫ x : (modelWithCornersEuclideanHalfSpace n).boundary M,
        f x.val *
          g.inner x.val
            (DifferentialGeometry.Geometry.Boundary.Normal.outwardNormal
                (I := modelWithCornersEuclideanHalfSpace n) (M := M) g x :
              TangentSpace _ x.val)
            (gradFun (I := modelWithCornersEuclideanHalfSpace n) g h x.val)
        ∂(DifferentialGeometry.Geometry.Boundary.surfaceMeasure
          (I := modelWithCornersEuclideanHalfSpace n) (M := M) g) := by
  classical
  have hμ_fin : IsFiniteMeasure
      (Integration.Measure.Riemannian.riemannianVolumeMeasure (I := modelWithCornersEuclideanHalfSpace n) (M := M) g) :=
    Integration.Measure.Riemannian.riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace
      (I := modelWithCornersEuclideanHalfSpace n) (M := M) g
  let X : Cₛ^∞⟮modelWithCornersEuclideanHalfSpace n; EuclideanSpace ℝ (Fin n),
      (TangentSpace (modelWithCornersEuclideanHalfSpace n) : M → Type _)⟯ :=
    gradFunSection (M := M) (n := n) g hh
  have hStokes :=
    integral_mul_divergence_g_with_boundary_add_tangentSectionAction_eq_surfaceMeasure_flux
      g X (f := f) hf
      (HasCompactSupport.of_compactSpace f)
  let Xf : Cₛ^∞⟮modelWithCornersEuclideanHalfSpace n; EuclideanSpace ℝ (Fin n),
      (TangentSpace (modelWithCornersEuclideanHalfSpace n) : M → Type _)⟯ :=
    gradFunSection (M := M) (n := n) g hf
  have h_inner_cont : Continuous (fun x : M =>
      g.inner x
        (gradFun (I := modelWithCornersEuclideanHalfSpace n) g f x)
        (gradFun (I := modelWithCornersEuclideanHalfSpace n) g h x)) := by
    simpa only [Xf, X, gradFunSection_apply] using
      (contMDiff_g_inner_of_smooth_sections
        (I := modelWithCornersEuclideanHalfSpace n) g Xf X).continuous
  have h_inner_int : Integrable (fun x : M =>
      g.inner x
        (gradFun (I := modelWithCornersEuclideanHalfSpace n) g f x)
        (gradFun (I := modelWithCornersEuclideanHalfSpace n) g h x))
      (Integration.Measure.Riemannian.riemannianVolumeMeasure (I := modelWithCornersEuclideanHalfSpace n) (M := M) g) := by
    obtain ⟨C, hC⟩ : ∃ C : ℝ, ∀ x : M,
        ‖g.inner x
          (gradFun (I := modelWithCornersEuclideanHalfSpace n) g f x)
          (gradFun (I := modelWithCornersEuclideanHalfSpace n) g h x)‖ ≤ C := by
      have hCpt := (isCompact_univ (X := M)).image h_inner_cont.norm
      obtain ⟨C, hCmem⟩ := hCpt.bddAbove
      exact ⟨C, fun x => hCmem ⟨x, Set.mem_univ _, rfl⟩⟩
    rw [← integrableOn_univ]
    exact Measure.integrableOn_of_bounded hμ_fin.measure_univ_lt_top.ne
      h_inner_cont.aestronglyMeasurable (Filter.Eventually.of_forall (by simpa using hC))
  have hfΔ_cont : Continuous (fun x : M =>
      f x * ΔGClassical (M := M) (n := n) g hh x) :=
    hf.continuous.mul
      (Divergence.divergence_g_with_boundary_contMDiff (I := modelWithCornersEuclideanHalfSpace n) g X).continuous
  have hfΔ_int : Integrable (fun x : M =>
      f x * ΔGClassical (M := M) (n := n) g hh x)
      (Integration.Measure.Riemannian.riemannianVolumeMeasure (I := modelWithCornersEuclideanHalfSpace n) (M := M) g) := by
    obtain ⟨C, hC⟩ : ∃ C : ℝ, ∀ x : M,
        ‖f x * ΔGClassical (M := M) (n := n) g hh x‖ ≤ C := by
      have hCpt := (isCompact_univ (X := M)).image hfΔ_cont.norm
      obtain ⟨C, hCmem⟩ := hCpt.bddAbove
      exact ⟨C, fun x => hCmem ⟨x, Set.mem_univ _, rfl⟩⟩
    rw [← integrableOn_univ]
    exact Measure.integrableOn_of_bounded hμ_fin.measure_univ_lt_top.ne
      hfΔ_cont.aestronglyMeasurable (Filter.Eventually.of_forall (by simpa using hC))
  have h_combined : ∀ x : M,
      g.inner x
          (gradFun (I := modelWithCornersEuclideanHalfSpace n) g f x)
          (gradFun (I := modelWithCornersEuclideanHalfSpace n) g h x) +
        f x * ΔGClassical (M := M) (n := n) g hh x =
      f x * Divergence.divergenceGWithBoundary (I := modelWithCornersEuclideanHalfSpace n) g X x +
        DirectionalDerivative.tangentSectionAction (I := modelWithCornersEuclideanHalfSpace n) X f x := by
    intro x
    have hΔ : Divergence.divergenceGWithBoundary (I := modelWithCornersEuclideanHalfSpace n) g X x =
        ΔGClassical (M := M) (n := n) g hh x := rfl
    have hact : DirectionalDerivative.tangentSectionAction (I := modelWithCornersEuclideanHalfSpace n) X f x =
        g.inner x
          (gradFun (I := modelWithCornersEuclideanHalfSpace n) g f x)
          (gradFun (I := modelWithCornersEuclideanHalfSpace n) g h x) := by
      rw [tangentSectionAction_grad_g_with_boundary_eq_inner
        (I := modelWithCornersEuclideanHalfSpace n) g X x]
      exact g.symm x _ _
    rw [hΔ, hact]
    ring
  rw [← integral_add h_inner_int hfΔ_int]
  rw [show (fun x : M =>
        g.inner x
            (gradFun (I := modelWithCornersEuclideanHalfSpace n) g f x)
            (gradFun (I := modelWithCornersEuclideanHalfSpace n) g h x) +
          f x * ΔGClassical (M := M) (n := n) g hh x) =
      (fun x : M =>
        f x * Divergence.divergenceGWithBoundary (I := modelWithCornersEuclideanHalfSpace n) g X x +
          DirectionalDerivative.tangentSectionAction (I := modelWithCornersEuclideanHalfSpace n) X f x) by
    funext x
    exact h_combined x]
  exact hStokes

end GreenBoundaryIntegral




end DifferentialGeometry.Analysis.Integration.DivergenceTheorem.WithBoundary.BoundaryContribution
