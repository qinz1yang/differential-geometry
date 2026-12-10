module

public import DifferentialGeometry.Analysis.Integration.Measure.Family.Decomposition
public import DifferentialGeometry.Analysis.Integration.Measure.Family.TimeDerivative

@[expose] public section

noncomputable section

open Bundle Manifold Set MeasureTheory Matrix Filter
open scoped Manifold Topology ContDiff ENNReal Matrix BigOperators

namespace DifferentialGeometry.Analysis.Integration.Measure.Family

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
variable {P : Type*} [TopologicalSpace P]

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private lemma density_cont_param
    {g : P → SmoothRiemannianMetric I M} {K : Set P}
    (hg : ∀ (x₀ : M) (i j : Fin (Module.finrank ℝ E)),
      ContinuousOn
        (fun p : P × M ↦ DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) (g p.1) x₀ p.2 i j)
        (K ×ˢ (trivializationAt E (TangentSpace I) x₀).baseSet))
    (x₀ : M) :
    ContinuousOn
      (fun p : P × M ↦ Chart.chartDensity (I := I) (g p.1) x₀ p.2)
      (K ×ˢ (trivializationAt E (TangentSpace I) x₀).baseSet) := by
  classical
  let n := Fin (Module.finrank ℝ E)
  have hdet : ContinuousOn
      (fun p : P × M ↦
        (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) (g p.1) x₀ p.2).det)
      (K ×ˢ (trivializationAt E (TangentSpace I) x₀).baseSet) := by
    have hexp :
        (fun p : P × M ↦
          (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) (g p.1) x₀ p.2).det) =
        fun p : P × M ↦
          ∑ σ : Equiv.Perm n, ((Equiv.Perm.sign σ : Int) : ℝ) *
            ∏ i, DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) (g p.1) x₀ p.2 (σ i) i := by
      funext p
      rw [Matrix.det_apply]
      simp [Units.smul_def]
      rfl
    rw [hexp]
    refine continuousOn_finsetSum _ (fun σ _ ↦ ?_)
    refine ContinuousOn.mul continuousOn_const ?_
    refine continuousOn_finsetProd _ (fun i _ ↦ ?_)
    exact hg x₀ (σ i) i
  exact Real.continuous_sqrt.comp_continuousOn hdet

private lemma density_extChart_cont_param
    {g : P → SmoothRiemannianMetric I M} {K : Set P}
    (hg : ∀ (x₀ : M) (i j : Fin (Module.finrank ℝ E)),
      ContinuousOn
        (fun p : P × M ↦ DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) (g p.1) x₀ p.2 i j)
        (K ×ˢ (trivializationAt E (TangentSpace I) x₀).baseSet))
    (α : M) :
    ContinuousOn
      (fun p : P × E ↦
        Chart.chartDensity (I := I) (g p.1) α ((extChartAt I α).symm p.2))
      (K ×ˢ (extChartAt I α).target) := by
  have hsymm_cont :
      ContinuousOn (extChartAt I α).symm (extChartAt I α).target :=
    continuousOn_extChartAt_symm (I := I) α
  have hpair : ContinuousOn
      (fun p : P × E ↦ (p.1, (extChartAt I α).symm p.2))
      (K ×ˢ (extChartAt I α).target) := by
    exact ContinuousOn.prodMk continuousOn_fst
      (hsymm_cont.comp continuousOn_snd (fun p hp ↦ hp.2))
  have hdensity := density_cont_param (I := I) (g := g) (K := K) hg α
  have hcomp := hdensity.comp hpair (fun p hp ↦ ⟨hp.1, by
      have hs := (extChartAt I α).map_target hp.2
      rw [DifferentialGeometry.Geometry.Coordinates.Frame.extChartAt_source_eq_chartAt_source (I := I)] at hs
      exact hs⟩)
  exact hcomp.congr fun _ _ => rfl

private lemma chart_integrand_cont_param
    [T2Space M] [SigmaCompactSpace M]
    {g : P → SmoothRiemannianMetric I M}
    {f : P → M → ℝ} {K : Set P}
    (hg : ∀ (x₀ : M) (i j : Fin (Module.finrank ℝ E)),
      ContinuousOn
        (fun p : P × M ↦ DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) (g p.1) x₀ p.2 i j)
        (K ×ˢ (trivializationAt E (TangentSpace I) x₀).baseSet))
    (hf : ContinuousOn (fun p : P × M ↦ f p.1 p.2)
      (K ×ˢ (Set.univ : Set M)))
    (α : M) :
    ContinuousOn
      (fun p : P × E ↦
        f p.1 ((extChartAt I α).symm p.2) *
          (Riemannian.chartAtlasPOU I M α : M → ℝ) ((extChartAt I α).symm p.2) *
          Chart.chartDensity (I := I) (g p.1) α ((extChartAt I α).symm p.2))
      (K ×ˢ (extChartAt I α).target) := by
  have hsymm_cont :
      ContinuousOn (extChartAt I α).symm (extChartAt I α).target :=
    continuousOn_extChartAt_symm (I := I) α
  have hpair : ContinuousOn
      (fun p : P × E ↦ (p.1, (extChartAt I α).symm p.2))
      (K ×ˢ (extChartAt I α).target) := by
    exact ContinuousOn.prodMk continuousOn_fst
      (hsymm_cont.comp continuousOn_snd (fun p hp ↦ hp.2))
  have hfc : ContinuousOn
      (fun p : P × E ↦ f p.1 ((extChartAt I α).symm p.2))
      (K ×ˢ (extChartAt I α).target) :=
    hf.comp hpair (fun p hp ↦ ⟨hp.1, Set.mem_univ _⟩)
  have hρc : ContinuousOn
      (fun p : P × E ↦
        (Riemannian.chartAtlasPOU I M α : M → ℝ) ((extChartAt I α).symm p.2))
      (K ×ˢ (extChartAt I α).target) := by
    exact (Riemannian.chartAtlasPOU I M α).contMDiff.continuous.continuousOn.comp
      (hsymm_cont.comp continuousOn_snd (fun p hp ↦ hp.2))
      (fun _ _ ↦ Set.mem_univ _)
  exact (hfc.mul hρc).mul (density_extChart_cont_param (I := I) hg α)

private theorem chart_int_cont_param
    [FirstCountableTopology P]
    [T2Space M] [SigmaCompactSpace M] [CompactSpace M]
    {g : P → SmoothRiemannianMetric I M}
    {f : P → M → ℝ} {K : Set P}
    (hK : IsCompact K)
    (hg : ∀ (x₀ : M) (i j : Fin (Module.finrank ℝ E)),
      ContinuousOn
        (fun p : P × M ↦ DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) (g p.1) x₀ p.2 i j)
        (K ×ˢ (trivializationAt E (TangentSpace I) x₀).baseSet))
    (hf : ContinuousOn (fun p : P × M ↦ f p.1 p.2)
      (K ×ˢ (Set.univ : Set M)))
    (α : M) :
    ContinuousOn
      (fun t : P ↦
        ∫ y in (extChartAt I α).target,
          f t ((extChartAt I α).symm y) *
            (Riemannian.chartAtlasPOU I M α : M → ℝ) ((extChartAt I α).symm y) *
            Chart.chartDensity (I := I) (g t) α ((extChartAt I α).symm y)
          ∂(Chart.modelHaar (E := E))) K := by
  classical
  let ρ : M → ℝ := fun x ↦ (Riemannian.chartAtlasPOU I M α : M → ℝ) x
  let T : Set M := tsupport ρ
  let target : Set E := (extChartAt I α).target
  let symm : E → M := (extChartAt I α).symm
  let F : P → E → ℝ := fun t y ↦
    f t (symm y) * ρ (symm y) *
      Chart.chartDensity (I := I) (g t) α (symm y)
  let T' : Set E := (extChartAt I α) '' T
  let μ : Measure E := (Chart.modelHaar (E := E)).restrict target
  have htarget_meas : MeasurableSet target := by
    simpa only [target] using Riemannian.measurableSet_extChartAt_target (I := I) α
  have hρ_cont : Continuous ρ := by
    simpa only [ρ] using (Riemannian.chartAtlasPOU I M α).contMDiff.continuous
  have hT_compact : IsCompact T := (isClosed_tsupport ρ).isCompact
  have hT_source : T ⊆ (extChartAt I α).source := by
    intro x hx
    rw [DifferentialGeometry.Geometry.Coordinates.Frame.extChartAt_source_eq_chartAt_source (I := I)]
    exact (Riemannian.chartAtlasPOU_isSubordinate I M α) hx
  have hT'_compact : IsCompact T' := by
    exact hT_compact.image_of_continuousOn
      ((continuousOn_extChartAt (I := I) α).mono hT_source)
  have hT'_target : T' ⊆ target := by
    rintro y ⟨x, hx, rfl⟩
    exact (extChartAt I α).map_source (hT_source hx)
  have hF_cont : ContinuousOn (fun p : P × E ↦ F p.1 p.2)
      (K ×ˢ target) := by
    simpa only [F, ρ, symm, target] using
      chart_integrand_cont_param (I := I) (M := M) (g := g) (f := f)
        (K := K) hg hf α
  have hF_zero : ∀ t ∈ K, ∀ y ∈ target, y ∉ T' → F t y = 0 := by
    intro t _ y hy hyT'
    have hsymm_not : symm y ∉ T := by
      intro hmem
      apply hyT'
      exact ⟨symm y, hmem, (extChartAt I α).right_inv hy⟩
    have hρ_zero : ρ (symm y) = 0 := by
      by_contra hne
      exact hsymm_not (subset_tsupport ρ (Function.mem_support.mpr hne))
    simp only [F, hρ_zero, mul_zero, zero_mul]
  obtain ⟨C, hC⟩ : ∃ C : ℝ, ∀ p ∈ K ×ˢ T', ‖F p.1 p.2‖ ≤ C := by
    by_cases hne : (K ×ˢ T' : Set (P × E)).Nonempty
    · have hc : ContinuousOn (fun p : P × E ↦ ‖F p.1 p.2‖)
          (K ×ˢ T') :=
        (hF_cont.mono (Set.prod_mono_right hT'_target)).norm
      obtain ⟨C, hC⟩ := (hK.prod hT'_compact).bddAbove_image hc
      exact ⟨C, fun p hp ↦ hC ⟨p, hp, rfl⟩⟩
    · exact ⟨0, fun p hp ↦ (hne ⟨p, hp⟩).elim⟩
  let C₀ : ℝ := max C 0
  let b : E → ℝ := fun y ↦ C₀ * T'.indicator (fun _ ↦ (1 : ℝ)) y
  have hb_int : Integrable b μ := by
    have hT'_meas : MeasurableSet T' := hT'_compact.measurableSet
    have hind : Integrable (T'.indicator (fun _ : E ↦ (1 : ℝ)))
        (Chart.modelHaar (E := E)) := by
      rw [integrable_indicator_iff hT'_meas]
      exact integrableOn_const hT'_compact.measure_ne_top
    have := (hind.restrict (s := target)).const_mul C₀
    simpa only [b, μ, smul_eq_mul] using this
  have hmeas : ∀ t ∈ K, AEStronglyMeasurable (F t) μ := by
    intro t ht
    have hslice : ContinuousOn (F t) target := by
      exact hF_cont.comp (continuousOn_const.prodMk continuousOn_id)
        (fun y hy ↦ ⟨ht, hy⟩)
    exact hslice.aestronglyMeasurable htarget_meas
  have hbound : ∀ t ∈ K, ∀ᵐ y ∂μ, ‖F t y‖ ≤ b y := by
    intro t ht
    refine (MeasureTheory.ae_restrict_iff' htarget_meas).mpr ?_
    refine Filter.Eventually.of_forall (fun y hy ↦ ?_)
    by_cases hyT' : y ∈ T'
    · rw [show b y = C₀ by simp only [b, Set.indicator_of_mem hyT', mul_one]]
      exact (hC (t, y) ⟨ht, hyT'⟩).trans (le_max_left _ _)
    · rw [hF_zero t ht y hy hyT']
      simp only [b, Set.indicator_of_notMem hyT', mul_zero, norm_zero]
      exact le_rfl
  intro t ht
  have hlim : ∀ᵐ y ∂μ,
      Tendsto (fun s ↦ F s y) (𝓝[K] t) (𝓝 (F t y)) := by
    refine (MeasureTheory.ae_restrict_iff' htarget_meas).mpr ?_
    refine Filter.Eventually.of_forall (fun y hy ↦ ?_)
    have hparam : ContinuousOn (fun s : P ↦ F s y) K := by
      exact hF_cont.comp (continuousOn_id.prodMk continuousOn_const)
        (fun s hs ↦ ⟨hs, hy⟩)
    exact hparam t ht
  have hdct := MeasureTheory.tendsto_integral_filter_of_dominated_convergence
    (l := 𝓝[K] t) (μ := μ) (F := F) (f := F t) (bound := b)
    (by filter_upwards [self_mem_nhdsWithin] with s hs; exact hmeas s hs)
    (by filter_upwards [self_mem_nhdsWithin] with s hs; exact hbound s hs)
    hb_int hlim
  change Tendsto (fun s => ∫ y, F s y ∂μ) (𝓝[K] t) (𝓝 (∫ y, F t y ∂μ))
  exact hdct

theorem integral_family_cont_param
    [FirstCountableTopology P]
    [T2Space M] [CompactSpace M]
    {g : P → SmoothRiemannianMetric I M}
    {f : P → M → ℝ} {K : Set P}
    (hK : IsCompact K)
    (hg : ∀ (x₀ : M) (i j : Fin (Module.finrank ℝ E)),
      ContinuousOn
        (fun p : P × M ↦ DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) (g p.1) x₀ p.2 i j)
        (K ×ˢ (trivializationAt E (TangentSpace I) x₀).baseSet))
    (hf : ContinuousOn (fun p : P × M ↦ f p.1 p.2)
      (K ×ˢ (Set.univ : Set M))) :
    ContinuousOn
      (fun t : P ↦
        ∫ x, f t x ∂(riemannianMeasureFamily (I := I) (M := M) g t)) K := by
  classical
  have hf_slice (t : P) (ht : t ∈ K) : Continuous (f t) := by
    rw [← continuousOn_univ]
    exact hf.comp (continuousOn_const.prodMk continuousOn_id)
      (fun x _ ↦ ⟨ht, Set.mem_univ x⟩)
  let S : Finset M := chartAtlasPOUFinset (I := I) (M := M)
  let J : M → P → ℝ := fun α t ↦
    ∫ y in (extChartAt I α).target,
      f t ((extChartAt I α).symm y) *
        (Riemannian.chartAtlasPOU I M α : M → ℝ) ((extChartAt I α).symm y) *
        Chart.chartDensity (I := I) (g t) α ((extChartAt I α).symm y)
      ∂(Chart.modelHaar (E := E))
  have hJ (α : M) : ContinuousOn (J α) K := by
    simpa only [J] using
      chart_int_cont_param (I := I) (M := M) (g := g) (f := f) (K := K)
        hK hg hf α
  have hsum : ContinuousOn (fun t ↦ ∑ α ∈ S, J α t) K := by
    exact continuousOn_finsetSum S (fun α _ ↦ hJ α)
  refine hsum.congr ?_
  intro t ht
  change (∫ x, f t x ∂(riemannianMeasureFamily (I := I) (M := M) g t)) =
    ∑ α ∈ S, J α t
  rw [integral_riemannianMeasureFamily_eq_finset_sum
    (I := I) (M := M) g f t (hf_slice t ht)]
  apply Finset.sum_congr rfl
  intro α hα
  let ρ : M → ℝ := fun x ↦ (Riemannian.chartAtlasPOU I M α : M → ℝ) x
  have hρ_cont : Continuous ρ := by
    simpa only [ρ] using (Riemannian.chartAtlasPOU I M α).contMDiff.continuous
  have hρ_nonneg : ∀ x, 0 ≤ ρ x := fun x ↦ (Riemannian.chartAtlasPOU I M).nonneg α x
  have hρ_meas : AEMeasurable (fun x : M ↦ ENNReal.ofReal (ρ x))
      (Chart.chartLocalMeasure (I := I) (g t) α) :=
    (ENNReal.measurable_ofReal.comp hρ_cont.measurable).aemeasurable
  have hρ_top : ∀ᵐ x ∂(Chart.chartLocalMeasure (I := I) (g t) α),
      ENNReal.ofReal (ρ x) < ⊤ := Filter.Eventually.of_forall (fun _ ↦ by simp)
  rw [integral_withDensity_eq_integral_toReal_smul₀
    (f := fun x : M ↦ ENNReal.ofReal (ρ x)) hρ_meas hρ_top]
  have hsmul : (fun x : M ↦ (ENNReal.ofReal (ρ x)).toReal • f t x) =
      fun x : M ↦ f t x * ρ x := by
    funext x
    rw [ENNReal.toReal_ofReal (hρ_nonneg x), smul_eq_mul, mul_comm]
  rw [hsmul, integral_chartLocalMeasure (I := I) (M := M) (g t) α]
  · change _ = J α t
    simp only [J, ρ]
    apply setIntegral_congr_fun (Riemannian.measurableSet_extChartAt_target (I := I) α)
    intro y _
    ring
  · exact ((hf_slice t ht).mul hρ_cont).measurable

end DifferentialGeometry.Analysis.Integration.Measure.Family

end
