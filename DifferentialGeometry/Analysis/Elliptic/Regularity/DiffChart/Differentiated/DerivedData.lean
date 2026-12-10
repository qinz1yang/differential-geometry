module

public import DifferentialGeometry.Analysis.Elliptic.Regularity.DiffChart.Differentiated.CrossTermIBP
public import DifferentialGeometry.Analysis.Elliptic.Regularity.DiffChart.Differentiated.EffectiveSource
public import DifferentialGeometry.Analysis.Elliptic.Regularity.DiffChart.Differentiated.VariationalIdentity
public import DifferentialGeometry.Analysis.Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.VariationalIdentity.LeibnizCommutator
public import DifferentialGeometry.Analysis.Sobolev.Euclidean.WeakDerivative.Commutation

@[expose] public section

open DifferentialGeometry.Geometry.Curvature

noncomputable section

open Bundle Manifold Set MeasureTheory Filter Topology Function
open scoped Manifold Topology ContDiff Matrix InnerProductSpace BigOperators
  RealInnerProductSpace ENNReal

namespace DifferentialGeometry.Analysis.Elliptic.Regularity.DiffChart.Differentiated




variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

open DifferentialGeometry.Analysis.Integration.Measure.Riemannian

open DifferentialGeometry.Analysis.Elliptic.Regularity.ChartBilinear.H1Compl
open DifferentialGeometry.Analysis.Elliptic.Regularity.LaplacianDomain.Chart
open DifferentialGeometry.Analysis.Elliptic.Regularity.DiffChart.ResidualRegularity
open DifferentialGeometry.Analysis.Sobolev.Chart

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

local notation "EuclN" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

variable [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] in
lemma mixed_partial_comm_of_contDiff
    {ψ : EuclN → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (i l : Fin (Module.finrank ℝ E)) (x : EuclN) :
    (fderiv ℝ (fun y : EuclN =>
        (fderiv ℝ ψ y) (EuclideanSpace.single l 1)) x)
        (EuclideanSpace.single i 1) =
      (fderiv ℝ (fun y : EuclN =>
        (fderiv ℝ ψ y) (EuclideanSpace.single i 1)) x)
        (EuclideanSpace.single l 1) := by
  classical
  set f' : EuclN → (EuclN →L[ℝ] ℝ) := fderiv ℝ ψ with hf'_def
  set f'' : EuclN →L[ℝ] (EuclN →L[ℝ] ℝ) := fderiv ℝ f' x with hf''_def
  have hψ_diff : Differentiable ℝ ψ := hψ.differentiable (by simp)
  have hf'_diff : Differentiable ℝ f' :=
    (hψ.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).differentiable (by simp)
  have h_hasFDerivAt_ψ : ∀ y : EuclN, HasFDerivAt ψ (f' y) y :=
    fun y => (hψ_diff y).hasFDerivAt
  have h_hasFDerivAt_f' : HasFDerivAt f' f'' x := (hf'_diff x).hasFDerivAt
  have h_symm := second_derivative_symmetric (𝕜 := ℝ) (f' := f')
    h_hasFDerivAt_ψ h_hasFDerivAt_f' (EuclideanSpace.single i 1)
    (EuclideanSpace.single l 1)
  have h_apply_e_l : HasFDerivAt
      (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single l (1 : ℝ)))
      (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single l (1 : ℝ)))
      (f' x) :=
    (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single l (1 : ℝ))).hasFDerivAt
  have h_apply_e_i : HasFDerivAt
      (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i (1 : ℝ)))
      (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i (1 : ℝ)))
      (f' x) :=
    (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i (1 : ℝ))).hasFDerivAt
  have h_lhs_HasFDerivAt :
      HasFDerivAt (fun y : EuclN => (fderiv ℝ ψ y) (EuclideanSpace.single l 1))
        ((ContinuousLinearMap.apply ℝ ℝ
          (EuclideanSpace.single l (1 : ℝ))).comp f'') x :=
    h_apply_e_l.comp x h_hasFDerivAt_f'
  have h_rhs_HasFDerivAt :
      HasFDerivAt (fun y : EuclN => (fderiv ℝ ψ y) (EuclideanSpace.single i 1))
        ((ContinuousLinearMap.apply ℝ ℝ
          (EuclideanSpace.single i (1 : ℝ))).comp f'') x :=
    h_apply_e_i.comp x h_hasFDerivAt_f'
  rw [h_lhs_HasFDerivAt.fderiv, h_rhs_HasFDerivAt.fderiv]
  change (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single l (1 : ℝ)))
        (f'' (EuclideanSpace.single i 1)) =
      (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i (1 : ℝ)))
        (f'' (EuclideanSpace.single l 1))
  simp only [ContinuousLinearMap.apply_apply]
  exact h_symm

private lemma integral_chosenSecondPartial_mul_eq_integral_chartPushed_mixed
    (g : SmoothRiemannianMetric I M) (α : M)
    {u_h : H1Compl (I := I) (M := M) g}
    (hu_h : u_h ∈ Iterated.laplacianDomainPow (I := I) (M := M) g 2)
    (i l : Fin (Module.finrank ℝ E))
    {ψ : EuclN → ℝ} (hψ_smooth : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (hψ_cs : HasCompactSupport ψ)
    (hψ_support : tsupport ψ ⊆ Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α) :
    ∫ y in Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α,
        chosenSecondPartialChartPushedU (I := I) (M := M) g α u_h i l y * ψ y
        ∂(volume : Measure EuclN) =
    ∫ y in Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α,
        (chartPushed (I := I) (M := M)
          (chartAtlasPOU I M) α
          ((LaplacianDomain.H1ComplToLp (I := I) (M := M) g u_h) : M → ℝ)) y *
          (fderiv ℝ (fun z : EuclN =>
              (fderiv ℝ ψ z) (EuclideanSpace.single l 1)) y)
            (EuclideanSpace.single i 1)
        ∂(volume : Measure EuclN) := by
  classical
  set Ω : Set EuclN := Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α with hΩ_def
  set ψl : EuclN → ℝ := fun y =>
    (fderiv ℝ ψ y) (EuclideanSpace.single l 1) with hψl_def
  have hψl_smooth : ContDiff ℝ (⊤ : ℕ∞) ψl :=
    Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.VariationalIdentity.contDiff_fderiv_apply_single (ψ := ψ) hψ_smooth l
  have hψl_cs : HasCompactSupport ψl :=
    hψ_cs.fderiv_apply (𝕜 := ℝ) (EuclideanSpace.single l 1)
  have hψl_support : tsupport ψl ⊆ Ω :=
    (Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.VariationalIdentity.tsupport_fderiv_apply_single_subset ψ l).trans hψ_support
  set uChart : EuclN → ℝ := chartPushed (I := I) (M := M)
    (chartAtlasPOU I M) α
    ((LaplacianDomain.H1ComplToLp (I := I) (M := M) g u_h) : M → ℝ) with hu_chart_def
  have h_u_chart_memW1p : DeGiorgi.MemW1p (d := Module.finrank ℝ E) 2 uChart Ω :=
    (laplacianDomainPow_two_chartPushed_memWkp_two_two
      (I := I) (M := M) g α hu_h).memW1p
  set g_i : EuclN → ℝ :=
    DifferentialGeometry.Analysis.Sobolev.Euclidean.chosenWeakPartialOrZero
      (d := Module.finrank ℝ E) 2 i uChart Ω with hg_i_def
  have h_g_i_isWeakPartial :
      DeGiorgi.HasWeakPartialDeriv (d := Module.finrank ℝ E) i g_i uChart Ω :=
    DifferentialGeometry.Analysis.Sobolev.Euclidean.chosenWeakPartialOrZero_isWeakPartial_of_mem
      h_u_chart_memW1p i
  have h_second_eq :
      chosenSecondPartialChartPushedU (I := I) (M := M) g α u_h i l =
      DifferentialGeometry.Analysis.Sobolev.Euclidean.chosenWeakPartialOrZero
        (d := Module.finrank ℝ E) 2 l g_i Ω := by
    unfold chosenSecondPartialChartPushedU; rfl
  have h_g_i_memW1p : DeGiorgi.MemW1p (d := Module.finrank ℝ E) 2 g_i Ω := by
    have h_step := (laplacianDomainPow_two_chartPushed_memWkp_two_two
      (I := I) (M := M) g α hu_h).chosenWeakPartial_mem i
    rw [DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp.one_iff_memW1p] at h_step
    exact h_step
  have h_second_isWeakPartial :
      DeGiorgi.HasWeakPartialDeriv (d := Module.finrank ℝ E) l
        (chosenSecondPartialChartPushedU (I := I) (M := M) g α u_h i l) g_i Ω := by
    rw [h_second_eq]
    exact DifferentialGeometry.Analysis.Sobolev.Euclidean.chosenWeakPartialOrZero_isWeakPartial_of_mem
      h_g_i_memW1p l
  have h_ibp_outer := h_second_isWeakPartial ψ hψ_smooth hψ_cs hψ_support
  have h_ibp_inner := h_g_i_isWeakPartial ψl hψl_smooth hψl_cs hψl_support
  have hA_eq : ∫ y in Ω, g_i y * (fderiv ℝ ψ y) (EuclideanSpace.single l 1)
        ∂(volume : Measure EuclN) =
      ∫ y in Ω, g_i y * ψl y ∂(volume : Measure EuclN) := rfl
  linarith [h_ibp_outer, h_ibp_inner, hA_eq]

omit [NeZero (Module.finrank ℝ E)] in
private lemma integral_chartPushed_mixed_partial_swap
    (g : SmoothRiemannianMetric I M) (α : M)
    (u_h : H1Compl (I := I) (M := M) g)
    (i l : Fin (Module.finrank ℝ E))
    {ψ : EuclN → ℝ} (hψ_smooth : ContDiff ℝ (⊤ : ℕ∞) ψ) :
    ∫ y in Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α,
        (chartPushed (I := I) (M := M)
          (chartAtlasPOU I M) α
          ((LaplacianDomain.H1ComplToLp (I := I) (M := M) g u_h) : M → ℝ)) y *
          (fderiv ℝ (fun z : EuclN =>
              (fderiv ℝ ψ z) (EuclideanSpace.single l 1)) y)
            (EuclideanSpace.single i 1)
        ∂(volume : Measure EuclN) =
    ∫ y in Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α,
        (chartPushed (I := I) (M := M)
          (chartAtlasPOU I M) α
          ((LaplacianDomain.H1ComplToLp (I := I) (M := M) g u_h) : M → ℝ)) y *
          (fderiv ℝ (fun z : EuclN =>
              (fderiv ℝ ψ z) (EuclideanSpace.single i 1)) y)
            (EuclideanSpace.single l 1)
        ∂(volume : Measure EuclN) := by
  classical
  refine setIntegral_congr_fun
    ((Sobolev.Chart.chartTargetEuclid_isOpen (I := I) (M := M) α).measurableSet)
    (fun y _hy => ?_)
  rw [mixed_partial_comm_of_contDiff (ψ := ψ) hψ_smooth i l y]

private lemma integral_chosenSecondPartial_mul_swap
    (g : SmoothRiemannianMetric I M) (α : M)
    {u_h : H1Compl (I := I) (M := M) g}
    (hu_h : u_h ∈ Iterated.laplacianDomainPow (I := I) (M := M) g 2)
    (i l : Fin (Module.finrank ℝ E))
    {ψ : EuclN → ℝ} (hψ_smooth : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (hψ_cs : HasCompactSupport ψ)
    (hψ_support : tsupport ψ ⊆ Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α) :
    ∫ y in Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α,
        chosenSecondPartialChartPushedU (I := I) (M := M) g α u_h i l y * ψ y
        ∂(volume : Measure EuclN) =
    ∫ y in Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α,
        chosenSecondPartialChartPushedU (I := I) (M := M) g α u_h l i y * ψ y
        ∂(volume : Measure EuclN) := by
  classical
  rw [integral_chosenSecondPartial_mul_eq_integral_chartPushed_mixed
      (I := I) (M := M) g α hu_h i l hψ_smooth hψ_cs hψ_support]
  rw [integral_chartPushed_mixed_partial_swap (I := I) (M := M) g α u_h i l hψ_smooth]
  rw [← integral_chosenSecondPartial_mul_eq_integral_chartPushed_mixed
      (I := I) (M := M) g α hu_h l i hψ_smooth hψ_cs hψ_support]

private lemma chosenSecondPartialChartPushedU_locallyIntegrableOn
    (g : SmoothRiemannianMetric I M) (α : M)
    {u_h : H1Compl (I := I) (M := M) g}
    (hu_h : u_h ∈ Iterated.laplacianDomainPow (I := I) (M := M) g 2)
    (i l : Fin (Module.finrank ℝ E)) :
    LocallyIntegrableOn
      (chosenSecondPartialChartPushedU (I := I) (M := M) g α u_h i l)
      (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α)
      (volume : Measure EuclN) := by
  classical
  intro x hx_in
  have hΩ_open : IsOpen (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α) :=
    Sobolev.Chart.chartTargetEuclid_isOpen (I := I) (M := M) α
  obtain ⟨r, hr_pos, hr_subset⟩ := Metric.isOpen_iff.mp hΩ_open x hx_in
  set B : Set EuclN := Metric.closedBall x (r / 2) with hB_def
  have hB_compact : IsCompact B := isCompact_closedBall _ _
  have hB_subset : B ⊆ Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α := by
    intro y hy
    apply hr_subset
    rw [Metric.mem_ball]
    rw [Metric.mem_closedBall] at hy
    linarith [hy, hr_pos]
  have h_memLp : MemLp (chosenSecondPartialChartPushedU (I := I) (M := M) g α u_h i l)
      2 ((volume : Measure EuclN).restrict B) :=
    chosenSecondPartialChartPushedU_locally_memLp
      (I := I) (M := M) g α hu_h i l hB_compact hB_subset
  have hB_finite : (volume : Measure EuclN) B < ⊤ := hB_compact.measure_lt_top
  have hB_isFin : IsFiniteMeasure ((volume : Measure EuclN).restrict B) := by
    refine ⟨?_⟩
    rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
    exact hB_finite
  have h_int : IntegrableOn (chosenSecondPartialChartPushedU (I := I) (M := M) g α u_h i l)
      B (volume : Measure EuclN) :=
    h_memLp.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  refine ⟨B, ?_, h_int⟩
  refine Filter.mem_inf_of_left ?_
  apply Filter.mem_of_superset (Metric.ball_mem_nhds x (by linarith : 0 < r / 2))
  exact Metric.ball_subset_closedBall

theorem chosenSecondPartialChartPushedU_swap_ae
    (g : SmoothRiemannianMetric I M) (α : M)
    {u_h : H1Compl (I := I) (M := M) g}
    (hu_h : u_h ∈ Iterated.laplacianDomainPow (I := I) (M := M) g 2)
    (i l : Fin (Module.finrank ℝ E)) :
    chosenSecondPartialChartPushedU (I := I) (M := M) g α u_h i l =ᵐ[
        (volume : Measure EuclN).restrict
          (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α)]
      chosenSecondPartialChartPushedU (I := I) (M := M) g α u_h l i := by
  have h_mem : DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp
      (d := Module.finrank ℝ E) 2 2
      (DifferentialGeometry.Analysis.Sobolev.Chart.chartPushed
        (I := I) (M := M) (chartAtlasPOU I M) α
        ((LaplacianDomain.H1ComplToLp (I := I) (M := M) g u_h :
          Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) : M → ℝ))
      (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α) :=
    laplacianDomainPow_two_chartPushed_memWkp_two_two
      (I := I) (M := M) g α hu_h
  exact DifferentialGeometry.Analysis.Sobolev.Euclidean.chosenWeakPartialOrZero_comm
    (d := Module.finrank ℝ E) (p := 2) (by norm_num)
    (DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid_isOpen
      (I := I) (M := M) α) h_mem i l

noncomputable def derivedUChart
    (g : SmoothRiemannianMetric I M) (α : M)
    (l : Fin (Module.finrank ℝ E))
    {u_h : H1Compl (I := I) (M := M) g}
    (hu_h : u_h ∈ Iterated.laplacianDomainPow (I := I) (M := M) g 2) : EuclN → ℝ :=
  (chartBilinearH1ComplDataOfLaplacianDomain (I := I) (M := M) g α
    (Iterated.laplacianDomainPow_succ_subset_laplacianDomain
      (I := I) (M := M) g 1 hu_h)).weakPartial l

noncomputable def derivedFChart
    (g : SmoothRiemannianMetric I M) (α : M)
    (l : Fin (Module.finrank ℝ E))
    {u_h : H1Compl (I := I) (M := M) g}
    (hu_h : u_h ∈ Iterated.laplacianDomainPow (I := I) (M := M) g 2) : EuclN → ℝ :=
  diffChartForcing (I := I) (M := M) g α l hu_h

noncomputable def derivedWeakPartial
    (g : SmoothRiemannianMetric I M) (α : M)
    (l : Fin (Module.finrank ℝ E))
    {u_h : H1Compl (I := I) (M := M) g}
    (i : Fin (Module.finrank ℝ E)) : EuclN → ℝ :=
  chosenSecondPartialChartPushedU (I := I) (M := M) g α u_h i l

lemma derived_weak_partial_isWeakPartial
    (g : SmoothRiemannianMetric I M) (α : M)
    (l : Fin (Module.finrank ℝ E))
    {u_h : H1Compl (I := I) (M := M) g}
    (hu_h : u_h ∈ Iterated.laplacianDomainPow (I := I) (M := M) g 2)
    (i : Fin (Module.finrank ℝ E)) :
    DeGiorgi.HasWeakPartialDeriv (d := Module.finrank ℝ E) i
      (derivedWeakPartial (I := I) (M := M) (u_h := u_h) g α l i)
      (derivedUChart (I := I) (M := M) g α l hu_h)
      (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α) := by
  classical
  unfold derivedWeakPartial derivedUChart
  have h_swap_ae := chosenSecondPartialChartPushedU_swap_ae
    (I := I) (M := M) g α hu_h i l
  have h_base_eq := chartBilinearH1ComplData_of_laplacianDomain_weak_partial_def
    (I := I) (M := M) g α
    (Iterated.laplacianDomainPow_succ_subset_laplacianDomain (I := I) (M := M) g 1 hu_h) l
  rw [h_base_eq]
  have h_bridge :=
    hasWeakPartialDeriv_chosenSecond_of_chartPushedWeakPartialLp
      (I := I) (M := M) g α hu_h l i
  intro φ hφ_smooth hφ_cs hφ_support
  have h_id_bridge := h_bridge φ hφ_smooth hφ_cs hφ_support
  have h_ae_integrand : (fun y : EuclN =>
        chosenSecondPartialChartPushedU (I := I) (M := M) g α u_h l i y * φ y) =ᵐ[
        (volume : Measure EuclN).restrict
          (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α)]
      (fun y : EuclN =>
        chosenSecondPartialChartPushedU (I := I) (M := M) g α u_h i l y * φ y) := by
    filter_upwards [h_swap_ae.symm] with y hy
    rw [hy]
  have h_integral_eq :
      ∫ y in Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α,
        chosenSecondPartialChartPushedU (I := I) (M := M) g α u_h l i y * φ y
        ∂(volume : Measure EuclN) =
      ∫ y in Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α,
        chosenSecondPartialChartPushedU (I := I) (M := M) g α u_h i l y * φ y
        ∂(volume : Measure EuclN) :=
    MeasureTheory.integral_congr_ae h_ae_integrand
  rw [h_integral_eq] at h_id_bridge
  exact h_id_bridge

omit [SigmaCompactSpace M] [NeZero (Module.finrank ℝ E)] in
lemma derived_u_chart_memLp_weighted
    (g : SmoothRiemannianMetric I M) (α : M)
    (l : Fin (Module.finrank ℝ E))
    {u_h : H1Compl (I := I) (M := M) g}
    (hu_h : u_h ∈ Iterated.laplacianDomainPow (I := I) (M := M) g 2) :
    MemLp (derivedUChart (I := I) (M := M) g α l hu_h) 2
      ((chartPulledWeightedMeasure (I := I) g α).restrict
        (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α)) := by
  unfold derivedUChart
  rw [chartBilinearH1ComplData_of_laplacianDomain_weak_partial_def
    (I := I) (M := M) g α
    (Iterated.laplacianDomainPow_succ_subset_laplacianDomain
      (I := I) (M := M) g 1 hu_h) l]
  exact Lp.memLp _

lemma derived_f_chart_memLp_weighted
    (g : SmoothRiemannianMetric I M) (α : M)
    (l : Fin (Module.finrank ℝ E))
    {u_h : H1Compl (I := I) (M := M) g}
    (hu_h : u_h ∈ Iterated.laplacianDomainPow (I := I) (M := M) g 2) :
    MemLp (derivedFChart (I := I) (M := M) g α l hu_h) 2
      ((chartPulledWeightedMeasure (I := I) g α).restrict
        (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α)) := by
  unfold derivedFChart
  exact diffChartForcing_memLp_two_weighted (I := I) (M := M)
    (g := g) (α := α) (l := l) (u_h := u_h) (hu_h := hu_h)

lemma derived_weak_partial_locally_memLp
    (g : SmoothRiemannianMetric I M) (α : M)
    (l : Fin (Module.finrank ℝ E))
    {u_h : H1Compl (I := I) (M := M) g}
    (hu_h : u_h ∈ Iterated.laplacianDomainPow (I := I) (M := M) g 2)
    (i : Fin (Module.finrank ℝ E))
    {K : Set EuclN} (hK_compact : IsCompact K)
    (hK_in : K ⊆ Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α) :
    MemLp (derivedWeakPartial (I := I) (M := M) (u_h := u_h) g α l i) 2
      ((volume : Measure EuclN).restrict K) := by
  unfold derivedWeakPartial
  exact chosenSecondPartialChartPushedU_locally_memLp
    (I := I) (M := M) g α hu_h i l hK_compact hK_in

noncomputable def derivedChartBilinearH1ComplData
    (g : SmoothRiemannianMetric I M) (α : M)
    (l : Fin (Module.finrank ℝ E))
    {u_h : H1Compl (I := I) (M := M) g}
    (hu_h : u_h ∈ Iterated.laplacianDomainPow (I := I) (M := M) g 2)
    (h_var_id :
      ∀ ψ : EuclN → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
        tsupport ψ ⊆ Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α →
        (∫ y in Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α,
          (∑ i : Fin (Module.finrank ℝ E),
            ∑ j : Fin (Module.finrank ℝ E),
              weightedInvGramOnEuclid (I := I) g α i j y *
                derivedWeakPartial (I := I) (M := M) (u_h := u_h) g α l i y *
                (fderiv ℝ ψ y) (EuclideanSpace.single j 1))
          ∂(volume : Measure EuclN)) +
        (∫ y in Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α,
          densityOnEuclid (I := I) g α y *
            derivedUChart (I := I) (M := M) g α l hu_h y * ψ y
          ∂(volume : Measure EuclN)) =
        ∫ y in Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α,
          densityOnEuclid (I := I) g α y *
            derivedFChart (I := I) (M := M) g α l hu_h y * ψ y
          ∂(volume : Measure EuclN)) :
    ChartBilinearH1ComplData (I := I) (M := M) g α where
  uChart := derivedUChart (I := I) (M := M) g α l hu_h
  fChart := derivedFChart (I := I) (M := M) g α l hu_h
  weakPartial := derivedWeakPartial (I := I) (M := M) (u_h := u_h) g α l
  u_chart_memLp_weighted :=
    derived_u_chart_memLp_weighted (I := I) (M := M) g α l hu_h
  f_chart_memLp_weighted :=
    derived_f_chart_memLp_weighted (I := I) (M := M) g α l hu_h
  weak_partial_locally_memLp := fun i _K hK_compact hK_in =>
    derived_weak_partial_locally_memLp (I := I) (M := M) g α l hu_h i
      hK_compact hK_in
  weak_partial_isWeakPartial := fun i =>
    derived_weak_partial_isWeakPartial (I := I) (M := M) g α l hu_h i
  variational_identity := h_var_id




end DifferentialGeometry.Analysis.Elliptic.Regularity.DiffChart.Differentiated

end
