module

public import DifferentialGeometry.Analysis.Elliptic.Regularity.Iterated.Defs
public import DifferentialGeometry.Analysis.Elliptic.Regularity.LaplacianDomain.Chart.LocalRegularity

@[expose] public section

section

noncomputable section

open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold Topology ContDiff ENNReal BigOperators
  RealInnerProductSpace InnerProductSpace

namespace DifferentialGeometry.Analysis.Elliptic.Regularity.Iterated.Bootstrap



variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Sobolev.Chart

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

local notation "EuclN" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

variable [I.Boundaryless] [T2Space M] [CompactSpace M]

open DifferentialGeometry.Analysis.Elliptic.Regularity.H1Compl
open DifferentialGeometry.Analysis.Elliptic.Regularity.ChartBilinear

omit [NeZero (Module.finrank ℝ E)] in
private lemma chartPushed_lp_class_locally_memLp_volume
    (g : SmoothRiemannianMetric I M) (α : M)
    (u_lp : Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g))
    {K : Set EuclN} (hK_compact : IsCompact K)
    (hK_in : K ⊆ Chart.chartTargetEuclid (I := I) (M := M) α) :
    MemLp
      (chartPushed (I := I) (M := M)
        (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I M) α
        ((u_lp : M → ℝ))) 2
      ((volume : Measure EuclN).restrict K) := by
  classical
  have h_lp_meas : Measurable ((u_lp : M → ℝ)) :=
    (Lp.stronglyMeasurable u_lp).measurable
  have h_lp_memLp_global : MemLp ((u_lp : M → ℝ)) 2
      (riemannianVolumeMeasure (I := I) (M := M) g) := Lp.memLp u_lp
  have h_memLp_w := chartPushed_memLp_chartPulledWeightedMeasure_restrict_of_memLp
    (I := I) (M := M) g α h_lp_meas h_lp_memLp_global
  exact memLp_volume_restrict_of_memLp_chartPulledWeightedMeasure
    h_memLp_w hK_compact hK_compact.isClosed.measurableSet hK_in

omit [NeZero (Module.finrank ℝ E)] in
theorem memWkpChart_zero_of_lp
    (g : SmoothRiemannianMetric I M)
    (u_lp : Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) :
    MemWkpChart (I := I) (M := M) 0 2 ((u_lp : M → ℝ)) := by
  intro α
  rw [DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp_zero]
  set K : Set EuclN := Approximation.Density.chartImagePOUTsupport (I := I) (M := M) α with hK_def
  have hK_compact : IsCompact K :=
    Approximation.Density.chartImagePOUTsupport_isCompact (I := I) (M := M) α
  have hK_in_target : K ⊆ Chart.chartTargetEuclid (I := I) (M := M) α :=
    Approximation.Density.chartImagePOUTsupport_subset_target (I := I) (M := M) α
  have h_memLp_K : MemLp
      (chartPushed (I := I) (M := M)
        (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I M) α
        ((u_lp : M → ℝ))) 2
      ((volume : Measure EuclN).restrict K) :=
    chartPushed_lp_class_locally_memLp_volume (I := I) (M := M) g α u_lp
      hK_compact hK_in_target
  set f : EuclN → ℝ := chartPushed (I := I) (M := M)
    (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I M) α ((u_lp : M → ℝ))
    with hf_def
  have hK_meas : MeasurableSet K := hK_compact.isClosed.measurableSet
  have h_chart_meas : MeasurableSet
      (Chart.chartTargetEuclid (I := I) (M := M) α) :=
    DifferentialGeometry.Analysis.Integration.Measure.Chart.chartTargetEuclid_measurableSet
      (I := I) (M := M) α
  have h_zero_off : ∀ y ∈ Chart.chartTargetEuclid (I := I) (M := M) α, y ∉ K → f y = 0 :=
    fun y hy hy_off => Approximation.Density.chartPushed_eq_zero_off_chartImagePOUTsupport
      (I := I) (M := M) α ((u_lp : M → ℝ)) hy hy_off
  have h_pointwise_eq : ∀ y ∈ Chart.chartTargetEuclid (I := I) (M := M) α,
      f y = Set.indicator K f y := by
    intro y hy
    by_cases hyK : y ∈ K
    · rw [Set.indicator_of_mem hyK]
    · rw [Set.indicator_of_notMem hyK, h_zero_off y hy hyK]
  have h_ind_memLp_global : MemLp (Set.indicator K f) 2 (volume : Measure EuclN) := by
    rw [MeasureTheory.memLp_indicator_iff_restrict hK_meas.nullMeasurableSet]
    exact h_memLp_K
  have h_ind_memLp_chartTarget : MemLp (Set.indicator K f) 2
      ((volume : Measure EuclN).restrict
        (Chart.chartTargetEuclid (I := I) (M := M) α)) :=
    h_ind_memLp_global.restrict _
  have h_ae_eq : (fun y => f y) =ᵐ[(volume : Measure EuclN).restrict
      (Chart.chartTargetEuclid (I := I) (M := M) α)]
      (fun y => Set.indicator K f y) :=
    (MeasureTheory.ae_restrict_iff' h_chart_meas).mpr
      (Filter.Eventually.of_forall (fun y hy => h_pointwise_eq y hy))
  exact h_ind_memLp_chartTarget.ae_eq h_ae_eq.symm

omit [NeZero (Module.finrank ℝ E)] in
theorem iteratedH2Regularity_zero
    (g : SmoothRiemannianMetric I M)
    (u_h : H1Compl (I := I) (M := M) g) :
    DifferentialGeometry.Analysis.Sobolev.Chart.MemWkpChart
      (I := I) (M := M) 0 2
      ((LaplacianDomain.H1ComplToLp (I := I) (M := M) g u_h :
        Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) : M → ℝ) :=
  memWkpChart_zero_of_lp (I := I) (M := M) g
    (LaplacianDomain.H1ComplToLp (I := I) (M := M) g u_h)

theorem iteratedH2Regularity_one
    (g : SmoothRiemannianMetric I M)
    {u_h : H1Compl (I := I) (M := M) g}
    (hu_h : u_h ∈ laplacianDomainPow (I := I) (M := M) g 1) :
    DifferentialGeometry.Analysis.Sobolev.Chart.MemWkpChart
      (I := I) (M := M) 2 2
      ((LaplacianDomain.H1ComplToLp (I := I) (M := M) g u_h :
        Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) : M → ℝ) ∧
    DifferentialGeometry.Analysis.Sobolev.Chart.wkpNormChart
      (I := I) (M := M) 2 2
      ((LaplacianDomain.H1ComplToLp (I := I) (M := M) g u_h :
        Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) : M → ℝ) < ⊤ := by
  rw [laplacianDomainPow_one] at hu_h
  exact LaplacianDomain.Chart.laplacianDomain_memWkpChart_two
    (I := I) (M := M) g hu_h

theorem laplacianDomainPow_memWkpChart_two_k_le_one
    (g : SmoothRiemannianMetric I M)
    {k : ℕ} (hk : k ≤ 1)
    {u_h : H1Compl (I := I) (M := M) g}
    (hu_h : u_h ∈ laplacianDomainPow (I := I) (M := M) g k) :
    DifferentialGeometry.Analysis.Sobolev.Chart.MemWkpChart
      (I := I) (M := M) (2 * k) 2
      ((LaplacianDomain.H1ComplToLp (I := I) (M := M) g u_h :
        Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) : M → ℝ) := by
  interval_cases k
  · simpa using iteratedH2Regularity_zero (I := I) (M := M) g u_h
  · have h_one : 2 * 1 = 2 := by norm_num
    rw [h_one]
    exact (iteratedH2Regularity_one (I := I) (M := M) g hu_h).1



end DifferentialGeometry.Analysis.Elliptic.Regularity.Iterated.Bootstrap

end
end

noncomputable section

open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold Topology ContDiff ENNReal BigOperators
  RealInnerProductSpace InnerProductSpace

namespace DifferentialGeometry.Analysis.Elliptic.Regularity.Iterated.Bootstrap



variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Sobolev.Chart

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

variable [I.Boundaryless] [T2Space M] [CompactSpace M]

omit [NeZero (Module.finrank ℝ E)] in
theorem laplacianDomainPow_two_preimage_eq
    (g : SmoothRiemannianMetric I M)
    {u_h : H1Compl (I := I) (M := M) g}
    (hu_h : u_h ∈ laplacianDomainPow (I := I) (M := M) g 2) :
    ∃ w_h : H1Compl (I := I) (M := M) g,
      w_h ∈ Operator.laplacianDomain (I := I) (M := M) g ∧
      LaplacianDomain.H1ComplToLp (I := I) (M := M) g w_h =
        Operator.laplacianDomain.preimage (I := I) (M := M) g
          ⟨u_h, laplacianDomainPow_succ_subset_laplacianDomain
            (I := I) (M := M) g 1 hu_h⟩ := by
  rw [show (2 : ℕ) = 1 + 1 from rfl] at hu_h
  rw [laplacianDomainPow_succ_mem_iff] at hu_h
  obtain ⟨f, hf⟩ := hu_h
  rw [iteratedResolventL2_one] at hf
  refine ⟨Operator.resolvent (I := I) (M := M) g f, ?_, ?_⟩
  · rw [Operator.laplacianDomain_mem_iff]
    exact ⟨f, rfl⟩
  · have h_resolventL2_apply : Spectral.Scalar.resolventL2 (I := I) (M := M) g f =
        LaplacianDomain.H1ComplToLp (I := I) (M := M) g (Operator.resolvent (I := I) (M := M) g f) := by
      rfl
    apply Operator.resolvent_injective (I := I) (M := M) g
    rw [Operator.resolvent_laplacianDomain_preimage_eq]
    rw [← h_resolventL2_apply]
    exact hf.symm

theorem laplacianDomainPow_two_h2_plus_rhs_h2
    (g : SmoothRiemannianMetric I M)
    {u_h : H1Compl (I := I) (M := M) g}
    (hu_h : u_h ∈ laplacianDomainPow (I := I) (M := M) g 2) :
    (DifferentialGeometry.Analysis.Sobolev.Chart.MemWkpChart
        (I := I) (M := M) 2 2
        ((LaplacianDomain.H1ComplToLp (I := I) (M := M) g u_h :
          Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) : M → ℝ) ∧
      DifferentialGeometry.Analysis.Sobolev.Chart.wkpNormChart
        (I := I) (M := M) 2 2
        ((LaplacianDomain.H1ComplToLp (I := I) (M := M) g u_h :
          Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) : M → ℝ) < ⊤) ∧
    (DifferentialGeometry.Analysis.Sobolev.Chart.MemWkpChart
        (I := I) (M := M) 2 2
        ((Operator.laplacianDomain.preimage (I := I) (M := M) g
            ⟨u_h, laplacianDomainPow_succ_subset_laplacianDomain
              (I := I) (M := M) g 1 hu_h⟩ :
          Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) : M → ℝ) ∧
      DifferentialGeometry.Analysis.Sobolev.Chart.wkpNormChart
        (I := I) (M := M) 2 2
        ((Operator.laplacianDomain.preimage (I := I) (M := M) g
            ⟨u_h, laplacianDomainPow_succ_subset_laplacianDomain
              (I := I) (M := M) g 1 hu_h⟩ :
          Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) : M → ℝ) < ⊤) := by
  have hu_h_dom : u_h ∈ Operator.laplacianDomain (I := I) (M := M) g :=
    laplacianDomainPow_succ_subset_laplacianDomain (I := I) (M := M) g 1 hu_h
  have hu_h_in_pow_one : u_h ∈ laplacianDomainPow (I := I) (M := M) g 1 := by
    rw [laplacianDomainPow_one]; exact hu_h_dom
  have h_u_h2 := iteratedH2Regularity_one (I := I) (M := M) g hu_h_in_pow_one
  obtain ⟨w_h, hw_h_dom, hw_h_eq⟩ :=
    laplacianDomainPow_two_preimage_eq (I := I) (M := M) g hu_h
  have hw_h_in_pow_one : w_h ∈ laplacianDomainPow (I := I) (M := M) g 1 := by
    rw [laplacianDomainPow_one]; exact hw_h_dom
  have h_w_h2 := iteratedH2Regularity_one (I := I) (M := M) g hw_h_in_pow_one
  refine ⟨h_u_h2, ?_⟩
  rw [show (Operator.laplacianDomain.preimage (I := I) (M := M) g
        ⟨u_h, laplacianDomainPow_succ_subset_laplacianDomain
          (I := I) (M := M) g 1 hu_h⟩) =
      LaplacianDomain.H1ComplToLp (I := I) (M := M) g w_h from hw_h_eq.symm]
  exact h_w_h2

theorem laplacianDomainPow_two_iterated_h2
    (g : SmoothRiemannianMetric I M)
    {u_h : H1Compl (I := I) (M := M) g}
    (hu_h : u_h ∈ laplacianDomainPow (I := I) (M := M) g 2) :
    DifferentialGeometry.Analysis.Sobolev.Chart.MemWkpChart
      (I := I) (M := M) 2 2
      ((LaplacianDomain.H1ComplToLp (I := I) (M := M) g u_h :
        Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) : M → ℝ) ∧
    DifferentialGeometry.Analysis.Sobolev.Chart.MemWkpChart
      (I := I) (M := M) 2 2
      ((Operator.laplacianDomain.preimage (I := I) (M := M) g
          ⟨u_h, laplacianDomainPow_succ_subset_laplacianDomain
            (I := I) (M := M) g 1 hu_h⟩ :
        Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) : M → ℝ) := by
  have h := laplacianDomainPow_two_h2_plus_rhs_h2 (I := I) (M := M) g hu_h
  exact ⟨h.1.1, h.2.1⟩



end DifferentialGeometry.Analysis.Elliptic.Regularity.Iterated.Bootstrap

end
