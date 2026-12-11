module

public import DifferentialGeometry.Analysis.Elliptic.MetricExtension
public import DifferentialGeometry.Analysis.Integration.Lp.ContinuousOn
public import DifferentialGeometry.Analysis.Integration.Measure.VolumeDensityFamily

public section

noncomputable section

set_option autoImplicit false

open Bundle Manifold MeasureTheory Set
open scoped ContDiff ENNReal InnerProductSpace Manifold Topology

namespace DifferentialGeometry.Analysis.Parabolic.Dirichlet

open DifferentialGeometry.Analysis.Multilinear.Coordinates
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.Integration.Measure.Family

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]


omit [IsManifold I ∞ M] in
private theorem chartInverse_prod_continuousOn {Z : Type*} [TopologicalSpace Z] (α : M) (J : Set Z) :
    ContinuousOn
      (fun p : Z × (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) =>
        (p.1, (extChartAt I α).symm ((toEuclidean (E := E)).symm p.2)))
      (J ×ˢ Elliptic.chartTargetEuclid (I := I) α) := by
  apply continuous_fst.continuousOn.prodMk
  apply (continuousOn_extChartAt_symm (I := I) α).comp
    ((toEuclidean (E := E)).symm.continuous.comp continuous_snd).continuousOn
  intro p hp
  exact Elliptic.toEuclidean_symm_mem_target hp.2

private theorem chartInverse_prod_mapsTo_baseSet {Z : Type*} (α : M) (J : Set Z) :
    MapsTo
      (fun p : Z × (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) =>
        (p.1, (extChartAt I α).symm ((toEuclidean (E := E)).symm p.2)))
      (J ×ˢ Elliptic.chartTargetEuclid (I := I) α)
      (J ×ˢ (trivializationAt E (TangentSpace I) α).baseSet) := by
  intro p hp
  refine ⟨hp.1, ?_⟩
  rw [trivializationAt_baseSet_eq_chartAt_source,
    ← extChartAt_source_eq_chartAt_source (I := I)]
  exact (extChartAt I α).map_target (Elliptic.toEuclidean_symm_mem_target hp.2)

theorem densityOnEuclid_family_continuousOn
    {D : TimeInterval.RealTimeInterval} {G : DifferentialGeometry.Geometry.Metric.Family.MetricConnectionFamilyOn (I := I) (M := M) D}
    (hG : DifferentialGeometry.Geometry.Metric.Family.MetricFamilySmoothOn (I := I) (M := M) D G.metric) {J : Set ℝ} (hJ : J ⊆ D.regular)
    (α : M) :
    ContinuousOn (fun p : ℝ × (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) => Elliptic.densityOnEuclid (I := I) (G.metric p.1) α p.2)
      (J ×ˢ Elliptic.chartTargetEuclid (I := I) α) := by
  have hd : ContinuousOn (fun p : ℝ × M => Integration.Measure.Chart.chartDensity (I := I) (G.metric p.1) α p.2)
      (J ×ˢ (trivializationAt E (TangentSpace I) α).baseSet) :=
    (Integration.Measure.chartDensity_family_contMDiffOn (I := I) G.metric α
      (hG.chartGramMatrix_contDiffOn (I := I) hJ α)).continuousOn
  have hc := hd.comp (chartInverse_prod_continuousOn (I := I) α J)
    (chartInverse_prod_mapsTo_baseSet (I := I) α J)
  exact hc

theorem gramOnEuclid_family_continuousOn
    {D : TimeInterval.RealTimeInterval} {G : DifferentialGeometry.Geometry.Metric.Family.MetricConnectionFamilyOn (I := I) (M := M) D}
    (hG : DifferentialGeometry.Geometry.Metric.Family.MetricFamilySmoothOn (I := I) (M := M) D G.metric) {J : Set ℝ} (hJ : J ⊆ D.regular)
    (α : M) (i j : Fin (Module.finrank ℝ E)) :
    ContinuousOn (fun p : ℝ × (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) => Elliptic.gramOnEuclid (I := I) (G.metric p.1) α i j p.2)
      (J ×ˢ Elliptic.chartTargetEuclid (I := I) α) := by
  have hg := hG.chartGramMatrix_continuousOn (I := I) hJ α i j
  have hc := hg.comp (chartInverse_prod_continuousOn (I := I) α J)
    (chartInverse_prod_mapsTo_baseSet (I := I) α J)
  exact hc

theorem invGramOnEuclid_family_continuousOn
    {D : TimeInterval.RealTimeInterval} {G : DifferentialGeometry.Geometry.Metric.Family.MetricConnectionFamilyOn (I := I) (M := M) D}
    (hG : DifferentialGeometry.Geometry.Metric.Family.MetricFamilySmoothOn (I := I) (M := M) D G.metric) {J : Set ℝ} (hJ : J ⊆ D.regular)
    (α : M) (i j : Fin (Module.finrank ℝ E)) :
    ContinuousOn (fun p : ℝ × (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) => Elliptic.invGramOnEuclid (I := I) (G.metric p.1) α i j p.2)
      (J ×ˢ Elliptic.chartTargetEuclid (I := I) α) := by
  let A := fun p : ℝ × (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) =>
    DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) (G.metric p.1) α
      ((extChartAt I α).symm ((toEuclidean (E := E)).symm p.2))
  have hA : ContinuousOn A (J ×ˢ Elliptic.chartTargetEuclid (I := I) α) := by
    apply continuousOn_pi.mpr
    intro i
    apply continuousOn_pi.mpr
    intro j
    exact gramOnEuclid_family_continuousOn hG hJ α i j
  intro p hp
  have hdet : (A p).det ≠ 0 := ne_of_gt
    (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix_det_pos (G.metric p.1) α
      ((chartInverse_prod_mapsTo_baseSet (I := I) α J) hp).2)
  have hinv : ContinuousAt Ring.inverse (A p).det := by
    simpa only [Ring.inverse_eq_inv'] using continuousAt_inv₀ hdet
  have hc := (continuousAt_matrix_inv (A p) hinv).comp_continuousWithinAt (hA p hp)
  exact (continuous_apply j).continuousAt.comp_continuousWithinAt
    ((continuous_apply i).continuousAt.comp_continuousWithinAt hc)

theorem exists_uniform_inv_gram_quadratic_lower_bound
    {D : TimeInterval.RealTimeInterval} {G : DifferentialGeometry.Geometry.Metric.Family.MetricConnectionFamilyOn (I := I) (M := M) D}
    (hG : DifferentialGeometry.Geometry.Metric.Family.MetricFamilySmoothOn (I := I) (M := M) D G.metric)
    {J : Set ℝ} (hJc : IsCompact J) (hJ : J ⊆ D.regular) (α : M)
    {K : Set (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))} (hKc : IsCompact K) (hKs : K ⊆ Elliptic.chartTargetEuclid (I := I) α) :
    ∃ c : ℝ, 0 < c ∧ ∀ t ∈ J, ∀ y ∈ K, ∀ ξ : (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))),
      c * ‖ξ‖ ^ 2 ≤
        ⟪ξ, DeGiorgi.matMulE (Matrix.of (fun i j : Fin (Module.finrank ℝ E) =>
          Elliptic.invGramOnEuclid (I := I) (G.metric t) α i j y)) ξ⟫_ℝ := by
  obtain ⟨c, hc, hbound⟩ := Schauder.exists_uniform_matrix_quadratic_lower_bound (hJc.prod hKc)
    (fun p : ℝ × (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) => Matrix.of (fun i j : Fin (Module.finrank ℝ E) =>
      Elliptic.invGramOnEuclid (I := I) (G.metric p.1) α i j p.2))
    (fun i j => (invGramOnEuclid_family_continuousOn hG hJ α i j).mono
      (_root_.Set.prod_mono Subset.rfl hKs))
    (fun p hp => Elliptic.invGramOnEuclid_posDef (I := I) (G.metric p.1) α (hKs hp.2))
  refine ⟨c, hc, ?_⟩
  intro t ht y hy ξ
  change c * ‖ξ‖ ^ 2 ≤ (DeGiorgi.matMulE _ ξ).ofLp ⬝ᵥ star ξ.ofLp
  rw [DeGiorgi.matMulE_ofLp, dotProduct_comm]
  exact hbound (t, y) ⟨ht, hy⟩ ξ

theorem exists_uniform_weighted_inv_gram_quadratic_lower_bound
    {D : TimeInterval.RealTimeInterval} {G : DifferentialGeometry.Geometry.Metric.Family.MetricConnectionFamilyOn (I := I) (M := M) D}
    (hG : DifferentialGeometry.Geometry.Metric.Family.MetricFamilySmoothOn (I := I) (M := M) D G.metric)
    {J : Set ℝ} (hJc : IsCompact J) (hJ : J ⊆ D.regular) (α : M)
    {K : Set (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))} (hKc : IsCompact K) (hKs : K ⊆ Elliptic.chartTargetEuclid (I := I) α) :
    ∃ c : ℝ, 0 < c ∧ ∀ t ∈ J, ∀ y ∈ K, ∀ ξ : (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))),
      c * ‖ξ‖ ^ 2 ≤
        ⟪ξ, DeGiorgi.matMulE (Matrix.of (fun i j : Fin (Module.finrank ℝ E) =>
          Elliptic.weightedInvGramOnEuclid (I := I) (G.metric t) α i j y)) ξ⟫_ℝ := by
  obtain ⟨c, hc, hbound⟩ := Schauder.exists_uniform_matrix_quadratic_lower_bound (hJc.prod hKc)
    (fun p : ℝ × (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) => Matrix.of (fun i j : Fin (Module.finrank ℝ E) =>
      Elliptic.weightedInvGramOnEuclid (I := I) (G.metric p.1) α i j p.2))
    (fun i j => ((densityOnEuclid_family_continuousOn hG hJ α).mul
      (invGramOnEuclid_family_continuousOn hG hJ α i j)).mono (_root_.Set.prod_mono Subset.rfl hKs))
    (fun p hp => Elliptic.weightedInvGramOnEuclid_posDef (I := I) (G.metric p.1) α (hKs hp.2))
  refine ⟨c, hc, ?_⟩
  intro t ht y hy ξ
  change c * ‖ξ‖ ^ 2 ≤ (DeGiorgi.matMulE _ ξ).ofLp ⬝ᵥ star ξ.ofLp
  rw [DeGiorgi.matMulE_ofLp, dotProduct_comm]
  exact hbound (t, y) ⟨ht, hy⟩ ξ

theorem chartCoeff_family_continuousOn
    {Z : Type*} [TopologicalSpace Z]
    (X : Z → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) {J : Set Z} (α : M)
    (hX : ContinuousOn (fun p : Z × M => TotalSpace.mk' E p.2 (X p.1 p.2))
      (J ×ˢ (trivializationAt E (TangentSpace I) α).baseSet))
    (i : Fin (Module.finrank ℝ E)) :
    ContinuousOn (fun p : Z × M => chartCoeff (I := I) α (X p.1) i p.2)
      (J ×ˢ (trivializationAt E (TangentSpace I) α).baseSet) := by
  let e := trivializationAt E (TangentSpace I : M → Type _) α
  have hc : ContinuousOn (fun p : Z × M =>
      (e (TotalSpace.mk' E p.2 (X p.1 p.2))).2) (J ×ˢ e.baseSet) := by
    apply continuous_snd.comp_continuousOn
    apply e.continuousOn.comp hX
    intro p hp
    exact e.mem_source.mpr hp.2
  let L := ((chartModelBasis E).coord i).toContinuousLinearMap
  have hcomp := L.continuous.comp_continuousOn hc
  refine hcomp.congr ?_
  intro p _
  change (chartModelBasis E).repr ((e (TotalSpace.mk' E p.2 (X p.1 p.2))).2) i =
    (chartModelBasis E).coord i ((e (TotalSpace.mk' E p.2 (X p.1 p.2))).2)
  rw [Module.Basis.coord_apply]

theorem chartCoeffOnE_comp_toEuclidean_symm_family_continuousOn
    {Z : Type*} [TopologicalSpace Z]
    (X : Z → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) {J : Set Z} (α : M)
    (hX : ContinuousOn (fun p : Z × M => TotalSpace.mk' E p.2 (X p.1 p.2))
      (J ×ˢ (trivializationAt E (TangentSpace I) α).baseSet)) (i : Fin (Module.finrank ℝ E)) :
    ContinuousOn (fun p : Z × (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) =>
      chartCoeffOnE (I := I) α (X p.1) i ((toEuclidean (E := E)).symm p.2))
      (J ×ˢ Elliptic.chartTargetEuclid (I := I) α) := by
  have hc := chartCoeff_family_continuousOn (I := I) X α
    hX i
  have hcomp := hc.comp (chartInverse_prod_continuousOn (I := I) α J)
    (chartInverse_prod_mapsTo_baseSet (I := I) α J)
  exact hcomp

theorem traceTimeDerivMetric_comp_chartInverse_continuousOn
    {D : TimeInterval.RealTimeInterval} {G : DifferentialGeometry.Geometry.Metric.Family.MetricConnectionFamilyOn (I := I) (M := M) D}
    (hG : DifferentialGeometry.Geometry.Metric.Family.MetricFamilySmoothOn (I := I) (M := M) D G.metric) {J : Set ℝ} (hJ : J ⊆ D.regular)
    (α : M) :
    ContinuousOn (fun p : ℝ × (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) =>
      traceTimeDerivMetric (I := I) G.metric p.1
        ((extChartAt I α).symm ((toEuclidean (E := E)).symm p.2)))
      (J ×ˢ Elliptic.chartTargetEuclid (I := I) α) := by
  apply (continuousOn_traceTimeDerivMetric_of_chartGram_contMDiffOn
    D.regular_isOpen (fun β i j => hG.chartGramMatrix_contDiffOn (I := I) Subset.rfl β i j)).comp
    (chartInverse_prod_continuousOn (I := I) α J)
  intro p hp
  exact ⟨hJ hp.1, mem_univ _⟩

theorem densityOnEuclid_family_memLp_top
    {D : TimeInterval.RealTimeInterval} {G : DifferentialGeometry.Geometry.Metric.Family.MetricConnectionFamilyOn (I := I) (M := M) D}
    (hG : DifferentialGeometry.Geometry.Metric.Family.MetricFamilySmoothOn (I := I) (M := M) D G.metric)
    {J : Set ℝ} (hJc : IsCompact J) (hJ : J ⊆ D.regular) (α : M)
    {Ω : Set (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))} (hΩm : MeasurableSet Ω) (hΩc : IsCompact (closure Ω))
    (hΩs : closure Ω ⊆ Elliptic.chartTargetEuclid (I := I) α) (μ : Measure (ℝ × (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))))) :
    MemLp (fun p : ℝ × (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) => Elliptic.densityOnEuclid (I := I) (G.metric p.1) α p.2) ∞
      (μ.restrict (J ×ˢ Ω)) := by
  exact (densityOnEuclid_family_continuousOn hG hJ α).mono
    (_root_.Set.prod_mono Subset.rfl hΩs) |>.memLp_top_of_subset_isCompact
      (hJc.prod hΩc) (hJc.measurableSet.prod hΩm)
      (_root_.Set.prod_mono Subset.rfl subset_closure)

theorem invGramOnEuclid_family_memLp_top
    {D : TimeInterval.RealTimeInterval} {G : DifferentialGeometry.Geometry.Metric.Family.MetricConnectionFamilyOn (I := I) (M := M) D}
    (hG : DifferentialGeometry.Geometry.Metric.Family.MetricFamilySmoothOn (I := I) (M := M) D G.metric)
    {J : Set ℝ} (hJc : IsCompact J) (hJ : J ⊆ D.regular) (α : M)
    {Ω : Set (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))} (hΩm : MeasurableSet Ω) (hΩc : IsCompact (closure Ω))
    (hΩs : closure Ω ⊆ Elliptic.chartTargetEuclid (I := I) α) (i j : Fin (Module.finrank ℝ E)) (μ : Measure (ℝ × (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))))) :
    MemLp (fun p : ℝ × (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) => Elliptic.invGramOnEuclid (I := I) (G.metric p.1) α i j p.2) ∞
      (μ.restrict (J ×ˢ Ω)) := by
  exact (invGramOnEuclid_family_continuousOn hG hJ α i j).mono
    (_root_.Set.prod_mono Subset.rfl hΩs) |>.memLp_top_of_subset_isCompact
      (hJc.prod hΩc) (hJc.measurableSet.prod hΩm)
      (_root_.Set.prod_mono Subset.rfl subset_closure)

theorem weightedInvGramOnEuclid_family_memLp_top
    {D : TimeInterval.RealTimeInterval} {G : DifferentialGeometry.Geometry.Metric.Family.MetricConnectionFamilyOn (I := I) (M := M) D}
    (hG : DifferentialGeometry.Geometry.Metric.Family.MetricFamilySmoothOn (I := I) (M := M) D G.metric)
    {J : Set ℝ} (hJc : IsCompact J) (hJ : J ⊆ D.regular) (α : M)
    {Ω : Set (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))} (hΩm : MeasurableSet Ω) (hΩc : IsCompact (closure Ω))
    (hΩs : closure Ω ⊆ Elliptic.chartTargetEuclid (I := I) α) (i j : Fin (Module.finrank ℝ E)) (μ : Measure (ℝ × (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))))) :
    MemLp (fun p : ℝ × (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) => Elliptic.weightedInvGramOnEuclid (I := I) (G.metric p.1) α i j p.2) ∞
      (μ.restrict (J ×ˢ Ω)) := by
  exact MemLp.fun_mul (p := ∞) (q := ∞) (r := ∞)
    (densityOnEuclid_family_memLp_top hG hJc hJ α hΩm hΩc hΩs μ)
    (invGramOnEuclid_family_memLp_top hG hJc hJ α hΩm hΩc hΩs i j μ)

theorem chartCoeffOnE_comp_toEuclidean_symm_family_memLp_top
    {Z : Type*} [TopologicalSpace Z] [MeasurableSpace Z] [OpensMeasurableSpace Z]
    (X : Z → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    {J : Set Z} (hJc : IsCompact J) (hJm : MeasurableSet J) (α : M)
    (hX : ContinuousOn (fun p : Z × M => TotalSpace.mk' E p.2 (X p.1 p.2))
      (J ×ˢ (trivializationAt E (TangentSpace I) α).baseSet))
    {Ω : Set (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))} (hΩm : MeasurableSet Ω) (hΩc : IsCompact (closure Ω))
    (hΩs : closure Ω ⊆ Elliptic.chartTargetEuclid (I := I) α)
    (i : Fin (Module.finrank ℝ E)) (μ : Measure (Z × (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))))) :
    MemLp (fun p : Z × (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) =>
      chartCoeffOnE (I := I) α (X p.1) i ((toEuclidean (E := E)).symm p.2)) ∞
      (μ.restrict (J ×ˢ Ω)) := by
  exact (chartCoeffOnE_comp_toEuclidean_symm_family_continuousOn X α hX i).mono
    (_root_.Set.prod_mono Subset.rfl hΩs) |>.memLp_top_of_subset_isCompact
      (hJc.prod hΩc) (hJm.prod hΩm)
      (_root_.Set.prod_mono Subset.rfl subset_closure)

theorem traceTimeDerivMetric_comp_chartInverse_memLp_top
    {D : TimeInterval.RealTimeInterval} {G : DifferentialGeometry.Geometry.Metric.Family.MetricConnectionFamilyOn (I := I) (M := M) D}
    (hG : DifferentialGeometry.Geometry.Metric.Family.MetricFamilySmoothOn (I := I) (M := M) D G.metric)
    {J : Set ℝ} (hJc : IsCompact J) (hJ : J ⊆ D.regular) (α : M)
    {Ω : Set (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))} (hΩm : MeasurableSet Ω) (hΩc : IsCompact (closure Ω))
    (hΩs : closure Ω ⊆ Elliptic.chartTargetEuclid (I := I) α) (μ : Measure (ℝ × (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))))) :
    MemLp (fun p : ℝ × (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) =>
      traceTimeDerivMetric (I := I) G.metric p.1
        ((extChartAt I α).symm ((toEuclidean (E := E)).symm p.2))) ∞
      (μ.restrict (J ×ˢ Ω)) := by
  exact (traceTimeDerivMetric_comp_chartInverse_continuousOn hG hJ α).mono
    (_root_.Set.prod_mono Subset.rfl hΩs) |>.memLp_top_of_subset_isCompact
      (hJc.prod hΩc) (hJc.measurableSet.prod hΩm)
      (_root_.Set.prod_mono Subset.rfl subset_closure)

end DifferentialGeometry.Analysis.Parabolic.Dirichlet
