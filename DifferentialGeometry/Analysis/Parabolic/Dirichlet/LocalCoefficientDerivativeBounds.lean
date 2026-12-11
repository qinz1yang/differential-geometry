module

public import DifferentialGeometry.Analysis.Integration.Lp.ContinuousOn
public import DifferentialGeometry.Analysis.Parabolic.Dirichlet.LocalCoefficientRegularity

public section

noncomputable section

open Bundle Manifold MeasureTheory Set
open scoped ContDiff ENNReal Manifold Topology

namespace DifferentialGeometry.Analysis.Parabolic.Dirichlet

open DifferentialGeometry.Geometry.Operator

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]


theorem densityOnEuclid_family_fderiv_contDiffOn
    {D : TimeInterval.RealTimeInterval} {G : DifferentialGeometry.Geometry.Metric.Family.MetricConnectionFamilyOn (I := I) (M := M) D}
    (hG : DifferentialGeometry.Geometry.Metric.Family.MetricFamilySmoothOn (I := I) (M := M) D G.metric)
    {J : Set ℝ} (hJ : J ⊆ D.regular) (α : M)
    {Ω : Set (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))} (hΩ : IsOpen Ω)
    (hΩs : Ω ⊆ Elliptic.chartTargetEuclid (I := I) α) :
    ContDiffOn ℝ ∞ (fun p : ℝ × (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) =>
      fderiv ℝ (Elliptic.densityOnEuclid (I := I) (G.metric p.1) α) p.2) (J ×ˢ Ω) := by
  exact (DifferentialGeometry.Analysis.spatialFDeriv_contDiffOn
    (G := fun t y => Elliptic.densityOnEuclid (I := I) (G.metric t) α y)
    D.regular_isOpen.uniqueDiffOn hΩ
    ((densityOnEuclid_family_contDiffOn hG Subset.rfl α).mono
      (_root_.Set.prod_mono Subset.rfl hΩs))).mono (_root_.Set.prod_mono hJ Subset.rfl)

theorem weightedInvGramOnEuclid_family_fderiv_fderiv_contDiffOn
    {D : TimeInterval.RealTimeInterval} {G : DifferentialGeometry.Geometry.Metric.Family.MetricConnectionFamilyOn (I := I) (M := M) D}
    (hG : DifferentialGeometry.Geometry.Metric.Family.MetricFamilySmoothOn (I := I) (M := M) D G.metric)
    {J : Set ℝ} (hJ : J ⊆ D.regular) (α : M)
    {Ω : Set (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))} (hΩ : IsOpen Ω)
    (hΩs : Ω ⊆ toEuclidean (E := E) '' interior (extChartAt I α).target)
    (i j : Fin (Module.finrank ℝ E)) (v : (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))) :
    ContDiffOn ℝ ∞ (fun p : ℝ × (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) =>
      fderiv ℝ (fun y =>
        fderiv ℝ (Elliptic.weightedInvGramOnEuclid (I := I) (G.metric p.1) α i j) y v) p.2)
      (J ×ˢ Ω) := by
  exact (DifferentialGeometry.Analysis.spatialFDeriv_contDiffOn
    (G := fun t y => fderiv ℝ (Elliptic.weightedInvGramOnEuclid (I := I) (G.metric t) α i j) y v)
    D.regular_isOpen.uniqueDiffOn hΩ
    ((weightedInvGramOnEuclid_family_fderiv_contDiffOn hG Subset.rfl α hΩ hΩs i j).clm_apply
      (contDiffOn_const (c := v)))).mono (_root_.Set.prod_mono hJ Subset.rfl)

theorem weightedInvGramOnEuclid_family_fderiv_fderiv_memLp_top
    {D : TimeInterval.RealTimeInterval} {G : DifferentialGeometry.Geometry.Metric.Family.MetricConnectionFamilyOn (I := I) (M := M) D}
    (hG : DifferentialGeometry.Geometry.Metric.Family.MetricFamilySmoothOn (I := I) (M := M) D G.metric)
    {J : Set ℝ} (hJc : IsCompact J) (hJ : J ⊆ D.regular) (α : M)
    {Ω : Set (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))} (hΩ : MeasurableSet Ω) (hΩc : IsCompact (closure Ω))
    (hΩs : closure Ω ⊆ toEuclidean (E := E) '' interior (extChartAt I α).target)
    (i j : Fin (Module.finrank ℝ E)) (v w : (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))) (μ : Measure (ℝ × (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))))) :
    MemLp (fun p : ℝ × (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) =>
      fderiv ℝ (fun y =>
        fderiv ℝ (Elliptic.weightedInvGramOnEuclid (I := I) (G.metric p.1) α i j) y v) p.2 w)
      ∞ (μ.restrict (J ×ˢ Ω)) := by
  let U := toEuclidean (E := E) '' interior (extChartAt I α).target
  have hU : IsOpen U := (toEuclidean (E := E)).isOpenMap _ isOpen_interior
  have hc := (weightedInvGramOnEuclid_family_fderiv_fderiv_contDiffOn hG hJ α hU Subset.rfl
    i j v).clm_apply (contDiffOn_const (c := w))
  exact (hc.continuousOn.mono (_root_.Set.prod_mono Subset.rfl hΩs)).memLp_top_of_subset_isCompact
    (hJc.prod hΩc) (hJc.measurableSet.prod hΩ) (_root_.Set.prod_mono Subset.rfl subset_closure)

theorem densityOnEuclid_family_fderiv_memLp_top
    {D : TimeInterval.RealTimeInterval} {G : DifferentialGeometry.Geometry.Metric.Family.MetricConnectionFamilyOn (I := I) (M := M) D}
    (hG : DifferentialGeometry.Geometry.Metric.Family.MetricFamilySmoothOn (I := I) (M := M) D G.metric)
    {J : Set ℝ} (hJc : IsCompact J) (hJ : J ⊆ D.regular) (α : M)
    {Ω : Set (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))} (hΩ : MeasurableSet Ω) (hΩc : IsCompact (closure Ω))
    (hΩs : closure Ω ⊆ toEuclidean (E := E) '' interior (extChartAt I α).target)
    (v : (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))) (μ : Measure (ℝ × (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))))) :
    MemLp (fun p : ℝ × (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) =>
      fderiv ℝ (Elliptic.densityOnEuclid (I := I) (G.metric p.1) α) p.2 v)
      ∞ (μ.restrict (J ×ˢ Ω)) := by
  let U := toEuclidean (E := E) '' interior (extChartAt I α).target
  have hU : IsOpen U := (toEuclidean (E := E)).isOpenMap _ isOpen_interior
  have hc := (densityOnEuclid_family_fderiv_contDiffOn hG hJ α hU
    (image_mono interior_subset)).clm_apply (contDiffOn_const (c := v))
  exact (hc.continuousOn.mono (_root_.Set.prod_mono Subset.rfl hΩs)).memLp_top_of_subset_isCompact
    (hJc.prod hΩc) (hJc.measurableSet.prod hΩ) (_root_.Set.prod_mono Subset.rfl subset_closure)

theorem densityOnEuclid_family_fderiv_fderiv_time_memLp_top
    {D : TimeInterval.RealTimeInterval} {G : DifferentialGeometry.Geometry.Metric.Family.MetricConnectionFamilyOn (I := I) (M := M) D}
    (hG : DifferentialGeometry.Geometry.Metric.Family.MetricFamilySmoothOn (I := I) (M := M) D G.metric)
    {J : Set ℝ} (hJc : IsCompact J) (hJ : J ⊆ D.regular) (α : M)
    {Ω : Set (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))} (hΩ : MeasurableSet Ω) (hΩc : IsCompact (closure Ω))
    (hΩs : closure Ω ⊆ toEuclidean (E := E) '' interior (extChartAt I α).target)
    (v : (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))) (μ : Measure (ℝ × (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))))) :
    MemLp (fun p : ℝ × (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) => fderiv ℝ
      (fun z : ℝ × (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) => fderiv ℝ
        (Elliptic.densityOnEuclid (I := I) (G.metric z.1) α) z.2 v) p (1, 0))
      ∞ (μ.restrict (J ×ˢ Ω)) := by
  let U := toEuclidean (E := E) '' interior (extChartAt I α).target
  have hU : IsOpen U := (toEuclidean (E := E)).isOpenMap _ isOpen_interior
  have hc := (densityOnEuclid_family_fderiv_contDiffOn hG Subset.rfl α hU
    (image_mono interior_subset)).clm_apply (contDiffOn_const (c := v))
  have hd := (hc.fderiv_of_isOpen (m := ∞) (D.regular_isOpen.prod hU) (by simp)).clm_apply
    (contDiffOn_const (c := ((1, 0) : ℝ × (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))))))
  exact (hd.continuousOn.mono (_root_.Set.prod_mono hJ hΩs)).memLp_top_of_subset_isCompact
    (hJc.prod hΩc) (hJc.measurableSet.prod hΩ) (_root_.Set.prod_mono Subset.rfl subset_closure)

theorem densityOnEuclid_mul_chartCoeffOnE_family_fderiv_memLp_top
    {D : TimeInterval.RealTimeInterval} {G : DifferentialGeometry.Geometry.Metric.Family.MetricConnectionFamilyOn (I := I) (M := M) D}
    (hG : DifferentialGeometry.Geometry.Metric.Family.MetricFamilySmoothOn (I := I) (M := M) D G.metric)
    {J : Set ℝ} (hJc : IsCompact J) (hJ : J ⊆ D.regular) (α : M)
    (X : ℝ → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hX : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E)) ∞
      (fun p : ℝ × M => TotalSpace.mk' E p.2 (X p.1 p.2))
      (D.regular ×ˢ (trivializationAt E (TangentSpace I) α).baseSet))
    {Ω : Set (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))} (hΩ : MeasurableSet Ω) (hΩc : IsCompact (closure Ω))
    (hΩs : closure Ω ⊆ toEuclidean (E := E) '' interior (extChartAt I α).target)
    (i : Fin (Module.finrank ℝ E)) (v : (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))) (μ : Measure (ℝ × (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))))) :
    MemLp (fun p : ℝ × (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) => fderiv ℝ (fun y =>
      Elliptic.densityOnEuclid (I := I) (G.metric p.1) α y *
        chartCoeffOnE (I := I) α (X p.1) i ((toEuclidean (E := E)).symm y)) p.2 v)
      ∞ (μ.restrict (J ×ˢ Ω)) := by
  let U := toEuclidean (E := E) '' interior (extChartAt I α).target
  have hU : IsOpen U := (toEuclidean (E := E)).isOpenMap _ isOpen_interior
  have hc := (densityOnEuclid_family_contDiffOn hG Subset.rfl α).mul
    (chartCoeffOnE_comp_toEuclidean_symm_family_contDiffOn X α hX i)
  have hd := (DifferentialGeometry.Analysis.spatialFDeriv_contDiffOn
    (G := fun t y => Elliptic.densityOnEuclid (I := I) (G.metric t) α y *
      chartCoeffOnE (I := I) α (X t) i ((toEuclidean (E := E)).symm y))
    D.regular_isOpen.uniqueDiffOn hU
    (hc.mono (_root_.Set.prod_mono Subset.rfl (image_mono interior_subset)))).clm_apply
      (contDiffOn_const (c := v))
  exact (hd.continuousOn.mono (_root_.Set.prod_mono hJ hΩs)).memLp_top_of_subset_isCompact
    (hJc.prod hΩc) (hJc.measurableSet.prod hΩ) (_root_.Set.prod_mono Subset.rfl subset_closure)

end DifferentialGeometry.Analysis.Parabolic.Dirichlet
