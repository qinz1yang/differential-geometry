module

public import DifferentialGeometry.Analysis.Elliptic.MetricExtension
public import DifferentialGeometry.Analysis.Integration.Measure.VolumeDensityFamily

public section

noncomputable section

open Bundle Manifold Set
open scoped ContDiff Manifold Topology

namespace DifferentialGeometry.Analysis.Parabolic.Dirichlet

open DifferentialGeometry.Analysis.Integration.Measure.Family
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Metric.Coordinates

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

local notation "EuclN" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

private theorem chartInverse_prod_contMDiffOn (α : M) (J : Set ℝ) :
    ContMDiffOn 𝓘(ℝ, ℝ × EuclN) (𝓘(ℝ, ℝ).prod I) ∞
      (fun p : ℝ × EuclN =>
        (p.1, (extChartAt I α).symm ((toEuclidean (E := E)).symm p.2)))
      (J ×ˢ Elliptic.chartTargetEuclid (I := I) α) := by
  have hfst : ContMDiffOn 𝓘(ℝ, ℝ × EuclN) 𝓘(ℝ, ℝ) ∞
      (Prod.fst : ℝ × EuclN → ℝ) (J ×ˢ Elliptic.chartTargetEuclid (I := I) α) :=
    (contMDiff_iff_contDiff.mpr contDiff_fst).contMDiffOn
  have hsnd : ContMDiffOn 𝓘(ℝ, ℝ × EuclN) 𝓘(ℝ, EuclN) ∞
      (Prod.snd : ℝ × EuclN → EuclN) (J ×ˢ Elliptic.chartTargetEuclid (I := I) α) :=
    (contMDiff_iff_contDiff.mpr contDiff_snd).contMDiffOn
  exact hfst.prodMk ((Elliptic.contMDiffOn_chart_symm (I := I) α).comp hsnd (fun p hp => hp.2))

private theorem chartInverse_mem_baseSet (α : M) {z : EuclN}
    (hz : z ∈ Elliptic.chartTargetEuclid (I := I) α) :
    (extChartAt I α).symm ((toEuclidean (E := E)).symm z) ∈
      (trivializationAt E (TangentSpace I) α).baseSet := by
  rw [trivializationAt_baseSet_eq_chartAt_source,
    ← extChartAt_source_eq_chartAt_source (I := I)]
  exact (extChartAt I α).map_target (Elliptic.toEuclidean_symm_mem_target hz)

theorem densityOnEuclid_family_contDiffOn
    {D : TimeInterval.RealTimeInterval} {G : DifferentialGeometry.Geometry.Metric.Family.MetricConnectionFamilyOn (I := I) (M := M) D}
    (hG : DifferentialGeometry.Geometry.Metric.Family.MetricFamilySmoothOn (I := I) (M := M) D G.metric)
    {J : Set ℝ} (hJ : J ⊆ D.regular) (α : M) :
    ContDiffOn ℝ ∞
      (fun p : ℝ × EuclN => Elliptic.densityOnEuclid (I := I) (G.metric p.1) α p.2)
      (J ×ˢ Elliptic.chartTargetEuclid (I := I) α) := by
  have hd := Integration.Measure.chartDensityOnE_family_contDiffOn hG hJ α
  have hc := hd.comp (s := J ×ˢ Elliptic.chartTargetEuclid (I := I) α)
    (contDiff_fst.prodMk ((toEuclidean (E := E)).symm.contDiff.comp contDiff_snd)).contDiffOn
    (fun p hp => ⟨hp.1, Elliptic.toEuclidean_symm_mem_target hp.2⟩)
  exact hc

theorem invGramOnEuclid_family_contDiffOn
    {D : TimeInterval.RealTimeInterval} {G : DifferentialGeometry.Geometry.Metric.Family.MetricConnectionFamilyOn (I := I) (M := M) D}
    (hG : DifferentialGeometry.Geometry.Metric.Family.MetricFamilySmoothOn (I := I) (M := M) D G.metric)
    {J : Set ℝ} (hJ : J ⊆ D.regular) (α : M)
    {Ω : Set EuclN} (hΩs : Ω ⊆ toEuclidean (E := E) '' interior (extChartAt I α).target)
    (i j : Fin (Module.finrank ℝ E)) :
    ContDiffOn ℝ ∞
      (fun p : ℝ × EuclN => Elliptic.invGramOnEuclid (I := I) (G.metric p.1) α i j p.2)
      (J ×ˢ Ω) := by
  have hA := hG.chartInvGramOnE_contDiffOn (I := I) hJ α i j
  have hcomp := hA.comp
    ((contDiff_fst.prodMk ((toEuclidean (E := E)).symm.contDiff.comp contDiff_snd)).contDiffOn)
    (s := J ×ˢ Ω) (by
      intro (p : ℝ × EuclN) hp
      refine ⟨hp.1, ?_⟩
      obtain ⟨z, hz, hzeq⟩ := hΩs hp.2
      change (toEuclidean (E := E)).symm p.2 ∈ interior (extChartAt I α).target
      rw [← hzeq, ContinuousLinearEquiv.symm_apply_apply]
      exact hz)
  exact hcomp

theorem invGramOnEuclid_family_fderiv_contDiffOn
    {D : TimeInterval.RealTimeInterval} {G : DifferentialGeometry.Geometry.Metric.Family.MetricConnectionFamilyOn (I := I) (M := M) D}
    (hG : DifferentialGeometry.Geometry.Metric.Family.MetricFamilySmoothOn (I := I) (M := M) D G.metric)
    {J : Set ℝ} (hJ : J ⊆ D.regular) (α : M)
    {Ω : Set EuclN} (hΩ : IsOpen Ω)
    (hΩs : Ω ⊆ toEuclidean (E := E) '' interior (extChartAt I α).target)
    (i j : Fin (Module.finrank ℝ E)) :
    ContDiffOn ℝ ∞ (fun p : ℝ × EuclN =>
      fderiv ℝ (Elliptic.invGramOnEuclid (I := I) (G.metric p.1) α i j) p.2) (J ×ˢ Ω) := by
  have hA := invGramOnEuclid_family_contDiffOn hG Subset.rfl α hΩs i j
  exact (DifferentialGeometry.Analysis.spatialFDeriv_contDiffOn
    (G := fun t y => Elliptic.invGramOnEuclid (I := I) (G.metric t) α i j y)
    D.regular_isOpen.uniqueDiffOn hΩ hA).mono (_root_.Set.prod_mono hJ Subset.rfl)

theorem weightedInvGramOnEuclid_family_contDiffOn
    {D : TimeInterval.RealTimeInterval} {G : DifferentialGeometry.Geometry.Metric.Family.MetricConnectionFamilyOn (I := I) (M := M) D}
    (hG : DifferentialGeometry.Geometry.Metric.Family.MetricFamilySmoothOn (I := I) (M := M) D G.metric)
    {J : Set ℝ} (hJ : J ⊆ D.regular) (α : M)
    {Ω : Set EuclN} (hΩs : Ω ⊆ toEuclidean (E := E) '' interior (extChartAt I α).target)
    (i j : Fin (Module.finrank ℝ E)) :
    ContDiffOn ℝ ∞ (fun p : ℝ × EuclN =>
      Elliptic.weightedInvGramOnEuclid (I := I) (G.metric p.1) α i j p.2) (J ×ˢ Ω) := by
  exact ((densityOnEuclid_family_contDiffOn hG hJ α).mono
    (_root_.Set.prod_mono Subset.rfl (hΩs.trans (image_mono interior_subset)))).mul
      (invGramOnEuclid_family_contDiffOn hG hJ α hΩs i j)

theorem chartCoeffOnE_comp_toEuclidean_symm_family_contDiffOn
    (X : ℝ → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) {J : Set ℝ} (α : M)
    (hX : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E)) ∞
      (fun p : ℝ × M => TotalSpace.mk' E p.2 (X p.1 p.2))
      (J ×ˢ (trivializationAt E (TangentSpace I) α).baseSet))
    (i : Fin (Module.finrank ℝ E)) :
    ContDiffOn ℝ ∞ (fun p : ℝ × EuclN =>
      chartCoeffOnE (I := I) α (X p.1) i ((toEuclidean (E := E)).symm p.2))
      (J ×ˢ Elliptic.chartTargetEuclid (I := I) α) := by
  let e := trivializationAt E (TangentSpace I : M → Type _) α
  have hcoord : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, E) ∞
      (fun p : ℝ × M => (e (TotalSpace.mk' E p.2 (X p.1 p.2))).2)
      (J ×ˢ e.baseSet) :=
    ((e.contMDiffOn_iff (fun p hp => by exact e.mem_source.mpr hp.2)).mp hX).2
  let L := ((Multilinear.Coordinates.chartModelBasis E).coord i).toContinuousLinearMap
  have hc := L.contDiff.contMDiff.comp_contMDiffOn hcoord
  have hcomp := hc.comp (chartInverse_prod_contMDiffOn (I := I) α J)
    (fun p hp => ⟨hp.1, chartInverse_mem_baseSet α hp.2⟩)
  exact hcomp.contDiffOn

theorem chartCoeffOnE_comp_toEuclidean_symm_family_fderiv_contDiffOn
    (X : ℝ → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) {J : Set ℝ}
    (hJ : UniqueDiffOn ℝ J) (α : M)
    (hX : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E)) ∞
      (fun p : ℝ × M => TotalSpace.mk' E p.2 (X p.1 p.2))
      (J ×ˢ (trivializationAt E (TangentSpace I) α).baseSet))
    {Ω : Set EuclN} (hΩ : IsOpen Ω) (hΩs : Ω ⊆ Elliptic.chartTargetEuclid (I := I) α)
    (i : Fin (Module.finrank ℝ E)) :
    ContDiffOn ℝ ∞ (fun p : ℝ × EuclN =>
      fderiv ℝ (fun y => chartCoeffOnE (I := I) α (X p.1) i
        ((toEuclidean (E := E)).symm y)) p.2) (J ×ˢ Ω) := by
  exact DifferentialGeometry.Analysis.spatialFDeriv_contDiffOn
    (G := fun t y => chartCoeffOnE (I := I) α (X t) i ((toEuclidean (E := E)).symm y))
    hJ hΩ ((chartCoeffOnE_comp_toEuclidean_symm_family_contDiffOn X α hX i).mono
      (_root_.Set.prod_mono Subset.rfl hΩs))

variable [T2Space M] [SigmaCompactSpace M]

theorem riemannianVolumeDensity_mul_chartInverse_family_contDiffOn
    {D : TimeInterval.RealTimeInterval} {G : DifferentialGeometry.Geometry.Metric.Family.MetricConnectionFamilyOn (I := I) (M := M) D}
    (hG : DifferentialGeometry.Geometry.Metric.Family.MetricFamilySmoothOn (I := I) (M := M) D G.metric)
    {J : Set ℝ} (hJ : J ⊆ D.regular) (q : SmoothRiemannianMetric I M)
    (α : M) (φ : C^∞⟮I, M; ℝ⟯) :
    ContDiffOn ℝ ∞ (fun p : ℝ × EuclN =>
      (Integration.Measure.riemannianVolumeDensitySmoothMap (G.metric p.1) q * φ)
        ((extChartAt I α).symm ((toEuclidean (E := E)).symm p.2)))
      (J ×ˢ Elliptic.chartTargetEuclid (I := I) α) := by
  have hnum : ContDiffOn ℝ ∞ (fun p : ℝ × EuclN => Elliptic.densityOnEuclid q α p.2)
      (J ×ˢ Elliptic.chartTargetEuclid (I := I) α) :=
    (Elliptic.densityOnEuclid_contDiffOn q α).comp contDiff_snd.contDiffOn (fun p hp => hp.2)
  have hden := densityOnEuclid_family_contDiffOn hG hJ α
  have hφ : ContDiffOn ℝ ∞ (fun p : ℝ × EuclN =>
      φ ((extChartAt I α).symm ((toEuclidean (E := E)).symm p.2)))
      (J ×ˢ Elliptic.chartTargetEuclid (I := I) α) :=
    ((φ.contMDiff.comp_contMDiffOn (Elliptic.contMDiffOn_chart_symm (I := I) α)).contDiffOn).comp
      contDiff_snd.contDiffOn (fun p hp => hp.2)
  have hc := (hnum.div hden (fun p hp => ne_of_gt
    (Integration.Measure.Chart.chartDensity_pos (G.metric p.1) α (by
      have hx := chartInverse_mem_baseSet α hp.2
      rwa [trivializationAt_baseSet_eq_chartAt_source] at hx)))).mul hφ
  refine hc.congr ?_
  intro p hp
  change Integration.Measure.riemannianVolumeDensity (G.metric p.1) q _ * φ _ = _
  rw [Integration.Measure.riemannianVolumeDensity_apply_of_mem_chart_source (G.metric p.1) q α (by
    have hx := chartInverse_mem_baseSet α hp.2
    rwa [trivializationAt_baseSet_eq_chartAt_source] at hx)]
  rfl

theorem weightedInvGramOnEuclid_mul_fderiv_volumeDensity_family_contDiffOn
    {D : TimeInterval.RealTimeInterval} {G : DifferentialGeometry.Geometry.Metric.Family.MetricConnectionFamilyOn (I := I) (M := M) D}
    (hG : DifferentialGeometry.Geometry.Metric.Family.MetricFamilySmoothOn (I := I) (M := M) D G.metric)
    {J : Set ℝ} (hJ : J ⊆ D.regular) (q : SmoothRiemannianMetric I M)
    (α : M) (φ : C^∞⟮I, M; ℝ⟯) {Ω : Set EuclN} (hΩ : IsOpen Ω)
    (hΩs : Ω ⊆ toEuclidean (E := E) '' interior (extChartAt I α).target)
    (i j : Fin (Module.finrank ℝ E)) :
    let P := fun t z => (Integration.Measure.riemannianVolumeDensitySmoothMap (G.metric t) q * φ)
      ((extChartAt I α).symm ((toEuclidean (E := E)).symm z))
    ContDiffOn ℝ ∞ (fun p : ℝ × EuclN =>
      Elliptic.weightedInvGramOnEuclid (I := I) (G.metric p.1) α i j p.2 *
        fderiv ℝ (P p.1) p.2 (EuclideanSpace.single j 1)) (J ×ˢ Ω) := by
  intro P
  have hP : ContDiffOn ℝ ∞ (Function.uncurry P) (D.regular ×ˢ Ω) :=
    (riemannianVolumeDensity_mul_chartInverse_family_contDiffOn hG Subset.rfl q α φ).mono
      (_root_.Set.prod_mono Subset.rfl (hΩs.trans (image_mono interior_subset)))
  have hPd := DifferentialGeometry.Analysis.spatialFDeriv_contDiffOn
    D.regular_isOpen.uniqueDiffOn hΩ hP
  exact ((weightedInvGramOnEuclid_family_contDiffOn hG Subset.rfl α hΩs i j).mul
    (hPd.clm_apply contDiffOn_const)).mono (_root_.Set.prod_mono hJ Subset.rfl)

theorem weightedInvGramOnEuclid_mul_fderiv_volumeDensity_family_fderiv_contDiffOn
    {D : TimeInterval.RealTimeInterval} {G : DifferentialGeometry.Geometry.Metric.Family.MetricConnectionFamilyOn (I := I) (M := M) D}
    (hG : DifferentialGeometry.Geometry.Metric.Family.MetricFamilySmoothOn (I := I) (M := M) D G.metric)
    {J : Set ℝ} (hJ : J ⊆ D.regular) (q : SmoothRiemannianMetric I M)
    (α : M) (φ : C^∞⟮I, M; ℝ⟯) {Ω : Set EuclN} (hΩ : IsOpen Ω)
    (hΩs : Ω ⊆ toEuclidean (E := E) '' interior (extChartAt I α).target)
    (i j : Fin (Module.finrank ℝ E)) :
    let P := fun t z => (Integration.Measure.riemannianVolumeDensitySmoothMap (G.metric t) q * φ)
      ((extChartAt I α).symm ((toEuclidean (E := E)).symm z))
    let R := fun t z => Elliptic.weightedInvGramOnEuclid (I := I) (G.metric t) α i j z *
      fderiv ℝ (P t) z (EuclideanSpace.single j 1)
    ContDiffOn ℝ ∞ (fun p : ℝ × EuclN => fderiv ℝ (R p.1) p.2) (J ×ˢ Ω) := by
  intro P R
  have hR : ContDiffOn ℝ ∞ (Function.uncurry R) (D.regular ×ˢ Ω) :=
    weightedInvGramOnEuclid_mul_fderiv_volumeDensity_family_contDiffOn
      hG Subset.rfl q α φ hΩ hΩs i j
  exact (DifferentialGeometry.Analysis.spatialFDeriv_contDiffOn
    D.regular_isOpen.uniqueDiffOn hΩ hR).mono (_root_.Set.prod_mono hJ Subset.rfl)

omit [T2Space M] [SigmaCompactSpace M] in
theorem weightedInvGramOnEuclid_family_fderiv_contDiffOn
    {D : TimeInterval.RealTimeInterval} {G : DifferentialGeometry.Geometry.Metric.Family.MetricConnectionFamilyOn (I := I) (M := M) D}
    (hG : DifferentialGeometry.Geometry.Metric.Family.MetricFamilySmoothOn (I := I) (M := M) D G.metric)
    {J : Set ℝ} (hJ : J ⊆ D.regular) (α : M)
    {Ω : Set EuclN} (hΩ : IsOpen Ω)
    (hΩs : Ω ⊆ toEuclidean (E := E) '' interior (extChartAt I α).target)
    (i j : Fin (Module.finrank ℝ E)) :
    ContDiffOn ℝ ∞ (fun p : ℝ × EuclN =>
      fderiv ℝ (Elliptic.weightedInvGramOnEuclid (I := I) (G.metric p.1) α i j) p.2) (J ×ˢ Ω) := by
  exact (DifferentialGeometry.Analysis.spatialFDeriv_contDiffOn
    (G := fun t y => Elliptic.weightedInvGramOnEuclid (I := I) (G.metric t) α i j y)
    D.regular_isOpen.uniqueDiffOn hΩ
    (weightedInvGramOnEuclid_family_contDiffOn hG Subset.rfl α hΩs i j)).mono
      (_root_.Set.prod_mono hJ Subset.rfl)

omit [T2Space M] [SigmaCompactSpace M] in
theorem hasDerivAt_densityOnEuclid
    {D : TimeInterval.RealTimeInterval} {G : DifferentialGeometry.Geometry.Metric.Family.MetricConnectionFamilyOn (I := I) (M := M) D}
    (hG : DifferentialGeometry.Geometry.Metric.Family.MetricFamilySmoothOn (I := I) (M := M) D G.metric)
    {t : ℝ} (ht : t ∈ D.regular) (α : M) {z : EuclN}
    (hz : z ∈ Elliptic.chartTargetEuclid (I := I) α) :
    HasDerivAt (fun s => Elliptic.densityOnEuclid (I := I) (G.metric s) α z)
      ((1 / 2) * traceTimeDerivMetric (I := I) G.metric t
        ((extChartAt I α).symm ((toEuclidean (E := E)).symm z)) *
          Elliptic.densityOnEuclid (G.metric t) α z) t := by
  let x : M := (extChartAt I α).symm ((toEuclidean (E := E)).symm z)
  have hx : x ∈ (trivializationAt E (TangentSpace I) α).baseSet :=
    chartInverse_mem_baseSet α hz
  obtain ⟨g', hg', hgeq⟩ := exists_metricFamilyRegularAt_eventuallyEq
    D.regular_isOpen ht (hG.chartGramMatrix_contDiffOn (J := D.regular) Subset.rfl)
  have hEntry (i j : Fin (Module.finrank ℝ E)) :
      HasDerivAt (fun s => chartGramMatrixFamily (I := I) G.metric α x s i j)
        (deriv (fun s => chartGramMatrixFamily (I := I) G.metric α x s i j) t) t := by
    have h' := hg'.hasDerivAt_chartGramMatrix α i j hx t
    have heqfun : (fun s => chartGramMatrixFamily (I := I) G.metric α x s i j) =ᶠ[𝓝 t]
        (fun s => chartGramMatrixFamily (I := I) g' α x s i j) := by
      filter_upwards [hgeq] with s hs
      simp only [chartGramMatrixFamily, hs]
    exact (h'.congr_of_eventuallyEq heqfun).congr_deriv heqfun.deriv_eq.symm
  have hderiv_eq (i j : Fin (Module.finrank ℝ E)) :
      deriv (fun s => chartGramMatrixFamily (I := I) g' α x s i j) t =
        deriv (fun s => chartGramMatrixFamily (I := I) G.metric α x s i j) t := by
    have heqfun : (fun s => chartGramMatrixFamily (I := I) G.metric α x s i j) =ᶠ[𝓝 t]
        (fun s => chartGramMatrixFamily (I := I) g' α x s i j) := by
      filter_upwards [hgeq] with s hs
      simp only [chartGramMatrixFamily, hs]
    exact heqfun.deriv_eq.symm
  have htrace : traceTimeDerivMetric (I := I) G.metric t x =
      Matrix.trace ((chartGramMatrixFamily (I := I) G.metric α x t)⁻¹ *
        (Matrix.of fun i j =>
          deriv (fun s => chartGramMatrixFamily (I := I) G.metric α x s i j) t)) := by
    rw [traceTimeDerivMetric_eq_of_eventuallyEq hgeq.symm x,
      traceTimeDerivMetric_eq_trace_chartGramMatrix hg' α hx]
    change Matrix.trace
        ((chartGramMatrix (I := I) (g' t) α x)⁻¹ *
          (Matrix.of fun i j =>
            deriv (fun s => chartGramMatrix (I := I) (g' s) α x i j) t)) =
      Matrix.trace
        ((chartGramMatrix (I := I) (G.metric t) α x)⁻¹ *
          (Matrix.of fun i j =>
            deriv (fun s => chartGramMatrix (I := I) (G.metric s) α x i j) t))
    have hA : chartGramMatrix (I := I) (g' t) α x =
        chartGramMatrix (I := I) (G.metric t) α x := by
      rw [hgeq.eq_of_nhds]
    have hB : (Matrix.of fun i j =>
        deriv (fun s => chartGramMatrix (I := I) (g' s) α x i j) t) =
        Matrix.of fun i j =>
          deriv (fun s => chartGramMatrix (I := I) (G.metric s) α x i j) t := by
      ext i j
      simpa only [chartGramMatrixFamily, Matrix.of_apply] using hderiv_eq i j
    rw [hA, hB]
  have hpos : 0 < (chartGramMatrixFamily (I := I) G.metric α x t).det := by
    simpa only [chartGramMatrixFamily_apply] using
      chartGramMatrix_det_pos (I := I) (G.metric t) α hx
  have h := hasDerivAt_chartDensityFamily_eq_half_trace_inv_mul
    (g_fam := G.metric) (x₀ := α) (t := t) (x := x) hx
    (Matrix.of fun i j =>
      deriv (fun s => chartGramMatrixFamily (I := I) G.metric α x s i j) t)
    hEntry
  change HasDerivAt (fun s => chartDensityFamily (I := I) G.metric α x s)
    ((1 / 2) * traceTimeDerivMetric (I := I) G.metric t x *
      chartDensityFamily (I := I) G.metric α x t) t
  exact h.congr_deriv (by
    rw [htrace]
    simp only [chartGramMatrixFamily_apply, chartDensityFamily_apply, Integration.Measure.Chart.chartDensity])

omit [T2Space M] [SigmaCompactSpace M] in
theorem densityOnEuclid_family_fderiv_time_eq
    {D : TimeInterval.RealTimeInterval} {G : DifferentialGeometry.Geometry.Metric.Family.MetricConnectionFamilyOn (I := I) (M := M) D}
    (hG : DifferentialGeometry.Geometry.Metric.Family.MetricFamilySmoothOn (I := I) (M := M) D G.metric)
    {t : ℝ} (ht : t ∈ D.regular) (α : M) {z : EuclN}
    (hz : z ∈ toEuclidean (E := E) '' interior (extChartAt I α).target) :
    fderiv ℝ (fun p : ℝ × EuclN => Elliptic.densityOnEuclid (I := I) (G.metric p.1) α p.2)
      (t, z) (1, 0) =
      (1 / 2) * traceTimeDerivMetric (I := I) G.metric t
        ((extChartAt I α).symm ((toEuclidean (E := E)).symm z)) *
          Elliptic.densityOnEuclid (G.metric t) α z := by
  let U := toEuclidean (E := E) '' interior (extChartAt I α).target
  have hU : IsOpen U := (toEuclidean (E := E)).isOpenMap _ isOpen_interior
  have hc := (densityOnEuclid_family_contDiffOn hG Subset.rfl α).mono
    (_root_.Set.prod_mono Subset.rfl (image_mono interior_subset))
  have hd := (hc.differentiableOn (by simp) (t, z) ⟨ht, hz⟩).differentiableAt
    ((D.regular_isOpen.prod hU).mem_nhds ⟨ht, hz⟩)
  have hs := hd.hasFDerivAt.comp t ((hasFDerivAt_id (𝕜 := ℝ) t).prodMk (hasFDerivAt_const (𝕜 := ℝ) z t))
  have hderiv := (hs.hasDerivAt).deriv
  have htderiv := (hasDerivAt_densityOnEuclid hG ht α ((image_mono interior_subset) hz)).deriv
  simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.id_apply, zero_apply] using hderiv.symm.trans htderiv

omit [T2Space M] [SigmaCompactSpace M] in
theorem traceTimeDerivMetric_comp_chartInverse_contDiffOn
    {D : TimeInterval.RealTimeInterval} {G : DifferentialGeometry.Geometry.Metric.Family.MetricConnectionFamilyOn (I := I) (M := M) D}
    (hG : DifferentialGeometry.Geometry.Metric.Family.MetricFamilySmoothOn (I := I) (M := M) D G.metric)
    {J : Set ℝ} (hJ : J ⊆ D.regular) (α : M)
    {Ω : Set EuclN}
    (hΩs : Ω ⊆ toEuclidean (E := E) '' interior (extChartAt I α).target) :
    ContDiffOn ℝ ∞ (fun p : ℝ × EuclN => traceTimeDerivMetric (I := I) G.metric p.1
      ((extChartAt I α).symm ((toEuclidean (E := E)).symm p.2))) (J ×ˢ Ω) := by
  let U := toEuclidean (E := E) '' interior (extChartAt I α).target
  let ρ := fun p : ℝ × EuclN => Elliptic.densityOnEuclid (I := I) (G.metric p.1) α p.2
  have hU : IsOpen U := (toEuclidean (E := E)).isOpenMap _ isOpen_interior
  have hρ : ContDiffOn ℝ ∞ ρ (D.regular ×ˢ U) :=
    (densityOnEuclid_family_contDiffOn hG Subset.rfl α).mono
      (_root_.Set.prod_mono Subset.rfl (image_mono interior_subset))
  have hdρ : ContDiffOn ℝ ∞ (fun p => fderiv ℝ ρ p (1, 0)) (D.regular ×ˢ U) :=
    (hρ.fderiv_of_isOpen (D.regular_isOpen.prod hU) (by simp)).clm_apply
      (contDiffOn_const (c := ((1 : ℝ), (0 : EuclN))))
  have hρne (p : ℝ × EuclN) (hp : p ∈ D.regular ×ˢ U) : ρ p ≠ 0 :=
    ne_of_gt (Elliptic.densityOnEuclid_pos (G.metric p.1) α ((image_mono interior_subset) hp.2))
  have hnum : ContDiffOn ℝ ∞ (fun p => (2 : ℝ) * fderiv ℝ ρ p (1, 0)) (D.regular ×ˢ U) :=
    (contDiffOn_const (c := (2 : ℝ))).mul hdρ
  have hc := hnum.div hρ hρne
  apply (hc.mono (_root_.Set.prod_mono hJ hΩs)).congr
  intro p hp
  change traceTimeDerivMetric (I := I) G.metric p.1 _ =
    (2 : ℝ) * fderiv ℝ ρ p (1, 0) / ρ p
  rw [densityOnEuclid_family_fderiv_time_eq hG (hJ hp.1) α (hΩs hp.2)]
  have hn := hρne p ⟨hJ hp.1, hΩs hp.2⟩
  dsimp only [ρ] at hn ⊢
  field_simp

end DifferentialGeometry.Analysis.Parabolic.Dirichlet
