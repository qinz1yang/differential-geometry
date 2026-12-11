module

public import DifferentialGeometry.Geometry.Connection.LeviCivita.FamilyRegularity
public import DifferentialGeometry.Geometry.Connection.LeviCivita.Metric
public import DifferentialGeometry.Geometry.Connection.LeviCivita.DifferenceNorm
public import DifferentialGeometry.Geometry.Metric.Family.ChartCurvature.ManifoldComponents
public import DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.Tensor0SMetricJointSmoothness

public section

set_option autoImplicit false
noncomputable section
open Set Bundle Manifold DifferentialGeometry
open DifferentialGeometry.Analysis
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Coordinates
open scoped Manifold ContDiff Topology BigOperators
namespace DifferentialGeometry.Geometry.Metric
section ChartGram
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

theorem chartGramOnE_set
    (g : ℝ → SmoothRiemannianMetric I M) (J : Set ℝ) (α : M)
    (hsmooth : ∀ (x₀ : M) (i j : Fin (Module.finrank ℝ E)),
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) ∞
        (fun p : ℝ × M =>
          DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) (g p.1) x₀ p.2 i j)
        (J ×ˢ (trivializationAt E (TangentSpace I) x₀).baseSet))
    (i j : Fin (Module.finrank ℝ E)) :
    ContDiffOn ℝ ∞
      (fun p : ℝ × E =>
        DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (g p.1) α i j p.2)
      (J ×ˢ interior ((extChartAt I α).target)) := by
  classical
  have hsymm : ContMDiffOn 𝓘(ℝ, E) I ∞ (extChartAt I α).symm (extChartAt I α).target :=
    contMDiffOn_extChartAt_symm (I := I) α
  have hsubset : (extChartAt I α).target ⊆
      (extChartAt I α).symm ⁻¹' (trivializationAt E (TangentSpace I) α).baseSet := by
    intro y hy
    have hsource : (extChartAt I α).symm y ∈ (extChartAt I α).source :=
      (extChartAt I α).map_target hy
    rw [extChartAt_source_eq_chartAt_source (I := I)] at hsource
    rw [trivializationAt_baseSet_eq_chartAt_source]
    exact hsource
  have hσ1 : ContMDiffOn 𝓘(ℝ, ℝ × E) 𝓘(ℝ, ℝ) ∞ (fun p : ℝ × E => p.1)
    (J ×ˢ interior ((extChartAt I α).target)) :=
    (contMDiff_iff_contDiff.mpr contDiff_fst).contMDiffOn
  have hsnd : ContMDiffOn 𝓘(ℝ, ℝ × E) 𝓘(ℝ, E) ∞ (fun p : ℝ × E => p.2)
      (J ×ˢ interior ((extChartAt I α).target)) :=
    (contMDiff_iff_contDiff.mpr contDiff_snd).contMDiffOn
  have hmaps2 : Set.MapsTo (fun p : ℝ × E => p.2)
      (J ×ˢ interior ((extChartAt I α).target)) (extChartAt I α).target :=
    fun p hp => interior_subset hp.2
  have hσ2 : ContMDiffOn 𝓘(ℝ, ℝ × E) I ∞
      (fun p : ℝ × E => (extChartAt I α).symm p.2) (J ×ˢ interior ((extChartAt I α).target)) :=
    hsymm.comp hsnd hmaps2
  have hσ : ContMDiffOn 𝓘(ℝ, ℝ × E) (𝓘(ℝ, ℝ).prod I) ∞
      (fun p : ℝ × E => (p.1, (extChartAt I α).symm p.2))
        (J ×ˢ interior ((extChartAt I α).target)) :=
    hσ1.prodMk hσ2
  have hcomp : ContMDiffOn 𝓘(ℝ, ℝ × E) 𝓘(ℝ) ∞
      (fun p : ℝ × E =>
        DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (g p.1) α i j p.2)
          (J ×ˢ interior ((extChartAt I α).target)) := by
    refine ((hsmooth α i j).comp hσ (fun p hp => ⟨hp.1, hsubset (interior_subset hp.2)⟩)).congr ?_
    intro p _
    rfl
  exact hcomp.contDiffOn

end ChartGram

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

variable (g : ℝ → SmoothRiemannianMetric I M) (J : Set ℝ)
  (hgram : ∀ (x₀ : M) (i j : Fin (Module.finrank ℝ E)),
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (g p.1) x₀ p.2 i j)
      (J ×ˢ (trivializationAt E (TangentSpace I) x₀).baseSet))

include hgram in
theorem metricFlatModel_contDiffOn (x₀ : M) :
    ContDiffOn ℝ ∞ (fun p : ℝ × E =>
      DifferentialGeometry.Geometry.Connection.metricFlatModelInChart (g p.1) x₀ p.2)
      (J ×ˢ interior (extChartAt I x₀).target) := by
  exact DifferentialGeometry.Geometry.Connection.contDiffOn_metricFlatModelInChart_of_chartGramSmoothOn
    g J hgram x₀

variable [CompleteSpace E]
include hgram in
theorem inverseFlatModel_contDiffOn (x₀ : M) :
    ContDiffOn ℝ ∞ (fun p : ℝ × E => ContinuousLinearMap.inverse
      (DifferentialGeometry.Geometry.Connection.metricFlatModelInChart (g p.1) x₀ p.2))
      (J ×ˢ interior (extChartAt I x₀).target) := by
  intro p hp
  have hi : ContDiffAt ℝ ∞ (fun A : E →L[ℝ] (E →L[ℝ] ℝ) => A.inverse)
      (DifferentialGeometry.Geometry.Connection.metricFlatModelInChart (g p.1) x₀ p.2) :=
    (metricFlatModelInChart_isInvertible_of_mem (g p.1) x₀ (interior_subset hp.2)).contDiffAt_map_inverse
  exact hi.comp_contDiffWithinAt
    (f := fun q : ℝ × E => DifferentialGeometry.Geometry.Connection.metricFlatModelInChart (g q.1) x₀ q.2)
    p (metricFlatModel_contDiffOn g J hgram x₀ p hp)

variable [I.Boundaryless]
include hgram in
theorem connectionModel_contDiffOn (hJ : UniqueDiffOn ℝ J) (x₀ : M)
    (i j k : CoordinateIdx (𝕜 := ℝ) E) :
    ContDiffOn ℝ ∞ (fun p : ℝ × E => leviCivitaChristoffelModelRHS (g p.1) x₀ i j k p.2)
      (J ×ˢ interior (extChartAt I x₀).target) := by
  have hf (a b : CoordinateIdx (𝕜 := ℝ) E) :
      ContDiffOn ℝ ∞ (fun p : ℝ × E => metricFlatModelInChartComponent (g p.1) x₀ a b p.2)
        (J ×ˢ interior (extChartAt I x₀).target) :=
    ((metricFlatModel_contDiffOn g J hgram x₀).clm_apply
      (contDiffOn_const (c := (Module.finBasis ℝ E) a))).clm_apply
      (contDiffOn_const (c := (Module.finBasis ℝ E) b))
  have hd (a b m : CoordinateIdx (𝕜 := ℝ) E) :
      ContDiffOn ℝ ∞ (fun p : ℝ × E => fderivWithin ℝ
        (metricFlatModelInChartComponent (g p.1) x₀ a b) (Set.range I) p.2
        ((Module.finBasis ℝ E) m)) (J ×ˢ interior (extChartAt I x₀).target) := by
    have hh := (spatialFDeriv_contDiffOn
      (G := fun t y => metricFlatModelInChartComponent (g t) x₀ a b y)
      hJ isOpen_interior (hf a b)).clm_apply (contDiffOn_const (c := (Module.finBasis ℝ E) m))
    rw [I.range_eq_univ]
    simp only [fderivWithin_univ]
    exact hh
  have hinv (a b : CoordinateIdx (𝕜 := ℝ) E) :
      ContDiffOn ℝ ∞ (fun p : ℝ × E => (Module.finBasis ℝ E).coord a
        (ContinuousLinearMap.inverse
          (DifferentialGeometry.Geometry.Connection.metricFlatModelInChart (g p.1) x₀ p.2)
          (LinearMap.toContinuousLinearMap ((Module.finBasis ℝ E).coord b))))
        (J ×ˢ interior (extChartAt I x₀).target) := by
    exact (LinearMap.toContinuousLinearMap ((Module.finBasis ℝ E).coord a)).contDiff.comp_contDiffOn
      ((inverseFlatModel_contDiffOn g J hgram x₀).clm_apply
        (contDiffOn_const (c := LinearMap.toContinuousLinearMap ((Module.finBasis ℝ E).coord b))))
  unfold leviCivitaChristoffelModelRHS
  exact contDiffOn_const.mul (ContDiffOn.sum fun l _ =>
    (hinv k l).mul (((hd j l i).add (hd i l j)).sub (hd i j l)))

omit [FiniteDimensional ℝ E] [CompleteSpace E] [I.Boundaryless] in
theorem coordinate_model_contMDiffOn {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (x₀ : M) (f : ℝ × E → F)
    (hf : ContDiffOn ℝ ∞ f (J ×ˢ interior (extChartAt I x₀).target)) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, F) ∞
      (fun p : ℝ × M => f (p.1, extChartAt I x₀ p.2))
      (J ×ˢ chartLeviCivitaGoodSet (I := I) x₀) := by
  have hm : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ × E) ∞
      (fun p : ℝ × M => (p.1, extChartAt I x₀ p.2))
      (J ×ˢ chartLeviCivitaGoodSet (I := I) x₀) := by
    intro p hp
    rw [contMDiffWithinAt_prod_module_iff]
    refine ⟨contMDiffWithinAt_fst, ?_⟩
    have hx : p.2 ∈ (chartAt H x₀).source := by
      rw [← extChartAt_source_eq_chartAt_source (I := I)]
      exact chartLeviCivitaGoodSet_mem_extChartAt_source hp.2
    exact ((contMDiffAt_extChartAt' (I := I) (n := ∞) hx).comp p contMDiffAt_snd).contMDiffWithinAt
  exact hf.contMDiffOn.comp hm (fun p hp =>
    ⟨hp.1, chartLeviCivitaGoodSet_extChartAt_mem_interior hp.2⟩)

include hgram in
theorem connectionComponents_contMDiffOn (hJ : UniqueDiffOn ℝ J) (x₀ : M)
    (i j k : CoordinateIdx (𝕜 := ℝ) E) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => Connection.christoffelSymbolInFrame (leviCivitaConnection (g p.1))
        (coordinateFrameAt (I := I) x₀) (coordinateFrameAt_isLocalFrame_one (I := I) x₀) p.2 i j k)
      (J ×ˢ chartLeviCivitaGoodSet (I := I) x₀) := by
  have hh := coordinate_model_contMDiffOn (I := I) J x₀
    (fun p : ℝ × E => leviCivitaChristoffelModelRHS (I := I) (g p.1) x₀ i j k p.2)
    (DifferentialGeometry.Geometry.Connection.contDiffOn_leviCivitaChristoffelModelRHS_of_chartGramSmoothOn
      g J hgram hJ x₀ i j k)
  apply hh.congr
  intro p hp
  exact (leviCivitaChristoffelModelRHS_eq_christoffel_of_mem (I := I) (g p.1) x₀
    (chartLeviCivitaGoodSet_mem_baseSet hp.2) i j k).symm

omit [I.Boundaryless] in
include hgram in
theorem inverseComponents_contMDiffOn (x₀ : M) (i j : CoordinateIdx (𝕜 := ℝ) E) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => MetricCompatibility.inverseMetricFlatModelInChartComponent (g p.1) x₀ i j (extChartAt I x₀ p.2))
      (J ×ˢ chartLeviCivitaGoodSet (I := I) x₀) := by
  apply coordinate_model_contMDiffOn (I := I) J x₀
    (fun p : ℝ × E => MetricCompatibility.inverseMetricFlatModelInChartComponent (I := I) (g p.1) x₀ i j p.2)
  exact (LinearMap.toContinuousLinearMap ((Module.finBasis ℝ E).coord i)).contDiff.comp_contDiffOn
    ((DifferentialGeometry.Geometry.Connection.contDiffOn_inverseMetricFlatModelInChart_of_chartGramSmoothOn
      g J hgram x₀).clm_apply
      (contDiffOn_const (c := LinearMap.toContinuousLinearMap ((Module.finBasis ℝ E).coord j))))

section ChartGramJoint
universe u_1 u_2 u_3
variable {E : Type u_1} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type u_2} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type u_3} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

theorem chartGramOnE_jointContDiffOn
    (g : ℝ → SmoothRiemannianMetric I M) (a b : ℝ) (α : M)
    (hsmooth : ∀ (x₀ : M) (i j : Fin (Module.finrank ℝ E)),
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) ∞
        (fun p : ℝ × M =>
          DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) (g p.1) x₀ p.2 i j)
        (Set.Ioo a b ×ˢ (trivializationAt E (TangentSpace I) x₀).baseSet))
    (i j : Fin (Module.finrank ℝ E)) :
    ContDiffOn ℝ ∞
      (fun p : ℝ × E =>
        DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (g p.1) α i j p.2)
      (Set.Ioo a b ×ˢ interior ((extChartAt I α).target)) :=
  chartGramOnE_set (I := I) g (Set.Ioo a b) α hsmooth i j

end ChartGramJoint

section ConnectionDifferenceJoint

variable {E' : Type*} [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] [FiniteDimensional ℝ E']
variable {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless]
variable {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' ∞ M'] [T2Space M']

theorem connectionDifferenceSq_jointContMDiffOn {J : Set ℝ}
    (g₁ g₂ : ℝ → SmoothRiemannianMetric I' M')
    (hgram₁ : ∀ (x₀ : M') (i j : Fin (Module.finrank ℝ E')),
      ContMDiffOn (𝓘(ℝ, ℝ).prod I') 𝓘(ℝ, ℝ) ∞
        (fun p : ℝ × M' => DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I') (g₁ p.1) x₀ p.2 i j)
        (J ×ˢ (trivializationAt E' (TangentSpace I') x₀).baseSet))
    (hgram₂ : ∀ (x₀ : M') (i j : Fin (Module.finrank ℝ E')),
      ContMDiffOn (𝓘(ℝ, ℝ).prod I') 𝓘(ℝ, ℝ) ∞
        (fun p : ℝ × M' => DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I') (g₂ p.1) x₀ p.2 i j)
        (J ×ˢ (trivializationAt E' (TangentSpace I') x₀).baseSet)) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod I') 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M' => connectionDifferenceSq (I := I') (g₁ p.1) (g₂ p.1) p.2)
      (J ×ˢ (Set.univ : Set M')) := by
  simp only [connectionDifferenceSq_def]
  refine DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S_jointContMDiffOn (I := I') g₁
    (fun t x => connectionDifferenceLowAt (I := I') (g₁ t) (g₂ t) x) hgram₁ ?_
  intro x₀ K t ht
  exact DifferentialGeometry.Geometry.Metric.Family.ChartCurvature.connectionDifference_chart_jointContMDiffOn (I := I') g₁ g₂ x₀ (hgram₁ x₀) (hgram₂ x₀) K ht

end ConnectionDifferenceJoint

end DifferentialGeometry.Geometry.Metric
