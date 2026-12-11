module

public import DifferentialGeometry.Geometry.Metric.Family.ChartCurvature.MetricFamilySmoothOn
public import DifferentialGeometry.Geometry.Connection.LeviCivita.Smooth.Christoffel

public section

noncomputable section

open Set Bundle
open DifferentialGeometry.Analysis
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Coordinates
open scoped Manifold ContDiff Topology BigOperators

namespace DifferentialGeometry.Geometry.Connection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private theorem chartGramOnE_contDiffOn_of_chartGramSmoothOn
    (g : ℝ → SmoothRiemannianMetric I M) (J : Set ℝ)
    (hgram : ∀ (x₀ : M) (i j : Fin (Module.finrank ℝ E)),
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) ∞
        (fun p : ℝ × M =>
          DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) (g p.1) x₀ p.2 i j)
        (J ×ˢ (trivializationAt E (TangentSpace I) x₀).baseSet))
    (α : M) (i j : Fin (Module.finrank ℝ E)) :
    ContDiffOn ℝ ∞
      (fun p : ℝ × E => DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (g p.1) α i j p.2)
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
      (fun p : ℝ × E => (extChartAt I α).symm p.2)
      (J ×ˢ interior ((extChartAt I α).target)) :=
    hsymm.comp hsnd hmaps2
  have hσ : ContMDiffOn 𝓘(ℝ, ℝ × E) (𝓘(ℝ, ℝ).prod I) ∞
      (fun p : ℝ × E => (p.1, (extChartAt I α).symm p.2))
        (J ×ˢ interior ((extChartAt I α).target)) :=
    hσ1.prodMk hσ2
  have hcomp : ContMDiffOn 𝓘(ℝ, ℝ × E) 𝓘(ℝ) ∞
      (fun p : ℝ × E => DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (g p.1) α i j p.2)
      (J ×ˢ interior ((extChartAt I α).target)) := by
    refine ((hgram α i j).comp hσ (fun p hp =>
      ⟨hp.1, hsubset (interior_subset hp.2)⟩)).congr ?_
    intro p _
    rfl
  exact hcomp.contDiffOn


theorem contDiffOn_christoffel_of_metricFamilySmoothOn
    {D : TimeInterval.RealTimeInterval} {g : ℝ → SmoothRiemannianMetric I M}
    (hg : DifferentialGeometry.Geometry.Metric.Family.MetricFamilySmoothOn (I := I) (M := M) D g) (x₀ : M)
    (i j k : CoordinateIdx (𝕜 := ℝ) E) :
    ContDiffOn ℝ ∞
      (fun p : ℝ × E => ChartBridge.Christoffel.chartChristoffel (I := I) (g p.1) x₀ i j k p.2)
      (D.regular ×ˢ interior (extChartAt I x₀).target) :=
  DifferentialGeometry.Geometry.Metric.Family.MetricFamilySmoothOn.chartChristoffelOnE_contDiffOn (I := I) hg
    (J := D.regular) Subset.rfl D.regular_isOpen.uniqueDiffOn x₀ i j k


theorem contDiffOn_metricFlatModelInChart_of_chartGramSmoothOn
    (g : ℝ → SmoothRiemannianMetric I M) (J : Set ℝ)
    (hgram : ∀ (x₀ : M) (i j : Fin (Module.finrank ℝ E)),
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) ∞
        (fun p : ℝ × M =>
          DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) (g p.1) x₀ p.2 i j)
        (J ×ˢ (trivializationAt E (TangentSpace I) x₀).baseSet))
    (x₀ : M) :
    ContDiffOn ℝ ∞ (fun p : ℝ × E =>
      metricFlatModelInChart (I := I) (g p.1) x₀ p.2)
      (J ×ˢ interior (extChartAt I x₀).target) := by
  apply contDiffOn_clm_apply.mpr
  intro v
  apply contDiffOn_clm_apply.mpr
  intro w
  let B := DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E
  have hs : ContDiffOn ℝ ∞ (fun p : ℝ × E =>
      ∑ i : Fin (Module.finrank ℝ E), ∑ j : Fin (Module.finrank ℝ E),
        (B.repr v i * B.repr w j) * DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (g p.1) x₀ i j p.2)
      (J ×ˢ interior (extChartAt I x₀).target) :=
    ContDiffOn.sum fun i _ => ContDiffOn.sum fun j _ =>
      contDiffOn_const.mul (chartGramOnE_contDiffOn_of_chartGramSmoothOn g J hgram x₀ i j)
  apply hs.congr
  intro p hp
  let A := metricFlatModelInChart (I := I) (g p.1) x₀ p.2
  have hbase (i j : Fin (Module.finrank ℝ E)) : A (B i) (B j) =
      DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (g p.1) x₀ i j p.2 := by
    rw [metricFlatModelInChart_apply_of_target (I := I) (g p.1) x₀
      (interior_subset hp.2)]
    rfl
  change A v w = _
  calc
    A v w = A (∑ i, B.repr v i • B i) (∑ j, B.repr w j • B j) := by
      rw [B.sum_repr, B.sum_repr]
    _ = ∑ i, ∑ j, (B.repr v i * B.repr w j) *
          DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (g p.1) x₀ i j p.2 := by
      simp only [map_sum, map_smul, sum_apply, smul_apply,
        smul_eq_mul, Finset.mul_sum, hbase]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring

theorem contDiffOn_inverseMetricFlatModelInChart_of_chartGramSmoothOn
    [CompleteSpace E]
    (g : ℝ → SmoothRiemannianMetric I M) (J : Set ℝ)
    (hgram : ∀ (x₀ : M) (i j : Fin (Module.finrank ℝ E)),
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) ∞
        (fun p : ℝ × M =>
          DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) (g p.1) x₀ p.2 i j)
        (J ×ˢ (trivializationAt E (TangentSpace I) x₀).baseSet))
    (x₀ : M) :
    ContDiffOn ℝ ∞ (fun p : ℝ × E => ContinuousLinearMap.inverse
      (metricFlatModelInChart (I := I) (g p.1) x₀ p.2))
      (J ×ˢ interior (extChartAt I x₀).target) := by
  intro p hp
  have hi : ContDiffAt ℝ ∞ (fun A : E →L[ℝ] (E →L[ℝ] ℝ) => A.inverse)
      (metricFlatModelInChart (I := I) (g p.1) x₀ p.2) :=
    (metricFlatModelInChart_isInvertible_of_mem (I := I) (g p.1) x₀
      (interior_subset hp.2)).contDiffAt_map_inverse
  exact hi.comp_contDiffWithinAt
    (f := fun q : ℝ × E => metricFlatModelInChart (I := I) (g q.1) x₀ q.2)
    p (contDiffOn_metricFlatModelInChart_of_chartGramSmoothOn g J hgram x₀ p hp)

theorem contDiffOn_leviCivitaChristoffelModelRHS_of_chartGramSmoothOn
    [I.Boundaryless]
    [CompleteSpace E]
    (g : ℝ → SmoothRiemannianMetric I M) (J : Set ℝ)
    (hgram : ∀ (x₀ : M) (i j : Fin (Module.finrank ℝ E)),
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) ∞
        (fun p : ℝ × M =>
          DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) (g p.1) x₀ p.2 i j)
        (J ×ˢ (trivializationAt E (TangentSpace I) x₀).baseSet))
    (hJ : UniqueDiffOn ℝ J) (x₀ : M)
    (i j k : CoordinateIdx (𝕜 := ℝ) E) :
    ContDiffOn ℝ ∞
      (fun p : ℝ × E => leviCivitaChristoffelModelRHS (I := I) (g p.1) x₀ i j k p.2)
      (J ×ˢ interior (extChartAt I x₀).target) := by
  have hf (a b : CoordinateIdx (𝕜 := ℝ) E) :
      ContDiffOn ℝ ∞
        (fun p : ℝ × E =>
          metricFlatModelInChartComponent (I := I) (g p.1) x₀ a b p.2)
        (J ×ˢ interior (extChartAt I x₀).target) :=
    ((contDiffOn_metricFlatModelInChart_of_chartGramSmoothOn g J hgram x₀).clm_apply
      (contDiffOn_const (c := (Module.finBasis ℝ E) a))).clm_apply
      (contDiffOn_const (c := (Module.finBasis ℝ E) b))
  have hd (a b m : CoordinateIdx (𝕜 := ℝ) E) :
      ContDiffOn ℝ ∞ (fun p : ℝ × E => fderivWithin ℝ
        (metricFlatModelInChartComponent (I := I) (g p.1) x₀ a b)
        (Set.range I) p.2 ((Module.finBasis ℝ E) m))
        (J ×ˢ interior (extChartAt I x₀).target) := by
    have hh := (spatialFDeriv_contDiffOn
      (G := fun t y => metricFlatModelInChartComponent (I := I) (g t) x₀ a b y)
      hJ isOpen_interior (hf a b)).clm_apply
      (contDiffOn_const (c := (Module.finBasis ℝ E) m))
    rw [I.range_eq_univ]
    simp only [fderivWithin_univ]
    exact hh
  have hinv (a b : CoordinateIdx (𝕜 := ℝ) E) :
      ContDiffOn ℝ ∞ (fun p : ℝ × E => (Module.finBasis ℝ E).coord a
        (ContinuousLinearMap.inverse
          (metricFlatModelInChart (I := I) (g p.1) x₀ p.2)
          (LinearMap.toContinuousLinearMap ((Module.finBasis ℝ E).coord b))))
        (J ×ˢ interior (extChartAt I x₀).target) :=
    (LinearMap.toContinuousLinearMap ((Module.finBasis ℝ E).coord a)).contDiff.comp_contDiffOn
      ((contDiffOn_inverseMetricFlatModelInChart_of_chartGramSmoothOn g J hgram x₀).clm_apply
        (contDiffOn_const
          (c := LinearMap.toContinuousLinearMap ((Module.finBasis ℝ E).coord b))))
  unfold leviCivitaChristoffelModelRHS
  exact contDiffOn_const.mul (ContDiffOn.sum fun l _ =>
    (hinv k l).mul (((hd j l i).add (hd i l j)).sub (hd i j l)))

end DifferentialGeometry.Geometry.Connection
