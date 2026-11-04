module

public import DifferentialGeometry.Analysis.Elliptic.Regularity.DiffChart.Differentiated.DerivedH2Interior
public import DifferentialGeometry.Analysis.Sobolev.Euclidean.SupportAndDomain.IteratedSobolevSupportPromotion

@[expose] public section

open DifferentialGeometry.Geometry.Curvature

noncomputable section

open Bundle Manifold MeasureTheory Set Filter Topology Function
open scoped Manifold Topology ContDiff Matrix InnerProductSpace BigOperators
  RealInnerProductSpace ENNReal NNReal

namespace DifferentialGeometry
namespace Analysis
namespace Laplacian
namespace ChartPushedMemWkpThreeSmooth

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Analysis.Sobolev.Chart
open DifferentialGeometry.Analysis.Laplacian.ChartBilinearH1Compl
open DifferentialGeometry.Analysis.Laplacian.CanonicalDerivedChartBilinearH1ComplData
open DifferentialGeometry.Analysis.Laplacian.DerivedChartBilinearH2Interior
open DifferentialGeometry.Analysis.Laplacian.ChartPushedMemWkpThree
open DifferentialGeometry.Analysis.Laplacian.DiffChartChosenFirstPartial
open DifferentialGeometry.Analysis.Laplacian.LaplacianDomainChartData
open DifferentialGeometry.Analysis.Laplacian.H1ComplWeakPartialLimit
open DifferentialGeometry.Analysis.Laplacian.H1ComplGradientH1LipschitzBound

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

local notation "EuclN" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

variable [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] in
theorem memWkp_of_memWkp_of_ae_eq_zero_off_compact
    (k : ℕ)
    {Ω Ω' K : Set EuclN}
    (hΩ_open : IsOpen Ω) (hΩ'_open : IsOpen Ω')
    (hΩ'_in_Ω : Ω' ⊆ Ω)
    (hK_compact : IsCompact K) (hK_in_Ω' : K ⊆ Ω')
    {u : EuclN → ℝ}
    (hu_local : DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp
      (d := Module.finrank ℝ E) k 2 u Ω')
    (hu_ae_zero : ∀ᵐ y ∂((volume : Measure EuclN).restrict (Ω \ K)),
      u y = 0) :
    DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp
      (d := Module.finrank ℝ E) k 2 u Ω :=
  DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp.extend_of_ae_zero_off_compact
    (d := Module.finrank ℝ E) (k := k) (p := 2) (by norm_num)
    hΩ_open hΩ'_open hK_compact hK_in_Ω' hΩ'_in_Ω hu_ae_zero hu_local

theorem chartPushed_chosenFirstPartial_memWkp_two_two
    (g : SmoothRiemannianMetric I M) (α : M)
    {u_h : H1Compl (I := I) (M := M) g}
    (hu_h : u_h ∈ laplacianDomainPow (I := I) (M := M) g 2)
    (i : Fin (Module.finrank ℝ E)) :
    DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp
      (d := Module.finrank ℝ E) 2 2
      (DifferentialGeometry.Analysis.Sobolev.Euclidean.chosenWeakPartialOrZero
        (d := Module.finrank ℝ E) 2 i
        (DifferentialGeometry.Analysis.Sobolev.Chart.chartPushed
          (I := I) (M := M) (chartAtlasPOU I M) α
          ((H1ComplToLp (I := I) (M := M) g u_h :
            Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) : M → ℝ))
        (chartTargetEuclid (I := I) (M := M) α))
      (chartTargetEuclid (I := I) (M := M) α) := by
  classical
  set D : ChartBilinearH1ComplData (I := I) (M := M) g α :=
    canonicalDerivedChartBilinearH1ComplData (I := I) (M := M) g α i hu_h
    with hD_def
  obtain ⟨Ω'', hΩ''_open, hΩ''_compact_closure, hΩ''_in_chart, hK_in_Ω'',
    h_D_uChart_memWkp22_Ω''⟩ :=
    derivedChartBilinear_memWkp_two_two_interior (I := I) (M := M) g α i hu_h
  set K_α : Set EuclN := chartImagePOUTsupport (I := I) (M := M) α with hK_α_def
  have hK_α_compact : IsCompact K_α :=
    chartImagePOUTsupport_isCompact (I := I) (M := M) α
  have hK_α_in_chart : K_α ⊆ chartTargetEuclid (I := I) (M := M) α :=
    chartImagePOUTsupport_subset_target (I := I) (M := M) α
  have h_chart_open : IsOpen (chartTargetEuclid (I := I) (M := M) α) :=
    DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid_isOpen
      (I := I) (M := M) α
  have hΩ''_in_chart' : Ω'' ⊆ chartTargetEuclid (I := I) (M := M) α :=
    subset_trans subset_closure hΩ''_in_chart
  have h_D_uChart_eq_base : D.uChart =
      (chartBilinearH1ComplDataOfLaplacianDomain (I := I) (M := M) g α
        (laplacianDomainPow_succ_subset_laplacianDomain (I := I) (M := M) g 1
          hu_h)).weakPartial i := by
    rfl
  have h_D_uChart_ae_zero_off_K_α :
      ∀ᵐ y ∂((volume : Measure EuclN).restrict
        (chartTargetEuclid (I := I) (M := M) α \ K_α)),
        D.uChart y = 0 := by
    rw [h_D_uChart_eq_base]
    exact base_weak_partial_ae_zero_off_chart_image_pou_tsupport (I := I) (M := M) g α
      (laplacianDomainPow_succ_subset_laplacianDomain
        (I := I) (M := M) g 1 hu_h) i
  have h_D_uChart_memWkp22_chart :
      DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp
        (d := Module.finrank ℝ E) 2 2 D.uChart
        (chartTargetEuclid (I := I) (M := M) α) :=
    memWkp_of_memWkp_of_ae_eq_zero_off_compact (E := E) 2
      h_chart_open hΩ''_open hΩ''_in_chart' hK_α_compact hK_in_Ω''
      h_D_uChart_memWkp22_Ω'' h_D_uChart_ae_zero_off_K_α
  have h_D_uChart_ae_eq_chosen :
      D.uChart =ᵐ[(volume : Measure EuclN).restrict
        (chartTargetEuclid (I := I) (M := M) α)]
      chartPushedChosenFirstPartial (I := I) (M := M) g α u_h i := by
    have h_eq : D.uChart = (((chartPushedWeakPartialLp (I := I) (M := M) g α i
        (chartPushedPartialLipschitzCanonical (I := I) (M := M) g α i) u_h
       ) : EuclN → ℝ)) := by
      rw [h_D_uChart_eq_base]
      exact
        chartBilinearH1ComplData_of_laplacianDomain_weak_partial_def
        (I := I) (M := M) g α
        (laplacianDomainPow_succ_subset_laplacianDomain
          (I := I) (M := M) g 1 hu_h) i
    rw [h_eq]
    exact chartPushedWeakPartialLp_ae_eq_chosenFirstPartial_on_chartTarget
      (I := I) (M := M) g α hu_h i
  have h_chosenFirst_memWkp22 :
      DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp
        (d := Module.finrank ℝ E) 2 2
        (chartPushedChosenFirstPartial (I := I) (M := M) g α u_h i)
        (chartTargetEuclid (I := I) (M := M) α) :=
    (DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp_congr_ae
      (d := Module.finrank ℝ E) (by norm_num : (1 : ℝ≥0∞) ≤ 2) h_chart_open
      h_D_uChart_ae_eq_chosen).mp h_D_uChart_memWkp22_chart
  exact h_chosenFirst_memWkp22

theorem chartPushed_memWkp_three_two_of_laplacianDomainPow_two
    (g : SmoothRiemannianMetric I M) (α : M)
    {u_h : H1Compl (I := I) (M := M) g}
    (hu_h : u_h ∈ laplacianDomainPow (I := I) (M := M) g 2) :
    DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp
      (d := Module.finrank ℝ E) 3 2
      (DifferentialGeometry.Analysis.Sobolev.Chart.chartPushed
        (I := I) (M := M) (chartAtlasPOU I M) α
        ((H1ComplToLp (I := I) (M := M) g u_h :
          Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) : M → ℝ))
      (DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid
        (I := I) (M := M) α) := by
  refine chartPushed_memWkp_three_two_of_chosen_partials_memWkp_two_two
    (I := I) (M := M) g α hu_h ?_
  intro i
  exact chartPushed_chosenFirstPartial_memWkp_two_two
    (I := I) (M := M) g α hu_h i

end ChartPushedMemWkpThreeSmooth
end Laplacian
end Analysis
end DifferentialGeometry

end
