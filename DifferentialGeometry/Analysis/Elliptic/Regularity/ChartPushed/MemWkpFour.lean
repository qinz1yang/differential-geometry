module

public import DifferentialGeometry.Analysis.Elliptic.Regularity.ChartPushed.MemWkpThree
public import DifferentialGeometry.Analysis.Elliptic.Regularity.DiffChart.ResidualRegularity.BilinearH1ComplFromDomainPow
public import DifferentialGeometry.Analysis.Elliptic.Regularity.DiffChart.ResidualRegularity.ChosenFirstPartialW1p
public import DifferentialGeometry.Analysis.Elliptic.Regularity.DiffChart.TwiceDifferentiated.DerivedData
public import DifferentialGeometry.Analysis.Elliptic.Regularity.DiffChart.TwiceDifferentiated.VariationalIdentity
public import DifferentialGeometry.Analysis.Elliptic.Regularity.Iterated.BaseFChart.MemWkpTwoTwo

@[expose] public section

noncomputable section

open Bundle Manifold Set MeasureTheory Filter Topology Function
open scoped Manifold Topology ContDiff Matrix InnerProductSpace BigOperators
  RealInnerProductSpace ENNReal NNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

section ChosenFirstPartialW2p

open Bundle Manifold Set MeasureTheory Filter Topology Function
open scoped Manifold Topology ContDiff Matrix InnerProductSpace BigOperators
  RealInnerProductSpace ENNReal

namespace DifferentialGeometry.Analysis.Elliptic.Regularity.ChartPushed




variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

open DifferentialGeometry.Analysis.Integration.Measure.Riemannian

open DifferentialGeometry.Analysis.Elliptic.Regularity.ChartBilinear.H1Compl
open DifferentialGeometry.Analysis.Elliptic.Regularity.H1Compl
open DifferentialGeometry.Analysis.Elliptic.Regularity.H1Compl
open DifferentialGeometry.Analysis.Elliptic.Regularity.LaplacianDomain.Chart
open DifferentialGeometry.Analysis.Elliptic.Regularity.DiffChart.ResidualRegularity
open DifferentialGeometry.Analysis.Elliptic.Regularity.DiffChart.ResidualRegularity
open DifferentialGeometry.Analysis.Sobolev.Chart

local notation "EuclN" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

variable [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

omit [NeZero (Module.finrank ℝ E)] in
theorem chartPushedChosenFirstPartial_memWkp_two_of_memWkp_three
    (g : SmoothRiemannianMetric I M) (α : M)
    {u_h : H1Compl (I := I) (M := M) g}
    (h_chartPushed_memWkp32 :
      DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp
        (d := Module.finrank ℝ E) 3 2
        (chartPushed (I := I) (M := M)
          (chartAtlasPOU I M) α
          ((LaplacianDomain.H1ComplToLp (I := I) (M := M) g u_h :
            Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) : M → ℝ))
        (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α))
    (l₁ : Fin (Module.finrank ℝ E)) :
    DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp
      (d := Module.finrank ℝ E) 2 2
      (chartPushedChosenFirstPartial (I := I) (M := M) g α u_h l₁)
      (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α) := by
  exact h_chartPushed_memWkp32.chosenWeakPartial_mem l₁

theorem diffChartBilinearH1Compl_u_chart_deriv_memWkp_two
    (g : SmoothRiemannianMetric I M) (α : M)
    (l₁ : Fin (Module.finrank ℝ E))
    {u_h : H1Compl g} (hu_h : u_h ∈ Iterated.laplacianDomainPow (I := I) (M := M) g 2)
    (h_base_f_chart_memW1p : DeGiorgi.MemW1p (d := Module.finrank ℝ E) 2
      (chartBilinearH1ComplDataOfLaplacianDomain (I := I) (M := M) g α
        (Iterated.laplacianDomainPow_succ_subset_laplacianDomain
          (I := I) (M := M) g 1 hu_h)).fChart
      (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α))
    (h_once_identity :
      ∀ ψ : EuclN → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
        tsupport ψ ⊆ Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α →
        (∫ y in Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α,
          (∑ i : Fin (Module.finrank ℝ E),
            ∑ j : Fin (Module.finrank ℝ E),
              weightedInvGramOnEuclid (I := I) g α i j y *
                (chosenSecondPartialChartPushedU
                  (I := I) (M := M) g α u_h i l₁) y *
                (fderiv ℝ ψ y) (EuclideanSpace.single j 1))
          ∂(volume : Measure EuclN)) +
        (∫ y in Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α,
          densityOnEuclid (I := I) g α y *
            (chartBilinearH1ComplDataOfLaplacianDomain (I := I) (M := M) g α
              (Iterated.laplacianDomainPow_succ_subset_laplacianDomain
                (I := I) (M := M) g 1 hu_h)).weakPartial l₁ y * ψ y
          ∂(volume : Measure EuclN)) =
        (∫ y in Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α,
          densityOnEuclid (I := I) g α y *
            chosenFChartDeriv (I := I) (M := M) g α hu_h l₁ y * ψ y
          ∂(volume : Measure EuclN)) -
        (∫ y in Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α,
          (∑ i : Fin (Module.finrank ℝ E),
            ∑ j : Fin (Module.finrank ℝ E),
              DiffChart.Differentiated.weightedInvGramDerivOnEuclid (I := I) g α i j l₁ y *
                (chartBilinearH1ComplDataOfLaplacianDomain (I := I) (M := M) g α
                  (Iterated.laplacianDomainPow_succ_subset_laplacianDomain
                    (I := I) (M := M) g 1 hu_h)).weakPartial i y *
                (fderiv ℝ ψ y) (EuclideanSpace.single j 1))
          ∂(volume : Measure EuclN)) -
        (∫ y in Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α,
          DiffChart.Differentiated.densityDerivOnEuclid (I := I) g α l₁ y *
            (chartBilinearH1ComplDataOfLaplacianDomain (I := I) (M := M) g α
              (Iterated.laplacianDomainPow_succ_subset_laplacianDomain
                (I := I) (M := M) g 1 hu_h)).uChart y * ψ y
          ∂(volume : Measure EuclN)) +
        (∫ y in Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α,
          DiffChart.Differentiated.densityDerivOnEuclid (I := I) g α l₁ y *
            (chartBilinearH1ComplDataOfLaplacianDomain (I := I) (M := M) g α
              (Iterated.laplacianDomainPow_succ_subset_laplacianDomain
                (I := I) (M := M) g 1 hu_h)).fChart y * ψ y
          ∂(volume : Measure EuclN)))
    (h_chartPushed_memWkp32 :
      DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp
        (d := Module.finrank ℝ E) 3 2
        (chartPushed (I := I) (M := M)
          (chartAtlasPOU I M) α
          ((LaplacianDomain.H1ComplToLp (I := I) (M := M) g u_h :
            Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) : M → ℝ))
        (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α)) :
    DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp
      (d := Module.finrank ℝ E) 2 2
      (diffChartBilinearH1ComplDataOfLaplacianDomainPowTwo
        (I := I) (M := M) g α hu_h l₁
        h_base_f_chart_memW1p h_once_identity).uChartDeriv
      (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α) := by
  classical
  change DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp
    (d := Module.finrank ℝ E) 2 2
    (((chartPushedWeakPartialLp (I := I) (M := M) g α l₁
      (chartPushedPartialLipschitzCanonical (I := I) (M := M) g α l₁) u_h
     ) : EuclN → ℝ))
    (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α)
  have h_chosenFirst_memWkp_two :=
    chartPushedChosenFirstPartial_memWkp_two_of_memWkp_three
      (I := I) (M := M) g α h_chartPushed_memWkp32 l₁
  have h_ae := chartPushedWeakPartialLp_ae_eq_chosenFirstPartial_on_chartTarget
    (I := I) (M := M) g α hu_h l₁
  exact (DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp_congr_ae
    (k := 2) (p := 2) (by norm_num : (1 : ℝ≥0∞) ≤ 2)
    (Sobolev.Chart.chartTargetEuclid_isOpen (I := I) (M := M) α) h_ae.symm).mp
    h_chosenFirst_memWkp_two




end DifferentialGeometry.Analysis.Elliptic.Regularity.ChartPushed

end ChosenFirstPartialW2p

section ChosenFirstPartialChartH2

open Bundle Manifold Set MeasureTheory Filter Topology Function
open scoped Manifold Topology ContDiff Matrix InnerProductSpace BigOperators
  RealInnerProductSpace ENNReal NNReal

namespace DifferentialGeometry.Analysis.Elliptic.Regularity.ChartPushed




variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

open DifferentialGeometry.Analysis.Integration.Measure.Riemannian

open DifferentialGeometry.Analysis.Elliptic.Regularity.ChartBilinear.H1Compl
open DifferentialGeometry.Analysis.Elliptic.Regularity.LaplacianDomain.Chart
open DifferentialGeometry.Analysis.Elliptic.Regularity.DiffChart.ResidualRegularity
open DifferentialGeometry.Analysis.Elliptic.Regularity.DiffChart.ResidualRegularity
open DifferentialGeometry.Analysis.Sobolev.Chart

local notation "EuclN" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

variable [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

noncomputable def chosenMixedSecondPartial
    (g : SmoothRiemannianMetric I M) (α : M)
    (u_h : H1Compl (I := I) (M := M) g)
    (l i : Fin (Module.finrank ℝ E)) : EuclN → ℝ :=
  DifferentialGeometry.Analysis.Sobolev.Euclidean.chosenWeakPartialOrZero
    (d := Module.finrank ℝ E) 2 i
    (chartPushedChosenFirstPartial (I := I) (M := M) g α u_h l)
    (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α)

omit [NeZero (Module.finrank ℝ E)] in
theorem target_iff_per_direction
    (g : SmoothRiemannianMetric I M) (α : M)
    (u_h : H1Compl (I := I) (M := M) g) (l : Fin (Module.finrank ℝ E)) :
    DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp
      (d := Module.finrank ℝ E) 2 2
      (chartPushedChosenFirstPartial (I := I) (M := M) g α u_h l)
      (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α) ↔
    DeGiorgi.MemW1p (d := Module.finrank ℝ E) 2
      (chartPushedChosenFirstPartial (I := I) (M := M) g α u_h l)
      (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α) ∧
    ∀ i : Fin (Module.finrank ℝ E),
      DeGiorgi.MemW1p (d := Module.finrank ℝ E) 2
        (chosenMixedSecondPartial (I := I) (M := M) g α u_h l i)
        (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α) := by
  constructor
  · intro h
    rw [DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp_succ] at h
    exact ⟨h.1, fun i =>
      DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp.one_iff_memW1p.mp
        (h.2 i)⟩
  · rintro ⟨h_first, h_second⟩
    rw [DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp_succ]
    exact ⟨h_first, fun i =>
      DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp.one_iff_memW1p.mpr
        (h_second i)⟩

omit [NeZero (Module.finrank ℝ E)] in
theorem chosenMixedSecondPartial_memW1p_of_chartPushed_memWkp_three
    (g : SmoothRiemannianMetric I M) (α : M)
    (u_h : H1Compl (I := I) (M := M) g)
    (h_chartPushed_memWkp_three :
      DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp
        (d := Module.finrank ℝ E) 3 2
        (DifferentialGeometry.Analysis.Sobolev.Chart.chartPushed
          (I := I) (M := M) (chartAtlasPOU I M) α
          ((LaplacianDomain.H1ComplToLp (I := I) (M := M) g u_h :
            Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) : M → ℝ))
        (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α))
    (l i : Fin (Module.finrank ℝ E)) :
    DeGiorgi.MemW1p (d := Module.finrank ℝ E) 2
      (chosenMixedSecondPartial (I := I) (M := M) g α u_h l i)
      (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α) := by
  have h_first := h_chartPushed_memWkp_three.chosenWeakPartial_mem l
  exact DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp.one_iff_memW1p.mp
    (h_first.chosenWeakPartial_mem i)

theorem chartPushedChosenFirstPartial_memWkp_two_of_chartPushed_memWkp_three
    (g : SmoothRiemannianMetric I M) (α : M)
    {u_h : H1Compl (I := I) (M := M) g}
    (hu_h : u_h ∈ Iterated.laplacianDomainPow (I := I) (M := M) g 2)
    (h_chartPushed_memWkp_three :
      DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp
        (d := Module.finrank ℝ E) 3 2
        (DifferentialGeometry.Analysis.Sobolev.Chart.chartPushed
          (I := I) (M := M) (chartAtlasPOU I M) α
          ((LaplacianDomain.H1ComplToLp (I := I) (M := M) g u_h :
            Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) : M → ℝ))
        (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α))
    (l : Fin (Module.finrank ℝ E)) :
    DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp
      (d := Module.finrank ℝ E) 2 2
      (chartPushedChosenFirstPartial (I := I) (M := M) g α u_h l)
      (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α) := by
  exact (target_iff_per_direction (I := I) (M := M) g α u_h l).mpr
    ⟨chartPushedChosenFirstPartial_memW1p_two
      (I := I) (M := M) g α hu_h l,
     fun i => chosenMixedSecondPartial_memW1p_of_chartPushed_memWkp_three
      (I := I) (M := M) g α u_h h_chartPushed_memWkp_three l i⟩

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
theorem chartPushed_chosenFirstPartial_memWkp_two_two_of_laplacianDomainPow_two
    [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]
    [NeZero (Module.finrank ℝ E)]
    (g : SmoothRiemannianMetric I M) (α : M)
    {u_h : H1Compl (I := I) (M := M) g}
    (hu_h : u_h ∈ Iterated.laplacianDomainPow (I := I) (M := M) g 2)
    (h_chartPushed_memWkp_three :
      DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp
        (d := Module.finrank ℝ E) 3 2
        (DifferentialGeometry.Analysis.Sobolev.Chart.chartPushed
          (I := I) (M := M) (chartAtlasPOU I M) α
          ((LaplacianDomain.H1ComplToLp (I := I) (M := M) g u_h :
            Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) : M → ℝ))
        (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α))
    (l : Fin (Module.finrank ℝ E)) :
    DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp
      (d := Module.finrank ℝ E) 2 2
      (DifferentialGeometry.Analysis.Sobolev.Euclidean.chosenWeakPartialOrZero
        (d := Module.finrank ℝ E) 2 l
        (DifferentialGeometry.Analysis.Sobolev.Chart.chartPushed
          (I := I) (M := M) (chartAtlasPOU I M) α
          ((LaplacianDomain.H1ComplToLp (I := I) (M := M) g u_h :
            Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) : M → ℝ))
        (DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid
          (I := I) (M := M) α))
      (DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid
        (I := I) (M := M) α) := by
  change DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp
    (d := Module.finrank ℝ E) 2 2
    (chartPushedChosenFirstPartial (I := I) (M := M) g α u_h l)
    (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α)
  exact chartPushedChosenFirstPartial_memWkp_two_of_chartPushed_memWkp_three
    (I := I) (M := M) g α hu_h h_chartPushed_memWkp_three l




end DifferentialGeometry.Analysis.Elliptic.Regularity.ChartPushed

end ChosenFirstPartialChartH2

section ChosenFChartDerivMemW1p

open Bundle Manifold Set MeasureTheory Filter Topology Function
open scoped Manifold Topology ContDiff Matrix InnerProductSpace BigOperators
  RealInnerProductSpace ENNReal

namespace DifferentialGeometry.Analysis.Elliptic.Regularity.ChartPushed




variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Analysis.Sobolev.Chart
open DifferentialGeometry.Analysis.Elliptic.Regularity.DiffChart.ResidualRegularity
open DifferentialGeometry.Analysis.Elliptic.Regularity.DiffChart.ResidualRegularity
open DifferentialGeometry.Analysis.Elliptic.Regularity.LaplacianDomain.Chart

local notation "EuclN" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

variable [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

omit [SigmaCompactSpace M] [NeZero (Module.finrank ℝ E)] in
theorem chosenFChartDeriv_memW1p_of_base_memWkp_two_two
    (g : SmoothRiemannianMetric I M) (α : M)
    {u_h : H1Compl (I := I) (M := M) g}
    (hu_h : u_h ∈ Iterated.laplacianDomainPow (I := I) (M := M) g 2)
    (direction : Fin (Module.finrank ℝ E))
    (h_base_f_chart_memWkp22 :
      DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp
        (d := Module.finrank ℝ E) 2 2
        (chartBilinearH1ComplDataOfLaplacianDomain (I := I) (M := M) g α
          (Iterated.laplacianDomainPow_succ_subset_laplacianDomain
            (I := I) (M := M) g 1 hu_h)).fChart
        (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α)) :
    DeGiorgi.MemW1p (d := Module.finrank ℝ E) 2
      (chosenFChartDeriv (I := I) (M := M) g α hu_h direction)
      (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α) := by
  classical
  unfold chosenFChartDeriv
  have h_step := h_base_f_chart_memWkp22.chosenWeakPartial_mem direction
  rw [DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp.one_iff_memW1p]
    at h_step
  exact h_step




end DifferentialGeometry.Analysis.Elliptic.Regularity.ChartPushed

end ChosenFChartDerivMemW1p

section TwiceDerivedChartBilinearH2Interior

open Bundle Manifold Set MeasureTheory Filter Topology Function
open scoped Manifold Topology ContDiff Matrix InnerProductSpace BigOperators
  RealInnerProductSpace ENNReal NNReal

namespace DifferentialGeometry.Analysis.Elliptic.Regularity.ChartPushed




variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

open DifferentialGeometry.Analysis.Integration.Measure.Riemannian

open DifferentialGeometry.Analysis.Elliptic.Regularity.ChartBilinear.H1Compl
open DifferentialGeometry.Analysis.Elliptic.Regularity.DiffChart.TwiceDifferentiated
open DifferentialGeometry.Analysis.Elliptic.Regularity.DiffChart.ResidualRegularity
open DifferentialGeometry.Analysis.Elliptic.Regularity.Iterated.NirenbergInterior
open DifferentialGeometry.Analysis.Elliptic.Regularity.DiffChart.TwiceDifferentiated
open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Sobolev.Chart

local notation "EuclN" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

theorem twiceDerivedChartBilinear_memWkp_two_two_interior
    [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]
    (g : SmoothRiemannianMetric I M) (α : M)
    {u_h : H1Compl (I := I) (M := M) g}
    (hu_h : u_h ∈ Iterated.laplacianDomainPow (I := I) (M := M) g 2)
    (l₁ l₂ : Fin (Module.finrank ℝ E))
    (h_twice_identity :
      ∀ ψ : EuclN → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
        tsupport ψ ⊆ Chart.chartTargetEuclid (I := I) (M := M) α →
        (∫ y in Chart.chartTargetEuclid (I := I) (M := M) α,
          (∑ i : Fin (Module.finrank ℝ E),
            ∑ j : Fin (Module.finrank ℝ E),
              weightedInvGramOnEuclid (I := I) g α i j y *
                chosenThirdMixedPartialChartPushedU
                  (I := I) (M := M) g α u_h i l₁ l₂ y *
                (fderiv ℝ ψ y) (EuclideanSpace.single j 1))
          ∂(volume : Measure EuclN))
        + (∫ y in Chart.chartTargetEuclid (I := I) (M := M) α,
            densityOnEuclid (I := I) g α y *
              chosenSecondPartialChartPushedU
                (I := I) (M := M) g α u_h l₁ l₂ y * ψ y
            ∂(volume : Measure EuclN)) =
        ∫ y in Chart.chartTargetEuclid (I := I) (M := M) α,
          densityOnEuclid (I := I) g α y *
            effectiveSourceChartSecondOrder (I := I) (M := M) g α l₁ l₂ hu_h y * ψ y
          ∂(volume : Measure EuclN)) :
    ∃ Ω'' : Set EuclN,
      IsOpen Ω'' ∧
      Approximation.Density.chartImagePOUTsupport (I := I) (M := M) α ⊆ Ω'' ∧
      IsCompact (closure Ω'') ∧
      closure Ω'' ⊆ Chart.chartTargetEuclid (I := I) (M := M) α ∧
      DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp
        (d := Module.finrank ℝ E) 2 2
        (chosenSecondPartialChartPushedU
          (I := I) (M := M) g α u_h l₁ l₂) Ω'' := by
  classical
  set D : ChartBilinearH1ComplData (I := I) (M := M) g α :=
    twiceDerivedChartBilinearH1ComplData (I := I) (M := M) g α hu_h l₁ l₂
      h_twice_identity
    with hD_def
  set K_α : Set EuclN := Approximation.Density.chartImagePOUTsupport (I := I) (M := M) α with hK_α_def
  have hK_α_compact : IsCompact K_α :=
    Approximation.Density.chartImagePOUTsupport_isCompact (I := I) (M := M) α
  have hK_α_in_chart : K_α ⊆ Chart.chartTargetEuclid (I := I) (M := M) α :=
    Approximation.Density.chartImagePOUTsupport_subset_target (I := I) (M := M) α
  have h_chart_open : IsOpen (Chart.chartTargetEuclid (I := I) (M := M) α) :=
    DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid_isOpen
      (I := I) (M := M) α
  obtain ⟨R_α, hR_α_pos, hR_α_subset⟩ :=
    hK_α_compact.exists_cthickening_subset_open h_chart_open hK_α_in_chart
  set ε : ℝ := R_α / 16 with hε_def
  have hε_pos : 0 < ε := by positivity
  set R₀ : ℝ := ε with hR₀_def
  have hR₀_pos : 0 < R₀ := hε_pos
  set Ω'' : Set EuclN := Metric.thickening (2 * ε) K_α with hΩ''_def
  have hΩ''_open : IsOpen Ω'' := Metric.isOpen_thickening
  have h_two_ε_pos : 0 < 2 * ε := by positivity
  have hK_α_in_Ω'' : K_α ⊆ Ω'' :=
    Metric.self_subset_thickening h_two_ε_pos K_α
  have h_closureΩ''_sub : closure Ω'' ⊆ Metric.cthickening (2 * ε) K_α := by
    refine closure_minimal (Metric.thickening_subset_cthickening _ _)
      Metric.isClosed_cthickening
  have h_cthick_two_ε_in_chart : Metric.cthickening (2 * ε) K_α ⊆
      Chart.chartTargetEuclid (I := I) (M := M) α := by
    have hle : (2 * ε) ≤ R_α := by change 2 * (R_α / 16) ≤ R_α; linarith
    have h := Metric.cthickening_mono hle K_α
    exact h.trans hR_α_subset
  have h_closureΩ''_in_chart :
      closure Ω'' ⊆ Chart.chartTargetEuclid (I := I) (M := M) α :=
    h_closureΩ''_sub.trans h_cthick_two_ε_in_chart
  have hΩ''_compact_closure : IsCompact (closure Ω'') :=
    hK_α_compact.cthickening.of_isClosed_subset isClosed_closure h_closureΩ''_sub
  have h_room : Metric.cthickening R₀ (closure Ω'') ⊆
      Chart.chartTargetEuclid (I := I) (M := M) α := by
    have h1 : Metric.cthickening R₀ (closure Ω'') ⊆
        Metric.cthickening R₀ (Metric.cthickening (2 * ε) K_α) :=
      Metric.cthickening_subset_of_subset _ h_closureΩ''_sub
    have h2 : Metric.cthickening R₀ (Metric.cthickening (2 * ε) K_α) ⊆
        Metric.cthickening (R₀ + 2 * ε) K_α := by
      apply Metric.cthickening_cthickening_subset
      · positivity
      · positivity
    have h3 : Metric.cthickening (R₀ + 2 * ε) K_α ⊆
        Metric.cthickening R_α K_α := by
      have hle : R₀ + 2 * ε ≤ R_α := by
        change R_α / 16 + 2 * (R_α / 16) ≤ R_α; linarith
      exact Metric.cthickening_mono hle K_α
    exact ((h1.trans h2).trans h3).trans hR_α_subset
  set Ω' : Set EuclN := Metric.thickening (8 * ε) K_α with hΩ'_def
  have hΩ'_open : IsOpen Ω' := Metric.isOpen_thickening
  have h_eight_ε_pos : 0 < 8 * ε := by positivity
  have h_closureΩ'_sub : closure Ω' ⊆ Metric.cthickening (8 * ε) K_α := by
    refine closure_minimal (Metric.thickening_subset_cthickening _ _)
      Metric.isClosed_cthickening
  have h_cthick_eight_ε_in_chart : Metric.cthickening (8 * ε) K_α ⊆
      Chart.chartTargetEuclid (I := I) (M := M) α := by
    have hle : (8 * ε) ≤ R_α := by change 8 * (R_α / 16) ≤ R_α; linarith
    have h := Metric.cthickening_mono hle K_α
    exact h.trans hR_α_subset
  have h_closureΩ'_in_chart :
      closure Ω' ⊆ Chart.chartTargetEuclid (I := I) (M := M) α :=
    h_closureΩ'_sub.trans h_cthick_eight_ε_in_chart
  have hΩ'_compact_closure : IsCompact (closure Ω') :=
    hK_α_compact.cthickening.of_isClosed_subset isClosed_closure h_closureΩ'_sub
  set K_η : Set EuclN := Metric.cthickening (3 * ε) K_α with hK_η_def
  have hK_η_compact : IsCompact K_η := hK_α_compact.cthickening
  set Ω_η : Set EuclN := Metric.thickening (5 * ε) K_α with hΩ_η_def
  have hΩ_η_open : IsOpen Ω_η := Metric.isOpen_thickening
  have hK_η_in_Ω_η : K_η ⊆ Ω_η := by
    refine Metric.cthickening_subset_thickening' (by positivity) (by linarith) K_α
  obtain ⟨δ_η, η, hδ_η_pos, hδ_η_sub_Ωη, hη_smooth, hη_support, hη_range,
      hη_one_on_cthick_K_η, hη_tsupp_in_Ω_η⟩ :=
    DifferentialGeometry.Analysis.Sobolev.Euclidean.exists_smooth_cutoff_with_neighborhood
      (d := Module.finrank ℝ E) hK_η_compact hΩ_η_open hK_η_in_Ω_η
  obtain ⟨N, hN_pos, h_fderiv_eta⟩ :=
    DifferentialGeometry.Analysis.Sobolev.Approximation.Density.exists_grad_bound_of_compactSupport_smooth
      hη_smooth hη_support
  have hN_nn : 0 ≤ N := hN_pos.le
  have hη_one_on_K_η : ∀ x ∈ K_η, η x = 1 := by
    intro x hx
    apply hη_one_on_cthick_K_η
    exact Metric.self_subset_cthickening _ hx
  have hΩ''_sub_K_η : Ω'' ⊆ K_η := by
    intro y hy
    have h1 : y ∈ Metric.cthickening (2 * ε) K_α :=
      Metric.thickening_subset_cthickening _ _ hy
    refine Metric.cthickening_mono (by linarith : (2 * ε) ≤ 3 * ε) K_α h1
  have hη_one_on_Ω'' : ∀ x ∈ Ω'', η x = 1 :=
    fun x hx => hη_one_on_K_η x (hΩ''_sub_K_η hx)
  have hη_in_Ω' : tsupport η ⊆ Ω' := by
    refine hη_tsupp_in_Ω_η.trans ?_
    rw [hΩ_η_def, hΩ'_def]
    exact LaplacianDomain.Chart.thickening_mono_of_lt (by linarith) K_α
  have hh_support_in_Ω' : ∀ {h : ℝ}, |h| ≤ R₀ →
      Metric.cthickening |h| (tsupport η) ⊆ Ω' := by
    intro h hh
    have h_tsupp_in_cthick_5ε : tsupport η ⊆ Metric.cthickening (5 * ε) K_α := by
      refine hη_tsupp_in_Ω_η.trans ?_
      rw [hΩ_η_def]
      exact Metric.thickening_subset_cthickening _ _
    by_cases h_abs : |h| ≤ 0
    · have hh_zero : |h| = 0 := le_antisymm h_abs (abs_nonneg _)
      have hcth_zero : Metric.cthickening |h| (tsupport η) = tsupport η := by
        rw [hh_zero, Metric.cthickening_zero]
        exact (isClosed_tsupport η).closure_eq
      rw [hcth_zero]
      exact hη_in_Ω'
    · have h_abs_pos : 0 < |h| := not_le.mp h_abs
      have h1 : Metric.cthickening |h| (tsupport η) ⊆
          Metric.cthickening |h| (Metric.cthickening (5 * ε) K_α) :=
        Metric.cthickening_subset_of_subset _ h_tsupp_in_cthick_5ε
      have h2 : Metric.cthickening |h| (Metric.cthickening (5 * ε) K_α) ⊆
          Metric.cthickening (|h| + 5 * ε) K_α := by
        apply Metric.cthickening_cthickening_subset
        · exact h_abs_pos.le
        · positivity
      have h_le : |h| + 5 * ε < 8 * ε := by
        calc |h| + 5 * ε ≤ R₀ + 5 * ε := by linarith
          _ = ε + 5 * ε := by rw [hR₀_def]
          _ = 6 * ε := by ring
          _ < 8 * ε := by linarith
      have h3 : Metric.cthickening (|h| + 5 * ε) K_α ⊆ Ω' := by
        rw [hΩ'_def]
        exact Metric.cthickening_subset_thickening' (by linarith) h_le K_α
      exact (h1.trans h2).trans h3
  obtain ⟨MBound, hM_nn, h_uniform_bd⟩ :=
    ChartBilinear.UniformDiffQuotBoundFromDomain.uniform_diffQuot_weakPartial_bound
      (I := I) (M := M) (g := g) (α := α) D
      hη_smooth hη_support hη_range hN_nn h_fderiv_eta
      hΩ'_open h_closureΩ'_in_chart hΩ'_compact_closure
      hη_in_Ω' hR₀_pos hh_support_in_Ω' hη_one_on_Ω'' hΩ''_open.measurableSet
  have h_closureΩ''_in_Ω' : closure Ω'' ⊆ Ω' := by
    exact h_closureΩ''_sub.trans
      (Metric.cthickening_subset_thickening' (by positivity)
        (by linarith : 2 * ε < 8 * ε) K_α)
  have h_uChart_memLp_vol_closureΩ' :
      MemLp D.uChart 2 (volume.restrict (closure Ω')) :=
    ChartBilinear.memLp_volume_restrict_of_memLp_chartPulledWeightedMeasure (I := I) (M := M)
      D.u_chart_memLp_weighted hΩ'_compact_closure
      hΩ'_compact_closure.isClosed.measurableSet h_closureΩ'_in_chart
  have h_uChart_memLp_vol_Ω' :
      MemLp D.uChart 2 (volume.restrict Ω') :=
    h_uChart_memLp_vol_closureΩ'.mono_measure
      (Measure.restrict_mono subset_closure le_rfl)
  have h_dwp_memLp_Ω' : ∀ i, MemLp (D.weakPartial i) 2 (volume.restrict Ω') := by
    intro i
    exact (D.weak_partial_locally_memLp i (closure Ω') hΩ'_compact_closure
      h_closureΩ'_in_chart).mono_measure (Measure.restrict_mono subset_closure le_rfl)
  have h_dwp_loc_Ω' : ∀ i,
      LocallyIntegrable (D.weakPartial i) (volume.restrict Ω') := by
    intro i
    exact (h_dwp_memLp_Ω' i).locallyIntegrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  have h_dwp_weak_Ω' : ∀ i,
      DeGiorgi.HasWeakPartialDeriv (d := Module.finrank ℝ E) i
        (D.weakPartial i) D.uChart Ω' := by
    intro i
    exact DeGiorgi.HasWeakPartialDeriv.restrict hΩ'_open
      (fun y hy => h_closureΩ'_in_chart (subset_closure hy))
      (D.weak_partial_isWeakPartial i)
  have h_uChart_memW1p_Ω' :
      DeGiorgi.MemW1p (d := Module.finrank ℝ E) 2 D.uChart Ω' :=
    ⟨h_uChart_memLp_vol_Ω', fun i =>
      ⟨D.weakPartial i, h_dwp_memLp_Ω' i, h_dwp_weak_Ω' i⟩⟩
  have h_uChart_memWkp_two_Ω'' :
      DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp
        (d := Module.finrank ℝ E) 2 2 D.uChart Ω'' :=
    DifferentialGeometry.Analysis.Sobolev.Euclidean.memWkp_two_two_of_uniform_diffQuot_bound
      (d := Module.finrank ℝ E) hΩ'_open hΩ''_open hΩ''_compact_closure
      h_closureΩ''_in_Ω' h_uChart_memW1p_Ω' h_dwp_weak_Ω' h_dwp_loc_Ω' hR₀_pos
      ⟨MBound, hM_nn, h_uniform_bd⟩
  refine ⟨Ω'', hΩ''_open, hK_α_in_Ω'', hΩ''_compact_closure,
    h_closureΩ''_in_chart, ?_⟩
  exact h_uChart_memWkp_two_Ω''




end DifferentialGeometry.Analysis.Elliptic.Regularity.ChartPushed

end TwiceDerivedChartBilinearH2Interior

section ChartPushedMemWkpFourSmooth


open Bundle Manifold MeasureTheory Set Filter Topology Function
open scoped Manifold Topology ContDiff Matrix InnerProductSpace BigOperators
  RealInnerProductSpace ENNReal NNReal

namespace DifferentialGeometry.Analysis.Elliptic.Regularity.ChartPushed




variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Analysis.Sobolev.Chart

open DifferentialGeometry.Analysis.Elliptic.Regularity.DiffChart.ResidualRegularity
open DifferentialGeometry.Analysis.Elliptic.Regularity.Iterated.NirenbergInterior
open DifferentialGeometry.Analysis.Elliptic.Regularity.DiffChart.TwiceDifferentiated
open DifferentialGeometry.Analysis.Elliptic.Regularity.DiffChart.Differentiated
open DifferentialGeometry.Analysis.Elliptic.Regularity.ChartPushed.MemWkpThreeSmooth
open DifferentialGeometry.Analysis.Elliptic.Regularity.DiffChart.ResidualRegularity

local notation "EuclN" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

variable [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

theorem chosenSecondPartialChartPushedU_memWkp_two_two_of_twice_diff_identity
    (g : SmoothRiemannianMetric I M) (α : M)
    {u_h : H1Compl (I := I) (M := M) g}
    (hu_h : u_h ∈ Iterated.laplacianDomainPow (I := I) (M := M) g 2)
    (l₁ l₂ : Fin (Module.finrank ℝ E))
    (h_twice_identity :
      ∀ ψ : EuclN → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
        tsupport ψ ⊆ Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α →
        (∫ y in Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α,
          (∑ i : Fin (Module.finrank ℝ E),
            ∑ j : Fin (Module.finrank ℝ E),
              weightedInvGramOnEuclid (I := I) g α i j y *
                chosenThirdMixedPartialChartPushedU
                  (I := I) (M := M) g α u_h i l₁ l₂ y *
                (fderiv ℝ ψ y) (EuclideanSpace.single j 1))
          ∂(volume : Measure EuclN))
        + (∫ y in Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α,
            densityOnEuclid (I := I) g α y *
              chosenSecondPartialChartPushedU
                (I := I) (M := M) g α u_h l₁ l₂ y * ψ y
            ∂(volume : Measure EuclN)) =
        ∫ y in Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α,
          densityOnEuclid (I := I) g α y *
            effectiveSourceChartSecondOrder (I := I) (M := M) g α l₁ l₂ hu_h y * ψ y
          ∂(volume : Measure EuclN)) :
    DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp
      (d := Module.finrank ℝ E) 2 2
      (chosenSecondPartialChartPushedU
        (I := I) (M := M) g α u_h l₁ l₂)
      (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α) := by
  classical
  obtain ⟨Ω'', hΩ''_open, hK_α_in_Ω'', hΩ''_compact_closure,
    h_closureΩ''_in_chart, h_memWkp22_Ω''⟩ :=
    twiceDerivedChartBilinear_memWkp_two_two_interior
      (I := I) (M := M) g α hu_h l₁ l₂ h_twice_identity
  set K_α : Set EuclN := Sobolev.Approximation.Density.chartImagePOUTsupport (I := I) (M := M) α with hK_α_def
  have hK_α_compact : IsCompact K_α :=
    Sobolev.Approximation.Density.chartImagePOUTsupport_isCompact (I := I) (M := M) α
  have hK_α_in_chart : K_α ⊆ Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α :=
    Sobolev.Approximation.Density.chartImagePOUTsupport_subset_target (I := I) (M := M) α
  have h_chart_open : IsOpen (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α) :=
    DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid_isOpen
      (I := I) (M := M) α
  have hΩ''_in_chart : Ω'' ⊆ Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α :=
    subset_trans subset_closure h_closureΩ''_in_chart
  have h_ae_zero_off_K_α :
      ∀ᵐ y ∂((volume : Measure EuclN).restrict
        (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α \ K_α)),
        chosenSecondPartialChartPushedU
          (I := I) (M := M) g α u_h l₁ l₂ y = 0 :=
    chosenSecondPartialChartPushedU_ae_zero_off_chartImagePOUTsupport
      (I := I) (M := M) g α hu_h l₁ l₂
  exact memWkp_of_memWkp_of_ae_eq_zero_off_compact (E := E) 2
    h_chart_open hΩ''_open hΩ''_in_chart hK_α_compact hK_α_in_Ω''
    h_memWkp22_Ω'' h_ae_zero_off_K_α

theorem chartPushedChosenFirstPartial_memWkp_three_two_of_twice_diff_identities
    (g : SmoothRiemannianMetric I M) (α : M)
    {u_h : H1Compl (I := I) (M := M) g}
    (hu_h : u_h ∈ Iterated.laplacianDomainPow (I := I) (M := M) g 2)
    (h_twice_identities :
      ∀ l₁ l₂ : Fin (Module.finrank ℝ E),
        ∀ ψ : EuclN → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
          tsupport ψ ⊆ Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α →
          (∫ y in Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α,
            (∑ i : Fin (Module.finrank ℝ E),
              ∑ j : Fin (Module.finrank ℝ E),
                weightedInvGramOnEuclid (I := I) g α i j y *
                  chosenThirdMixedPartialChartPushedU
                    (I := I) (M := M) g α u_h i l₁ l₂ y *
                  (fderiv ℝ ψ y) (EuclideanSpace.single j 1))
            ∂(volume : Measure EuclN))
          + (∫ y in Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α,
              densityOnEuclid (I := I) g α y *
                chosenSecondPartialChartPushedU
                  (I := I) (M := M) g α u_h l₁ l₂ y * ψ y
              ∂(volume : Measure EuclN)) =
          ∫ y in Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α,
            densityOnEuclid (I := I) g α y *
              effectiveSourceChartSecondOrder (I := I) (M := M) g α l₁ l₂ hu_h y * ψ y
            ∂(volume : Measure EuclN))
    (l₁ : Fin (Module.finrank ℝ E)) :
    DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp
      (d := Module.finrank ℝ E) 3 2
      (chartPushedChosenFirstPartial (I := I) (M := M) g α u_h l₁)
      (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α) := by
  classical
  refine ⟨chartPushedChosenFirstPartial_memW1p_two
    (I := I) (M := M) g α hu_h l₁, ?_⟩
  intro l₂
  have h_chosenSecond :
      DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp
        (d := Module.finrank ℝ E) 2 2
        (chosenSecondPartialChartPushedU (I := I) (M := M) g α u_h l₁ l₂)
        (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α) :=
    chosenSecondPartialChartPushedU_memWkp_two_two_of_twice_diff_identity
      (I := I) (M := M) g α hu_h l₁ l₂ (h_twice_identities l₁ l₂)
  change DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp
    (d := Module.finrank ℝ E) 2 2
    (chosenSecondPartialChartPushedU (I := I) (M := M) g α u_h l₁ l₂)
    (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α)
  exact h_chosenSecond

theorem chartPushed_memWkp_four_two_of_laplacianDomainPow_two_of_twice_diff_identities
    (g : SmoothRiemannianMetric I M) (α : M)
    {u_h : H1Compl (I := I) (M := M) g}
    (hu_h : u_h ∈ Iterated.laplacianDomainPow (I := I) (M := M) g 2)
    (h_twice_identities :
      ∀ l₁ l₂ : Fin (Module.finrank ℝ E),
        ∀ ψ : EuclN → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
          tsupport ψ ⊆ Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α →
          (∫ y in Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α,
            (∑ i : Fin (Module.finrank ℝ E),
              ∑ j : Fin (Module.finrank ℝ E),
                weightedInvGramOnEuclid (I := I) g α i j y *
                  chosenThirdMixedPartialChartPushedU
                    (I := I) (M := M) g α u_h i l₁ l₂ y *
                  (fderiv ℝ ψ y) (EuclideanSpace.single j 1))
            ∂(volume : Measure EuclN))
          + (∫ y in Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α,
              densityOnEuclid (I := I) g α y *
                chosenSecondPartialChartPushedU
                  (I := I) (M := M) g α u_h l₁ l₂ y * ψ y
              ∂(volume : Measure EuclN)) =
          ∫ y in Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α,
            densityOnEuclid (I := I) g α y *
              effectiveSourceChartSecondOrder (I := I) (M := M) g α l₁ l₂ hu_h y * ψ y
            ∂(volume : Measure EuclN)) :
    DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp
      (d := Module.finrank ℝ E) 4 2
      (DifferentialGeometry.Analysis.Sobolev.Chart.chartPushed
        (I := I) (M := M) (chartAtlasPOU I M) α
        ((LaplacianDomain.H1ComplToLp (I := I) (M := M) g u_h :
          Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) : M → ℝ))
      (DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid
        (I := I) (M := M) α) := by
  classical
  refine ⟨chartPushed_memW1p_of_laplacianDomainPow_two
    (I := I) (M := M) g α hu_h, ?_⟩
  intro l₁
  change DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp
    (d := Module.finrank ℝ E) 3 2
    (chartPushedChosenFirstPartial (I := I) (M := M) g α u_h l₁)
    (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α)
  exact chartPushedChosenFirstPartial_memWkp_three_two_of_twice_diff_identities
    (I := I) (M := M) g α hu_h h_twice_identities l₁

theorem laplacianDomainPow_memWkpChart_four_two_of_twice_diff_identities
    (g : SmoothRiemannianMetric I M)
    {u_h : H1Compl (I := I) (M := M) g}
    (hu_h : u_h ∈ Iterated.laplacianDomainPow (I := I) (M := M) g 2)
    (h_twice_identities :
      ∀ α : M, ∀ l₁ l₂ : Fin (Module.finrank ℝ E),
        ∀ ψ : EuclN → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
          tsupport ψ ⊆ Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α →
          (∫ y in Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α,
            (∑ i : Fin (Module.finrank ℝ E),
              ∑ j : Fin (Module.finrank ℝ E),
                weightedInvGramOnEuclid (I := I) g α i j y *
                  chosenThirdMixedPartialChartPushedU
                    (I := I) (M := M) g α u_h i l₁ l₂ y *
                  (fderiv ℝ ψ y) (EuclideanSpace.single j 1))
            ∂(volume : Measure EuclN))
          + (∫ y in Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α,
              densityOnEuclid (I := I) g α y *
                chosenSecondPartialChartPushedU
                  (I := I) (M := M) g α u_h l₁ l₂ y * ψ y
              ∂(volume : Measure EuclN)) =
          ∫ y in Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α,
            densityOnEuclid (I := I) g α y *
              effectiveSourceChartSecondOrder (I := I) (M := M) g α l₁ l₂ hu_h y * ψ y
            ∂(volume : Measure EuclN)) :
    DifferentialGeometry.Analysis.Sobolev.Chart.MemWkpChart
      (I := I) (M := M) 4 2
      ((LaplacianDomain.H1ComplToLp (I := I) (M := M) g u_h :
        Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) : M → ℝ) ∧
    DifferentialGeometry.Analysis.Sobolev.Chart.wkpNormChart
      (I := I) (M := M) 4 2
      ((LaplacianDomain.H1ComplToLp (I := I) (M := M) g u_h :
        Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) : M → ℝ) < ⊤ := by
  have h_mem : DifferentialGeometry.Analysis.Sobolev.Chart.MemWkpChart
      (I := I) (M := M) 4 2
      ((LaplacianDomain.H1ComplToLp (I := I) (M := M) g u_h :
        Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) : M → ℝ) := by
    intro α
    exact chartPushed_memWkp_four_two_of_laplacianDomainPow_two_of_twice_diff_identities
      (I := I) (M := M) g α hu_h (h_twice_identities α)
  exact ⟨h_mem, wkpNormChart_lt_top_of_memWkpChart
    (I := I) (M := M) (k := 4) (p := 2) (by norm_num) h_mem⟩




end DifferentialGeometry.Analysis.Elliptic.Regularity.ChartPushed

end ChartPushedMemWkpFourSmooth

section ChartPushedMemWkpFour

open Bundle Manifold MeasureTheory Set Filter Topology Function
open scoped Manifold Topology ContDiff Matrix InnerProductSpace BigOperators
  RealInnerProductSpace ENNReal NNReal

namespace DifferentialGeometry.Analysis.Elliptic.Regularity.ChartPushed




variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Analysis.Sobolev.Chart

open DifferentialGeometry.Analysis.Elliptic.Regularity.DiffChart.ResidualRegularity
open DifferentialGeometry.Analysis.Elliptic.Regularity.Iterated.NirenbergInterior
open DifferentialGeometry.Analysis.Elliptic.Regularity.DiffChart.TwiceDifferentiated
open DifferentialGeometry.Analysis.Elliptic.Regularity.Iterated.BaseFChart
open DifferentialGeometry.Analysis.Elliptic.Regularity.DiffChart.TwiceDifferentiated

local notation "EuclN" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

variable [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

private lemma twice_diff_identities_at
    (g : SmoothRiemannianMetric I M) (α : M)
    {u_h : H1Compl (I := I) (M := M) g}
    (hu_h : u_h ∈ Iterated.laplacianDomainPow (I := I) (M := M) g 2) :
    ∀ l₁ l₂ : Fin (Module.finrank ℝ E),
      ∀ ψ : EuclN → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
        tsupport ψ ⊆ Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α →
        (∫ y in Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α,
          (∑ i : Fin (Module.finrank ℝ E),
            ∑ j : Fin (Module.finrank ℝ E),
              weightedInvGramOnEuclid (I := I) g α i j y *
                chosenThirdMixedPartialChartPushedU
                  (I := I) (M := M) g α u_h i l₁ l₂ y *
                (fderiv ℝ ψ y) (EuclideanSpace.single j 1))
          ∂(volume : Measure EuclN))
        + (∫ y in Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α,
            densityOnEuclid (I := I) g α y *
              chosenSecondPartialChartPushedU
                (I := I) (M := M) g α u_h l₁ l₂ y * ψ y
            ∂(volume : Measure EuclN)) =
        ∫ y in Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α,
          densityOnEuclid (I := I) g α y *
            effectiveSourceChartSecondOrder (I := I) (M := M) g α l₁ l₂ hu_h y * ψ y
          ∂(volume : Measure EuclN) := by
  intro l₁ l₂ ψ hψ_smooth hψ_cs hψ_support
  have h_base_f_chart_memWkp22 :=
    base_f_chart_memWkp_two_two
      (I := I) (M := M) g α hu_h
  have h_chosenFChartDeriv_memW1p :=
    chosenFChartDeriv_memW1p_of_base_memWkp_two_two
      (I := I) (M := M) g α hu_h l₁ h_base_f_chart_memWkp22
  exact twice_differentiated_variational_identity_holds
    (I := I) (M := M) g α hu_h l₁ l₂ h_chosenFChartDeriv_memW1p
    hψ_smooth hψ_cs hψ_support

theorem chartPushed_memWkp_four_two_of_laplacianDomainPow_two
    (g : SmoothRiemannianMetric I M) (α : M)
    {u_h : H1Compl (I := I) (M := M) g}
    (hu_h : u_h ∈ Iterated.laplacianDomainPow (I := I) (M := M) g 2) :
    DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp
      (d := Module.finrank ℝ E) 4 2
      (DifferentialGeometry.Analysis.Sobolev.Chart.chartPushed
        (I := I) (M := M) (chartAtlasPOU I M) α
        ((LaplacianDomain.H1ComplToLp (I := I) (M := M) g u_h :
          Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) : M → ℝ))
      (DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid
        (I := I) (M := M) α) :=
  chartPushed_memWkp_four_two_of_laplacianDomainPow_two_of_twice_diff_identities
    (I := I) (M := M) g α hu_h
    (twice_diff_identities_at (I := I) (M := M) g α hu_h)

theorem laplacianDomainPow_memWkpChart_four_two_of_laplacianDomainPow_two
    (g : SmoothRiemannianMetric I M)
    {u_h : H1Compl (I := I) (M := M) g}
    (hu_h : u_h ∈ Iterated.laplacianDomainPow (I := I) (M := M) g 2) :
    DifferentialGeometry.Analysis.Sobolev.Chart.MemWkpChart
      (I := I) (M := M) 4 2
      ((LaplacianDomain.H1ComplToLp (I := I) (M := M) g u_h :
        Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) : M → ℝ) ∧
    DifferentialGeometry.Analysis.Sobolev.Chart.wkpNormChart
      (I := I) (M := M) 4 2
      ((LaplacianDomain.H1ComplToLp (I := I) (M := M) g u_h :
        Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) : M → ℝ) < ⊤ :=
  laplacianDomainPow_memWkpChart_four_two_of_twice_diff_identities
    (I := I) (M := M) g hu_h
    (fun α => twice_diff_identities_at (I := I) (M := M) g α hu_h)




end DifferentialGeometry.Analysis.Elliptic.Regularity.ChartPushed

end ChartPushedMemWkpFour

end
