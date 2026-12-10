module

public import DifferentialGeometry.Analysis.Elliptic.Regularity.ChartPushed.MemWkpFour
public import DifferentialGeometry.Analysis.Elliptic.Regularity.DiffChart.TwiceDifferentiated.VariationalIdentity
public import DifferentialGeometry.Analysis.Elliptic.Regularity.Iterated.BaseFChart.MemWkpTwoTwo
public import DifferentialGeometry.Analysis.Elliptic.Regularity.Iterated.NirenbergInterior.MixedPartials

@[expose] public section

noncomputable section

open Bundle Manifold Set MeasureTheory Filter Topology Function
open scoped Manifold Topology ContDiff Matrix InnerProductSpace BigOperators
  RealInnerProductSpace ENNReal

namespace DifferentialGeometry.Analysis.Elliptic.Regularity.Iterated.VariationalIdentity




variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

open DifferentialGeometry.Analysis.Integration.Measure.Riemannian

open DifferentialGeometry.Analysis.Elliptic.Regularity.ChartBilinear.H1Compl
open DifferentialGeometry.Analysis.Elliptic.Regularity.LaplacianDomain.Chart
open DifferentialGeometry.Analysis.Elliptic.Regularity.Iterated.NirenbergInterior
open DifferentialGeometry.Analysis.Elliptic.Regularity.DiffChart.ResidualRegularity
open DifferentialGeometry.Analysis.Elliptic.Regularity.DiffChart.ResidualRegularity
open DifferentialGeometry.Analysis.Elliptic.Regularity.DiffChart.Differentiated
open DifferentialGeometry.Analysis.Elliptic.Regularity.DiffChart.TwiceDifferentiated
open DifferentialGeometry.Analysis.Elliptic.Regularity.ChartPushed
open DifferentialGeometry.Analysis.Elliptic.Regularity.Iterated.BaseFChart
open DifferentialGeometry.Analysis.Elliptic.Regularity.Iterated.NirenbergInterior
open DifferentialGeometry.Analysis.Sobolev.Chart
open DifferentialGeometry.Analysis.Sobolev.Euclidean

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

local notation "EuclN" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

variable [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

structure IteratedDiffChartBilinearData
    (g : SmoothRiemannianMetric I M) (α : M)
    (u_h : H1Compl (I := I) (M := M) g) (m : ℕ) where
  directions : Fin m → Fin (Module.finrank ℝ E)
  diffChartForcing : EuclN → ℝ
  fChartEffective_memLp_weighted :
    MemLp diffChartForcing 2
      ((chartPulledWeightedMeasure (I := I) g α).restrict
        (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α))
  m_diff_variational_identity :
    ∀ ψ : EuclN → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α →
      (∫ y in Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α,
        (∑ i : Fin (Module.finrank ℝ E),
          ∑ j : Fin (Module.finrank ℝ E),
            weightedInvGramOnEuclid (I := I) g α i j y *
              chosenMthMixedPartialChartPushedU (I := I) (M := M) g α u_h
                (m + 1) (Fin.cons i directions) y *
              (fderiv ℝ ψ y) (EuclideanSpace.single j 1))
        ∂(volume : Measure EuclN)) +
      (∫ y in Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α,
        densityOnEuclid (I := I) g α y *
          chosenMthMixedPartialChartPushedU (I := I) (M := M) g α u_h
            m directions y * ψ y
        ∂(volume : Measure EuclN)) =
      ∫ y in Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α,
        densityOnEuclid (I := I) g α y * diffChartForcing y * ψ y
        ∂(volume : Measure EuclN)

def IteratedDiffChartBilinearData.mkFromHypotheses
    {g : SmoothRiemannianMetric I M} {α : M}
    {u_h : H1Compl (I := I) (M := M) g} {m : ℕ}
    (directions : Fin m → Fin (Module.finrank ℝ E))
    (diffChartForcing : EuclN → ℝ)
    (fChartEffective_memLp_weighted :
      MemLp diffChartForcing 2
        ((chartPulledWeightedMeasure (I := I) g α).restrict
          (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α)))
    (m_diff_variational_identity :
      ∀ ψ : EuclN → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
        tsupport ψ ⊆ Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α →
        (∫ y in Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α,
          (∑ i : Fin (Module.finrank ℝ E),
            ∑ j : Fin (Module.finrank ℝ E),
              weightedInvGramOnEuclid (I := I) g α i j y *
                chosenMthMixedPartialChartPushedU (I := I) (M := M) g α u_h
                  (m + 1) (Fin.cons i directions) y *
                (fderiv ℝ ψ y) (EuclideanSpace.single j 1))
          ∂(volume : Measure EuclN)) +
        (∫ y in Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α,
          densityOnEuclid (I := I) g α y *
            chosenMthMixedPartialChartPushedU (I := I) (M := M) g α u_h
              m directions y * ψ y
          ∂(volume : Measure EuclN)) =
        ∫ y in Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α,
          densityOnEuclid (I := I) g α y * diffChartForcing y * ψ y
          ∂(volume : Measure EuclN)) :
    IteratedDiffChartBilinearData (I := I) (M := M) g α u_h m :=
  { directions := directions
    diffChartForcing := diffChartForcing
    fChartEffective_memLp_weighted := fChartEffective_memLp_weighted
    m_diff_variational_identity := m_diff_variational_identity }

namespace IteratedDiffChartBilinearData

omit [NeZero (Module.finrank ℝ E)] in
private lemma m_zero_principal_integrand_eq
    {g : SmoothRiemannianMetric I M} {α : M}
    {u_h : H1Compl (I := I) (M := M) g}
    (y : EuclN) (i j : Fin (Module.finrank ℝ E)) :
    weightedInvGramOnEuclid (I := I) g α i j y *
        chosenMthMixedPartialChartPushedU (I := I) (M := M) g α u_h 1
          (Fin.cons i (Fin.elim0)) y *
        (fderiv ℝ (fun _ : EuclN => (0 : ℝ)) y) (EuclideanSpace.single j 1) =
      weightedInvGramOnEuclid (I := I) g α i j y *
        chartPushedChosenFirstPartial (I := I) (M := M) g α u_h i y *
        (fderiv ℝ (fun _ : EuclN => (0 : ℝ)) y) (EuclideanSpace.single j 1) := by
  rw [chosenMthMixedPartialChartPushedU_one_eq_chosenFirstPartial]
  rfl

omit [NeZero (Module.finrank ℝ E)] in
private lemma chosenMthMixed_one_cons_eq_chartPushedChosenFirstPartial
    (g : SmoothRiemannianMetric I M) (α : M)
    (u_h : H1Compl (I := I) (M := M) g)
    (i : Fin (Module.finrank ℝ E)) :
    chosenMthMixedPartialChartPushedU (I := I) (M := M) g α u_h 1
        (Fin.cons i (Fin.elim0)) =
      chartPushedChosenFirstPartial (I := I) (M := M) g α u_h i := by
  rw [chosenMthMixedPartialChartPushedU_one_eq_chosenFirstPartial]
  rfl

omit [NeZero (Module.finrank ℝ E)] in
private lemma chosenMthMixed_zero_elim0_eq_chartPushed
    (g : SmoothRiemannianMetric I M) (α : M)
    (u_h : H1Compl (I := I) (M := M) g) :
    chosenMthMixedPartialChartPushedU (I := I) (M := M) g α u_h 0
        (Fin.elim0) =
      chartPushed (I := I) (M := M) (chartAtlasPOU I M) α
        ((LaplacianDomain.H1ComplToLp (I := I) (M := M) g u_h) : M → ℝ) := rfl

def ofBase
    (g : SmoothRiemannianMetric I M) (α : M)
    {u_h : H1Compl (I := I) (M := M) g}
    (hu_h : u_h ∈ laplacianDomainPow (I := I) (M := M) g 2) :
    IteratedDiffChartBilinearData (I := I) (M := M) g α u_h 0 where
  directions := Fin.elim0
  diffChartForcing :=
    (chartBilinearH1ComplDataOfLaplacianDomain (I := I) (M := M) g α
      (laplacianDomainPow_succ_subset_laplacianDomain
        (I := I) (M := M) g 1 hu_h)).fChart
  fChartEffective_memLp_weighted :=
    (chartBilinearH1ComplDataOfLaplacianDomain (I := I) (M := M) g α
      (laplacianDomainPow_succ_subset_laplacianDomain
        (I := I) (M := M) g 1 hu_h)).f_chart_memLp_weighted
  m_diff_variational_identity := by
    classical
    intro ψ hψ_smooth hψ_cs hψ_support
    set hu_h_lap : u_h ∈ Operator.laplacianDomain (I := I) (M := M) g :=
      laplacianDomainPow_succ_subset_laplacianDomain
        (I := I) (M := M) g 1 hu_h
    set D := chartBilinearH1ComplDataOfLaplacianDomain
      (I := I) (M := M) g α hu_h_lap with hD_def
    have h_base := D.variational_identity ψ hψ_smooth hψ_cs hψ_support
    have h_wp_ae := weakPartial_ae_eq_chartPushedChosenFirstPartial
      (I := I) (M := M) g α hu_h
    have h_u_ae := uChart_ae_eq_chartPushed
      (I := I) (M := M) g α hu_h_lap
    have h_principal_eq :
        ∫ y in Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α,
          (∑ i : Fin (Module.finrank ℝ E),
            ∑ j : Fin (Module.finrank ℝ E),
              weightedInvGramOnEuclid (I := I) g α i j y *
                chosenMthMixedPartialChartPushedU (I := I) (M := M) g α u_h 1
                  (Fin.cons i (Fin.elim0)) y *
                (fderiv ℝ ψ y) (EuclideanSpace.single j 1))
          ∂(volume : Measure EuclN) =
        ∫ y in Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α,
          (∑ i : Fin (Module.finrank ℝ E),
            ∑ j : Fin (Module.finrank ℝ E),
              weightedInvGramOnEuclid (I := I) g α i j y *
                D.weakPartial i y *
                (fderiv ℝ ψ y) (EuclideanSpace.single j 1))
          ∂(volume : Measure EuclN) := by
      refine MeasureTheory.integral_congr_ae ?_
      have h_wp_all : ∀ i, (chartBilinearH1ComplDataOfLaplacianDomain
            (I := I) (M := M) g α hu_h_lap).weakPartial i =ᵐ[
            (volume : Measure EuclN).restrict
              (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α)]
          chartPushedChosenFirstPartial (I := I) (M := M) g α u_h i :=
        fun i => weakPartial_ae_eq_chartPushedChosenFirstPartial
          (I := I) (M := M) g α hu_h i
      have h_ae_eqs : ∀ i,
          ∀ᵐ y ∂((volume : Measure EuclN).restrict
              (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α)),
            chartPushedChosenFirstPartial (I := I) (M := M) g α u_h i y =
            (chartBilinearH1ComplDataOfLaplacianDomain (I := I) (M := M)
              g α hu_h_lap).weakPartial i y := by
        intro i
        filter_upwards [h_wp_all i] with y hy
        exact hy.symm
      have h_all_ae :
          ∀ᵐ y ∂((volume : Measure EuclN).restrict
              (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α)),
            ∀ i : Fin (Module.finrank ℝ E),
              chartPushedChosenFirstPartial (I := I) (M := M) g α u_h i y =
              (chartBilinearH1ComplDataOfLaplacianDomain (I := I) (M := M)
                g α hu_h_lap).weakPartial i y := by
        rw [Filter.eventually_all]
        exact h_ae_eqs
      filter_upwards [h_all_ae] with y hy
      refine Finset.sum_congr rfl ?_
      intro i _
      refine Finset.sum_congr rfl ?_
      intro j _
      rw [chosenMthMixed_one_cons_eq_chartPushedChosenFirstPartial
        (I := I) (M := M) g α u_h i, hy i]
    have h_mass_eq :
        ∫ y in Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α,
          densityOnEuclid (I := I) g α y *
            chosenMthMixedPartialChartPushedU (I := I) (M := M) g α u_h 0
              (Fin.elim0) y * ψ y
          ∂(volume : Measure EuclN) =
        ∫ y in Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α,
          densityOnEuclid (I := I) g α y *
            D.uChart y * ψ y
          ∂(volume : Measure EuclN) := by
      refine MeasureTheory.integral_congr_ae ?_
      filter_upwards [h_u_ae] with y hy
      rw [chosenMthMixed_zero_elim0_eq_chartPushed]
      rw [hy]
    rw [h_principal_eq, h_mass_eq]
    exact h_base

end IteratedDiffChartBilinearData

namespace IteratedDiffChartBilinearData

omit [NeZero (Module.finrank ℝ E)] in
private lemma chosenMthMixed_two_cons_const_eq_chosenSecond
    (g : SmoothRiemannianMetric I M) (α : M)
    (u_h : H1Compl (I := I) (M := M) g)
    (i l : Fin (Module.finrank ℝ E)) :
    chosenMthMixedPartialChartPushedU (I := I) (M := M) g α u_h 2
        (Fin.cons i (fun _ : Fin 1 => l)) =
      chosenSecondPartialChartPushedU (I := I) (M := M) g α u_h i l := by
  apply chosenMthMixedPartialChartPushedU_two_eq_chosenSecondPartialChartPushedU
  · rfl
  · rfl

omit [NeZero (Module.finrank ℝ E)] in
private lemma chosenMthMixed_one_const_eq_chartPushedChosenFirstPartial
    (g : SmoothRiemannianMetric I M) (α : M)
    (u_h : H1Compl (I := I) (M := M) g)
    (l : Fin (Module.finrank ℝ E)) :
    chosenMthMixedPartialChartPushedU (I := I) (M := M) g α u_h 1
        (fun _ : Fin 1 => l) =
      chartPushedChosenFirstPartial (I := I) (M := M) g α u_h l := by
  rw [chosenMthMixedPartialChartPushedU_one_eq_chosenFirstPartial]

def ofDiff
    (g : SmoothRiemannianMetric I M) (α : M)
    {u_h : H1Compl (I := I) (M := M) g}
    (hu_h : u_h ∈ laplacianDomainPow (I := I) (M := M) g 2)
    (l : Fin (Module.finrank ℝ E)) :
    IteratedDiffChartBilinearData (I := I) (M := M) g α u_h 1 where
  directions := fun _ => l
  diffChartForcing :=
    DifferentialGeometry.Analysis.Elliptic.Regularity.DiffChart.Differentiated.diffChartForcing
      (I := I) (M := M) g α l hu_h
  fChartEffective_memLp_weighted :=
    DifferentialGeometry.Analysis.Elliptic.Regularity.DiffChart.Differentiated.diffChartForcing_memLp_two_weighted
      (I := I) (M := M) (g := g) (α := α) (l := l) (hu_h := hu_h)
  m_diff_variational_identity := by
    classical
    intro ψ hψ_smooth hψ_cs hψ_support
    have h_once := derived_chart_variational_identity
      (I := I) (M := M) g α l hu_h hψ_smooth hψ_cs hψ_support
    have h_principal_eq :
        ∫ y in Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α,
          (∑ i : Fin (Module.finrank ℝ E),
            ∑ j : Fin (Module.finrank ℝ E),
              weightedInvGramOnEuclid (I := I) g α i j y *
                chosenMthMixedPartialChartPushedU (I := I) (M := M) g α u_h 2
                  (Fin.cons i (fun _ : Fin 1 => l)) y *
                (fderiv ℝ ψ y) (EuclideanSpace.single j 1))
          ∂(volume : Measure EuclN) =
        ∫ y in Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α,
          (∑ i : Fin (Module.finrank ℝ E),
            ∑ j : Fin (Module.finrank ℝ E),
              weightedInvGramOnEuclid (I := I) g α i j y *
                chosenSecondPartialChartPushedU (I := I) (M := M) g α u_h i l y *
                (fderiv ℝ ψ y) (EuclideanSpace.single j 1))
          ∂(volume : Measure EuclN) := by
      refine MeasureTheory.setIntegral_congr_fun
        (Sobolev.Chart.chartTargetEuclid_isOpen (I := I) (M := M) α).measurableSet ?_
      intro y _hy
      refine Finset.sum_congr rfl ?_
      intro i _
      refine Finset.sum_congr rfl ?_
      intro j _
      rw [chosenMthMixed_two_cons_const_eq_chosenSecond
        (I := I) (M := M) g α u_h i l]
    have h_wp_ae :=
      weakPartial_ae_eq_chartPushedChosenFirstPartial
        (I := I) (M := M) g α hu_h l
    have h_mass_eq :
        ∫ y in Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α,
          densityOnEuclid (I := I) g α y *
            chosenMthMixedPartialChartPushedU (I := I) (M := M) g α u_h 1
              (fun _ : Fin 1 => l) y * ψ y
          ∂(volume : Measure EuclN) =
        ∫ y in Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α,
          densityOnEuclid (I := I) g α y *
            (chartBilinearH1ComplDataOfLaplacianDomain (I := I) (M := M) g α
              (laplacianDomainPow_succ_subset_laplacianDomain
                (I := I) (M := M) g 1 hu_h)).weakPartial l y * ψ y
          ∂(volume : Measure EuclN) := by
      refine MeasureTheory.integral_congr_ae ?_
      filter_upwards [h_wp_ae] with y hy
      rw [chosenMthMixed_one_const_eq_chartPushedChosenFirstPartial
        (I := I) (M := M) g α u_h l]
      rw [← hy]
    rw [h_principal_eq, h_mass_eq]
    exact h_once

end IteratedDiffChartBilinearData

namespace IteratedDiffChartBilinearData

omit [NeZero (Module.finrank ℝ E)] in
private lemma chosenMthMixed_three_cons_two_eq_chosenThird
    (g : SmoothRiemannianMetric I M) (α : M)
    (u_h : H1Compl (I := I) (M := M) g)
    (i l₁ l₂ : Fin (Module.finrank ℝ E)) :
    chosenMthMixedPartialChartPushedU (I := I) (M := M) g α u_h 3
        (Fin.cons i (![l₁, l₂])) =
      chosenThirdMixedPartialChartPushedU (I := I) (M := M) g α u_h i l₁ l₂ := by
  apply chosenMthMixedPartialChartPushedU_three_eq_chosenThirdMixedPartialChartPushedU
  · rfl
  · rfl
  · rfl

omit [NeZero (Module.finrank ℝ E)] in
private lemma chosenMthMixed_two_pair_eq_chosenSecond
    (g : SmoothRiemannianMetric I M) (α : M)
    (u_h : H1Compl (I := I) (M := M) g)
    (l₁ l₂ : Fin (Module.finrank ℝ E)) :
    chosenMthMixedPartialChartPushedU (I := I) (M := M) g α u_h 2
        (![l₁, l₂]) =
      chosenSecondPartialChartPushedU (I := I) (M := M) g α u_h l₁ l₂ := by
  apply chosenMthMixedPartialChartPushedU_two_eq_chosenSecondPartialChartPushedU
  · rfl
  · rfl

def ofDiffTwice
    (g : SmoothRiemannianMetric I M) (α : M)
    {u_h : H1Compl (I := I) (M := M) g}
    (hu_h : u_h ∈ laplacianDomainPow (I := I) (M := M) g 2)
    (l₁ l₂ : Fin (Module.finrank ℝ E)) :
    IteratedDiffChartBilinearData (I := I) (M := M) g α u_h 2 where
  directions := ![l₁, l₂]
  diffChartForcing :=
    DifferentialGeometry.Analysis.Elliptic.Regularity.DiffChart.TwiceDifferentiated.effectiveSourceChartSecondOrder
      (I := I) (M := M) g α l₁ l₂ hu_h
  fChartEffective_memLp_weighted :=
    DifferentialGeometry.Analysis.Elliptic.Regularity.DiffChart.TwiceDifferentiated.fChartEffectiveTwice_memLp_two_weighted
      (I := I) (M := M) (g := g) (α := α) (l₁ := l₁) (l₂ := l₂) (hu_h := hu_h)
  m_diff_variational_identity := by
    classical
    intro ψ hψ_smooth hψ_cs hψ_support
    have h_base_f_chart_memWkp22 :=
      base_f_chart_memWkp_two_two
        (I := I) (M := M) g α hu_h
    have h_chosenFChartDeriv_memW1p :=
      chosenFChartDeriv_memW1p_of_base_memWkp_two_two
        (I := I) (M := M) g α hu_h l₁ h_base_f_chart_memWkp22
    have h_twice := twice_differentiated_variational_identity_holds
      (I := I) (M := M) g α hu_h l₁ l₂ h_chosenFChartDeriv_memW1p
      hψ_smooth hψ_cs hψ_support
    have h_principal_eq :
        ∫ y in Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α,
          (∑ i : Fin (Module.finrank ℝ E),
            ∑ j : Fin (Module.finrank ℝ E),
              weightedInvGramOnEuclid (I := I) g α i j y *
                chosenMthMixedPartialChartPushedU (I := I) (M := M) g α u_h 3
                  (Fin.cons i (![l₁, l₂])) y *
                (fderiv ℝ ψ y) (EuclideanSpace.single j 1))
          ∂(volume : Measure EuclN) =
        ∫ y in Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α,
          (∑ i : Fin (Module.finrank ℝ E),
            ∑ j : Fin (Module.finrank ℝ E),
              weightedInvGramOnEuclid (I := I) g α i j y *
                chosenThirdMixedPartialChartPushedU
                  (I := I) (M := M) g α u_h i l₁ l₂ y *
                (fderiv ℝ ψ y) (EuclideanSpace.single j 1))
          ∂(volume : Measure EuclN) := by
      refine MeasureTheory.setIntegral_congr_fun
        (Sobolev.Chart.chartTargetEuclid_isOpen (I := I) (M := M) α).measurableSet ?_
      intro y _hy
      refine Finset.sum_congr rfl ?_
      intro i _
      refine Finset.sum_congr rfl ?_
      intro j _
      rw [chosenMthMixed_three_cons_two_eq_chosenThird
        (I := I) (M := M) g α u_h i l₁ l₂]
    have h_mass_eq :
        ∫ y in Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α,
          densityOnEuclid (I := I) g α y *
            chosenMthMixedPartialChartPushedU (I := I) (M := M) g α u_h 2
              (![l₁, l₂]) y * ψ y
          ∂(volume : Measure EuclN) =
        ∫ y in Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α,
          densityOnEuclid (I := I) g α y *
            chosenSecondPartialChartPushedU
              (I := I) (M := M) g α u_h l₁ l₂ y * ψ y
          ∂(volume : Measure EuclN) := by
      refine MeasureTheory.setIntegral_congr_fun
        (Sobolev.Chart.chartTargetEuclid_isOpen (I := I) (M := M) α).measurableSet ?_
      intro y _hy
      rw [chosenMthMixed_two_pair_eq_chosenSecond
        (I := I) (M := M) g α u_h l₁ l₂]
    rw [h_principal_eq, h_mass_eq]
    exact h_twice

end IteratedDiffChartBilinearData




end DifferentialGeometry.Analysis.Elliptic.Regularity.Iterated.VariationalIdentity

end
