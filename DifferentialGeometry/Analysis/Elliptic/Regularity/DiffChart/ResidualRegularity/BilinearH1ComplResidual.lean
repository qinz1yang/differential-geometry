module

public import DifferentialGeometry.Analysis.Elliptic.Regularity.DiffChart.ResidualRegularity.BilinearH1ComplResidualMemW1p
public import DifferentialGeometry.Analysis.Elliptic.Regularity.GradInner.Laplacian.LpIdentity

@[expose] public section


noncomputable section

open Bundle Manifold Set MeasureTheory Filter Topology Function
open scoped Manifold Topology ContDiff Matrix InnerProductSpace BigOperators
  RealInnerProductSpace ENNReal

namespace DifferentialGeometry.Analysis.Elliptic.Regularity.DiffChart.ResidualRegularity




variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

open DifferentialGeometry.Analysis.Integration.Measure.Riemannian

open DifferentialGeometry.Analysis.Elliptic.Regularity.ChartBilinear.H1Compl
open DifferentialGeometry.Analysis.Elliptic.Regularity.LaplacianDomain.Chart
open DifferentialGeometry.Analysis.Elliptic.Regularity.GradInner.Laplacian
open DifferentialGeometry.Analysis.Elliptic.Regularity.DiffChart.Differentiated

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

local notation "EuclN" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

variable [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

noncomputable def diffChartBilinearH1ComplDataOfSmoothToH1Compl
    (g : SmoothRiemannianMetric I M) (α : M) (v : SmoothScalar g)
    (direction : Fin (Module.finrank ℝ E))
    (h_identity :
      ∀ ψ : EuclN → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
        tsupport ψ ⊆ Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α →
        (∫ y in Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α,
          (∑ i : Fin (Module.finrank ℝ E),
            ∑ j : Fin (Module.finrank ℝ E),
              weightedInvGramOnEuclid (I := I) g α i j y *
                (chosenSecondPartialChartPushedU
                  (I := I) (M := M) g α (smoothToH1Compl (I := I) (M := M) g v)
                  i direction) y *
                (fderiv ℝ ψ y) (EuclideanSpace.single j 1))
          ∂(volume : Measure EuclN)) +
        (∫ y in Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α,
          densityOnEuclid (I := I) g α y *
            (chartBilinearH1ComplDataOfLaplacianDomain (I := I) (M := M) g α
              (Iterated.laplacianDomainPow_succ_subset_laplacianDomain
                (I := I) (M := M) g 1
                (smoothToH1Compl_mem_laplacianDomainPow_two
                  (I := I) (M := M) g v))).weakPartial direction y * ψ y
          ∂(volume : Measure EuclN)) =
        (∫ y in Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α,
          densityOnEuclid (I := I) g α y *
            chosenFChartDeriv (I := I) (M := M) g α
              (smoothToH1Compl_mem_laplacianDomainPow_two
                (I := I) (M := M) g v) direction y * ψ y
          ∂(volume : Measure EuclN)) -
        (∫ y in Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α,
          (∑ i : Fin (Module.finrank ℝ E),
            ∑ j : Fin (Module.finrank ℝ E),
              weightedInvGramDerivOnEuclid (I := I) g α i j direction y *
                (chartBilinearH1ComplDataOfLaplacianDomain (I := I) (M := M) g α
                  (Iterated.laplacianDomainPow_succ_subset_laplacianDomain
                    (I := I) (M := M) g 1
                    (smoothToH1Compl_mem_laplacianDomainPow_two
                      (I := I) (M := M) g v))).weakPartial i y *
                (fderiv ℝ ψ y) (EuclideanSpace.single j 1))
          ∂(volume : Measure EuclN)) -
        (∫ y in Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α,
          densityDerivOnEuclid (I := I) g α direction y *
            (chartBilinearH1ComplDataOfLaplacianDomain (I := I) (M := M) g α
              (Iterated.laplacianDomainPow_succ_subset_laplacianDomain
                (I := I) (M := M) g 1
                (smoothToH1Compl_mem_laplacianDomainPow_two
                  (I := I) (M := M) g v))).uChart y * ψ y
          ∂(volume : Measure EuclN)) +
        (∫ y in Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α,
          densityDerivOnEuclid (I := I) g α direction y *
            (chartBilinearH1ComplDataOfLaplacianDomain (I := I) (M := M) g α
              (Iterated.laplacianDomainPow_succ_subset_laplacianDomain
                (I := I) (M := M) g 1
                (smoothToH1Compl_mem_laplacianDomainPow_two
                  (I := I) (M := M) g v))).fChart y * ψ y
          ∂(volume : Measure EuclN))) :
    DiffChartBilinearH1ComplData (I := I) (M := M) g α :=
  diffChartBilinearH1ComplDataOfLaplacianDomainPowTwoOfResidualMemW1p
    (I := I) (M := M) g α
    (smoothToH1Compl_mem_laplacianDomainPow_two (I := I) (M := M) g v)
    direction
    (memW1p_fChartResidual_smoothToH1Compl (I := I) (M := M) g α v)
    h_identity

noncomputable def smoothFChartResidual
    (g : SmoothRiemannianMetric I M) (α : M) (v : SmoothScalar g) : EuclN → ℝ :=
  DifferentialGeometry.Analysis.Elliptic.Regularity.DiffChart.ResidualRegularity.fChartResidual
    (I := I) (M := M) g α (smoothToH1Compl (I := I) (M := M) g v)

omit [NeZero (Module.finrank ℝ E)] in
lemma smoothFChartResidual_memW1p
    (g : SmoothRiemannianMetric I M) (α : M) (v : SmoothScalar g) :
    DeGiorgi.MemW1p (d := Module.finrank ℝ E) 2
      (smoothFChartResidual (I := I) (M := M) g α v)
      (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α) := by
  unfold smoothFChartResidual
  exact memW1p_fChartResidual_smoothToH1Compl (I := I) (M := M) g α v

omit [NeZero (Module.finrank ℝ E)] in
lemma smoothFChartResidual_tendsto_fChartResidual_lp_weighted
    (g : SmoothRiemannianMetric I M) (α : M)
    {u_h : H1Compl (I := I) (M := M) g}
    (v : ℕ → SmoothScalar g)
    (h_tendsto : Tendsto (fun n => smoothToH1Compl (I := I) (M := M) g (v n))
      atTop (𝓝 u_h)) :
    Tendsto (fun n =>
      eLpNorm
        (fun y => smoothFChartResidual (I := I) (M := M) g α (v n) y -
          DifferentialGeometry.Analysis.Elliptic.Regularity.DiffChart.ResidualRegularity.fChartResidual
            (I := I) (M := M) g α u_h y) 2
        ((chartPulledWeightedMeasure (I := I) g α).restrict
          (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α)))
      atTop (𝓝 0) := by
  classical
  have h_residual_tendsto : Tendsto (fun n =>
      DifferentialGeometry.Analysis.Elliptic.Regularity.DiffChart.ResidualRegularity.fHLeibnizResidualLp
        (I := I) (M := M) g α (smoothToH1Compl (I := I) (M := M) g (v n)))
      atTop (𝓝 (DifferentialGeometry.Analysis.Elliptic.Regularity.DiffChart.ResidualRegularity.fHLeibnizResidualLp
        (I := I) (M := M) g α u_h)) := by
    set ρα : C^∞⟮I, M; ℝ⟯ := chartAtlasPOU I M α
    set Δρα : C^∞⟮I, M; ℝ⟯ := LaplacianDomain.Multiplication.laplacianOfChartPOU (I := I) (M := M) g α
    have h_A : Tendsto (fun n => -((2 : ℝ) •
        GradInner.CLM.gradInnerCLM (I := I) (M := M) g ρα
          (smoothToH1Compl (I := I) (M := M) g (v n))))
        atTop (𝓝 (-((2 : ℝ) •
          GradInner.CLM.gradInnerCLM (I := I) (M := M) g ρα u_h))) := by
      have h_grad : Tendsto (fun n =>
          GradInner.CLM.gradInnerCLM (I := I) (M := M) g ρα
            (smoothToH1Compl (I := I) (M := M) g (v n)))
          atTop (𝓝 (GradInner.CLM.gradInnerCLM (I := I) (M := M) g ρα u_h)) :=
        ((GradInner.CLM.gradInnerCLM (I := I) (M := M) g ρα).continuous.tendsto _).comp
          h_tendsto
      have h_smul : Tendsto (fun n => (2 : ℝ) •
          GradInner.CLM.gradInnerCLM (I := I) (M := M) g ρα
            (smoothToH1Compl (I := I) (M := M) g (v n)))
          atTop (𝓝 ((2 : ℝ) •
            GradInner.CLM.gradInnerCLM (I := I) (M := M) g ρα u_h)) :=
        Tendsto.const_smul h_grad (2 : ℝ)
      exact h_smul.neg
    have h_B : Tendsto (fun n =>
        SmoothScalar.smoothMulLp (I := I) (M := M) g Δρα
          (LaplacianDomain.H1ComplToLp (I := I) (M := M) g
            (smoothToH1Compl (I := I) (M := M) g (v n))))
        atTop (𝓝 (SmoothScalar.smoothMulLp (I := I) (M := M) g Δρα
          (LaplacianDomain.H1ComplToLp (I := I) (M := M) g u_h))) := by
      have h_H1Lp : Tendsto (fun n =>
          LaplacianDomain.H1ComplToLp (I := I) (M := M) g
            (smoothToH1Compl (I := I) (M := M) g (v n)))
          atTop (𝓝 (LaplacianDomain.H1ComplToLp (I := I) (M := M) g u_h)) :=
        ((LaplacianDomain.H1ComplToLp (I := I) (M := M) g).continuous.tendsto _).comp h_tendsto
      exact ((SmoothScalar.smoothMulLp (I := I) (M := M) g Δρα).continuous.tendsto _).comp h_H1Lp
    have h_sub : Tendsto (fun n =>
        -((2 : ℝ) • GradInner.CLM.gradInnerCLM (I := I) (M := M) g ρα
          (smoothToH1Compl (I := I) (M := M) g (v n))) -
          SmoothScalar.smoothMulLp (I := I) (M := M) g Δρα
            (LaplacianDomain.H1ComplToLp (I := I) (M := M) g
              (smoothToH1Compl (I := I) (M := M) g (v n))))
        atTop (𝓝 (-((2 : ℝ) • GradInner.CLM.gradInnerCLM (I := I) (M := M) g ρα u_h) -
          SmoothScalar.smoothMulLp (I := I) (M := M) g Δρα
            (LaplacianDomain.H1ComplToLp (I := I) (M := M) g u_h))) :=
      h_A.sub h_B
    simpa only [DifferentialGeometry.Analysis.Elliptic.Regularity.DiffChart.ResidualRegularity.fHLeibnizResidualLp,
      ρα, Δρα] using h_sub
  have h_chartPulled_tendsto : Tendsto (fun n =>
      chartPushedRawLpFromLp (I := I) (M := M) g α
        (DifferentialGeometry.Analysis.Elliptic.Regularity.DiffChart.ResidualRegularity.fHLeibnizResidualLp
          (I := I) (M := M) g α (smoothToH1Compl (I := I) (M := M) g (v n))))
      atTop (𝓝 (chartPushedRawLpFromLp (I := I) (M := M) g α
        (DifferentialGeometry.Analysis.Elliptic.Regularity.DiffChart.ResidualRegularity.fHLeibnizResidualLp
          (I := I) (M := M) g α u_h))) :=
    DifferentialGeometry.Analysis.Elliptic.Regularity.LaplacianDomain.Chart.chartPushedRawLpFromLp_tendsto
      (I := I) (M := M) g α h_residual_tendsto
  have h_norm_tendsto : Tendsto (fun n =>
      ‖chartPushedRawLpFromLp (I := I) (M := M) g α
        (DifferentialGeometry.Analysis.Elliptic.Regularity.DiffChart.ResidualRegularity.fHLeibnizResidualLp
          (I := I) (M := M) g α (smoothToH1Compl (I := I) (M := M) g (v n))) -
        chartPushedRawLpFromLp (I := I) (M := M) g α
          (DifferentialGeometry.Analysis.Elliptic.Regularity.DiffChart.ResidualRegularity.fHLeibnizResidualLp
            (I := I) (M := M) g α u_h)‖)
      atTop (𝓝 0) := by
    have h_sub : Tendsto (fun n =>
        chartPushedRawLpFromLp (I := I) (M := M) g α
          (DifferentialGeometry.Analysis.Elliptic.Regularity.DiffChart.ResidualRegularity.fHLeibnizResidualLp
            (I := I) (M := M) g α (smoothToH1Compl (I := I) (M := M) g (v n))) -
          chartPushedRawLpFromLp (I := I) (M := M) g α
            (DifferentialGeometry.Analysis.Elliptic.Regularity.DiffChart.ResidualRegularity.fHLeibnizResidualLp
              (I := I) (M := M) g α u_h))
        atTop (𝓝 0) := by
      have := h_chartPulled_tendsto.sub (tendsto_const_nhds
        (x := chartPushedRawLpFromLp (I := I) (M := M) g α
          (DifferentialGeometry.Analysis.Elliptic.Regularity.DiffChart.ResidualRegularity.fHLeibnizResidualLp
            (I := I) (M := M) g α u_h)))
      simpa using this
    change Tendsto
      ((fun a => ‖a‖) ∘ fun n =>
        chartPushedRawLpFromLp (I := I) (M := M) g α
            (DifferentialGeometry.Analysis.Elliptic.Regularity.DiffChart.ResidualRegularity.fHLeibnizResidualLp
              (I := I) (M := M) g α (smoothToH1Compl (I := I) (M := M) g (v n))) -
          chartPushedRawLpFromLp (I := I) (M := M) g α
            (DifferentialGeometry.Analysis.Elliptic.Regularity.DiffChart.ResidualRegularity.fHLeibnizResidualLp
              (I := I) (M := M) g α u_h)) atTop (𝓝 0)
    simpa only [norm_zero] using (continuous_norm.tendsto (0 :
      Lp ℝ 2 ((chartPulledWeightedMeasure (I := I) g α).restrict
        (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α)))).comp h_sub
  have h_two_ne_zero : (2 : ℝ≥0∞) ≠ 0 := by norm_num
  have h_two_ne_top : (2 : ℝ≥0∞) ≠ ⊤ := by norm_num
  have h_eLpNorm_eq : ∀ n,
      eLpNorm
        (((chartPushedRawLpFromLp (I := I) (M := M) g α
          (DifferentialGeometry.Analysis.Elliptic.Regularity.DiffChart.ResidualRegularity.fHLeibnizResidualLp
            (I := I) (M := M) g α (smoothToH1Compl (I := I) (M := M) g (v n))) -
          chartPushedRawLpFromLp (I := I) (M := M) g α
            (DifferentialGeometry.Analysis.Elliptic.Regularity.DiffChart.ResidualRegularity.fHLeibnizResidualLp
              (I := I) (M := M) g α u_h)) : Lp ℝ 2 _) : EuclN → ℝ) 2
        ((chartPulledWeightedMeasure (I := I) g α).restrict
          (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α)) =
      ENNReal.ofReal
        ‖chartPushedRawLpFromLp (I := I) (M := M) g α
          (DifferentialGeometry.Analysis.Elliptic.Regularity.DiffChart.ResidualRegularity.fHLeibnizResidualLp
            (I := I) (M := M) g α (smoothToH1Compl (I := I) (M := M) g (v n))) -
        chartPushedRawLpFromLp (I := I) (M := M) g α
          (DifferentialGeometry.Analysis.Elliptic.Regularity.DiffChart.ResidualRegularity.fHLeibnizResidualLp
            (I := I) (M := M) g α u_h)‖ := by
    intro n
    rw [Lp.norm_def]
    rw [ENNReal.ofReal_toReal
      ((Lp.memLp _).eLpNorm_lt_top.ne)]
  have h_eLp_tendsto : Tendsto (fun n =>
      eLpNorm
        (((chartPushedRawLpFromLp (I := I) (M := M) g α
          (DifferentialGeometry.Analysis.Elliptic.Regularity.DiffChart.ResidualRegularity.fHLeibnizResidualLp
            (I := I) (M := M) g α (smoothToH1Compl (I := I) (M := M) g (v n))) -
          chartPushedRawLpFromLp (I := I) (M := M) g α
            (DifferentialGeometry.Analysis.Elliptic.Regularity.DiffChart.ResidualRegularity.fHLeibnizResidualLp
              (I := I) (M := M) g α u_h)) : Lp ℝ 2 _) : EuclN → ℝ) 2
        ((chartPulledWeightedMeasure (I := I) g α).restrict
          (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α)))
      atTop (𝓝 0) := by
    have h_funeq : (fun n =>
        eLpNorm
          (((chartPushedRawLpFromLp (I := I) (M := M) g α
            (DifferentialGeometry.Analysis.Elliptic.Regularity.DiffChart.ResidualRegularity.fHLeibnizResidualLp
              (I := I) (M := M) g α (smoothToH1Compl (I := I) (M := M) g (v n))) -
            chartPushedRawLpFromLp (I := I) (M := M) g α
              (DifferentialGeometry.Analysis.Elliptic.Regularity.DiffChart.ResidualRegularity.fHLeibnizResidualLp
                (I := I) (M := M) g α u_h)) : Lp ℝ 2 _) : EuclN → ℝ) 2
          ((chartPulledWeightedMeasure (I := I) g α).restrict
            (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α))) =
        fun n => ENNReal.ofReal
          ‖chartPushedRawLpFromLp (I := I) (M := M) g α
            (DifferentialGeometry.Analysis.Elliptic.Regularity.DiffChart.ResidualRegularity.fHLeibnizResidualLp
              (I := I) (M := M) g α (smoothToH1Compl (I := I) (M := M) g (v n))) -
          chartPushedRawLpFromLp (I := I) (M := M) g α
            (DifferentialGeometry.Analysis.Elliptic.Regularity.DiffChart.ResidualRegularity.fHLeibnizResidualLp
              (I := I) (M := M) g α u_h)‖ := by
      funext n
      exact h_eLpNorm_eq n
    rw [h_funeq]
    have h_ofReal_zero : ENNReal.ofReal (0 : ℝ) = 0 := by simp
    rw [show (0 : ℝ≥0∞) = ENNReal.ofReal 0 from h_ofReal_zero.symm]
    exact ENNReal.tendsto_ofReal h_norm_tendsto
  have h_subFun_aeEq : ∀ n,
      ((chartPushedRawLpFromLp (I := I) (M := M) g α
          (DifferentialGeometry.Analysis.Elliptic.Regularity.DiffChart.ResidualRegularity.fHLeibnizResidualLp
            (I := I) (M := M) g α (smoothToH1Compl (I := I) (M := M) g (v n))) -
          chartPushedRawLpFromLp (I := I) (M := M) g α
            (DifferentialGeometry.Analysis.Elliptic.Regularity.DiffChart.ResidualRegularity.fHLeibnizResidualLp
              (I := I) (M := M) g α u_h) : Lp ℝ 2 _) : EuclN → ℝ) =ᵐ[
        (chartPulledWeightedMeasure (I := I) g α).restrict
          (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α)]
      fun y => smoothFChartResidual (I := I) (M := M) g α (v n) y -
        DifferentialGeometry.Analysis.Elliptic.Regularity.DiffChart.ResidualRegularity.fChartResidual
          (I := I) (M := M) g α u_h y := by
    intro n
    have h_sub_coe :=
      MeasureTheory.Lp.coeFn_sub
        (chartPushedRawLpFromLp (I := I) (M := M) g α
          (DifferentialGeometry.Analysis.Elliptic.Regularity.DiffChart.ResidualRegularity.fHLeibnizResidualLp
            (I := I) (M := M) g α (smoothToH1Compl (I := I) (M := M) g (v n))))
        (chartPushedRawLpFromLp (I := I) (M := M) g α
          (DifferentialGeometry.Analysis.Elliptic.Regularity.DiffChart.ResidualRegularity.fHLeibnizResidualLp
            (I := I) (M := M) g α u_h))
    filter_upwards [h_sub_coe] with y hy
    rw [hy]
    rfl
  convert h_eLp_tendsto using 1
  funext n
  exact eLpNorm_congr_ae (h_subFun_aeEq n).symm

omit [NeZero (Module.finrank ℝ E)] in
theorem memW1p_fChartResidual_of_wkpNorm_cauchy_and_lim_eq
    (g : SmoothRiemannianMetric I M) (α : M)
    {u_h : H1Compl (I := I) (M := M) g}
    (v : ℕ → SmoothScalar g)
    (h_lim_eq : ∃ F_lim : EuclN → ℝ,
      DeGiorgi.MemW1p (d := Module.finrank ℝ E) 2 F_lim
        (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α) ∧
      Tendsto (fun n =>
        DifferentialGeometry.Analysis.Sobolev.Euclidean.iteratedWeakSobolevNorm
          (d := Module.finrank ℝ E) 1 2
          (fun y => smoothFChartResidual (I := I) (M := M) g α (v n) y - F_lim y)
          (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α))
        atTop (𝓝 0) ∧
      F_lim =ᵐ[(volume : Measure EuclN).restrict
        (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α)]
        DifferentialGeometry.Analysis.Elliptic.Regularity.DiffChart.ResidualRegularity.fChartResidual
          (I := I) (M := M) g α u_h) :
    DeGiorgi.MemW1p (d := Module.finrank ℝ E) 2
      (DifferentialGeometry.Analysis.Elliptic.Regularity.DiffChart.ResidualRegularity.fChartResidual
        (I := I) (M := M) g α u_h)
      (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α) := by
  classical
  obtain ⟨F_lim, h_F_lim_w1p, _h_F_lim_tendsto, h_F_lim_aeEq⟩ := h_lim_eq
  exact (DifferentialGeometry.Analysis.Sobolev.Euclidean.MemW1p_congr_ae
    h_F_lim_aeEq).mp h_F_lim_w1p

omit [NeZero (Module.finrank ℝ E)] in
theorem memW1p_fChartResidual_of_wkpNorm_cauchy_identification
    (g : SmoothRiemannianMetric I M) (α : M)
    {u_h : H1Compl (I := I) (M := M) g}
    (v : ℕ → SmoothScalar g)
    (h_cauchy : ∀ ε > 0, ∃ N, ∀ m n, N ≤ m → N ≤ n →
      DifferentialGeometry.Analysis.Sobolev.Euclidean.iteratedWeakSobolevNorm
        (d := Module.finrank ℝ E) 1 2
        (fun y => smoothFChartResidual (I := I) (M := M) g α (v m) y -
          smoothFChartResidual (I := I) (M := M) g α (v n) y)
        (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α) ≤ ENNReal.ofReal ε)
    (h_identification : ∀ F_lim : EuclN → ℝ,
      DeGiorgi.MemW1p (d := Module.finrank ℝ E) 2 F_lim
        (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α) →
      Tendsto (fun n =>
        DifferentialGeometry.Analysis.Sobolev.Euclidean.iteratedWeakSobolevNorm
          (d := Module.finrank ℝ E) 1 2
          (fun y => smoothFChartResidual (I := I) (M := M) g α (v n) y - F_lim y)
          (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α))
        atTop (𝓝 0) →
      F_lim =ᵐ[(volume : Measure EuclN).restrict
        (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α)]
        DifferentialGeometry.Analysis.Elliptic.Regularity.DiffChart.ResidualRegularity.fChartResidual
          (I := I) (M := M) g α u_h) :
    DeGiorgi.MemW1p (d := Module.finrank ℝ E) 2
      (DifferentialGeometry.Analysis.Elliptic.Regularity.DiffChart.ResidualRegularity.fChartResidual
        (I := I) (M := M) g α u_h)
      (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α) := by
  classical
  have h_smooth_W1p : ∀ n,
      DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp
        (d := Module.finrank ℝ E) 1 2
        (smoothFChartResidual (I := I) (M := M) g α (v n))
        (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α) := by
    intro n
    rw [DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp.one_iff_memW1p]
    exact smoothFChartResidual_memW1p (I := I) (M := M) g α (v n)
  obtain ⟨F_lim, hF_lim_memWkp, hF_lim_tendsto⟩ :=
    DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp.exists_limit_of_wkpNorm_cauchy
      (hΩ_open := Sobolev.Chart.chartTargetEuclid_isOpen (I := I) (M := M) α)
      (k := 1) (p := 2) (hp_one := by norm_num)
      (u := fun n => smoothFChartResidual (I := I) (M := M) g α (v n))
      h_smooth_W1p h_cauchy
  have hF_lim_W1p : DeGiorgi.MemW1p (d := Module.finrank ℝ E) 2 F_lim
      (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α) :=
    (DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp.one_iff_memW1p).mp hF_lim_memWkp
  have hF_lim_aeEq := h_identification F_lim hF_lim_W1p hF_lim_tendsto
  exact (DifferentialGeometry.Analysis.Sobolev.Euclidean.MemW1p_congr_ae
    hF_lim_aeEq).mp hF_lim_W1p

private noncomputable def diffChartBilinearH1ComplDataOfSmoothResidualApproximation
    (g : SmoothRiemannianMetric I M) (α : M)
    {u_h : H1Compl g} (hu_h : u_h ∈ Iterated.laplacianDomainPow (I := I) (M := M) g 2)
    (v : ℕ → SmoothScalar g)
    (h_cauchy : ∀ ε > 0, ∃ N, ∀ m n, N ≤ m → N ≤ n →
      DifferentialGeometry.Analysis.Sobolev.Euclidean.iteratedWeakSobolevNorm
        (d := Module.finrank ℝ E) 1 2
        (fun y => smoothFChartResidual (I := I) (M := M) g α (v m) y -
          smoothFChartResidual (I := I) (M := M) g α (v n) y)
        (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α) ≤ ENNReal.ofReal ε)
    (h_identification : ∀ F_lim : EuclN → ℝ,
      DeGiorgi.MemW1p (d := Module.finrank ℝ E) 2 F_lim
        (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α) →
      Tendsto (fun n =>
        DifferentialGeometry.Analysis.Sobolev.Euclidean.iteratedWeakSobolevNorm
          (d := Module.finrank ℝ E) 1 2
          (fun y => smoothFChartResidual (I := I) (M := M) g α (v n) y - F_lim y)
          (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α))
        atTop (𝓝 0) →
      F_lim =ᵐ[(volume : Measure EuclN).restrict
        (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α)]
        DifferentialGeometry.Analysis.Elliptic.Regularity.DiffChart.ResidualRegularity.fChartResidual
          (I := I) (M := M) g α u_h)
    (direction : Fin (Module.finrank ℝ E))
    (h_identity :
      ∀ ψ : EuclN → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
        tsupport ψ ⊆ Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α →
        (∫ y in Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α,
          (∑ i : Fin (Module.finrank ℝ E),
            ∑ j : Fin (Module.finrank ℝ E),
              weightedInvGramOnEuclid (I := I) g α i j y *
                (chosenSecondPartialChartPushedU
                  (I := I) (M := M) g α u_h i direction) y *
                (fderiv ℝ ψ y) (EuclideanSpace.single j 1))
          ∂(volume : Measure EuclN)) +
        (∫ y in Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α,
          densityOnEuclid (I := I) g α y *
            (chartBilinearH1ComplDataOfLaplacianDomain (I := I) (M := M) g α
              (Iterated.laplacianDomainPow_succ_subset_laplacianDomain
                (I := I) (M := M) g 1 hu_h)).weakPartial direction y * ψ y
          ∂(volume : Measure EuclN)) =
        (∫ y in Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α,
          densityOnEuclid (I := I) g α y *
            chosenFChartDeriv (I := I) (M := M) g α hu_h direction y * ψ y
          ∂(volume : Measure EuclN)) -
        (∫ y in Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α,
          (∑ i : Fin (Module.finrank ℝ E),
            ∑ j : Fin (Module.finrank ℝ E),
              weightedInvGramDerivOnEuclid (I := I) g α i j direction y *
                (chartBilinearH1ComplDataOfLaplacianDomain (I := I) (M := M) g α
                  (Iterated.laplacianDomainPow_succ_subset_laplacianDomain
                    (I := I) (M := M) g 1 hu_h)).weakPartial i y *
                (fderiv ℝ ψ y) (EuclideanSpace.single j 1))
          ∂(volume : Measure EuclN)) -
        (∫ y in Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α,
          densityDerivOnEuclid (I := I) g α direction y *
            (chartBilinearH1ComplDataOfLaplacianDomain (I := I) (M := M) g α
              (Iterated.laplacianDomainPow_succ_subset_laplacianDomain
                (I := I) (M := M) g 1 hu_h)).uChart y * ψ y
          ∂(volume : Measure EuclN)) +
        (∫ y in Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α,
          densityDerivOnEuclid (I := I) g α direction y *
            (chartBilinearH1ComplDataOfLaplacianDomain (I := I) (M := M) g α
              (Iterated.laplacianDomainPow_succ_subset_laplacianDomain
                (I := I) (M := M) g 1 hu_h)).fChart y * ψ y
          ∂(volume : Measure EuclN))) :
    DiffChartBilinearH1ComplData (I := I) (M := M) g α :=
  diffChartBilinearH1ComplDataOfLaplacianDomainPowTwoOfResidualMemW1p
    (I := I) (M := M) g α hu_h direction
    (memW1p_fChartResidual_of_wkpNorm_cauchy_identification
      (I := I) (M := M) g α v h_cauchy h_identification)
    h_identity




end DifferentialGeometry.Analysis.Elliptic.Regularity.DiffChart.ResidualRegularity

end
