module

public import DifferentialGeometry.Analysis.Elliptic.Regularity.DiffChart.ResidualRegularity.BilinearH1ComplFromDomainPow
public import DifferentialGeometry.Analysis.Elliptic.Regularity.SmoothFChartResidual.Linearity
public import DifferentialGeometry.Analysis.Elliptic.Regularity.Iterated.Bootstrap.H2RegularitySuccessor
public import DifferentialGeometry.Analysis.Elliptic.Regularity.LaplacianDomain.Multiplication.H1Completion
import all DifferentialGeometry.Analysis.Elliptic.Regularity.LaplacianDomain.Multiplication.H1Completion
public import DifferentialGeometry.Analysis.Sobolev.Chart.SmoothDensity.SmoothMul
public import DifferentialGeometry.Analysis.Elliptic.Regularity.GradInner.Laplacian.DensityExtension
public import DifferentialGeometry.Analysis.Elliptic.Regularity.LaplacianDomain.Chart.VariationalData
public import DifferentialGeometry.Analysis.Sobolev.Intrinsic.WeakGradientUnique
public import DifferentialGeometry.Analysis.Sobolev.Intrinsic.WeakProduct

@[expose] public section

noncomputable section

open Bundle Manifold Set MeasureTheory Filter Topology Function
open scoped Manifold Topology ContDiff Matrix InnerProductSpace BigOperators
  RealInnerProductSpace ENNReal

namespace DifferentialGeometry.Analysis.Elliptic.Regularity.FChartResidual



variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

section
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Analysis.Elliptic.Regularity.ChartBilinear.H1Compl
open DifferentialGeometry.Analysis.Elliptic.Regularity.LaplacianDomain.Chart
open DifferentialGeometry.Analysis.Elliptic.Regularity.LaplacianDomain.Multiplication

local notation "EuclN" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

variable [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]



theorem memWkpChart_two_two_smooth_mul_laplacianDomain
    (g : SmoothRiemannianMetric I M) (φ : C^∞⟮I, M; ℝ⟯)
    {u_h : H1Compl g} (hu_h : u_h ∈ Operator.laplacianDomain (I := I) (M := M) g) :
    DifferentialGeometry.Analysis.Sobolev.Chart.MemWkpChart
      (I := I) (M := M) 2 2
      (fun x : M => (φ : M → ℝ) x *
        ((LaplacianDomain.H1ComplToLp (I := I) (M := M) g u_h :
          Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) : M → ℝ) x) := by
  have h_uh := (laplacianDomain_memWkpChart_two
    (I := I) (M := M) g hu_h).1
  exact DifferentialGeometry.Analysis.Sobolev.Chart.MemWkpChart_smooth_mul
    (I := I) (M := M) (by norm_num : (1 : ℝ≥0∞) ≤ 2) φ h_uh

theorem memWkpChart_two_two_smoothMulLp_laplacianDomain_coeFn
    (g : SmoothRiemannianMetric I M) (φ : C^∞⟮I, M; ℝ⟯)
    {u_h : H1Compl g} (hu_h : u_h ∈ Operator.laplacianDomain (I := I) (M := M) g) :
    DifferentialGeometry.Analysis.Sobolev.Chart.MemWkpChart
      (I := I) (M := M) 2 2
      ((SmoothScalar.smoothMulLp (I := I) (M := M) g φ
        (LaplacianDomain.H1ComplToLp (I := I) (M := M) g u_h) :
        Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) : M → ℝ) := by
  classical
  have h_phase3 := smoothMulH1Compl_mem_laplacianDomain
    (I := I) (M := M) g φ hu_h
  have h_cstep := (laplacianDomain_memWkpChart_two
    (I := I) (M := M) g h_phase3).1
  have h_phase2 := H1ComplToLp_smoothMulH1Compl (I := I) (M := M) g φ u_h
  rw [h_phase2] at h_cstep
  exact h_cstep

theorem memWkpChart_two_two_smoothMulLp_preimage_coeFn
    (g : SmoothRiemannianMetric I M) (φ : C^∞⟮I, M; ℝ⟯)
    {u_h : H1Compl g} (hu_h : u_h ∈ Iterated.laplacianDomainPow (I := I) (M := M) g 2) :
    DifferentialGeometry.Analysis.Sobolev.Chart.MemWkpChart
      (I := I) (M := M) 2 2
      ((SmoothScalar.smoothMulLp (I := I) (M := M) g φ
        (Operator.laplacianDomain.preimage (I := I) (M := M) g
          ⟨u_h, Iterated.laplacianDomainPow_succ_subset_laplacianDomain
            (I := I) (M := M) g 1 hu_h⟩) :
        Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) : M → ℝ) := by
  classical
  obtain ⟨w_h, hw_h_dom, hw_h_eq⟩ :=
    Iterated.Bootstrap.laplacianDomainPow_two_preimage_eq (I := I) (M := M) g hu_h
  have h_phase3 := smoothMulH1Compl_mem_laplacianDomain
    (I := I) (M := M) g φ hw_h_dom
  have h_cstep := (laplacianDomain_memWkpChart_two
    (I := I) (M := M) g h_phase3).1
  have h_phase2 := H1ComplToLp_smoothMulH1Compl (I := I) (M := M) g φ w_h
  rw [h_phase2, hw_h_eq] at h_cstep
  exact h_cstep


end

section
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Analysis.Elliptic.Regularity.LaplacianDomain.Multiplication

local notation "EuclN" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

variable [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]



omit [NeZero (Module.finrank ℝ E)] in
lemma leibnizCompensatedSourceResidualCLMOfSmoothFactor_eq_fHLeibnizResidualLp
    (g : SmoothRiemannianMetric I M) (α : M)
    (u_h : H1Compl (I := I) (M := M) g) :
    leibnizCompensatedSourceResidualCLMOfSmoothFactor (I := I) (M := M) g
        (chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) u_h =
      -((2 : ℝ) • GradInner.CLM.gradInnerCLM (I := I) (M := M) g
          (chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) u_h) -
        SmoothScalar.smoothMulLp (I := I) (M := M) g
          (laplacianOfChartPOU (I := I) (M := M) g α)
          (LaplacianDomain.H1ComplToLp (I := I) (M := M) g u_h) := by
  classical
  rw [leibnizCompensatedSourceResidualCLMOfSmoothFactor_apply]
  rfl

omit [NeZero (Module.finrank ℝ E)] in
theorem preimage_smoothMulH1Compl_eq_smoothMulLp_preimage_add_residual
    (g : SmoothRiemannianMetric I M) (α : M)
    {u_h : H1Compl (I := I) (M := M) g}
    (hu_dom : u_h ∈ Operator.laplacianDomain (I := I) (M := M) g) :
    Operator.laplacianDomain.preimage (I := I) (M := M) g
        ⟨smoothMulH1Compl (I := I) (M := M) g
            (chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) u_h,
          smoothMulH1Compl_mem_laplacianDomain (I := I) (M := M) g
            (chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) hu_dom⟩ =
      SmoothScalar.smoothMulLp (I := I) (M := M) g
          (chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯)
          (Operator.laplacianDomain.preimage (I := I) (M := M) g ⟨u_h, hu_dom⟩) +
        leibnizCompensatedSourceResidualCLMOfSmoothFactor (I := I) (M := M) g
          (chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) u_h := by
  classical
  have h_preimage_smoothMulH1Compl :=
    laplacianDomain_preimage_smoothMulH1Compl (I := I) (M := M) g
      (chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) hu_dom
  unfold leibnizCompensatedSourceOfSmoothFactor at h_preimage_smoothMulH1Compl
  have h_diff_eq :
      LaplacianDomain.H1ComplToLp (I := I) (M := M) g u_h -
        Operator.laplacianOp (I := I) (M := M) g ⟨u_h, hu_dom⟩ =
      Operator.laplacianDomain.preimage (I := I) (M := M) g ⟨u_h, hu_dom⟩ := by
    rw [Operator.laplacianOp_apply]
    abel
  rw [h_diff_eq] at h_preimage_smoothMulH1Compl
  exact h_preimage_smoothMulH1Compl

omit [NeZero (Module.finrank ℝ E)] in
theorem leibnizCompensatedSourceResidualCLMOfSmoothFactor_eq_preimageDiff
    (g : SmoothRiemannianMetric I M) (α : M)
    {u_h : H1Compl (I := I) (M := M) g}
    (hu_dom : u_h ∈ Operator.laplacianDomain (I := I) (M := M) g) :
    leibnizCompensatedSourceResidualCLMOfSmoothFactor (I := I) (M := M) g
        (chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) u_h =
      Operator.laplacianDomain.preimage (I := I) (M := M) g
          ⟨smoothMulH1Compl (I := I) (M := M) g
              (chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) u_h,
            smoothMulH1Compl_mem_laplacianDomain (I := I) (M := M) g
              (chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) hu_dom⟩ -
        SmoothScalar.smoothMulLp (I := I) (M := M) g
          (chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯)
          (Operator.laplacianDomain.preimage (I := I) (M := M) g ⟨u_h, hu_dom⟩) := by
  classical
  have h := preimage_smoothMulH1Compl_eq_smoothMulLp_preimage_add_residual
    (I := I) (M := M) g α hu_dom
  rw [h]
  abel


end

section
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian

open DifferentialGeometry.Analysis.Elliptic.Regularity.ChartBilinear.H1Compl
open DifferentialGeometry.Analysis.Elliptic.Regularity.LaplacianDomain.Chart
open DifferentialGeometry.Analysis.Elliptic.Regularity.LaplacianDomain.Multiplication
open DifferentialGeometry.Analysis.Elliptic.Regularity.GradInner.Laplacian
open DifferentialGeometry.Analysis.Elliptic.Regularity.GradInner.Laplacian
open DifferentialGeometry.Analysis.Elliptic.Regularity.GradInner.Laplacian
open DifferentialGeometry.Analysis.Elliptic.Regularity.DiffChart.ResidualRegularity
open DifferentialGeometry.Analysis.Sobolev.Chart

local notation "EuclN" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

variable [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]



private lemma rhoAlpha_mul_preimage_coeFn_memWkpChart_two_two
    (g : SmoothRiemannianMetric I M) (α : M)
    {u_h : H1Compl (I := I) (M := M) g}
    (hu_h : u_h ∈ Iterated.laplacianDomainPow (I := I) (M := M) g 2) :
    DifferentialGeometry.Analysis.Sobolev.Chart.MemWkpChart
      (I := I) (M := M) 2 2
      (fun x : M => (chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) x *
        ((Operator.laplacianDomain.preimage (I := I) (M := M) g
            ⟨u_h, Iterated.laplacianDomainPow_succ_subset_laplacianDomain
              (I := I) (M := M) g 1 hu_h⟩ :
          Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) : M → ℝ) x) := by
  classical
  have h_preimage_h2 := (Iterated.Bootstrap.laplacianDomainPow_two_h2_plus_rhs_h2
    (I := I) (M := M) g hu_h).2.1
  exact DifferentialGeometry.Analysis.Sobolev.Chart.MemWkpChart_smooth_mul
    (I := I) (M := M) (by norm_num : (1 : ℝ≥0∞) ≤ 2)
    (chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) h_preimage_h2

theorem fHLeibnizResidualLp_coeFn_memWkpChart_two_two_of_mem
    (g : SmoothRiemannianMetric I M) (α : M)
    {u_h : H1Compl (I := I) (M := M) g}
    (hu_h : u_h ∈ Iterated.laplacianDomainPow (I := I) (M := M) g 2)
    (h_mem : smoothMulH1Compl (I := I) (M := M) g
        (chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) u_h ∈
      Iterated.laplacianDomainPow (I := I) (M := M) g 2) :
    DifferentialGeometry.Analysis.Sobolev.Chart.MemWkpChart
      (I := I) (M := M) 2 2
      (fun x : M =>
        ((Operator.laplacianDomain.preimage (I := I) (M := M) g
            ⟨smoothMulH1Compl (I := I) (M := M) g
                (chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) u_h,
              smoothMulH1Compl_mem_laplacianDomain (I := I) (M := M) g
                (chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯)
                (Iterated.laplacianDomainPow_succ_subset_laplacianDomain
                  (I := I) (M := M) g 1 hu_h)⟩ :
          Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) : M → ℝ) x -
        (chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) x *
          ((Operator.laplacianDomain.preimage (I := I) (M := M) g
              ⟨u_h, Iterated.laplacianDomainPow_succ_subset_laplacianDomain
                (I := I) (M := M) g 1 hu_h⟩ :
            Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) : M → ℝ) x) := by
  classical
  have h_smHC_h2 := (Iterated.Bootstrap.laplacianDomainPow_two_h2_plus_rhs_h2
    (I := I) (M := M) g h_mem).2.1
  have h_smoothMul_h2 := rhoAlpha_mul_preimage_coeFn_memWkpChart_two_two
    (I := I) (M := M) g α hu_h
  have h_preimage_eq :
      Operator.laplacianDomain.preimage (I := I) (M := M) g
          ⟨smoothMulH1Compl (I := I) (M := M) g
              (chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) u_h,
            smoothMulH1Compl_mem_laplacianDomain (I := I) (M := M) g
              (chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯)
              (Iterated.laplacianDomainPow_succ_subset_laplacianDomain
                (I := I) (M := M) g 1 hu_h)⟩ =
      Operator.laplacianDomain.preimage (I := I) (M := M) g
        ⟨smoothMulH1Compl (I := I) (M := M) g
            (chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) u_h,
          Iterated.laplacianDomainPow_succ_subset_laplacianDomain
            (I := I) (M := M) g 1 h_mem⟩ := rfl
  rw [h_preimage_eq]
  exact DifferentialGeometry.Analysis.Sobolev.Chart.MemWkpChart_sub
    (I := I) (M := M) (by norm_num : (1 : ℝ≥0∞) ≤ 2)
    h_smHC_h2 h_smoothMul_h2

theorem fHLeibnizResidualLp_coeFn_memWkpChart_two_two_density
    (g : SmoothRiemannianMetric I M) (α : M)
    {u_h : H1Compl (I := I) (M := M) g}
    (hu_h : u_h ∈ Iterated.laplacianDomainPow (I := I) (M := M) g 2)
    (h_smooth_seq : ℕ → SmoothScalar g)
    (h_convergence_H1Compl : Tendsto
      (fun n => smoothToH1Compl (I := I) (M := M) g (h_smooth_seq n))
      atTop (𝓝 u_h))
    (h_convergence_candidate : Tendsto
      (fun n => gradInnerLaplacianRhs (I := I) (M := M) g
        (chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯)
        (smoothToH1Compl_mem_laplacianDomainPow_two
          (I := I) (M := M) g (h_smooth_seq n)))
      atTop (𝓝 (gradInnerLaplacianRhs
        (I := I) (M := M) g
        (chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) hu_h)))
    (h_smooth_identity : ∀ n,
      gradInnerLaplacianRhs (I := I) (M := M) g
          (chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯)
          (smoothToH1Compl_mem_laplacianDomainPow_two
            (I := I) (M := M) g (h_smooth_seq n)) =
        LaplacianDomain.smoothToLp (I := I) (M := M) g
          (gradInnerSmoothBundle (I := I) (M := M) g
            (chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯)
            (h_smooth_seq n)).oneSubLapClassical) :
    DifferentialGeometry.Analysis.Sobolev.Chart.MemWkpChart
      (I := I) (M := M) 2 2
      (fun x : M =>
        ((Operator.laplacianDomain.preimage (I := I) (M := M) g
            ⟨smoothMulH1Compl (I := I) (M := M) g
                (chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) u_h,
              smoothMulH1Compl_mem_laplacianDomain (I := I) (M := M) g
                (chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯)
                (Iterated.laplacianDomainPow_succ_subset_laplacianDomain
                  (I := I) (M := M) g 1 hu_h)⟩ :
          Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) : M → ℝ) x -
        (chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) x *
          ((Operator.laplacianDomain.preimage (I := I) (M := M) g
              ⟨u_h, Iterated.laplacianDomainPow_succ_subset_laplacianDomain
                (I := I) (M := M) g 1 hu_h⟩ :
            Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) : M → ℝ) x) := by
  classical
  have h_mem := smoothMulH1Compl_mem_pow_two_of_smooth_approximation
    (I := I) (M := M) g (chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) hu_h
    h_smooth_seq h_convergence_H1Compl h_convergence_candidate h_smooth_identity
  exact fHLeibnizResidualLp_coeFn_memWkpChart_two_two_of_mem
    (I := I) (M := M) g α hu_h h_mem

private noncomputable def diffChartBilinearH1ComplDataOfResidualRegularity
    (g : SmoothRiemannianMetric I M) (α : M)
    {u_h : H1Compl g} (hu_h : u_h ∈ Iterated.laplacianDomainPow (I := I) (M := M) g 2)
    (direction : Fin (Module.finrank ℝ E))
    (h_residual_memW1p : DeGiorgi.MemW1p (d := Module.finrank ℝ E) 2
      (fChartResidual (I := I) (M := M) g α u_h)
      (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α))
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
              DiffChart.Differentiated.weightedInvGramDerivOnEuclid (I := I) g α i j direction y *
                (chartBilinearH1ComplDataOfLaplacianDomain (I := I) (M := M) g α
                  (Iterated.laplacianDomainPow_succ_subset_laplacianDomain
                    (I := I) (M := M) g 1 hu_h)).weakPartial i y *
                (fderiv ℝ ψ y) (EuclideanSpace.single j 1))
          ∂(volume : Measure EuclN)) -
        (∫ y in Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α,
          DiffChart.Differentiated.densityDerivOnEuclid (I := I) g α direction y *
            (chartBilinearH1ComplDataOfLaplacianDomain (I := I) (M := M) g α
              (Iterated.laplacianDomainPow_succ_subset_laplacianDomain
                (I := I) (M := M) g 1 hu_h)).uChart y * ψ y
          ∂(volume : Measure EuclN)) +
        (∫ y in Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α,
          DiffChart.Differentiated.densityDerivOnEuclid (I := I) g α direction y *
            (chartBilinearH1ComplDataOfLaplacianDomain (I := I) (M := M) g α
              (Iterated.laplacianDomainPow_succ_subset_laplacianDomain
                (I := I) (M := M) g 1 hu_h)).fChart y * ψ y
          ∂(volume : Measure EuclN))) :
    DiffChart.Differentiated.DiffChartBilinearH1ComplData (I := I) (M := M) g α :=
  diffChartBilinearH1ComplDataOfLaplacianDomainPowTwoOfResidualMemW1p
    (I := I) (M := M) g α hu_h direction h_residual_memW1p h_identity


end

section
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian

open DifferentialGeometry.Analysis.Elliptic.Regularity.ChartBilinear.H1Compl
open DifferentialGeometry.Analysis.Elliptic.Regularity.LaplacianDomain.Chart
open DifferentialGeometry.Analysis.Elliptic.Regularity.LaplacianDomain.Multiplication
open DifferentialGeometry.Analysis.Elliptic.Regularity.GradInner.Laplacian
open DifferentialGeometry.Analysis.Elliptic.Regularity.DiffChart.ResidualRegularity
open DifferentialGeometry.Analysis.Sobolev.Chart

local notation "EuclN" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

variable [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]



noncomputable def preimageFun
    (g : SmoothRiemannianMetric I M)
    {u_h : H1Compl (I := I) (M := M) g}
    (hu_h : u_h ∈ Iterated.laplacianDomainPow (I := I) (M := M) g 2) : M → ℝ :=
  fun x =>
    ((Operator.laplacianDomain.preimage (I := I) (M := M) g
        ⟨u_h, Iterated.laplacianDomainPow_succ_subset_laplacianDomain
          (I := I) (M := M) g 1 hu_h⟩ :
      Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) : M → ℝ) x

noncomputable def preimageSmoothMulH1ComplFun
    (g : SmoothRiemannianMetric I M) (α : M)
    {u_h : H1Compl (I := I) (M := M) g}
    (hu_h : u_h ∈ Iterated.laplacianDomainPow (I := I) (M := M) g 2) : M → ℝ :=
  fun x =>
    ((Operator.laplacianDomain.preimage (I := I) (M := M) g
        ⟨smoothMulH1Compl (I := I) (M := M) g
            (chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) u_h,
          smoothMulH1Compl_mem_laplacianDomain (I := I) (M := M) g
            (chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯)
            (Iterated.laplacianDomainPow_succ_subset_laplacianDomain
              (I := I) (M := M) g 1 hu_h)⟩ :
      Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) : M → ℝ) x

noncomputable def rhoAlphaFun (α : M) : M → ℝ :=
  fun x => (chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) x

private lemma memW1p_chartPushedRaw_rhoAlpha_mul_preimage
    (g : SmoothRiemannianMetric I M) (α : M)
    {u_h : H1Compl (I := I) (M := M) g}
    (hu_h : u_h ∈ Iterated.laplacianDomainPow (I := I) (M := M) g 2) :
    DeGiorgi.MemW1p (d := Module.finrank ℝ E) 2
      (Integration.Measure.Chart.chartPushedRaw (I := I) (M := M) α
        (fun x : M => rhoAlphaFun (I := I) (M := M) α x *
          preimageFun (I := I) (M := M) g hu_h x))
      (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α) := by
  classical
  have h_preimage_h2 : MemWkpChart (I := I) (M := M) 2 2
      (preimageFun (I := I) (M := M) g hu_h) := by
    unfold preimageFun
    exact (Iterated.Bootstrap.laplacianDomainPow_two_h2_plus_rhs_h2 (I := I) (M := M) g hu_h).2.1
  have h_preimage_h1 : MemWkpChart (I := I) (M := M) 1 2
      (preimageFun (I := I) (M := M) g hu_h) := by
    intro β
    have h_β := h_preimage_h2 β
    exact DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp.le_of_le
      (k := 1) (k' := 2) (by norm_num : 1 ≤ 2) h_β
  have h_bridge :=
    DifferentialGeometry.Analysis.Sobolev.Manifold.Rellich.Chart.memW1p_chartPushedRaw_pou_mul_of_memWkpChart
      (I := I) (M := M) (p := 2) (u := preimageFun (I := I) (M := M) g hu_h)
      h_preimage_h1 α
  simpa only [rhoAlphaFun] using h_bridge

private lemma memW1p_chartPushedRaw_rhoAlpha_mul_preimage_smoothMulH1Compl
    (g : SmoothRiemannianMetric I M) (α : M)
    {u_h : H1Compl (I := I) (M := M) g}
    (hu_h : u_h ∈ Iterated.laplacianDomainPow (I := I) (M := M) g 2)
    (h_mem : smoothMulH1Compl (I := I) (M := M) g
        (chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) u_h ∈
      Iterated.laplacianDomainPow (I := I) (M := M) g 2) :
    DeGiorgi.MemW1p (d := Module.finrank ℝ E) 2
      (Integration.Measure.Chart.chartPushedRaw (I := I) (M := M) α
        (fun x : M => rhoAlphaFun (I := I) (M := M) α x *
          preimageSmoothMulH1ComplFun (I := I) (M := M) g α hu_h x))
      (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α) := by
  classical
  have h_mem_dom : smoothMulH1Compl (I := I) (M := M) g
      (chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) u_h ∈
        Operator.laplacianDomain (I := I) (M := M) g :=
    Iterated.laplacianDomainPow_succ_subset_laplacianDomain (I := I) (M := M) g 1 h_mem
  have h_smHC_h2 : MemWkpChart (I := I) (M := M) 2 2
      (preimageSmoothMulH1ComplFun (I := I) (M := M) g α hu_h) := by
    have h := (Iterated.Bootstrap.laplacianDomainPow_two_h2_plus_rhs_h2
      (I := I) (M := M) g h_mem).2.1
    unfold preimageSmoothMulH1ComplFun
    convert h using 0
  have h_smHC_h1 : MemWkpChart (I := I) (M := M) 1 2
      (preimageSmoothMulH1ComplFun (I := I) (M := M) g α hu_h) := by
    intro β
    have h_β := h_smHC_h2 β
    exact DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp.le_of_le
      (k := 1) (k' := 2) (by norm_num : 1 ≤ 2) h_β
  have h_bridge :=
    DifferentialGeometry.Analysis.Sobolev.Manifold.Rellich.Chart.memW1p_chartPushedRaw_pou_mul_of_memWkpChart
      (I := I) (M := M) (p := 2)
      (u := preimageSmoothMulH1ComplFun (I := I) (M := M) g α hu_h) h_smHC_h1 α
  simpa only [rhoAlphaFun] using h_bridge

omit [NeZero (Module.finrank ℝ E)] in
private lemma fChartResidual_aeEq_chartPushedRaw_diff
    (g : SmoothRiemannianMetric I M) (α : M)
    {u_h : H1Compl (I := I) (M := M) g}
    (hu_h : u_h ∈ Iterated.laplacianDomainPow (I := I) (M := M) g 2) :
    fChartResidual (I := I) (M := M) g α u_h =ᵐ[
        (chartPulledWeightedMeasure (I := I) g α).restrict
          (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α)]
      fun y =>
        Integration.Measure.Chart.chartPushedRaw (I := I) α
          (preimageSmoothMulH1ComplFun (I := I) (M := M) g α hu_h) y -
        Integration.Measure.Chart.chartPushedRaw (I := I) α
          (fun x : M => rhoAlphaFun (I := I) (M := M) α x *
            preimageFun (I := I) (M := M) g hu_h x) y := by
  classical
  have hu_dom : u_h ∈ Operator.laplacianDomain (I := I) (M := M) g :=
    Iterated.laplacianDomainPow_succ_subset_laplacianDomain (I := I) (M := M) g 1 hu_h
  have h_lp_id := leibnizCompensatedSourceResidualCLMOfSmoothFactor_eq_preimageDiff
    (I := I) (M := M) g α hu_dom
  have h_clm_eq := leibnizCompensatedSourceResidualCLMOfSmoothFactor_eq_fHLeibnizResidualLp
    (I := I) (M := M) g α u_h
  set ρα : C^∞⟮I, M; ℝ⟯ := chartAtlasPOU I M α with hρα_def
  have h_residual_eq :
      fHLeibnizResidualLp (I := I) (M := M) g α u_h =
        Operator.laplacianDomain.preimage (I := I) (M := M) g
            ⟨smoothMulH1Compl (I := I) (M := M) g ρα u_h,
              smoothMulH1Compl_mem_laplacianDomain (I := I) (M := M) g ρα hu_dom⟩ -
          SmoothScalar.smoothMulLp (I := I) (M := M) g ρα
            (Operator.laplacianDomain.preimage (I := I) (M := M) g ⟨u_h, hu_dom⟩) := by
    have h_def : fHLeibnizResidualLp (I := I) (M := M) g α u_h =
        leibnizCompensatedSourceResidualCLMOfSmoothFactor (I := I) (M := M) g ρα u_h := by
      rw [h_clm_eq]; rfl
    rw [h_def]
    exact h_lp_id
  set preimage_smHC_Lp :
      Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g) :=
    Operator.laplacianDomain.preimage (I := I) (M := M) g
      ⟨smoothMulH1Compl (I := I) (M := M) g ρα u_h,
        smoothMulH1Compl_mem_laplacianDomain (I := I) (M := M) g ρα hu_dom⟩
    with hpreimage_smHC_def
  set preimage_Lp : Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g) :=
    Operator.laplacianDomain.preimage (I := I) (M := M) g ⟨u_h, hu_dom⟩
    with hpreimage_Lp_def
  set smoothMul_Lp : Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g) :=
    SmoothScalar.smoothMulLp (I := I) (M := M) g ρα preimage_Lp
    with hsmoothMul_def
  have h_chartPushed_eq :
      chartPushedRawLpFromLp (I := I) (M := M) g α
          (fHLeibnizResidualLp (I := I) (M := M) g α u_h) =
        chartPushedRawLpFromLp (I := I) (M := M) g α
          (preimage_smHC_Lp - smoothMul_Lp) := by
    rw [h_residual_eq]
  have h_coeFn_sub :=
    DifferentialGeometry.Analysis.Elliptic.Regularity.SmoothFChartResidual.chartPushedRawLpFromLp_coeFn_sub
    (I := I) (M := M) g α preimage_smHC_Lp smoothMul_Lp
  have h_coeFn_eq :
      ((chartPushedRawLpFromLp (I := I) (M := M) g α
          (fHLeibnizResidualLp (I := I) (M := M) g α u_h) :
          Lp ℝ 2 ((chartPulledWeightedMeasure (I := I) g α).restrict
            (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α))) : EuclN → ℝ) =ᵐ[
          (chartPulledWeightedMeasure (I := I) g α).restrict
            (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α)]
        fun y =>
          ((chartPushedRawLpFromLp (I := I) (M := M) g α preimage_smHC_Lp :
              Lp ℝ 2 ((chartPulledWeightedMeasure (I := I) g α).restrict
                (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α))) : EuclN → ℝ) y -
          ((chartPushedRawLpFromLp (I := I) (M := M) g α smoothMul_Lp :
              Lp ℝ 2 ((chartPulledWeightedMeasure (I := I) g α).restrict
                (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α))) : EuclN → ℝ) y := by
    rw [h_chartPushed_eq]
    exact h_coeFn_sub
  have h_preimage_smHC_aeEq :=
    chartPushedRawLpFromLp_coeFn (I := I) (M := M) g α preimage_smHC_Lp
  have h_smoothMul_aeEq :
      ((smoothMul_Lp : Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) : M → ℝ) =ᵐ[
        riemannianVolumeMeasure (I := I) (M := M) g]
      fun x : M => (ρα : M → ℝ) x * ((preimage_Lp : Lp ℝ 2 _) : M → ℝ) x :=
    SmoothScalar.smoothMulLp_apply_coeFn (I := I) (M := M) g ρα preimage_Lp
  have h_smoothMul_meas : Measurable
      ((smoothMul_Lp : Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) : M → ℝ) :=
    (Lp.stronglyMeasurable _).measurable
  have h_prod_meas : Measurable
      (fun x : M => (ρα : M → ℝ) x * ((preimage_Lp : Lp ℝ 2 _) : M → ℝ) x) :=
    (ρα.contMDiff.continuous).measurable.mul (Lp.stronglyMeasurable _).measurable
  have h_chartPushedRaw_smoothMul_aeEq :=
    chartPushedRaw_aeEq_of_aeEq (I := I) (M := M) g α
      h_smoothMul_meas h_prod_meas h_smoothMul_aeEq
  have h_smoothMul_coeFn_aeEq :=
    chartPushedRawLpFromLp_coeFn (I := I) (M := M) g α smoothMul_Lp
  unfold fChartResidual
  filter_upwards [h_coeFn_eq, h_preimage_smHC_aeEq, h_smoothMul_coeFn_aeEq,
    h_chartPushedRaw_smoothMul_aeEq] with y h_lhs h_pre_smHC h_smMul_coeFn h_smMul_aeEq
  rw [h_lhs, h_pre_smHC, h_smMul_coeFn, h_smMul_aeEq]
  rfl

theorem fChartResidual_memW1p_of_iteratedClosure
    (g : SmoothRiemannianMetric I M) (α : M)
    {u_h : H1Compl (I := I) (M := M) g}
    (hu_h : u_h ∈ Iterated.laplacianDomainPow (I := I) (M := M) g 2)
    (h_mem : smoothMulH1Compl (I := I) (M := M) g
        (chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) u_h ∈
      Iterated.laplacianDomainPow (I := I) (M := M) g 2)
    (h_support : preimageSmoothMulH1ComplFun (I := I) (M := M) g α hu_h
      =ᵐ[riemannianVolumeMeasure (I := I) (M := M) g]
      fun x => rhoAlphaFun (I := I) (M := M) α x *
        preimageSmoothMulH1ComplFun (I := I) (M := M) g α hu_h x) :
    DeGiorgi.MemW1p (d := Module.finrank ℝ E) 2
      (fChartResidual (I := I) (M := M) g α u_h)
      (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α) := by
  classical
  have h_preimage_meas : Measurable
      (preimageSmoothMulH1ComplFun (I := I) (M := M) g α hu_h) := by
    unfold preimageSmoothMulH1ComplFun
    exact (Lp.stronglyMeasurable _).measurable
  have h_prod_meas : Measurable
      (fun x => rhoAlphaFun (I := I) (M := M) α x *
        preimageSmoothMulH1ComplFun (I := I) (M := M) g α hu_h x) := by
    refine Measurable.mul ?_ h_preimage_meas
    exact ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯).contMDiff.continuous).measurable
  have h_chartPushed_aeEq :=
    chartPushedRaw_aeEq_of_aeEq (I := I) (M := M) g α
      h_preimage_meas h_prod_meas h_support
  have h_decomp_weighted := fChartResidual_aeEq_chartPushedRaw_diff
    (I := I) (M := M) g α hu_h
  have h_residual_rewritten :
      fChartResidual (I := I) (M := M) g α u_h =ᵐ[
        (chartPulledWeightedMeasure (I := I) g α).restrict
          (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α)]
      fun y =>
        Integration.Measure.Chart.chartPushedRaw (I := I) α
          (fun x => rhoAlphaFun (I := I) (M := M) α x *
            preimageSmoothMulH1ComplFun (I := I) (M := M) g α hu_h x) y -
        Integration.Measure.Chart.chartPushedRaw (I := I) α
          (fun x : M => rhoAlphaFun (I := I) (M := M) α x *
            preimageFun (I := I) (M := M) g hu_h x) y := by
    filter_upwards [h_decomp_weighted, h_chartPushed_aeEq] with y hy hyEq
    rw [hy, hyEq]
  have h_vol_abs : (volume : Measure EuclN).restrict
      (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α) ≪
        (chartPulledWeightedMeasure (I := I) g α).restrict
          (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α) := by
    intro A hA
    have h_chartTarget_meas : MeasurableSet
        (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α) :=
      (Sobolev.Chart.chartTargetEuclid_isOpen (I := I) (M := M) α).measurableSet
    unfold chartPulledWeightedMeasure at hA
    rw [show ((volume : Measure EuclN).withDensity
          (fun y => ENNReal.ofReal (densityOnEuclid (I := I) g α y))).restrict
          (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α) =
        ((volume : Measure EuclN).restrict
            (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α)).withDensity
          (fun y => ENNReal.ofReal (densityOnEuclid (I := I) g α y))
      from MeasureTheory.restrict_withDensity h_chartTarget_meas _] at hA
    rw [MeasureTheory.withDensity_apply_eq_zero'
      (μ := (volume : Measure EuclN).restrict
        (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α))
      (f := fun y : EuclN => ENNReal.ofReal (densityOnEuclid (I := I) g α y))
      (ENNReal.measurable_ofReal.comp_aemeasurable
        ((ChartBilinear.densityOnEuclid_continuousOn (I := I) g α).aemeasurable h_chartTarget_meas))]
      at hA
    rw [Measure.restrict_apply' h_chartTarget_meas]
    rw [Measure.restrict_apply' h_chartTarget_meas] at hA
    refine MeasureTheory.measure_mono_null ?_ hA
    intro y ⟨hy_A, hy_chart⟩
    refine ⟨⟨?_, hy_A⟩, hy_chart⟩
    have h_pos : 0 < densityOnEuclid (I := I) g α y :=
      densityOnEuclid_pos (I := I) g α hy_chart
    exact (ENNReal.ofReal_pos.mpr h_pos).ne'
  have h_residual_rewritten_vol :
      fChartResidual (I := I) (M := M) g α u_h =ᵐ[
        (volume : Measure EuclN).restrict
          (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α)]
      fun y =>
        Integration.Measure.Chart.chartPushedRaw (I := I) α
          (fun x => rhoAlphaFun (I := I) (M := M) α x *
            preimageSmoothMulH1ComplFun (I := I) (M := M) g α hu_h x) y -
        Integration.Measure.Chart.chartPushedRaw (I := I) α
          (fun x : M => rhoAlphaFun (I := I) (M := M) α x *
            preimageFun (I := I) (M := M) g hu_h x) y :=
    h_vol_abs.ae_le h_residual_rewritten
  have h_piece1 := memW1p_chartPushedRaw_rhoAlpha_mul_preimage_smoothMulH1Compl
    (I := I) (M := M) g α hu_h h_mem
  have h_piece2 := memW1p_chartPushedRaw_rhoAlpha_mul_preimage
    (I := I) (M := M) g α hu_h
  have h_piece2_neg :
      DeGiorgi.MemW1p (d := Module.finrank ℝ E) 2
        (fun y => (-1 : ℝ) * Integration.Measure.Chart.chartPushedRaw (I := I) α
          (fun x : M => rhoAlphaFun (I := I) (M := M) α x *
            preimageFun (I := I) (M := M) g hu_h x) y)
        (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α) :=
    DifferentialGeometry.Analysis.Sobolev.Euclidean.IteratedSobolevSpace.const_smul
      (by norm_num : (1 : ℝ≥0∞) ≤ 2) h_piece2 (-1 : ℝ)
  have h_diff : DeGiorgi.MemW1p (d := Module.finrank ℝ E) 2
      (fun y =>
        Integration.Measure.Chart.chartPushedRaw (I := I) α
          (fun x => rhoAlphaFun (I := I) (M := M) α x *
            preimageSmoothMulH1ComplFun (I := I) (M := M) g α hu_h x) y -
        Integration.Measure.Chart.chartPushedRaw (I := I) α
          (fun x : M => rhoAlphaFun (I := I) (M := M) α x *
            preimageFun (I := I) (M := M) g hu_h x) y)
      (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α) := by
    have h_add := DifferentialGeometry.Analysis.Sobolev.Euclidean.IteratedSobolevSpace.add
      (by norm_num : (1 : ℝ≥0∞) ≤ 2) h_piece1 h_piece2_neg
    have h_eq : (fun y =>
        Integration.Measure.Chart.chartPushedRaw (I := I) α
          (fun x => rhoAlphaFun (I := I) (M := M) α x *
            preimageSmoothMulH1ComplFun (I := I) (M := M) g α hu_h x) y +
        (-1 : ℝ) * Integration.Measure.Chart.chartPushedRaw (I := I) α
          (fun x : M => rhoAlphaFun (I := I) (M := M) α x *
            preimageFun (I := I) (M := M) g hu_h x) y) =
      (fun y =>
        Integration.Measure.Chart.chartPushedRaw (I := I) α
          (fun x => rhoAlphaFun (I := I) (M := M) α x *
            preimageSmoothMulH1ComplFun (I := I) (M := M) g α hu_h x) y -
        Integration.Measure.Chart.chartPushedRaw (I := I) α
          (fun x : M => rhoAlphaFun (I := I) (M := M) α x *
            preimageFun (I := I) (M := M) g hu_h x) y) := by
      funext y; ring
    rw [h_eq] at h_add
    exact h_add
  have hΩ : IsOpen (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α) :=
    Sobolev.Chart.chartTargetEuclid_isOpen (I := I) (M := M) α
  exact (DifferentialGeometry.Analysis.Sobolev.Euclidean.MemW1p_congr_ae
    (d := Module.finrank ℝ E) (p := 2) h_residual_rewritten_vol.symm).mp h_diff


end



end DifferentialGeometry.Analysis.Elliptic.Regularity.FChartResidual

end
