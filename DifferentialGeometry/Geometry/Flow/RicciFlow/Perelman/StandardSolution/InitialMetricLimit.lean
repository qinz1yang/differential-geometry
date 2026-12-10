module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Limits.OpenExhaustion
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.BoundedFlowExtension
public import DifferentialGeometry.Geometry.Metric.Convergence.Curvature.TensorConvergence

@[expose] public section

set_option autoImplicit false
noncomputable section
open Set Filter Bundle Manifold
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Derivatives
open scoped Manifold ContDiff Topology ENNReal
namespace DifferentialGeometry.RicciFlow
abbrev _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.InitialMetricLimit.E3 := EuclideanSpace ℝ (Fin 3)

theorem exists_standard_solution_limit_of_initial_convergence_on_open_cover
    (U : ℕ → TopologicalSpace.Opens DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.InitialMetricLimit.E3) (hcover : ∀ x : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.InitialMetricLimit.E3, ∃ n, x ∈ U n)
    {D : Analysis.TimeInterval.RealTimeInterval} (S : ∀ n : ℕ, ℕ → DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := 𝓡 3) (M := U n))
    (hS : ∀ n i, IsSolutionOn (S n i) D)
    {T : ℝ} (hT : 0 < T) (hslab : Icc 0 T ⊆ D.carrier) (hreg : Ioo 0 T ⊆ D.regular)
    (hgram : ∀ n k (x : U n) (i j : Fin (Module.finrank ℝ DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.InitialMetricLimit.E3)),
      ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞
        (fun p : ℝ × U n => DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix
          ((S n k).metric p.1) x p.2 i j)
        (Icc 0 T ×ˢ (trivializationAt DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.InitialMetricLimit.E3 (TangentSpace (𝓡 3)) x).baseSet))
    (hinitial : ∀ n, DifferentialGeometry.Geometry.Metric.Convergence.MetricCInfConvergenceOnCompacts (fun i => (S n i).metric 0)
      (DifferentialGeometry.Geometry.Neck.metric.restrictOpen (U n)) (DifferentialGeometry.Geometry.Neck.metric.restrictOpen (U n)))
    (hcurv : ∀ n, ∀ K : Set (U n), IsCompact K → ∀ q : ℕ,
      ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ i in atTop,
        ∀ t ∈ Icc 0 T, ∀ x ∈ K, curvDerivNorm q ((S n i).metric t) x ≤ B)
    (N : ℕ → ℕ)
    (hcompat : ∀ n m t, t ∈ Icc 0 T →
      (fun i => ((S n (i - N n)).metric t).restrictOpenOfSubset
        (inf_le_left : U n ⊓ U m ≤ U n)) =ᶠ[atTop]
      (fun i => ((S m (i - N m)).metric t).restrictOpenOfSubset
        (inf_le_right : U n ⊓ U m ≤ U m)))
    {C : ℝ} (hbound : ∀ n (x : U n), ∀ᶠ i in atTop, ∀ t ∈ Icc 0 T,
      curvDerivNorm 0 ((S n i).metric t) x ≤ C) :
    ∃ rho : ℕ → ℕ, StrictMono rho ∧ ∃ Q : StandardSolution,
      ENNReal.ofReal T ≤ Q.val.lifetime ∧
      ∀ n, ∀ K : Set (U n), IsCompact K → ∀ p : ℕ, ∀ e : ℝ, 0 < e →
        ∃ j : ℕ, ∀ i ≥ j, ∀ t ∈ Ico 0 T,
          DifferentialGeometry.Geometry.Metric.Convergence.metricDerivNormSupOn K p ((S n (rho i - N n)).metric t)
            ((Q.val.metric t).restrictOpen (U n)) (DifferentialGeometry.Geometry.Neck.metric.restrictOpen (U n)) < e := by
  obtain ⟨rho, hrho, G, hzero, hflow, hGgram, hconv⟩ :=
    exists_global_solution_subsequence_of_initial_convergence_on_open_cover
      U hcover S hS DifferentialGeometry.Geometry.Neck.metric hT hslab hreg hgram hinitial hcurv N hcompat
  have hnorm : ∀ t ∈ Icc 0 T, ∀ x : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.InitialMetricLimit.E3, curvDerivNorm 0 (G t) x ≤ C := by
    intro t ht x
    apply DifferentialGeometry.Geometry.Metric.Convergence.Curvature.curvDerivNorm_zero_le_of_open_cover_metric_limits U hcover
      (fun n i => (S n (rho i - N n)).metric t) (G t) DifferentialGeometry.Geometry.Neck.metric ?_ ?_ x
    · intro n K hK e he
      obtain ⟨j, hj⟩ := hconv n K hK 2 e he
      exact ⟨j, fun i hi => hj i hi t ht⟩
    · intro n y
      exact (((tendsto_sub_atTop_nat (N n)).comp hrho.tendsto_atTop).eventually
        (hbound n y)).mono fun i hi => hi t ht
  obtain ⟨Q, hTQ, hQ⟩ := exists_standard_solution_extending_bounded_flow
    ({ metric := G } : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := 𝓡 3) (M := DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.InitialMetricLimit.E3))
    hflow hT Subset.rfl Subset.rfl hzero hGgram
    (C := C ^ 2) (fun t ht x => (Real.sqrt_le_iff.mp (hnorm t ht x)).2)
  refine ⟨rho, hrho, Q, hTQ, fun n K hK p e he => ?_⟩
  obtain ⟨j, hj⟩ := hconv n K hK p e he
  refine ⟨j, fun i hi t ht => ?_⟩
  rw [hQ t ht]
  exact hj i hi t (Ico_subset_Icc_self ht)

end DifferentialGeometry.RicciFlow
