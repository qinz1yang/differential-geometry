module

public import DifferentialGeometry.Analysis.Parabolic.MaximumPrinciple.Scalar.CompleteHeatComparison
public import DifferentialGeometry.Geometry.Curvature.Bounds.ScalarNorm
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Estimates.Shi.Cutoff.Basic
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Solution.Regularity

public section

set_option autoImplicit false

noncomputable section

open Set Bundle Manifold DifferentialGeometry DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.RicciFlow DifferentialGeometry.Analysis.Parabolic
open scoped Manifold ContDiff Topology ENNReal

namespace DifferentialGeometry.RicciFlow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [IsManifold I 1 M] [IsManifold I 2 M]
  [SigmaCompactSpace M] [T2Space M]
variable {D : Analysis.TimeInterval.RealTimeInterval}

theorem le_scalar_of_initial_le
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (hS : IsSolutionOn (I := I) S D)
    {T c K : ℝ} (hT : 0 < T)
    (hslab : Icc 0 T ⊆ D.carrier)
    (hreg : Ioc 0 T ⊆ D.regular)
    (hcomplete : RiemannianMetricComplete (I := I) (S.metric 0))
    (hcurv : ∀ t ∈ Icc 0 T, ∀ x : M,
      Real.sqrt (normSq0S (I := I) (S.metric t) x 4
        (S.rm04 t x)) ≤ K)
    (h0 : ∀ x : M, c ≤ S.scalar 0 x) :
    ∀ t ∈ Icc 0 T, ∀ x : M, c ≤ S.scalar t x := by
  let G := DifferentialGeometry.Geometry.Metric.Family.flowG S
  have hQs := smoothOfSolution S hS
  have hnorm : ∀ t ∈ Icc 0 T, ∀ x : M,
      nablaKRm04NormSqIntrinsic S 0 t x ≤ K ^ 2 := by
    intro t ht x
    exact (Real.sqrt_le_iff.mp (hcurv t ht x)).2
  have hcut := nonempty_shi_barrier_cutoff_data_of_solution S hS hT hslab hreg
    hcomplete (sq_nonneg K) hnorm
  let q : ℝ → M → ℝ := fun t x => c - S.scalar t x
  have hcont : ContinuousOn (fun p : ℝ × M => q p.1 p.2)
      (Icc 0 T ×ˢ (univ : Set M)) :=
    continuousOn_const.sub (hS.scalarCont.mono (_root_.Set.prod_mono hslab subset_rfl))
  have htime : ∀ t ∈ Icc 0 T, 0 < t → ∀ x : M,
      DifferentiableWithinAt ℝ (fun r => q r x) (Icc 0 T) t := by
    intro t ht _hp x
    exact (hS.scalarTime ht hslab x).const_sub c
  have hspace : ∀ t ∈ Icc 0 T, 0 < t → ContMDiff I 𝓘(ℝ, ℝ) ∞ (q t) := by
    intro t _ht _hp
    exact contMDiff_const.sub (scalarSmoothOfSolution S t)
  have hinit : ∀ x : M, q 0 x ≤ 0 := by
    intro x
    exact sub_nonpos.mpr (h0 x)
  have hbound : ∀ t ∈ Icc 0 T, ∀ x : M,
      q t x ≤ c + (Module.finrank ℝ E : ℝ) ^ 2 * K := by
    intro t ht x
    have hs := scalar_abs_le_rm (I := I) (M := M) (S.metric t) x
    have hd : Module.finrank ℝ (TangentSpace I x) = Module.finrank ℝ E := rfl
    have hs' : |S.scalar t x| ≤ (Module.finrank ℝ E : ℝ) ^ 2 *
        Real.sqrt (normSq0S (I := I) (S.metric t) x 4
          (S.rm04 t x)) := by
      simpa only [DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.scalar, DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.rm04,
        metricRm04_apply, hd] using hs
    have hle : |S.scalar t x| ≤
        (Module.finrank ℝ E : ℝ) ^ 2 * K :=
      hs'.trans (mul_le_mul_of_nonneg_left (hcurv t ht x) (sq_nonneg _))
    have hneg := neg_le_abs (S.scalar t x)
    change c - S.scalar t x ≤ c + (Module.finrank ℝ E : ℝ) ^ 2 * K
    nlinarith only [hle, hneg]
  have hheat : ∀ t ∈ Icc 0 T, 0 < t → ∀ x : M,
      parabolicOperatorWithDrift G T (fun _ _ => 0) q t x ≤ 0 := by
    intro t ht hp x
    have htreg : t ∈ D.regular := hreg ⟨hp, ht.2⟩
    have hevolution := hQs.scalarEvolution G (fun _ => rfl) (fun _ => rfl)
      ⟨t, htreg⟩ x
    have hd : derivWithin (fun r => S.scalar r x) (Icc 0 T) t =
        Family.laplacianAt G t (S.scalar t) x +
          2 * normSq0S (S.metric t) x 2 (S.ricci t x) :=
      (hevolution.hasDerivAt (D.regular_mem_nhds htreg)).hasDerivWithinAt.derivWithin
        ((uniqueDiffOn_Icc hT) t ht)
    have hpq := parabolic_const_sub G T (fun _ _ => 0) S.scalar c t x
      ((uniqueDiffOn_Icc hT) t ht) (hS.scalarTime ht hslab x)
      (fun y => (scalarSmoothOfSolution S t).mdifferentiableAt (by simp))
      (gradientFun_mdiffAt (G.metric t) (scalarSmoothOfSolution S t) x)
    change parabolicOperatorWithDrift G T (fun _ _ => 0)
      (fun r y => c - S.scalar r y) t x ≤ 0
    rw [hpq, parabolicOperatorWithDrift_eq, hd, Family.heatOperatorWithDrift_zero_drift]
    have hn := normSq0S_nonneg (S.metric t) x 2 (S.ricci t x)
    change -(Family.laplacianAt G t (S.scalar t) x + 2 * _ -
      Family.laplacianAt G t (S.scalar t) x) ≤ 0
    linarith only [hn]
  have hb := DifferentialGeometry.Analysis.nonpositive_of_heat_subsolution_and_cutoffs G T hT q
    (c + (Module.finrank ℝ E : ℝ) ^ 2 * K)
    hcont htime hspace hinit hbound hheat hcut
  intro t ht x
  exact sub_nonpos.mp (hb t ht x)

end DifferentialGeometry.RicciFlow
