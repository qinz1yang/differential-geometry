import DifferentialGeometry.Geometry.Curvature.Bounds.RicciOperatorNorm
import DifferentialGeometry.Geometry.Flow.RicciFlow.Estimates.ScalarDerivativeBounds
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.ClosedSlabExistence
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.SlabJointSmoothness
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.SlabUniqueness

set_option autoImplicit false

noncomputable section

open Set
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.RicciFlow
open DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.RicciFlow.Surgery.Topology.OrientedThreeStage
open scoped Manifold ContDiff BigOperators

namespace DifferentialGeometry.PDE.RicciFlow

universe u

private theorem exists_curvature_derivative_bound_of_closedSlab
    {P : OrientedThreeStage.{u}} {a b : ℝ} (S : P.ClosedSlab a b) (N : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ k ≤ N, ∀ t ∈ Icc a b, ∀ x : P.Carrier,
      curvDerivNormSq k (S.flow.base.metric t) x ≤ B := by
  have hgram := chartGramMatrix_joint_contMDiffOn S.flow.base.metric (Icc a b)
    S.smoothUpTo.jointContMDiffOn
  have hk (k : ℕ) : ∃ B : ℝ, 0 ≤ B ∧ ∀ t ∈ Icc a b, ∀ x : P.Carrier,
      curvDerivNormSq k (S.flow.base.metric t) x ≤ B := by
    obtain ⟨B, hB, hbound⟩ := nablaKRmSlabSup S.flow.base.metric S.flow.base.metric
      hgram hgram k
    refine ⟨B, hB, fun t ht x => ?_⟩
    have heq := curvNormSq_eq (solutionOfMetric (D := RealTimeInterval.univ 0) S.flow.base.metric) k t x
    change curvDerivNormSq k (S.flow.base.metric t) x = _ at heq
    rw [heq]
    exact hbound t ht x
  choose B hB hbound using hk
  refine ⟨∑ k ∈ Finset.range (N + 1), B k, Finset.sum_nonneg (fun k _ => hB k), ?_⟩
  intro k hk t ht x
  exact (hbound k t ht x).trans
    (Finset.single_le_sum (fun j _ => hB j) (Finset.mem_range.mpr (by omega)))

private theorem scalar_gradient_norm_sq_le_of_curvature_jet
    {P : OrientedThreeStage.{u}} {D : RealTimeInterval}
    (S : SolutionOn (I := ThreeModel) (M := P.Carrier) D)
    {t B : ℝ} (x : P.Carrier)
    (hfirst : curvDerivNormSq 1 (S.base.metric t) x ≤ B) :
    (S.base.metric t).inner x (gradientFun (S.base.metric t) (S.scalar t) x)
      (gradientFun (S.base.metric t) (S.scalar t) x) ≤
        ((Module.finrank ℝ ThreeSpace : ℝ) ^ 2 * Real.sqrt B) ^ 2 := by
  have h := abs_scalarDifferential_le_of_curvature_jet S x hfirst
    (gradientFun (S.base.metric t) (S.scalar t) x)
  have hn := metric_inner_self_nonneg (S.base.metric t) x
    (gradientFun (S.base.metric t) (S.scalar t) x)
  change |mvfderiv (I := ThreeModel) (S.scalar t) x
    (gradientFun (S.base.metric t) (S.scalar t) x)| ≤ _ at h
  rw [← inner_gradientFun, abs_of_nonneg hn] at h
  have hs := Real.sq_sqrt hn
  have hA : 0 ≤ (Module.finrank ℝ ThreeSpace : ℝ) ^ 2 * Real.sqrt B := by positivity
  nlinarith [Real.sqrt_nonneg ((S.base.metric t).inner x
    (gradientFun (S.base.metric t) (S.scalar t) x)
    (gradientFun (S.base.metric t) (S.scalar t) x))]

private theorem exists_pos_scalar_derivative_threshold {A B C : ℝ} (hC : 0 < C) :
    ∃ q : ℝ, 0 < q ∧ A < C ^ 2 * q ^ 3 ∧ B < C * q ^ 2 := by
  let q : ℝ := max 1 (max (A / C ^ 2) (B / C)) + 1
  have hq1 : 1 ≤ q := by dsimp [q]; linarith [le_max_left 1 (max (A / C ^ 2) (B / C))]
  have hAq : A / C ^ 2 < q := by
    have hh := (le_max_left (A / C ^ 2) (B / C)).trans (le_max_right 1 (max (A / C ^ 2) (B / C)))
    dsimp [q]
    linarith
  have hBq : B / C < q := by
    have hh := (le_max_right (A / C ^ 2) (B / C)).trans (le_max_right 1 (max (A / C ^ 2) (B / C)))
    dsimp [q]
    linarith
  refine ⟨q, lt_of_lt_of_le zero_lt_one hq1, ?_, ?_⟩
  · have h := (div_lt_iff₀ (sq_pos_of_pos hC)).mp hAq
    have hp : q ≤ q ^ 3 := le_self_pow₀ hq1 (by decide)
    exact h.trans_le (by nlinarith [mul_le_mul_of_nonneg_left hp (sq_nonneg C)])
  · have h := (div_lt_iff₀ hC).mp hBq
    have hp : q ≤ q ^ 2 := le_self_pow₀ hq1 (by decide)
    exact h.trans_le (by nlinarith [mul_le_mul_of_nonneg_left hp hC.le])

theorem exists_uniform_initial_scalar_derivative_bounds
    (P : OrientedThreeStage.{u}) (g : P.Metric) :
    ∃ τ : ℝ, 0 < τ ∧ ∀ C : ℝ, 0 < C → ∃ q : ℝ, 0 < q ∧
      ∀ {finish : ℝ} (G : P.IncomingSlab 0 finish), G.flow.base.metric 0 = g →
      ∀ t ∈ Ioc 0 τ, t < finish → ∀ x : P.Carrier,
        (G.flow.base.metric t).inner x (gradientFun (G.flow.base.metric t) (G.flow.scalar t) x)
          (gradientFun (G.flow.base.metric t) (G.flow.scalar t) x) <
            C ^ 2 * (max q (G.flow.scalar t x)) ^ 3 ∧
        |derivWithin (fun v => G.flow.scalar v x) (Iic t) t| <
          C * (max q (G.flow.scalar t x)) ^ 2 := by
  obtain ⟨d, hd, S, hS⟩ := exists_closedSlab_of_metric P g 0
  obtain ⟨B, hB, hjets⟩ := exists_curvature_derivative_bound_of_closedSlab S 2
  refine ⟨d / 2, half_pos hd, ?_⟩
  intro C hC
  let A := ((Module.finrank ℝ ThreeSpace : ℝ) ^ 2 * Real.sqrt B) ^ 2
  let T := (Module.finrank ℝ ThreeSpace : ℝ) ^ 6 * Real.sqrt B +
    2 * (Module.finrank ℝ ThreeSpace : ℝ) ^ 4 * B
  obtain ⟨q, hq, hAq, hTq⟩ := exists_pos_scalar_derivative_threshold (A := A) (B := T) hC
  refine ⟨q, hq, ?_⟩
  intro finish G hG t ht htf x
  let F := S.restrictIncoming le_rfl hd le_rfl
  have heq := G.metric_eq_on_Ico_of_initial F (hG.trans hS.symm)
  have htd : t < d := ht.2.trans_lt (half_lt_self hd)
  have heqt : G.flow.base.metric t = S.flow.base.metric t :=
    heq t ⟨ht.1.le, lt_min htf htd⟩
  have hjet (k : ℕ) (hk : k ≤ 2) : curvDerivNormSq k (G.flow.base.metric t) x ≤ B := by
    rw [heqt]
    exact hjets k hk t ⟨ht.1.le, htd.le⟩ x
  have hgradient := scalar_gradient_norm_sq_le_of_curvature_jet G.flow x (hjet 1 (by decide))
  have htime := abs_deriv_scalar_le_of_curvature_jets G.flow G.equation
    (show t ∈ (RealTimeInterval.closedOpen 0 finish G.lt).regular from ⟨ht.1, htf⟩)
    x (hjet 0 (by decide)) (hjet 2 le_rfl)
  have hderiv : derivWithin (fun v => G.flow.scalar v x) (Iic t) t =
      deriv (fun v => G.flow.scalar v x) t :=
    ((G.equation.scalarTime
      (show t ∈ (RealTimeInterval.closedOpen 0 finish G.lt).carrier from ⟨ht.1.le, htf⟩)
      Subset.rfl x).differentiableAt
      ((RealTimeInterval.closedOpen 0 finish G.lt).regular_mem_nhds ⟨ht.1, htf⟩)).derivWithin
      (uniqueDiffWithinAt_Iic t)
  have hp3 : q ^ 3 ≤ (max q (G.flow.scalar t x)) ^ 3 :=
    pow_le_pow_left₀ hq.le (le_max_left _ _) _
  have hp2 : q ^ 2 ≤ (max q (G.flow.scalar t x)) ^ 2 :=
    pow_le_pow_left₀ hq.le (le_max_left _ _) _
  constructor
  · exact hgradient.trans_lt (hAq.trans_le (mul_le_mul_of_nonneg_left hp3 (sq_nonneg C)))
  · rw [hderiv]
    exact htime.trans_lt (hTq.trans_le (mul_le_mul_of_nonneg_left hp2 hC.le))

end DifferentialGeometry.PDE.RicciFlow
