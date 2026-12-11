module

public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Analysis.Normed.Group.Bounded
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.CostUpperSemicontinuity
public import DifferentialGeometry.Topology.Compactness.LocallyBounded
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.InitialVectorBound

public section

set_option autoImplicit false

noncomputable section

open Bundle Filter Manifold Set
open DifferentialGeometry
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open DifferentialGeometry.RicciFlow
open DifferentialGeometry.RicciFlow.Perelman
open scoped ContDiff Manifold Topology BigOperators

namespace DifferentialGeometry.RicciFlow

variable {E H M : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
  [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [PseudoMetricSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M]
  {D : Analysis.TimeInterval.RealTimeInterval}

theorem lCost_locally_bddAbove_of_rm
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (hS : IsSolutionOn (I := I) S D)
    (K T tau : ℝ) (htau : 0 < tau)
    (hreg : Icc (T - tau) T ⊆ D.regular)
    (hRm : ∀ t ∈ Icc (T - tau) T, ∀ q : M,
      normSq0S (I := I) (S.metric t) q 4
        (S.rm04 t q) ≤ K)
    (x y : M) :
    ∃ A : ℝ, ∀ᶠ q in 𝓝 y, lCost S T x q tau < A := by
  classical
  let b : ℝ := Real.sqrt tau
  have hb : 0 < b := Real.sqrt_pos.2 htau
  have hb2 : b ^ 2 = tau := Real.sq_sqrt htau.le
  have hregSq : Icc (T - b ^ 2) T ⊆ D.regular := by
    simpa only [hb2] using hreg
  have hclock : ∀ s ∈ Icc (0 : ℝ) b,
      T - s ^ 2 ∈ D.regular := by
    intro s hs
    apply hregSq
    have hs2 : s ^ 2 ≤ b ^ 2 :=
      (sq_le_sq₀ hs.1 hb.le).2 hs.2
    exact ⟨sub_le_sub_left hs2 T, sub_le_self T (sq_nonneg s)⟩
  by_cases hreach : ∃ alpha : ℝ → M,
      ContMDiff (modelWithCornersSelf ℝ ℝ) I 1 alpha ∧
        alpha 0 = x ∧ alpha b = y
  · obtain ⟨alpha, halpha, hstart, hend⟩ := hreach
    refine ⟨lRegularizedAction S T alpha 0 b + 1, ?_⟩
    exact lCost_lt_event_of_rm (I := I) S hS K T tau htau
      hreg hRm x y alpha halpha hstart hend
      (lRegularizedAction S T alpha 0 b + 1)
      (lt_add_one (lRegularizedAction S T alpha 0 b))
  · have hnoChart : ¬ ∃ alpha : ℝ → M,
        ContMDiff (modelWithCornersSelf ℝ ℝ) I 1 alpha ∧
          alpha 0 = x ∧
          alpha b = (extChartAt I y).symm (extChartAt I y y) := by
      simpa only [(extChartAt I y).left_inv
        (mem_extChartAt_source (I := I) y)] using hreach
    obtain ⟨ε, hε, hnoBall⟩ :=
      lNoCurve_nhds (I := I) S hS x b hb y
        (q0 := extChartAt I y y)
        (mem_extChartAt_target (I := I) y) hnoChart
    have hball : ∀ᶠ q in 𝓝 y,
        extChartAt I y q ∈ Metric.ball (extChartAt I y y) ε :=
      (continuousAt_extChartAt (I := I) y).preimage_mem_nhds
        (Metric.ball_mem_nhds _ hε)
    refine ⟨1, ?_⟩
    filter_upwards [extChartAt_source_mem_nhds (I := I) y, hball]
      with q hqsource hqball
    have hnoq : ¬ ∃ alpha : ℝ → M,
        ContMDiff (modelWithCornersSelf ℝ ℝ) I 1 alpha ∧
          alpha 0 = x ∧ alpha b = q := by
      simpa only [(extChartAt I y).left_inv hqsource] using
        hnoBall (extChartAt I y q) hqball
    have hzero : lCost S T x q tau = 0 := by
      simpa only [hb2] using
        lCost_zero_no_curve (I := I) S T x q b hb hnoq
    rw [hzero]
    norm_num

theorem lCost_bddAbove_on_compact_of_rm
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (hS : IsSolutionOn (I := I) S D)
    (K T tau : ℝ) (htau : 0 < tau)
    (hreg : Icc (T - tau) T ⊆ D.regular)
    (hRm : ∀ t ∈ Icc (T - tau) T, ∀ q : M,
      normSq0S (I := I) (S.metric t) q 4
        (S.rm04 t q) ≤ K)
    (x : M) {Cpt : Set M} (hCpt : IsCompact Cpt) :
    ∃ A : ℝ, 0 ≤ A ∧
      ∀ y ∈ Cpt, lCost S T x y tau ≤ A := by
  exact DifferentialGeometry.Topology.bddAbove_on_compact_of_locally_bddAbove
    (fun y => lCost_locally_bddAbove_of_rm (I := I) S hS K T tau htau hreg hRm x y)
    hCpt

end DifferentialGeometry.RicciFlow

end

public section

set_option autoImplicit false

noncomputable section

open Bundle Filter Manifold Set
open DifferentialGeometry
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open DifferentialGeometry.RicciFlow
open DifferentialGeometry.RicciFlow.Perelman
open scoped ContDiff Manifold Topology

namespace DifferentialGeometry.RicciFlow

variable {E H M : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [PseudoMetricSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M]
  [T2Space (TangentBundle I M)] [SigmaCompactSpace M]
  {D : Analysis.TimeInterval.RealTimeInterval}

theorem lMinVec_local_bdd_of_rm
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (hS : IsSolutionOn (I := I) S D)
    (K T : ℝ)
    (hg : RiemannianMetricComplete (I := I) (S.metric T))
    (tau : ℝ) (htau : 0 < tau)
    (hreg : Icc (T - tau) T ⊆ D.regular)
    (hRm : ∀ t ∈ Icc (T - tau) T, ∀ q : M,
      normSq0S (I := I) (S.metric t) q 4
        (S.rm04 t q) ≤ K)
    (x y : M) :
    ∃ U : Set M, IsOpen U ∧ y ∈ U ∧
      ∃ C : ℝ, 0 ≤ C ∧
        ∀ Z : TangentSpace I x,
          (Z, tau) ∈ lMinDomain S D T x →
          lExp S D T x Z tau ∈ U →
          ‖(Z : E)‖ ≤ C := by
  classical
  let b : ℝ := Real.sqrt tau
  have hb : 0 < b := Real.sqrt_pos.2 htau
  have hb2 : b ^ 2 = tau := Real.sq_sqrt htau.le
  have hregSq : Icc (T - b ^ 2) T ⊆ D.regular := by
    simpa only [hb2] using hreg
  have hRmSq : ∀ t ∈ Icc (T - b ^ 2) T, ∀ q : M,
      normSq0S (I := I) (S.metric t) q 4
        (S.rm04 t q) ≤ K := by
    simpa only [hb2] using hRm
  obtain ⟨A, hA⟩ :=
    lCost_locally_bddAbove_of_rm (I := I) S hS K T tau htau
      hreg hRm x y
  obtain ⟨U, hUcost, hUopen, hyU⟩ := mem_nhds_iff.mp hA
  refine ⟨U, hUopen, hyU, ?_⟩
  by_contra hbound
  push Not at hbound
  choose Z hZmin hZend hZnorm using
    fun n : ℕ => hbound (n : ℝ) (Nat.cast_nonneg n)
  have hdom (n : ℕ) : b ∈ lRegularizedDomain S D T x (Z n) := by
    have hn : (Z n, tau) ∈ lExpPosDom S D T x :=
      ((mem_lMinDomain S T x (Z n) tau).1 (hZmin n)).1
    exact ((mem_lExpPosDom S T x (Z n) tau).1 hn).2.2
  have hact (n : ℕ) :
      lRegularizedAction S T (lRegularizedCurve S D T x (Z n)) 0 b ≤ A := by
    have hn := ((mem_lMinDomain S T x (Z n) tau).1 (hZmin n)).2
    have heq :
        lRegularizedAction S T (lRegularizedCurve S D T x (Z n)) 0 b =
          lCost S T x (lExp S D T x (Z n) tau) tau := by
      calc
        lRegularizedAction S T (lRegularizedCurve S D T x (Z n)) 0 b =
            lLength S T
              (squareRootReparametrization (lRegularizedCurve S D T x (Z n))) 0 tau := by
          simpa only [b] using
            (lLength_squareRootReparametrization_eq_lRegularizedAction (I := I) S T
              (lRegularizedCurve S D T x (Z n)) tau htau.le).symm
        _ = lCost S T x (lExp S D T x (Z n) tau) tau := by
          rw [show squareRootReparametrization (lRegularizedCurve S D T x (Z n)) =
            (fun r => lRegularizedCurve S D T x (Z n) (Real.sqrt r)) by rfl]
          simpa only [lExp] using hn
    rw [heq]
    exact (hUcost (hZend n)).le
  have hbounded : Bornology.IsBounded
      (range (fun n : ℕ => (Z n : E))) := by
    exact lRegInit_bound_of_rm (I := I) S hS K T hg x b A hb
      hregSq hRmSq Z hdom hact
  obtain ⟨C, hC⟩ := hbounded.exists_norm_le
  obtain ⟨n, hn⟩ := exists_nat_gt C
  have hnorm : ‖(Z n : E)‖ ≤ C :=
    hC (Z n : E) ⟨n, rfl⟩
  exact (not_lt_of_ge hnorm) (hn.trans (hZnorm n))

end DifferentialGeometry.RicciFlow

end
end
