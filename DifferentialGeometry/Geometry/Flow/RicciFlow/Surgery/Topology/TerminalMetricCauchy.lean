module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Bounds.CovariantDerivative.TimeLipschitz
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.TerminalMetricJetBounds
public import DifferentialGeometry.Geometry.Metric.Convergence.DerivativeNorm.Restriction
public import DifferentialGeometry.Geometry.Metric.Convergence.Metric.Compactness
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Order.Group.Defs
import all Mathlib.Algebra.Order.GroupWithZero.Basic
import all Mathlib.Algebra.Order.GroupWithZero.Defs
import all Mathlib.Algebra.Order.Monoid.Defs
import all Mathlib.Algebra.Order.Ring.Defs
import all Mathlib.Algebra.Order.Ring.Star
import all Mathlib.Algebra.Order.Star.Basic
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.Normed.Order.Lattice
import all Mathlib.Analysis.RCLike.Lemmas
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Data.Nat.Basic
import all Mathlib.Order.Filter.AtTopBot.Basic
import all Mathlib.Order.Notation
import all Mathlib.Tactic.Linarith.Lemmas
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common
import all Mathlib.Topology.Algebra.Module.ModuleTopology
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.MetricSpace.ProperSpace
import all Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import all Mathlib.Topology.Neighborhoods
import all Mathlib.Topology.NhdsWithin
import all Mathlib.Topology.Order.DenselyOrdered
import all Mathlib.Topology.Order.OrderClosed

public section

noncomputable section

open Bundle Set Filter
open DifferentialGeometry.Geometry.Metric.Convergence
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

universe u
variable {P : OrientedThreeStage.{u}} {a s : ℝ}

theorem IncomingSlab.exists_terminalRegular_metric_time_lipschitz
    (G : P.IncomingSlab a s) {x : P.Carrier} (hx : x ∈ G.terminalRegularRegion) (N : ℕ) :
    ∃ (V : Set P.Carrier) (c L : ℝ), IsOpen V ∧ x ∈ V ∧ c ∈ Ioo a s ∧ 0 ≤ L ∧
      ∀ q ≤ N, ∀ t ∈ Ico c s, ∀ u ∈ Ico c s, ∀ y ∈ V,
        metricDerivNorm q (G.flow.metric t) (G.flow.metric u)
          (G.flow.metric a) y ≤ L * |t - u| := by
  classical
  obtain ⟨V, c, B, A, C, hV, hxV, _, _, hc, hB, _, hC, heq, hcurv, hjets⟩ :=
    G.exists_terminalRegular_fixed_reference_metric_jets hx
  let gRef := G.flow.metric a
  let gSeq : ℕ → ℝ → P.Metric := fun _ t => G.flow.metric t
  obtain ⟨KShi, hKShi, hShiOf⟩ :=
    RicciFlow.exists_movingShiBoundOn_constant_of_curvature_derivative_bounds
      (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (M := P.Carrier) N A
  have heqV : ∀ t ∈ Ico c s, DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.MetricUniformEquivalentOn V gRef (G.flow.metric t) B :=
    fun t ht => ⟨hB, fun y hy v => (heq t ht).2 y (subset_closure hy) v⟩
  have hjetsV : ∀ r, 1 ≤ r → r ≤ N → ∀ t ∈ Ico c s, ∀ y ∈ V,
      DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.metricCovDerivNorm r (G.flow.metric t) gRef y ≤ C r := by
    intro r _ _ t ht y hy
    exact hjets r r le_rfl t ht y (subset_closure hy)
  have hshiW : ∀ ψ ∈ Ico c s, DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Bounds.Ricci.MovingShiBoundOn V c ψ gSeq N KShi := by
    intro ψ hψ
    exact hShiOf gSeq V c ψ (fun m _ i t ht y hy =>
      hcurv m t ⟨ht.1, ht.2.trans_lt hψ.2⟩ y (subset_closure hy))
  have hqLip : ∀ q : ℕ, q ≤ N → ∃ L : ℝ, 0 ≤ L ∧
      ∀ t ∈ Ico c s, ∀ u ∈ Ico c s, ∀ y ∈ V,
        metricDerivNorm q (G.flow.metric t) (G.flow.metric u) gRef y ≤ L * |t - u| := by
    intro q hq
    obtain ⟨L, hL, hbound⟩ := RicciFlow.exists_metric_time_lipschitz_constant_of_local_evolution
      hV gRef hB N C hKShi q hq
    refine ⟨L, hL, hbound G.flow.metric heqV hjetsV hshiW ?_⟩
    intro t ht y hy slots
    have he := DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Bounds.Ricci.hevComp_of_solutions (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (β := c) (ψ := t) (N := q)
      (gSeq := gSeq) (gRef := gRef)
      (fun _ => Analysis.TimeInterval.RealTimeInterval.closedOpen a s G.lt) (fun _ => G.flow)
      (fun _ => G.equation) (fun _ _ => rfl)
      (fun _ r hr => ⟨hc.1.trans_le hr.1, hr.2.trans_lt ht.2⟩)
      (fun _ p hp V x₀ => DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Metric.Solution.solutionTowerSwap_regularity gRef G.flow G.equation q
        (fun {_} hr => (Analysis.TimeInterval.RealTimeInterval.closedOpen a s G.lt).regular_isOpen.mem_nhds hr)
        p hp V x₀)
    exact he 0 y t ⟨ht.1, le_rfl⟩ slots
  have hall : ∀ q : ℕ, ∃ L : ℝ, 0 ≤ L ∧ (q ≤ N →
      ∀ t ∈ Ico c s, ∀ u ∈ Ico c s, ∀ y ∈ V,
        metricDerivNorm q (G.flow.metric t) (G.flow.metric u) gRef y ≤ L * |t - u|) := by
    intro q
    by_cases hq : q ≤ N
    · obtain ⟨L, hL, hlip⟩ := hqLip q hq
      exact ⟨L, hL, fun _ => hlip⟩
    · exact ⟨0, le_rfl, fun h => (hq h).elim⟩
  choose L hL hLb using hall
  refine ⟨V, c, ∑ q ∈ Finset.range (N + 1), L q, hV, hxV, hc,
    Finset.sum_nonneg (fun q _ => hL q), ?_⟩
  intro q hq t ht u hu y hy
  exact (hLb q hq t ht u hu y hy).trans
    (mul_le_mul_of_nonneg_right
      (Finset.single_le_sum (fun r _ => hL r) (Finset.mem_range.mpr (by omega))) (abs_nonneg _))

theorem IncomingSlab.exists_metric_time_lipschitz_on_compact_regularRegion
    (G : P.IncomingSlab a s) {K : Set P.Carrier} (hK : IsCompact K)
    (hKreg : K ⊆ G.terminalRegularRegion) (N : ℕ) :
    ∃ c ∈ Ioo a s, ∃ L : ℝ, 0 ≤ L ∧
      ∀ q ≤ N, ∀ t ∈ Ico c s, ∀ u ∈ Ico c s, ∀ y ∈ K,
        metricDerivNorm q (G.flow.metric t) (G.flow.metric u)
          (G.flow.metric a) y ≤ L * |t - u| := by
  classical
  have hlocal : ∀ x : K, ∃ (V : Set P.Carrier) (c L : ℝ),
      IsOpen V ∧ (x : P.Carrier) ∈ V ∧ c ∈ Ioo a s ∧ 0 ≤ L ∧
      ∀ q ≤ N, ∀ t ∈ Ico c s, ∀ u ∈ Ico c s, ∀ y ∈ V,
        metricDerivNorm q (G.flow.metric t) (G.flow.metric u)
          (G.flow.metric a) y ≤ L * |t - u| :=
    fun x => G.exists_terminalRegular_metric_time_lipschitz (hKreg x.2) N
  choose V c L hV hxV hc hL hLb using hlocal
  obtain ⟨F, hF⟩ := hK.elim_finite_subcover V hV
    (fun y hy => mem_iUnion.mpr ⟨⟨y, hy⟩, hxV ⟨y, hy⟩⟩)
  have hbase : ∀ᶠ t in 𝓝[<] s, t ∈ Ioo a s := Ioo_mem_nhdsLT G.lt
  have htimes : ∀ᶠ t in 𝓝[<] s, t ∈ Ioo a s ∧ ∀ x ∈ F, t ∈ Ico (c x) s :=
    hbase.and
      ((Filter.eventually_all_finset F).mpr (fun x _ => Ico_mem_nhdsLT (hc x).2))
  obtain ⟨d, hd, hdF⟩ := htimes.exists
  refine ⟨d, hd, ∑ x ∈ F, L x, Finset.sum_nonneg (fun x _ => hL x), ?_⟩
  intro q hq t ht u hu y hy
  obtain ⟨x, hxF, hyV⟩ := mem_iUnion₂.mp (hF hy)
  exact (hLb x q hq t ⟨(hdF x hxF).1.trans ht.1, ht.2⟩
    u ⟨(hdF x hxF).1.trans hu.1, hu.2⟩ y hyV).trans
      (mul_le_mul_of_nonneg_right (Finset.single_le_sum (fun x _ => hL x) hxF) (abs_nonneg _))

end DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage

noncomputable section

open Set Filter Manifold
open DifferentialGeometry DifferentialGeometry.Geometry.Metric.Convergence
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

universe u
variable {P : OrientedThreeStage.{u}} {a s : ℝ}

open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

theorem IncomingSlab.exists_metric_time_lipschitz_on_terminalRegularOpen
    (G : P.IncomingSlab a s) {K : Set G.terminalRegularOpen} (hK : IsCompact K) (N : ℕ) :
    ∃ c ∈ Ioo a s, ∃ L : ℝ, 0 ≤ L ∧
      ∀ q ≤ N, ∀ t ∈ Ico c s, ∀ u ∈ Ico c s, ∀ y ∈ K,
        metricDerivNorm q ((G.flow.metric t).restrictOpen G.terminalRegularOpen)
          ((G.flow.metric u).restrictOpen G.terminalRegularOpen)
          ((G.flow.metric a).restrictOpen G.terminalRegularOpen) y ≤ L * |t - u| := by
  obtain ⟨c, hc, L, hL, hb⟩ := G.exists_metric_time_lipschitz_on_compact_regularRegion
    (hK.image continuous_subtype_val) (by rintro _ ⟨x, _, rfl⟩; exact x.property) N
  refine ⟨c, hc, L, hL, ?_⟩
  intro q hq t ht u hu y hy
  rw [DerivativeNorm.Restriction.metricDerivNorm_restrictOpen]
  exact hb q hq t ht u hu y ⟨y, hy, rfl⟩

theorem IncomingSlab.metric_sequence_cauchy_on_compacts
    (G : P.IncomingSlab a s) {τ : ℕ → ℝ} (hτ : Tendsto τ atTop (𝓝[<] s))
    {K : Set G.terminalRegularOpen} (hK : IsCompact K) (N : ℕ) :
    ∀ ε : ℝ, 0 < ε → ∃ n₀ : ℕ, ∀ m, n₀ ≤ m → ∀ n, n₀ ≤ n →
      ∀ q ≤ N, ∀ x ∈ K,
        metricDerivNorm q ((G.flow.metric (τ m)).restrictOpen G.terminalRegularOpen)
          ((G.flow.metric (τ n)).restrictOpen G.terminalRegularOpen)
          ((G.flow.metric a).restrictOpen G.terminalRegularOpen) x < ε := by
  obtain ⟨c, hc, L, hL, hlip⟩ := G.exists_metric_time_lipschitz_on_terminalRegularOpen hK N
  have hcauchy : CauchySeq τ := Filter.Tendsto.cauchySeq (hτ.mono_right nhdsWithin_le_nhds)
  intro ε hε
  have hδ : 0 < ε / (L + 1) := div_pos hε (by linarith)
  obtain ⟨n₁, hn₁⟩ := Metric.cauchySeq_iff.mp hcauchy (ε / (L + 1)) hδ
  obtain ⟨n₂, hn₂⟩ := eventually_atTop.mp (hτ.eventually (Ico_mem_nhdsLT hc.2))
  refine ⟨max n₁ n₂, ?_⟩
  intro m hm n hn q hq x hx
  have htimes := hn₁ m ((le_max_left _ _).trans hm) n ((le_max_left _ _).trans hn)
  rw [Real.dist_eq] at htimes
  have hprod : L * |τ m - τ n| < ε := by
    have hmul : |τ m - τ n| * (L + 1) < ε :=
      (lt_div_iff₀ (by linarith : 0 < L + 1)).mp htimes
    nlinarith [abs_nonneg (τ m - τ n)]
  exact (hlip q hq (τ m) (hn₂ m ((le_max_right _ _).trans hm))
    (τ n) (hn₂ n ((le_max_right _ _).trans hn)) x hx).trans_lt hprod

theorem IncomingSlab.metric_sequence_inner_cauchy
    (G : P.IncomingSlab a s) {τ : ℕ → ℝ} (hτ : Tendsto τ atTop (𝓝[<] s))
    (x : G.terminalRegularOpen) (v w : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel x) :
    CauchySeq (fun n => ((G.flow.metric (τ n)).restrictOpen
      G.terminalRegularOpen).inner x v w) := by
  apply metricInner_cauchy _ ((G.flow.metric a).restrictOpen G.terminalRegularOpen) x v w
  intro ε hε
  obtain ⟨n₀, hn₀⟩ := G.metric_sequence_cauchy_on_compacts hτ
    (isCompact_singleton (x := x)) 0 ε hε
  exact ⟨n₀, fun m hm n hn => hn₀ m hm n hn 0 le_rfl x (mem_singleton x)⟩

end DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage
