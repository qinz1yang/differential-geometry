module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.EventData
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.TerminalMetricCauchy
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.TerminalMetricPrelimit
public import DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Norm.ReferenceChange
public import DifferentialGeometry.Geometry.Metric.Convergence.Metric.Limit
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Order.GroupWithZero.Basic
import all Mathlib.Algebra.Order.GroupWithZero.Defs
import all Mathlib.Algebra.Order.Monoid.Defs
import all Mathlib.Algebra.Order.Ring.Defs
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.RCLike.Lemmas
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Data.Nat.Basic
import all Mathlib.Order.Notation
import all Mathlib.Tactic.CancelDenoms.Core
import all Mathlib.Tactic.Linarith.Lemmas
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Ineq
import all Mathlib.Tactic.NormNum.Inv
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Positivity.Core
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import all Mathlib.Topology.Metrizable.Basic
import all Mathlib.Topology.NhdsWithin

public section

noncomputable section

open Set Filter Manifold
open DifferentialGeometry DifferentialGeometry.Geometry.Metric.Convergence
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

universe u
variable {P : OrientedThreeStage.{u}} {a s : ℝ}

open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

theorem IncomingSlab.exists_metric_limit_on_terminalRegularOpen
    (G : P.IncomingSlab a s) :
    ∃ gInf : SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel G.terminalRegularOpen,
      ∀ K : Set G.terminalRegularOpen, IsCompact K → ∀ p : ℕ,
        ∀ ε : ℝ, 0 < ε → ∀ᶠ t in 𝓝[<] s, ∀ q ≤ p, ∀ x ∈ K,
          metricDerivNorm q ((G.flow.metric t).restrictOpen G.terminalRegularOpen)
            gInf ((G.flow.metric a).restrictOpen G.terminalRegularOpen) x < ε := by
  classical
  obtain ⟨τ, hτmono, hτmem, hτlim⟩ := exists_seq_strictMono_tendsto' G.lt
  have hτ : Tendsto τ atTop (𝓝[<] s) :=
    tendsto_nhdsWithin_iff.mpr ⟨hτlim, Eventually.of_forall (fun n => (hτmem n).2)⟩
  let g : ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel G.terminalRegularOpen :=
    fun t => (G.flow.metric t).restrictOpen G.terminalRegularOpen
  let gRef : SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel G.terminalRegularOpen :=
    (G.flow.metric a).restrictOpen G.terminalRegularOpen
  obtain ⟨hbdd, hlow⟩ := G.terminal_metric_sequence_bounds hτ
  have hbdd' : ∀ q : ℕ, ∀ K : Set G.terminalRegularOpen, IsCompact K → ∃ C : ℝ,
      ∀ n : ℕ, ∀ x ∈ K, DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.metricCovDerivNorm q (g (τ n)) gRef x ≤ C := by
    intro q K hK
    obtain ⟨C, hC⟩ := hbdd q K hK
    exact ⟨C, hC⟩
  have hlip : ∀ q : ℕ, ∀ K : Set G.terminalRegularOpen, IsCompact K →
      ∃ c ∈ Ico a s, ∃ L : ℝ,
        ∀ t ∈ Ico c s, ∀ u ∈ Ico c s, ∀ x ∈ K,
          metricDerivNorm q (g t) (g u) gRef x ≤ L * |t - u| := by
    intro q K hK
    obtain ⟨c, hc, L, hL, hb⟩ := G.exists_metric_time_lipschitz_on_terminalRegularOpen hK q
    exact ⟨c, ⟨hc.1.le, hc.2⟩, L, fun t ht u hu x hx =>
      hb q le_rfl t ht u hu x hx⟩
  obtain ⟨gInf, hconv⟩ := exists_metric_limit_of_locally_bounded_of_time_lipschitz
    g gRef hτ hbdd' hlow hlip
  refine ⟨gInf, ?_⟩
  intro K hK p ε hε
  have hpoint (q : Fin (p + 1)) : ∀ᶠ t in 𝓝[<] s, ∀ x ∈ K,
      metricDerivNorm q.val (g t) gInf gRef x < ε :=
    hconv K hK q.val ε hε
  filter_upwards [eventually_all.mpr hpoint] with t ht q hq x hx
  exact ht ⟨q, Nat.lt_succ_of_le hq⟩ x hx

theorem IncomingSlab.nonempty_terminalLimitMetric (G : P.IncomingSlab a s) :
    Nonempty G.TerminalLimitMetric := by
  obtain ⟨gInf, hconv⟩ := G.exists_metric_limit_on_terminalRegularOpen
  refine ⟨⟨gInf, ?_⟩⟩
  intro K hK p ε hε
  let gRef := (G.flow.metric a).restrictOpen G.terminalRegularOpen
  obtain ⟨D, hD, hcompare⟩ := DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Norm.exists_metric_deriv_norm_reference_bound hK gRef gInf p
  let δ : ℝ := ε / (2 * (D + 1) * ((p : ℝ) + 1))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hevent : ∀ᶠ t in 𝓝[<] s, ∀ x ∈ K,
      metricDerivNorm p ((G.flow.metric t).restrictOpen G.terminalRegularOpen)
        gInf gInf x < ε := by
    filter_upwards [hconv K hK p δ hδ] with t ht
    intro x hx
    have hsum : (∑ j ∈ Finset.range (p + 1), metricDerivNorm j
        ((G.flow.metric t).restrictOpen G.terminalRegularOpen) gInf gRef x) ≤
        ((p : ℝ) + 1) * δ := by
      calc
        _ ≤ ∑ _j ∈ Finset.range (p + 1), δ := Finset.sum_le_sum (fun j hj =>
          (ht j (Nat.le_of_lt_succ (Finset.mem_range.mp hj)) x hx).le)
        _ = _ := by simp
    have hbound := hcompare ((G.flow.metric t).restrictOpen G.terminalRegularOpen)
      gInf p le_rfl x hx
    have hsmall : D * (((p : ℝ) + 1) * δ) ≤ ε / 2 := by
      dsimp [δ]
      have hden : 0 < 2 * (D + 1) * ((p : ℝ) + 1) := by positivity
      rw [← mul_div_assoc, ← mul_div_assoc]
      apply (div_le_iff₀ hden).mpr
      nlinarith [mul_nonneg (show 0 ≤ (p : ℝ) by positivity) hε.le]
    exact ((hbound.trans (mul_le_mul_of_nonneg_left hsum hD)).trans hsmall).trans_lt
      (by linarith)
  exact (mem_nhdsLT_iff_exists_mem_Ico_Ioo_subset G.lt).mp hevent

end DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage

open Bundle Manifold Set
open scoped Manifold ContDiff BigOperators

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

private theorem inner_sub_le_metricDerivNorm
    {M : Type u} [TopologicalSpace M] [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace M]
    [IsManifold DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ M] [T2Space M]
    (g h : SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel M) (x : M)
    (v w : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel x) :
    |g.inner x v w - h.inner x v w| ≤
      DifferentialGeometry.Geometry.Metric.Convergence.metricDerivNorm 0 g h h x *
        (Real.sqrt (h.inner x v v) * Real.sqrt (h.inner x w w)) := by
  have hbound := DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.abs_apply_le_sqrt_normSq_mul_prod (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) h x 2
    (DifferentialGeometry.Geometry.Metric.Convergence.metricDiffCovDerivAt 0 g h h x) ![v, w]
  have heval : DifferentialGeometry.Geometry.Metric.Convergence.metricDiffCovDerivAt 0 g h h x ![v, w] =
      g.inner x v w - h.inner x v w := by
    change (DifferentialGeometry.Geometry.Connection.MetricCompatibility.Tensor.metricTensorField g x - DifferentialGeometry.Geometry.Connection.MetricCompatibility.Tensor.metricTensorField h x)
      ![v, w] = _
    simp only [sub_apply, DifferentialGeometry.Geometry.Connection.MetricCompatibility.Tensor.metricTensorField_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [heval] at hbound
  simpa only [DifferentialGeometry.Geometry.Metric.Convergence.metricDerivNorm, Fin.prod_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.head_cons] using hbound

namespace OrientedThreeStage.IncomingSlab

variable {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {a s : ℝ} (G : P.IncomingSlab a s)

theorem _root_.DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.IncomingSlab.terminalLimitMetric_unique (g h : G.TerminalLimitMetric) : g.metric = h.metric := by
  let : SecondCountableTopology P.Carrier :=
    ChartedSpace.secondCountable_of_sigmaCompact DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace P.Carrier
  let : LocallyCompactSpace G.terminalRegularOpen :=
    ChartedSpace.locallyCompactSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace G.terminalRegularOpen
  apply SmoothRiemannianMetric.ext_inner
  intro x v w
  by_contra hne
  let δ := |g.metric.inner x v w - h.metric.inner x v w|
  have hδ : 0 < δ := abs_pos.mpr (sub_ne_zero.mpr hne)
  let Cg := Real.sqrt (g.metric.inner x v v) * Real.sqrt (g.metric.inner x w w)
  let Ch := Real.sqrt (h.metric.inner x v v) * Real.sqrt (h.metric.inner x w w)
  have hCg : 0 ≤ Cg := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hCh : 0 ≤ Ch := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  let εg := δ / (2 * (Cg + 1))
  let εh := δ / (2 * (Ch + 1))
  have heg : 0 < εg := div_pos hδ (by positivity)
  have heh : 0 < εh := div_pos hδ (by positivity)
  obtain ⟨dg, hdg, hbg⟩ := g.converges {x} (isCompact_singleton) 0 εg heg
  obtain ⟨dh, hdh, hbh⟩ := h.converges {x} (isCompact_singleton) 0 εh heh
  obtain ⟨t, hleft, hright⟩ := exists_between (max_lt hdg.2 hdh.2)
  let gt := (G.flow.metric t).restrictOpen G.terminalRegularOpen
  have htg := hbg t ⟨(le_max_left dg dh).trans_lt hleft, hright⟩ x (mem_singleton x)
  have hth := hbh t ⟨(le_max_right dg dh).trans_lt hleft, hright⟩ x (mem_singleton x)
  have hg : |gt.inner x v w - g.metric.inner x v w| < δ / 2 := by
    calc
      _ ≤ DifferentialGeometry.Geometry.Metric.Convergence.metricDerivNorm 0 gt g.metric g.metric x * Cg :=
        inner_sub_le_metricDerivNorm gt g.metric x v w
      _ ≤ εg * Cg := mul_le_mul_of_nonneg_right htg.le hCg
      _ < εg * (Cg + 1) := mul_lt_mul_of_pos_left (lt_add_one Cg) heg
      _ = δ / 2 := by dsimp [εg]; field_simp
  have hh : |gt.inner x v w - h.metric.inner x v w| < δ / 2 := by
    calc
      _ ≤ DifferentialGeometry.Geometry.Metric.Convergence.metricDerivNorm 0 gt h.metric h.metric x * Ch :=
        inner_sub_le_metricDerivNorm gt h.metric x v w
      _ ≤ εh * Ch := mul_le_mul_of_nonneg_right hth.le hCh
      _ < εh * (Ch + 1) := mul_lt_mul_of_pos_left (lt_add_one Ch) heh
      _ = δ / 2 := by dsimp [εh]; field_simp
  have htriangle : δ ≤ |gt.inner x v w - g.metric.inner x v w| +
      |gt.inner x v w - h.metric.inner x v w| := by
    dsimp [δ]
    calc
      _ ≤ |g.metric.inner x v w - gt.inner x v w| +
          |gt.inner x v w - h.metric.inner x v w| := abs_sub_le _ _ _
      _ = _ := by rw [abs_sub_comm (g.metric.inner x v w) (gt.inner x v w)]
  linarith

end OrientedThreeStage.IncomingSlab

end DifferentialGeometry.RicciFlow.Surgery.Topology
