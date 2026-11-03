module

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
import all Mathlib.Data.FunLike.Basic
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

@[expose] public section

noncomputable section

open Set Filter Manifold
open DifferentialGeometry DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow.Surgery.Topology.OrientedThreeStage

universe u
variable {P : OrientedThreeStage.{u}} {a s : ℝ}

private local instance terminalSigmaCompact (G : P.IncomingSlab a s) :
    SigmaCompactSpace G.terminalRegularOpen :=
  isSigmaCompact_iff_sigmaCompactSpace.mp
    (DifferentialGeometry.Geometry.isSigmaCompact_of_isOpen ThreeModel
      G.terminalRegularOpen.isOpen)
private local instance terminalC1 (G : P.IncomingSlab a s) :
    IsManifold ThreeModel 1 G.terminalRegularOpen := IsManifold.of_le (n := ∞) (by decide)
private local instance terminalC2 (G : P.IncomingSlab a s) :
    IsManifold ThreeModel 2 G.terminalRegularOpen := IsManifold.of_le (n := ∞) (by decide)

theorem IncomingSlab.exists_metric_limit_on_terminalRegularOpen
    (G : P.IncomingSlab a s) :
    ∃ gInf : SmoothRiemannianMetric ThreeModel G.terminalRegularOpen,
      ∀ K : Set G.terminalRegularOpen, IsCompact K → ∀ p : ℕ,
        ∀ ε : ℝ, 0 < ε → ∀ᶠ t in 𝓝[<] s, ∀ q ≤ p, ∀ x ∈ K,
          metricDerivNorm q ((G.flow.base.metric t).restrictOpen G.terminalRegularOpen)
            gInf ((G.flow.base.metric a).restrictOpen G.terminalRegularOpen) x < ε := by
  classical
  obtain ⟨τ, hτmono, hτmem, hτlim⟩ := exists_seq_strictMono_tendsto' G.lt
  have hτ : Tendsto τ atTop (𝓝[<] s) :=
    tendsto_nhdsWithin_iff.mpr ⟨hτlim, Eventually.of_forall (fun n => (hτmem n).2)⟩
  let g : ℝ → SmoothRiemannianMetric ThreeModel G.terminalRegularOpen :=
    fun t => (G.flow.base.metric t).restrictOpen G.terminalRegularOpen
  let gRef : SmoothRiemannianMetric ThreeModel G.terminalRegularOpen :=
    (G.flow.base.metric a).restrictOpen G.terminalRegularOpen
  obtain ⟨hbdd, hlow⟩ := G.terminal_metric_sequence_bounds hτ
  have hbdd' : ∀ q : ℕ, ∀ K : Set G.terminalRegularOpen, IsCompact K → ∃ C : ℝ,
      ∀ n : ℕ, ∀ x ∈ K, metricCovDerivNorm q (g (τ n)) gRef x ≤ C := by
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
  let gRef := (G.flow.base.metric a).restrictOpen G.terminalRegularOpen
  obtain ⟨D, hD, hcompare⟩ := exists_metric_deriv_norm_reference_bound hK gRef gInf p
  let δ : ℝ := ε / (2 * (D + 1) * ((p : ℝ) + 1))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hevent : ∀ᶠ t in 𝓝[<] s, ∀ x ∈ K,
      metricDerivNorm p ((G.flow.base.metric t).restrictOpen G.terminalRegularOpen)
        gInf gInf x < ε := by
    filter_upwards [hconv K hK p δ hδ] with t ht
    intro x hx
    have hsum : (∑ j ∈ Finset.range (p + 1), metricDerivNorm j
        ((G.flow.base.metric t).restrictOpen G.terminalRegularOpen) gInf gRef x) ≤
        ((p : ℝ) + 1) * δ := by
      calc
        _ ≤ ∑ _j ∈ Finset.range (p + 1), δ := Finset.sum_le_sum (fun j hj =>
          (ht j (Nat.le_of_lt_succ (Finset.mem_range.mp hj)) x hx).le)
        _ = _ := by simp
    have hbound := hcompare ((G.flow.base.metric t).restrictOpen G.terminalRegularOpen)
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

end DifferentialGeometry.RicciFlow.Surgery.Topology.OrientedThreeStage
