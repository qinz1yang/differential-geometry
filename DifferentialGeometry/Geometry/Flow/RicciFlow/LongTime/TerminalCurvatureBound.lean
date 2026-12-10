module

public import DifferentialGeometry.Geometry.Metric.Convergence.Curvature.TensorConvergence
public import DifferentialGeometry.Analysis.Asymptotics.LimsupDecay
public import DifferentialGeometry.Analysis.Calculus.SecondDifference
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.History.TracedRegion

public section

set_option autoImplicit false

noncomputable section

open Set Filter Manifold
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
  DifferentialGeometry.RicciFlow DifferentialGeometry.RicciFlow.Surgery.Topology
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

theorem terminal_rmNormSq_le {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {a s : ℝ}
    (G : P.IncomingSlab a s) (L : G.TerminalLimitMetric) (x : G.terminalRegularOpen)
    {B d : ℝ} (hd : d < s)
    (hb : ∀ v ∈ Ioo d s, normSq0S (G.flow.metric v) (x : P.Carrier) 4
        (metricRm04At (G.flow.metric v) (x : P.Carrier)) ≤ B) :
    normSq0S L.metric x 4 (metricRm04At L.metric x) ≤ B := by
  classical
  have hK : IsCompact ({x} : Set G.terminalRegularOpen) := isCompact_singleton
  have hex : ∀ k : ℕ, ∃ τ ∈ Ioo d s, ∀ j : ℕ, j ≤ 2 →
      DifferentialGeometry.Geometry.Metric.Convergence.metricDerivNorm j
        ((G.flow.metric τ).restrictOpen G.terminalRegularOpen) L.metric L.metric x <
        1 / ((k : ℝ) + 1) := by
    intro k
    have hε : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    obtain ⟨d0, hd0, h0⟩ := L.converges {x} hK 0 _ hε
    obtain ⟨d1, hd1, h1⟩ := L.converges {x} hK 1 _ hε
    obtain ⟨d2, hd2, h2⟩ := L.converges {x} hK 2 _ hε
    have hDs : max (max d d0) (max d1 d2) < s :=
      max_lt (max_lt hd hd0.2) (max_lt hd1.2 hd2.2)
    have hle1 : d ≤ max (max d d0) (max d1 d2) := (le_max_left _ _).trans (le_max_left _ _)
    have hle2 : d0 ≤ max (max d d0) (max d1 d2) := (le_max_right _ _).trans (le_max_left _ _)
    have hle3 : d1 ≤ max (max d d0) (max d1 d2) := (le_max_left _ _).trans (le_max_right _ _)
    have hle4 : d2 ≤ max (max d d0) (max d1 d2) := (le_max_right _ _).trans (le_max_right _ _)
    refine ⟨(max (max d d0) (max d1 d2) + s) / 2, ⟨by linarith, by linarith⟩, ?_⟩
    intro j hj
    interval_cases j
    · exact h0 _ ⟨by linarith, by linarith⟩ x rfl
    · exact h1 _ ⟨by linarith, by linarith⟩ x rfl
    · exact h2 _ ⟨by linarith, by linarith⟩ x rfl
  choose τ hτ hτb using hex
  have hconv : DifferentialGeometry.Geometry.Metric.Convergence.MetricCPConvergenceOn ({x} : Set G.terminalRegularOpen) 2
      (fun k => (G.flow.metric (τ k)).restrictOpen G.terminalRegularOpen)
      L.metric L.metric := by
    intro ε hε
    obtain ⟨k0, hk0⟩ := exists_nat_one_div_lt hε
    refine ⟨k0, fun k hk => ?_⟩
    have hkk : 1 / ((k : ℝ) + 1) ≤ 1 / ((k0 : ℝ) + 1) := by
      have : (k0 : ℝ) ≤ k := by exact_mod_cast hk
      gcongr
    refine lt_of_le_of_lt
      (DifferentialGeometry.Geometry.Metric.Convergence.Time.metricDerivNormSupOn_le_of_forall _ _ _ _ _ _ (by positivity)
        (fun j hj y hy => ?_)) (hkk.trans_lt hk0)
    rw [Set.mem_singleton_iff] at hy
    subst hy
    exact (hτb k j hj).le
  refine le_of_tendsto (hconv.tendsto_normSq_metricRm04At hK (Set.mem_singleton x)) ?_
  filter_upwards with k
  rw [Geometry.Neck.rmNormSq_restrictOpen]
  exact hb _ (hτ k)

end DifferentialGeometry.RicciFlow.LongTime

namespace DifferentialGeometry.RicciFlow.Surgery.Topology.BackwardPointTrace

universe u

theorem isRmBoundedBy_of_active_time {H : EventData.ObservedHistory.{u}} {a t : Icc (0 : ℝ) H.horizon}
    {hat : a ≤ t} {x : (H.stageAt t).Carrier}
    (B : BackwardPointTrace H (H.activeStage a) (H.activeStage t)
      (H.activeStage_mono hat) x) {K : ℝ}
    (hbound : ∀ (v : Icc (0 : ℝ) H.horizon) (hav : a ≤ v) (hvt : v ≤ t),
      normSq0S (H.stageMetric (H.activeStage v) v)
        (B.point (H.activeStage v) (H.activeStage_mono hav) (H.activeStage_mono hvt)) 4
        (metricRm04At (H.stageMetric (H.activeStage v) v)
          (B.point (H.activeStage v) (H.activeStage_mono hav)
            (H.activeStage_mono hvt))) ≤ K ^ 2) :
    B.isRmBoundedBy (hat := hat) K := by
  refine ⟨hbound, ?_⟩
  intro i hf hl
  have key : ∀ (s : Icc (0 : ℝ) H.horizon) (has : a ≤ s) (hst : s ≤ t)
      (j : Fin (H.eventCount + 1)) (hj : H.activeStage s = j)
      (hf' : H.activeStage a ≤ j) (hl' : j ≤ H.activeStage t),
      normSq0S (H.stageMetric j s) (B.point j hf' hl') 4
        (metricRm04At (H.stageMetric j s) (B.point j hf' hl')) ≤ K ^ 2 := by
    intro s has hst j hj hf' hl'
    subst hj
    exact hbound s has hst
  have hmono := H.time_strictMono.monotone
  have hat_lt : (a : ℝ) < H.time i.succ := by
    by_contra hn
    have h1 := H.le_activeStage a i.succ (not_lt.mp hn)
    have h2 : i.castSucc < i.succ := i.castSucc_lt_succ
    exact absurd (h1.trans hf) (not_le.mpr h2)
  have htt : H.time i.succ ≤ (t : ℝ) :=
    (hmono hl).trans (H.activeStage_time_le t)
  have hd : max (a : ℝ) (H.time i.castSucc) < H.time i.succ :=
    max_lt hat_lt (H.time_strictMono (i.castSucc_lt_succ))
  apply DifferentialGeometry.RicciFlow.LongTime.terminal_rmNormSq_le (H.event i).incoming (H.event i).terminal _ hd
  intro v hv
  have hav : (a : ℝ) ≤ v := (le_max_left _ _).trans hv.1.le
  have hiv : H.time i.castSucc ≤ v := (le_max_right _ _).trans hv.1.le
  have hvt : v ≤ (t : ℝ) := hv.2.le.trans htt
  let vv : Icc (0 : ℝ) H.horizon := ⟨v, a.2.1.trans hav, hvt.trans t.2.2⟩
  have hact : H.activeStage vv = i.castSucc := by
    apply le_antisymm _ (H.le_activeStage vv i.castSucc hiv)
    by_contra hn
    have hsucc : i.succ ≤ H.activeStage vv := by
      rw [not_le] at hn
      exact Fin.castSucc_lt_iff_succ_le.mp hn
    have := (hmono hsucc).trans (H.activeStage_time_le vv)
    exact absurd hv.2 (not_lt.mpr this)
  have h := key vv hav hvt i.castSucc hact hf (i.castSucc_lt_succ.le.trans hl)
  simpa [EventData.ObservedHistory.stageMetric] using h

end DifferentialGeometry.RicciFlow.Surgery.Topology.BackwardPointTrace
