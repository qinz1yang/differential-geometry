module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.HistoryParabolicBall.Defs
public import Mathlib.Topology.Order.Compact
public import DifferentialGeometry.Geometry.Curvature.Naturality.Pullback.LocalNorm
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.GoodPointDerivatives
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.Noncollapsing.Parabolic
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.LGeometry.Action.Basic
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.HistorySurvivorIncoming
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.SlabTerminalConvergence
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.History.EventGeometry
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.History.TerminalTimeTranslation
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Data.FunLike.Basic
import all Mathlib.Order.Notation
import all Mathlib.Topology.Algebra.Monoid.Defs
import all Mathlib.Topology.Algebra.Ring.Real
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.RetainedCoreMetricEvent
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.TerminalTraceConstruction
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.TowerBookkeeping
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.HistoryMetricEvent
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.HistorySurvivorFlow
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Solution.Locality
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Order.GroupWithZero.Basic
import all Mathlib.Algebra.Order.GroupWithZero.Defs
import all Mathlib.Algebra.Order.Ring.Defs
import all Mathlib.Analysis.Normed.Group.Constructions
import all Mathlib.Analysis.Normed.Order.Lattice
import all Mathlib.Analysis.RCLike.Lemmas
import all Mathlib.Data.Set.BooleanAlgebra
import all Mathlib.Order.Interval.Set.Basic
import all Mathlib.Topology.Algebra.Module.ModuleTopology
import all Mathlib.Topology.MetricSpace.ProperSpace
import all Mathlib.Topology.Order.OrderClosed
import all Mathlib.Topology.VectorBundle.Constructions
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.BackwardTrace.Scalar
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.HistorySurvivorFirstLoss
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.IncomingReciprocal

@[expose] public section

section HistoryParabolicBallSource

set_option autoImplicit false
noncomputable section

open Set Filter
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

namespace BackwardPointTrace

variable {H : ObservedHistory.{u}}
    {a t : Icc (0 : ℝ) H.horizon} {hat : a ≤ t}
    {p : (H.stageAt t).Carrier}

private theorem normSq0S_point_eq_of_stage_eq
    {j k : Fin (H.eventCount + 1)} (heq : j = k)
    (A : BackwardPointTrace H (H.activeStage a) (H.activeStage t) (H.activeStage_mono hat) p)
    (hj : H.activeStage a ≤ j) (hjt : j ≤ H.activeStage t)
    (hk : H.activeStage a ≤ k) (hkt : k ≤ H.activeStage t) (s : ℝ) :
    normSq0S (H.stageMetric j s) (A.point j hj hjt) 4
      (metricRm04At (H.stageMetric j s) (A.point j hj hjt)) =
    normSq0S (H.stageMetric k s) (A.point k hk hkt) 4
      (metricRm04At (H.stageMetric k s) (A.point k hk hkt)) := by
  subst k
  rfl

theorem isRmControlled.restrictFirst
    (A : BackwardPointTrace H (H.activeStage a) (H.activeStage t)
      (H.activeStage_mono hat) p) {r r' : ℝ} (hA : A.isRmControlled (hat := hat) r)
    (hr' : 0 ≤ r') (hrr' : r' ≤ r)
    {b : Icc (0 : ℝ) H.horizon} (hab : a ≤ b) (hbt : b ≤ t) :
    (A.restrictFirst (H.activeStage_mono hab) (H.activeStage_mono hbt)).isRmControlled (hat := hbt) r' := by
  have hpow := pow_le_pow_left₀ hr' hrr' 4
  constructor
  · intro s hbs hst
    exact (mul_le_mul_of_nonneg_right hpow (normSq0S_nonneg _ _ _ _)).trans
      (hA.1 s (hab.trans hbs) hst)
  · intro i hf hl
    exact (mul_le_mul_of_nonneg_right hpow (normSq0S_nonneg _ _ _ _)).trans
      (hA.2 i ((H.activeStage_mono hab).trans hf) hl)

end BackwardPointTrace

namespace ObservedHistory

variable (H : ObservedHistory.{u})

theorem isParabolicallyRmControlledBall.radius_sq_le_time
    {t : Icc (0 : ℝ) H.horizon} {p : (H.stageAt t).Carrier} {r : ℝ}
    (h : H.isParabolicallyRmControlledBall t p r) : r ^ 2 ≤ (t : ℝ) := by
  obtain ⟨_, a, _, heq, _⟩ := h
  have := a.property.1
  rw [heq] at this
  linarith

theorem isParabolicallyRmControlledBall.mono_radius
    {t : Icc (0 : ℝ) H.horizon} {p : (H.stageAt t).Carrier} {r r' : ℝ}
    (h : H.isParabolicallyRmControlledBall t p r) (hr' : 0 < r') (hrr' : r' ≤ r) :
    H.isParabolicallyRmControlledBall t p r' := by
  obtain ⟨hr, a, hat, heq, htrace⟩ := h
  have hpow : r' ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ hr'.le hrr' 2
  let b : Icc (0 : ℝ) H.horizon :=
    ⟨(t : ℝ) - r' ^ 2, by have := a.property.1; rw [heq] at this; linarith,
      (sub_le_self _ (sq_nonneg _)).trans t.property.2⟩
  have hab : a ≤ b := by change (a : ℝ) ≤ (t : ℝ) - r' ^ 2; rw [heq]; linarith
  have hbt : b ≤ t := show (t : ℝ) - r' ^ 2 ≤ t from sub_le_self _ (sq_nonneg _)
  refine ⟨hr', b, hbt, rfl, ?_⟩
  intro x hx
  obtain ⟨A, hA⟩ := htrace x (riemannianBallOf_mono _ _ hrr' hx)
  exact ⟨A.restrictFirst (H.activeStage_mono hab) (H.activeStage_mono hbt),
    hA.restrictFirst A hr'.le hrr' hab hbt⟩

theorem isParabolicallyRmControlledBall_of_closedPrefixAt
    (t : Icc (0 : ℝ) H.horizon) (ht : H.time (H.activeStage t) < (t : ℝ))
    (B : Perelman.FlowMetricBall (H.closedPrefixAt t ht).flow
      ⟨t, (H.activeStage_time_le t), le_rfl⟩)
    (hB : B.IsParabolicallyRmControlled) :
    H.isParabolicallyRmControlledBall t B.center B.radius := by
  let a : Icc (0 : ℝ) H.horizon := ⟨(t : ℝ) - B.radius ^ 2,
    (H.time_nonneg _).trans (hB.1 ⟨le_rfl, sub_le_self _ (sq_nonneg _)⟩).1,
    (sub_le_self _ (sq_nonneg _)).trans t.property.2⟩
  have hat : a ≤ t := show (t : ℝ) - B.radius ^ 2 ≤ t from sub_le_self _ (sq_nonneg _)
  have hstage (s : Icc (0 : ℝ) H.horizon) (has : a ≤ s) (hst : s ≤ t) :
      H.activeStage s = H.activeStage t := by
    apply le_antisymm (H.activeStage_mono hst)
    apply H.le_activeStage
    exact (hB.1 ⟨has, hst⟩).1
  have hea : H.activeStage a = H.activeStage t := hstage a le_rfl hat
  refine ⟨B.radius_pos, a, hat, rfl, ?_⟩
  intro x hx
  let A : BackwardPointTrace H (H.activeStage a) (H.activeStage t) (H.activeStage_mono hat) x :=
    { point := fun j _ hj => by
        have he : j = H.activeStage t := le_antisymm hj (by simpa only [hea] using ‹H.activeStage a ≤ j›)
        exact he.symm ▸ x
      endpoint_eq := rfl
      crossing := by
        intro i hf hl
        have hi := i.castSucc_lt_succ
        rw [hea] at hf
        exact False.elim ((not_lt_of_ge (hl.trans hf)) hi) }
  refine ⟨A, ?_, ?_⟩
  · intro s has hst
    have hs := hstage s has hst
    have hxB : x ∈ B.set := by
      change x ∈ riemannianBallOf ((H.closedPrefixAt t ht).flow.base.metric t) B.center B.radius
      rwa [H.closedPrefixAt_metric]
    have hb := hB.2 s ⟨has, hst⟩ x hxB
    change B.radius ^ 4 * normSq0S ((H.closedPrefixAt t ht).flow.base.metric s) x 4
      (metricRm04At ((H.closedPrefixAt t ht).flow.base.metric s) x) ≤ 1 at hb
    rw [H.closedPrefixAt_metric] at hb
    rw [A.normSq0S_point_eq_of_stage_eq (hat := hat) hs
      (H.activeStage_mono has) (H.activeStage_mono hst) (H.activeStage_mono hat) le_rfl]
    simpa only [A.endpoint_eq] using hb
  · intro i hf hl
    have hi := i.castSucc_lt_succ
    rw [hea] at hf
    exact False.elim ((not_lt_of_ge (hl.trans hf)) hi)

theorem exists_pos_isParabolicallyRmControlledBall_of_time_gt_stageTime
    (t : Icc (0 : ℝ) H.horizon) (ht : H.time (H.activeStage t) < (t : ℝ)) :
    ∃ r : ℝ, 0 < r ∧ ∀ p : (H.stageAt t).Carrier, H.isParabolicallyRmControlledBall t p r := by
  let S := (H.closedPrefixAt t ht).flow
  have hS : IsSolutionOn S := (H.closedPrefixAt t ht).equation
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod (isCompact_univ :
      IsCompact (univ : Set (H.stageAt t).Carrier))).bddAbove_image hS.continuousOn_rmNormSq
  have hsmall : ∀ᶠ r : ℝ in 𝓝 0, r ^ 2 < (t : ℝ) - H.time (H.activeStage t) ∧
      r ^ 4 * C < 1 := by
    have hpow : Continuous (fun r : ℝ => r ^ 2) := continuous_id.pow 2
    have hmul : Continuous (fun r : ℝ => r ^ 4 * C) := (continuous_id.pow 4).mul_const C
    exact ((hpow.continuousAt.eventually_lt_const (by simpa using sub_pos.mpr ht))).and
      (hmul.continuousAt.eventually_lt_const (by norm_num))
  have hsmall' : ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ),
      r ^ 2 < (t : ℝ) - H.time (H.activeStage t) ∧ r ^ 4 * C < 1 :=
    hsmall.filter_mono nhdsWithin_le_nhds
  have hpos : ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ), 0 < r := self_mem_nhdsWithin
  obtain ⟨r, hrpos, hrsmall⟩ := (hpos.and hsmall').exists
  refine ⟨r, hrpos, ?_⟩
  intro p
  let B : Perelman.FlowMetricBall S ⟨t, H.activeStage_time_le t, le_rfl⟩ := ⟨p, r, hrpos⟩
  have hB : B.IsParabolicallyRmControlled := by
    refine ⟨?_, ?_⟩
    · intro s hs
      change H.time (H.activeStage t) ≤ s ∧ s ≤ (t : ℝ)
      exact ⟨by have hleft : (t : ℝ) - r ^ 2 ≤ s := hs.1; linarith [hrsmall.1], hs.2⟩
    · intro s hs x hx
      have hs' : s ∈ Icc (H.time (H.activeStage t)) (t : ℝ) :=
        ⟨by have hleft : (t : ℝ) - r ^ 2 ≤ s := hs.1; linarith [hrsmall.1], hs.2⟩
      have hb : Perelman.FlowMetricBall.rmNormSq S s x ≤ C := hC ⟨(s, x), ⟨hs', mem_univ _⟩, rfl⟩
      exact (mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ r ^ 4)).trans hrsmall.2.le
  exact H.isParabolicallyRmControlledBall_of_closedPrefixAt t ht B hB

theorem csSup_parabolicallyRmControlledBall_mem_Icc
    {t : Icc (0 : ℝ) H.horizon} {p : (H.stageAt t).Carrier} {q₀ R : ℝ}
    (hq₀ : H.isParabolicallyRmControlledBall t p q₀) (hR : q₀ ≤ R) :
    sSup {r ∈ Icc q₀ R | H.isParabolicallyRmControlledBall t p r} ∈ Icc q₀ R := by
  let S := {r ∈ Icc q₀ R | H.isParabolicallyRmControlledBall t p r}
  have hmem : q₀ ∈ S := ⟨⟨le_rfl, hR⟩, hq₀⟩
  have hbdd : BddAbove S := ⟨R, fun r hr => hr.1.2⟩
  exact ⟨le_csSup hbdd hmem, csSup_le ⟨q₀, hmem⟩ (fun r hr => hr.1.2)⟩

theorem isParabolicallyRmControlledBall_of_lt_csSup
    {t : Icc (0 : ℝ) H.horizon} {p : (H.stageAt t).Carrier} {q₀ R q : ℝ}
    (hq₀ : H.isParabolicallyRmControlledBall t p q₀) (hR : q₀ ≤ R)
    (hq : 0 < q)
    (hqs : q < sSup {r ∈ Icc q₀ R | H.isParabolicallyRmControlledBall t p r}) :
    H.isParabolicallyRmControlledBall t p q := by
  have hmem : q₀ ∈ {r ∈ Icc q₀ R | H.isParabolicallyRmControlledBall t p r} :=
    ⟨⟨le_rfl, hR⟩, hq₀⟩
  obtain ⟨r, hr, hqr⟩ := exists_lt_of_lt_csSup ⟨q₀, hmem⟩ hqs
  exact hr.2.mono_radius H hq hqr.le

theorem isParabolicallyRmControlledBall_of_csSup_eq_twice
    {t : Icc (0 : ℝ) H.horizon} {p : (H.stageAt t).Carrier} {q₀ ρ : ℝ}
    (hq₀ : H.isParabolicallyRmControlledBall t p q₀) (hq₀ρ : q₀ ≤ 2 * ρ)
    (hs : sSup {r ∈ Icc q₀ (2 * ρ) | H.isParabolicallyRmControlledBall t p r} = 2 * ρ) :
    H.isParabolicallyRmControlledBall t p ρ := by
  have hρ : 0 < ρ := by have := hq₀.1; linarith
  exact H.isParabolicallyRmControlledBall_of_lt_csSup hq₀ hq₀ρ hρ (by rw [hs]; linarith)

theorem isParabolicallyRmControlledBall.terminal_curvature_bound
    {t : Icc (0 : ℝ) H.horizon} {p : (H.stageAt t).Carrier} {r : ℝ}
    (h : H.isParabolicallyRmControlledBall t p r)
    (x : (H.stageAt t).Carrier)
    (hx : x ∈ riemannianBallOf (H.stageMetric (H.activeStage t) t) p r) :
    r ^ 4 * normSq0S (H.stageMetric (H.activeStage t) t) x 4
      (metricRm04At (H.stageMetric (H.activeStage t) t) x) ≤ 1 := by
  obtain ⟨_, a, hat, _, htrace⟩ := h
  obtain ⟨A, hA⟩ := htrace x hx
  have hbound := hA.1 t hat le_rfl
  have he : A.point (H.activeStage t) (H.activeStage_mono hat) (H.activeStage_mono le_rfl) = x :=
    A.endpoint_eq
  rw [he] at hbound
  exact hbound

theorem curvature_bound_csSup_parabolicallyRmControlledBall
    {t : Icc (0 : ℝ) H.horizon} {p : (H.stageAt t).Carrier} {q₀ R : ℝ}
    (hq₀ : H.isParabolicallyRmControlledBall t p q₀) (hR : q₀ ≤ R)
    (x : (H.stageAt t).Carrier)
    (hx : x ∈ riemannianBallOf (H.stageMetric (H.activeStage t) t) p
      (sSup {r ∈ Icc q₀ R | H.isParabolicallyRmControlledBall t p r})) :
    (sSup {r ∈ Icc q₀ R | H.isParabolicallyRmControlledBall t p r}) ^ 4 *
      normSq0S (H.stageMetric (H.activeStage t) t) x 4
        (metricRm04At (H.stageMetric (H.activeStage t) t) x) ≤ 1 := by
  let s := sSup {r ∈ Icc q₀ R | H.isParabolicallyRmControlledBall t p r}
  have hs : 0 < s := hq₀.1.trans_le (H.csSup_parabolicallyRmControlledBall_mem_Icc hq₀ hR).1
  have hdist : (riemannianEDistOf (H.stageMetric (H.activeStage t) t) p x).toReal < s :=
    ENNReal.toReal_lt_of_lt_ofReal hx
  have hmax : max (riemannianEDistOf (H.stageMetric (H.activeStage t) t) p x).toReal 0 < s :=
    max_lt hdist hs
  have hc : ContinuousAt (fun r : ℝ => r ^ 4 *
      normSq0S (H.stageMetric (H.activeStage t) t) x 4
        (metricRm04At (H.stageMetric (H.activeStage t) t) x)) s := by fun_prop
  have : (𝓝[<] s).NeBot := inferInstance
  apply le_of_tendsto (hc.tendsto.mono_left (nhdsWithin_le_nhds : 𝓝[<] s ≤ 𝓝 s))
  filter_upwards [Ioo_mem_nhdsLT hmax] with r hr
  have hrpos : 0 < r := (le_max_right _ _).trans_lt hr.1
  have hx' : x ∈ riemannianBallOf (H.stageMetric (H.activeStage t) t) p r := by
    exact (ENNReal.lt_ofReal_iff_toReal_lt (show
      riemannianEDistOf (H.stageMetric (H.activeStage t) t) p x ≠ ⊤ from hx.ne_top)).mpr
      ((le_max_left _ _).trans_lt hr.1)
  exact (H.isParabolicallyRmControlledBall_of_lt_csSup hq₀ hR hrpos hr.2).terminal_curvature_bound H x hx'

theorem crossed_event_iff_mem_Ioc (H : ObservedHistory.{u})
    (a t : Icc (0 : ℝ) H.horizon) (i : Fin H.eventCount) :
    (H.activeStage a ≤ i.castSucc ∧ i.succ ≤ H.activeStage t) ↔
      H.time i.succ ∈ Ioc (a : ℝ) (t : ℝ) := by
  have ha := H.event_reached_iff a i
  have ht := H.event_reached_iff t i
  constructor
  · intro h
    constructor
    · apply lt_of_not_ge
      intro hbad
      have hai := ha.mp hbad
      have hval : (H.activeStage a).val ≤ i.val := h.1
      omega
    · apply ht.mpr
      have hval : i.val + 1 ≤ (H.activeStage t).val := h.2
      omega
  · intro h
    constructor
    · change (H.activeStage a).val ≤ i.val
      by_contra hbad
      have hlt : i.val < (H.activeStage a).val := by omega
      exact (not_le_of_gt h.1) (ha.mpr hlt)
    · change i.val + 1 ≤ (H.activeStage t).val
      exact Nat.succ_le_of_lt (ht.mp h.2)

end ObservedHistory

end DifferentialGeometry.RicciFlow.Surgery.Topology

namespace DifferentialGeometry.RicciFlow.Surgery.Topology.ObservedHistory

universe u
variable (H : ObservedHistory.{u}) (first last : Fin (H.eventCount + 1)) (hle : first ≤ last)
  {s : ℝ} (G : (H.stage last).IncomingSlab (H.time last) s) (L : G.TerminalLimitMetric)
  (K : Set G.terminalRegularOpen)

private theorem rmNormSq_incomingFootprint_slab
    (j : Fin H.eventCount) (hf : first ≤ j.castSucc) (hl : j.succ ≤ last)
    (v : ℝ) (z : H.backwardSurvivorIncomingFootprint first last hle G K) :
    normSq0S (((H.backwardSurvivorSlabMetric first last hle j hf hl v).restrictOpen
      (H.backwardSurvivorIncomingDomain first last hle G)).restrictOpen
        (H.backwardSurvivorIncomingFootprint first last hle G K)) z 4
      (metricRm04At (((H.backwardSurvivorSlabMetric first last hle j hf hl v).restrictOpen
      (H.backwardSurvivorIncomingDomain first last hle G)).restrictOpen
        (H.backwardSurvivorIncomingFootprint first last hle G K)) z) =
    normSq0S ((H.event j).terminal.extendedMetric v)
      (H.backwardSurvivorTerminalMap first last hle j hf hl z.val.val) 4
      (metricRm04At ((H.event j).terminal.extendedMetric v)
        (H.backwardSurvivorTerminalMap first last hle j hf hl z.val.val)) := by
  rw [Geometry.Neck.rmNormSq_restrictOpen,
    Geometry.Neck.rmNormSq_restrictOpen]
  exact normSq0S_metricRm04At_localPullMetric _ _ _ _

private theorem rmNormSq_incomingFootprint_last
    (v : ℝ) (z : H.backwardSurvivorIncomingFootprint first last hle G K) :
    normSq0S ((H.backwardSurvivorIncomingMetric first last hle G L v).restrictOpen
        (H.backwardSurvivorIncomingFootprint first last hle G K)) z 4
      (metricRm04At ((H.backwardSurvivorIncomingMetric first last hle G L v).restrictOpen
        (H.backwardSurvivorIncomingFootprint first last hle G K)) z) =
    normSq0S (L.extendedMetric v)
      (H.backwardSurvivorIncomingFootprintMap first last hle G K z) 4
      (metricRm04At (L.extendedMetric v)
        (H.backwardSurvivorIncomingFootprintMap first last hle G K z)) := by
  rw [Geometry.Neck.rmNormSq_restrictOpen]
  exact normSq0S_metricRm04At_localPullMetric _ _ _ _

private theorem rmNormSq_incomingFootprint_slab_before
    (gflow : ℝ → SmoothRiemannianMetric ThreeModel
      (H.backwardSurvivorIncomingFootprint first last hle G K))
    (j : Fin H.eventCount) (hf : first ≤ j.castSucc) (hl : j.succ ≤ last)
    (v : ℝ) (hv : v < H.time j.succ)
    (hg : gflow v = ((H.backwardSurvivorSlabMetric first last hle j hf hl v).restrictOpen
      (H.backwardSurvivorIncomingDomain first last hle G)).restrictOpen
        (H.backwardSurvivorIncomingFootprint first last hle G K))
    (z : H.backwardSurvivorIncomingFootprint first last hle G K)
    (A : BackwardPointTrace H first last hle
      (H.backwardSurvivorIncomingFootprintMap first last hle G K z).val) :
    normSq0S (gflow v) z 4 (metricRm04At (gflow v) z) =
      normSq0S (H.stageMetric j.castSucc v) (A.point j.castSucc hf (j.castSucc_lt_succ.le.trans hl)) 4
        (metricRm04At (H.stageMetric j.castSucc v)
          (A.point j.castSucc hf (j.castSucc_lt_succ.le.trans hl))) := by
  rw [hg, H.rmNormSq_incomingFootprint_slab, (H.event j).terminal.extendedMetric_before hv,
    Geometry.Neck.rmNormSq_restrictOpen,
    H.backwardSurvivorTerminalMap_val,
    H.backwardSurvivorMap_eq_point first last hle j.castSucc hf (j.castSucc_lt_succ.le.trans hl)
      z.val.val A]
  simp only [stageMetric, Fin.lastCases_castSucc]

private theorem trace_rmNormSq_eq_of_stage_eq
    {j k : Fin (H.eventCount + 1)} (hjk : j = k)
    {x : (H.stage last).Carrier} (A : BackwardPointTrace H first last hle x)
    (hj : first ≤ j) (hjl : j ≤ last) (hk : first ≤ k) (hkl : k ≤ last) (v : ℝ) :
    normSq0S (H.stageMetric j v) (A.point j hj hjl) 4
      (metricRm04At (H.stageMetric j v) (A.point j hj hjl)) =
    normSq0S (H.stageMetric k v) (A.point k hk hkl) 4
      (metricRm04At (H.stageMetric k v) (A.point k hk hkl)) := by
  subst k
  rfl

end DifferentialGeometry.RicciFlow.Surgery.Topology.ObservedHistory

namespace DifferentialGeometry.RicciFlow.Surgery.Topology.ObservedHistory

universe u
variable (H : ObservedHistory.{u})

theorem isParabolicallyRmControlledBall_of_incomingFootprint_on_ball
    (a t : Icc (0 : ℝ) H.horizon) (hat : a ≤ t)
    (first : Fin (H.eventCount + 1)) (hle : first ≤ H.activeStage t)
    (hfirst : H.time first ≤ (a : ℝ))
    (G : (H.stage (H.activeStage t)).IncomingSlab (H.time (H.activeStage t)) t)
    (L : G.TerminalLimitMetric)
    (K : Set G.terminalRegularOpen)
    (gflow : ℝ → SmoothRiemannianMetric ThreeModel
      (H.backwardSurvivorIncomingFootprint first (H.activeStage t) hle G K))
    (hslabs : ∀ (j : Fin H.eventCount) (hf : first ≤ j.castSucc) (hl : j.succ ≤ H.activeStage t),
      ∀ v ∈ Icc (H.time j.castSucc) (H.time j.succ),
        gflow v = ((H.backwardSurvivorSlabMetric first (H.activeStage t) hle j hf hl v).restrictOpen
          (H.backwardSurvivorIncomingDomain first (H.activeStage t) hle G)).restrictOpen
            (H.backwardSurvivorIncomingFootprint first (H.activeStage t) hle G K))
    (hlast : ∀ v ∈ Icc (H.time (H.activeStage t)) t,
      gflow v = (H.backwardSurvivorIncomingMetric first (H.activeStage t) hle G L v).restrictOpen
        (H.backwardSurvivorIncomingFootprint first (H.activeStage t) hle G K))
    (hmatch : ∀ v ∈ Icc (H.time (H.activeStage t)) t,
      L.extendedMetric v = (H.stageMetric (H.activeStage t) v).restrictOpen G.terminalRegularOpen)
    (p : (H.stageAt t).Carrier) {r : ℝ} (hr : 0 < r)
    (ha : (a : ℝ) = (t : ℝ) - r ^ 2)
    (hball : riemannianBallOf (H.stageMetric (H.activeStage t) t) p r ⊆
      range (fun z : H.backwardSurvivorIncomingFootprint first (H.activeStage t) hle G K =>
        (H.backwardSurvivorIncomingFootprintMap first (H.activeStage t) hle G K z).val))
    (hbound : ∀ v ∈ Icc (a : ℝ) t,
      ∀ z : H.backwardSurvivorIncomingFootprint first (H.activeStage t) hle G K,
        (H.backwardSurvivorIncomingFootprintMap first (H.activeStage t) hle G K z).val ∈
          riemannianBallOf (H.stageMetric (H.activeStage t) t) p r →
        r ^ 4 * normSq0S (gflow v) z 4 (metricRm04At (gflow v) z) ≤ 1) :
    H.isParabolicallyRmControlledBall t p r := by
  have hfa : first ≤ H.activeStage a := H.le_activeStage a first hfirst
  refine ⟨hr, a, hat, ha, ?_⟩
  intro x hx
  obtain ⟨z, rfl⟩ := hball hx
  let A : BackwardPointTrace H first (H.activeStage t) hle
      (H.backwardSurvivorIncomingFootprintMap first (H.activeStage t) hle G K z).val :=
    Classical.choice z.val.val.property
  let A' := A.restrictFirst hfa (H.activeStage_mono hat)
  refine ⟨A', ?_, ?_⟩
  · intro v hav hvt
    have hfv : first ≤ H.activeStage v := hfa.trans (H.activeStage_mono hav)
    have hvl : H.activeStage v ≤ H.activeStage t := H.activeStage_mono hvt
    have hb := hbound v ⟨hav, hvt⟩ z hx
    by_cases hsame : H.activeStage v = H.activeStage t
    · have hvlast : H.time (H.activeStage t) ≤ (v : ℝ) := by
        rw [← hsame]
        exact H.activeStage_time_le v
      rw [hlast v ⟨hvlast, hvt⟩, H.rmNormSq_incomingFootprint_last, hmatch v ⟨hvlast, hvt⟩,
        Geometry.Neck.rmNormSq_restrictOpen] at hb
      change r ^ 4 * normSq0S (H.stageMetric (H.activeStage v) v)
        (A.point (H.activeStage v) hfv hvl) 4
        (metricRm04At (H.stageMetric (H.activeStage v) v) (A.point (H.activeStage v) hfv hvl)) ≤ 1
      rw [H.trace_rmNormSq_eq_of_stage_eq first (H.activeStage t) hle hsame A
        hfv hvl hle le_rfl v, A.endpoint_eq]
      exact hb
    · have hlt : H.activeStage v < H.activeStage t := lt_of_le_of_ne hvl hsame
      let j : Fin H.eventCount := ⟨(H.activeStage v).val, by have := (H.activeStage t).isLt; omega⟩
      have hj : j.castSucc = H.activeStage v := rfl
      have hfl : first ≤ j.castSucc := hfv
      have hjl : j.succ ≤ H.activeStage t := hlt
      have hvj : (v : ℝ) ∈ Ico (H.time j.castSucc) (H.time j.succ) :=
        ⟨H.activeStage_time_le v, H.activeStage_before_next v j.isLt⟩
      rw [H.rmNormSq_incomingFootprint_slab_before first (H.activeStage t) hle G K gflow
        j hfl hjl v hvj.2 (hslabs j hfl hjl v ⟨hvj.1, hvj.2.le⟩) z A] at hb
      have hh := H.trace_rmNormSq_eq_of_stage_eq (H.activeStage a) (H.activeStage t)
        (H.activeStage_mono hat) hj.symm A' (H.activeStage_mono hav) (H.activeStage_mono hvt)
        (H.activeStage_mono hav) (j.castSucc_lt_succ.le.trans hjl) v
      rw [hh]
      exact hb
  · intro j hf hl
    have hjf : first ≤ j.castSucc := hfa.trans hf
    have hjtime := (H.crossed_event_iff_mem_Ioc a t j).mp ⟨hf, hl⟩
    have hb := hbound (H.time j.succ) ⟨hjtime.1.le, hjtime.2⟩ z hx
    rw [hslabs j hjf hl _ ⟨(H.time_strictMono j.castSucc_lt_succ).le, le_rfl⟩,
      H.rmNormSq_incomingFootprint_slab, (H.event j).terminal.extendedMetric_terminal] at hb
    have he : H.backwardSurvivorTerminalMap first (H.activeStage t) hle j hjf hl z.val.val =
        ⟨A'.point j.castSucc hf (j.castSucc_lt_succ.le.trans hl),
          (A'.crossing j hf hl).mem_terminalRegularRegion (H.event j)⟩ := by
      apply Subtype.ext
      exact H.backwardSurvivorMap_eq_point first (H.activeStage t) hle j.castSucc hjf
        (j.castSucc_lt_succ.le.trans hl) z.val.val A
    rw [he] at hb
    exact hb

theorem isParabolicallyRmControlledBall_of_incomingFootprint
    (a t : Icc (0 : ℝ) H.horizon) (hat : a ≤ t)
    (first : Fin (H.eventCount + 1)) (hle : first ≤ H.activeStage t)
    (hfirst : H.time first ≤ (a : ℝ))
    (G : (H.stage (H.activeStage t)).IncomingSlab (H.time (H.activeStage t)) t)
    (L : G.TerminalLimitMetric)
    (K : Set G.terminalRegularOpen)
    (gflow : ℝ → SmoothRiemannianMetric ThreeModel
      (H.backwardSurvivorIncomingFootprint first (H.activeStage t) hle G K))
    (hslabs : ∀ (j : Fin H.eventCount) (hf : first ≤ j.castSucc) (hl : j.succ ≤ H.activeStage t),
      ∀ v ∈ Icc (H.time j.castSucc) (H.time j.succ),
        gflow v = ((H.backwardSurvivorSlabMetric first (H.activeStage t) hle j hf hl v).restrictOpen
          (H.backwardSurvivorIncomingDomain first (H.activeStage t) hle G)).restrictOpen
            (H.backwardSurvivorIncomingFootprint first (H.activeStage t) hle G K))
    (hlast : ∀ v ∈ Icc (H.time (H.activeStage t)) t,
      gflow v = (H.backwardSurvivorIncomingMetric first (H.activeStage t) hle G L v).restrictOpen
        (H.backwardSurvivorIncomingFootprint first (H.activeStage t) hle G K))
    (hmatch : ∀ v ∈ Icc (H.time (H.activeStage t)) t,
      L.extendedMetric v = (H.stageMetric (H.activeStage t) v).restrictOpen G.terminalRegularOpen)
    (p : (H.stageAt t).Carrier) {r : ℝ} (hr : 0 < r)
    (ha : (a : ℝ) = (t : ℝ) - r ^ 2)
    (hball : riemannianBallOf (H.stageMetric (H.activeStage t) t) p r ⊆
      range (fun z : H.backwardSurvivorIncomingFootprint first (H.activeStage t) hle G K =>
        (H.backwardSurvivorIncomingFootprintMap first (H.activeStage t) hle G K z).val))
    (hbound : ∀ v ∈ Icc (a : ℝ) t,
      ∀ z : H.backwardSurvivorIncomingFootprint first (H.activeStage t) hle G K,
        r ^ 4 * normSq0S (gflow v) z 4 (metricRm04At (gflow v) z) ≤ 1) :
    H.isParabolicallyRmControlledBall t p r := by
  exact H.isParabolicallyRmControlledBall_of_incomingFootprint_on_ball a t hat first hle
    hfirst G L K gflow hslabs hlast hmatch p hr ha hball (fun v hv z _ => hbound v hv z)

theorem isParabolicallyRmControlledBall_of_incomingFootprint_flow_ball
    (t : Icc (0 : ℝ) H.horizon) (first : Fin (H.eventCount + 1)) (hle : first ≤ H.activeStage t)
    {c : ℝ} (hfirst : H.time first ≤ c) (hct : c ≤ (t : ℝ))
    (G : (H.stage (H.activeStage t)).IncomingSlab (H.time (H.activeStage t)) t)
    (L : G.TerminalLimitMetric) (K : Set G.terminalRegularOpen)
    (S : SolutionOn (I := ThreeModel)
      (M := H.backwardSurvivorIncomingFootprint first (H.activeStage t) hle G K)
      (RealTimeInterval.closed c t hct))
    (hslabs : ∀ (j : Fin H.eventCount) (hf : first ≤ j.castSucc) (hl : j.succ ≤ H.activeStage t),
      ∀ v ∈ Icc (H.time j.castSucc) (H.time j.succ),
        S.base.metric v = ((H.backwardSurvivorSlabMetric first (H.activeStage t) hle j hf hl v).restrictOpen
          (H.backwardSurvivorIncomingDomain first (H.activeStage t) hle G)).restrictOpen
            (H.backwardSurvivorIncomingFootprint first (H.activeStage t) hle G K))
    (hlast : ∀ v ∈ Icc (H.time (H.activeStage t)) t,
      S.base.metric v = (H.backwardSurvivorIncomingMetric first (H.activeStage t) hle G L v).restrictOpen
        (H.backwardSurvivorIncomingFootprint first (H.activeStage t) hle G K))
    (hmatch : ∀ v ∈ Icc (H.time (H.activeStage t)) t,
      L.extendedMetric v = (H.stageMetric (H.activeStage t) v).restrictOpen G.terminalRegularOpen)
    (p : (H.stageAt t).Carrier)
    (B : Perelman.FlowMetricBall S ⟨t, hct, le_rfl⟩)
    (hB : B.IsParabolicallyRmControlled)
    (himage : (fun z : H.backwardSurvivorIncomingFootprint first (H.activeStage t) hle G K =>
        (H.backwardSurvivorIncomingFootprintMap first (H.activeStage t) hle G K z).val) '' B.set =
      riemannianBallOf (H.stageMetric (H.activeStage t) t) p B.radius) :
    H.isParabolicallyRmControlledBall t p B.radius := by
  have hstart : c ≤ (t : ℝ) - B.radius ^ 2 :=
    (hB.1 ⟨le_rfl, sub_le_self _ (sq_nonneg _)⟩).1
  let a : Icc (0 : ℝ) H.horizon :=
    ⟨(t : ℝ) - B.radius ^ 2, (H.time_nonneg first).trans (hfirst.trans hstart),
      (sub_le_self _ (sq_nonneg _)).trans t.property.2⟩
  have hat : a ≤ t := show (t : ℝ) - B.radius ^ 2 ≤ t from sub_le_self _ (sq_nonneg _)
  apply H.isParabolicallyRmControlledBall_of_incomingFootprint_on_ball a t hat first hle
    (hfirst.trans hstart) G L K S.base.metric hslabs hlast hmatch p B.radius_pos rfl
  · rw [← himage]
    exact image_subset_range _ _
  · intro v hv z hz
    rw [← himage] at hz
    obtain ⟨w, hw, hwe⟩ := hz
    have hwz : w = z :=
      H.backwardSurvivorIncomingFootprintMap_injective first (H.activeStage t) hle G K
        (Subtype.ext hwe)
    subst w
    exact hB.2 v hv z hw

end DifferentialGeometry.RicciFlow.Surgery.Topology.ObservedHistory

namespace DifferentialGeometry.RicciFlow.Surgery.Topology.ObservedHistory

universe u
variable (H : ObservedHistory.{u})

theorem closedPrefixAt_endpointTerminalLimitMetric_extendedMetric
    (t : Icc (0 : ℝ) H.horizon) (ht : H.time (H.activeStage t) < (t : ℝ))
    {v : ℝ} (hv : v ≤ (t : ℝ)) :
    ((H.closedPrefixAt t ht).endpointTerminalLimitMetric (H.stageAt t)).extendedMetric v =
      (H.stageMetric (H.activeStage t) v).restrictOpen
        ((H.closedPrefixAt t ht).restrictIncoming le_rfl (H.closedPrefixAt t ht).lt le_rfl).terminalRegularOpen := by
  rw [OrientedThreeStage.ClosedSlab.endpointTerminalLimitMetric_extendedMetric_of_le _ hv,
    H.closedPrefixAt_metric]

theorem isParabolicallyRmControlledBall_of_closedPrefixAt_incomingFootprint
    (t : Icc (0 : ℝ) H.horizon) (ht : H.time (H.activeStage t) < (t : ℝ))
    (first : Fin (H.eventCount + 1)) (hle : first ≤ H.activeStage t) :
    let G := (H.closedPrefixAt t ht).restrictIncoming le_rfl (H.closedPrefixAt t ht).lt le_rfl
    let L := (H.closedPrefixAt t ht).endpointTerminalLimitMetric (H.stageAt t)
    ∀ (K : Set G.terminalRegularOpen)
      (gflow : ℝ → SmoothRiemannianMetric ThreeModel
        (H.backwardSurvivorIncomingFootprint first (H.activeStage t) hle G K)),
    (∀ (j : Fin H.eventCount) (hf : first ≤ j.castSucc) (hl : j.succ ≤ H.activeStage t),
      ∀ v ∈ Icc (H.time j.castSucc) (H.time j.succ),
        gflow v = ((H.backwardSurvivorSlabMetric first (H.activeStage t) hle j hf hl v).restrictOpen
          (H.backwardSurvivorIncomingDomain first (H.activeStage t) hle G)).restrictOpen
            (H.backwardSurvivorIncomingFootprint first (H.activeStage t) hle G K)) →
    (∀ v ∈ Icc (H.time (H.activeStage t)) t,
      gflow v = (H.backwardSurvivorIncomingMetric first (H.activeStage t) hle G L v).restrictOpen
        (H.backwardSurvivorIncomingFootprint first (H.activeStage t) hle G K)) →
    ∀ (p : (H.stageAt t).Carrier) (r Δ C : ℝ), 0 < r → r ^ 2 ≤ Δ →
    H.time first ≤ (t : ℝ) - Δ →
    riemannianBallOf (H.stageMetric (H.activeStage t) t) p r ⊆
      range (fun z : H.backwardSurvivorIncomingFootprint first (H.activeStage t) hle G K =>
        (H.backwardSurvivorIncomingFootprintMap first (H.activeStage t) hle G K z).val) →
    (∀ v ∈ Icc ((t : ℝ) - Δ) t,
      ∀ z : H.backwardSurvivorIncomingFootprint first (H.activeStage t) hle G K,
        DifferentialGeometry.Tensor0SBundle.normSq0S (gflow v) z 4
          (DifferentialGeometry.Geometry.Curvature.metricRm04At (gflow v) z) ≤ C) →
    r ^ 4 * C ≤ 1 → H.isParabolicallyRmControlledBall t p r := by
  intro G L K gflow hslabs hlast p r Δ C hr hΔ hroom hball hbound hscale
  have hfirst : H.time first ≤ (t : ℝ) - r ^ 2 := hroom.trans (sub_le_sub_left hΔ _)
  let a : Icc (0 : ℝ) H.horizon :=
    ⟨(t : ℝ) - r ^ 2, (H.time_nonneg first).trans hfirst,
      (sub_le_self _ (sq_nonneg _)).trans t.property.2⟩
  have hat : a ≤ t := show (t : ℝ) - r ^ 2 ≤ t from sub_le_self _ (sq_nonneg _)
  apply H.isParabolicallyRmControlledBall_of_incomingFootprint a t hat first hle hfirst
    G L K gflow hslabs hlast
    (fun v hv => H.closedPrefixAt_endpointTerminalLimitMetric_extendedMetric t ht hv.2)
    p hr rfl hball
  intro v hv z
  exact (mul_le_mul_of_nonneg_left (hbound v
    ⟨(sub_le_sub_left hΔ _).trans hv.1, hv.2⟩ z) (by positivity : 0 ≤ r ^ 4)).trans hscale

end DifferentialGeometry.RicciFlow.Surgery.Topology.ObservedHistory

noncomputable section
namespace DifferentialGeometry.RicciFlow.Surgery.Topology.ObservedHistory
universe u

open _root_.Manifold TopologicalSpace in
private theorem exists_common_flow_of_parabolicallyRmControlledBall_of_time_gt
    (H : ObservedHistory.{u}) (t : Icc (0 : ℝ) H.horizon)
    (ht : H.time (H.activeStage t) < t.val) (p : (H.stageAt t).Carrier) (r : ℝ)
    (hball : H.isParabolicallyRmControlledBall t p r) :
    ∃ (a : Icc (0 : ℝ) H.horizon) (hat : a ≤ t), a.val = t.val - r ^ 2 ∧
      ∃ U : Opens (H.stageAt t).Carrier,
        (U : Set (H.stageAt t).Carrier) = riemannianBallOf (H.stageMetric (H.activeStage t) t) p r ∧
        ∃ f : (j : H.StageInterval (H.activeStage a) (H.activeStage t)) → U → (H.stage j.val).Carrier,
          ∃ hf : ∀ j, IsLocalDiffeomorph ThreeModel ThreeModel ∞ (f j),
            (∀ j, Function.Injective (f j)) ∧
            (∀ (i : Fin H.eventCount) (hi : H.activeStage a ≤ i.castSucc)
                (hl : i.succ ≤ H.activeStage t), ∀ x : U,
              (H.event i).RegularCrossing
                (f ⟨i.castSucc, hi, i.castSucc_lt_succ.le.trans hl⟩ x)
                (f ⟨i.succ, hi.trans i.castSucc_lt_succ.le, hl⟩ x)) ∧
            (∀ x : U, f ⟨H.activeStage t, H.activeStage_mono hat, le_rfl⟩ x = x.val) ∧
            ∃ S : SolutionOn (I := ThreeModel) (M := U) (RealTimeInterval.closed a.val t.val hat),
              IsSolutionOn S ∧
              (∀ j : H.StageInterval (H.activeStage a) (H.activeStage t),
                ∀ v ∈ Icc a.val t.val, v ∈ H.stageDomain j.val →
                  S.base.metric v = localPullMetric (H.stageMetric j.val v) (f j) (hf j)) ∧
              (∀ v ∈ Icc a.val t.val, ∀ x : U,
                r ^ 4 * normSq0S (S.base.metric v) x 4 (S.base.rm04 v x) ≤ 1) := by
  classical
  obtain ⟨hr, a, hat, ha, htraces⟩ := hball
  let U : Opens (H.stageAt t).Carrier :=
    ⟨riemannianBallOf (H.stageMetric (H.activeStage t) t) p r,
      isOpen_lt (Geometry.Riemannian.continuous_riemannianEDist _ p) continuous_const⟩
  let first := H.activeStage a
  let last := H.activeStage t
  have hle : first ≤ last := H.activeStage_mono hat
  let G := (H.closedPrefixAt t ht).restrictIncoming le_rfl (H.closedPrefixAt t ht).lt le_rfl
  let L := (H.closedPrefixAt t ht).endpointTerminalLimitMetric (H.stageAt t)
  have hG (v : ℝ) : G.flow.base.metric v = H.stageMetric last v := H.closedPrefixAt_metric t ht v
  have hinit : G.flow.base.metric (H.time last) = H.initialMetric last := H.closedPrefixAt_initial t ht
  have hsurv (x : U) : x.val ∈ H.backwardSurvivorDomain first last hle :=
    ⟨(htraces x.val x.property).choose⟩
  let Ψ₀ : U → H.backwardSurvivorDomain first last hle := fun x => ⟨x.val, hsurv x⟩
  have hΨ₀ : IsLocalDiffeomorph ThreeModel ThreeModel ∞ Ψ₀ := fun x =>
    isLocalDiffeomorphAt_subtypeCodRestrict hsurv (isLocalDiffeomorph_subtype_val U x)
  have hregular (x : U) : Ψ₀ x ∈ H.backwardSurvivorIncomingDomain first last hle G := by
    change x.val ∈ G.terminalRegularRegion
    rw [(H.closedPrefixAt t ht).terminalRegularRegion_eq_univ]
    exact mem_univ _
  let Ψ : U → H.backwardSurvivorIncomingDomain first last hle G := fun x => ⟨Ψ₀ x, hregular x⟩
  have hΨ : IsLocalDiffeomorph ThreeModel ThreeModel ∞ Ψ := fun x =>
    isLocalDiffeomorphAt_subtypeCodRestrict hregular (hΨ₀ x)
  let f (j : H.StageInterval first last) : U → (H.stage j.val).Carrier :=
    (H.backwardSurvivorMap first last hle j.val j.property.1 j.property.2 ∘ Subtype.val) ∘ Ψ
  have hf (j : H.StageInterval first last) : IsLocalDiffeomorph ThreeModel ThreeModel ∞ (f j) :=
    isLocalDiffeomorph_comp
      (isLocalDiffeomorph_comp
        (H.backwardSurvivorMap_isLocalDiffeomorph first last hle j.val j.property.1 j.property.2)
        (isLocalDiffeomorph_subtype_val (H.backwardSurvivorIncomingDomain first last hle G))) hΨ
  have hflast (x : U) : f ⟨last, hle, le_rfl⟩ x = x.val :=
    H.backwardSurvivorMap_last first last hle (Ψ₀ x)
  obtain ⟨gflow, hslabs, hlast, _, hsol⟩ :=
    H.exists_backwardSurvivorIncoming_isSolutionOn first last hle G L hinit
  let S₀ : SolutionOn (I := ThreeModel)
      (M := H.backwardSurvivorIncomingDomain first last hle G)
      (RealTimeInterval.closed (H.time first) t.val
        ((H.time_strictMono.monotone hle).trans ht.le)) := { base := { metric := gflow } }
  let : SigmaCompactSpace (H.backwardSurvivorDomain first last hle) :=
    isSigmaCompact_iff_sigmaCompactSpace.mp
      (DifferentialGeometry.Geometry.isSigmaCompact_of_isOpen ThreeModel
        (H.backwardSurvivorDomain first last hle).isOpen)
  let : SigmaCompactSpace (H.backwardSurvivorIncomingDomain first last hle G) :=
    isSigmaCompact_iff_sigmaCompactSpace.mp
      (DifferentialGeometry.Geometry.isSigmaCompact_of_isOpen ThreeModel
        (H.backwardSurvivorIncomingDomain first last hle G).isOpen)
  let S := (S₀.localPullback Ψ hΨ).timeRestrict (RealTimeInterval.closed a.val t.val hat)
  have hS : IsSolutionOn S := isSolutionOn_timeRestrict (hsol.localPullback Ψ hΨ)
    (Icc_subset_Icc (H.activeStage_time_le a) le_rfl)
    (Ioo_subset_Ioo (H.activeStage_time_le a) le_rfl)
  have hmetric (j : H.StageInterval first last) (v : ℝ) (hv : v ∈ Icc a.val t.val)
      (hjv : v ∈ H.stageDomain j.val) :
      S.base.metric v = localPullMetric (H.stageMetric j.val v) (f j) (hf j) := by
    change localPullMetric (gflow v) Ψ hΨ = _
    rcases lt_or_eq_of_le hv.2 with hvt | rfl
    · have hg := H.metric_eq_stage_pullback_of_backwardSurvivorIncoming first last hle t.val G L gflow
        (fun i hi hl v hv => hslabs i hi hl v (Ico_subset_Icc_self hv))
        (fun v hv => hlast v (Ico_subset_Icc_self hv)) (fun v _ => hG v)
        j.val j.property.1 j.property.2 hjv hvt
      exact (congrArg (fun g => localPullMetric g Ψ hΨ) hg).trans
        (localPullMetric_comp (H.stageMetric j.val v)
        (H.backwardSurvivorMap first last hle j.val j.property.1 j.property.2 ∘ Subtype.val) Ψ
        (isLocalDiffeomorph_comp
          (H.backwardSurvivorMap_isLocalDiffeomorph first last hle j.val j.property.1 j.property.2)
          (isLocalDiffeomorph_subtype_val (H.backwardSurvivorIncomingDomain first last hle G))) hΨ (hf j))
    · have hj : j = ⟨last, hle, le_rfl⟩ :=
        Subtype.ext ((H.mem_stageDomain_iff t j.val).mp hjv).symm
      subst j
      let k := H.backwardSurvivorIncomingMap first last hle G
      have hk := H.backwardSurvivorIncomingMap_isLocalDiffeomorph first last hle G
      have hv := isLocalDiffeomorph_subtype_val (I := ThreeModel) G.terminalRegularOpen
      have hkΨ := isLocalDiffeomorph_comp hk hΨ
      have hc := isLocalDiffeomorph_comp hv hkΨ
      have hg : gflow t.val = localPullMetric (L.extendedMetric t.val) k hk :=
        hlast _ ⟨ht.le, le_rfl⟩
      have hend : L.extendedMetric t.val =
          (H.stageMetric last t.val).restrictOpen G.terminalRegularOpen :=
        H.closedPrefixAt_endpointTerminalLimitMetric_extendedMetric t ht le_rfl
      have hfend : f ⟨last, hle, le_rfl⟩ = Subtype.val ∘ (k ∘ Ψ) := by
        funext y
        exact H.backwardSurvivorMap_last first last hle (Ψ y).val
      have hpull (F F' : U → (H.stage last).Carrier)
          (hF : IsLocalDiffeomorph ThreeModel ThreeModel ∞ F)
          (hF' : IsLocalDiffeomorph ThreeModel ThreeModel ∞ F') (heq : F = F') :
          localPullMetric (H.stageMetric last t.val) F hF =
            localPullMetric (H.stageMetric last t.val) F' hF' := by
        subst F'
        rfl
      calc
        localPullMetric (gflow t.val) Ψ hΨ =
            localPullMetric (localPullMetric (L.extendedMetric t.val) k hk) Ψ hΨ :=
          congrArg (fun g => localPullMetric g Ψ hΨ) hg
        _ = localPullMetric (L.extendedMetric t.val) (k ∘ Ψ) hkΨ :=
          localPullMetric_comp _ k Ψ hk hΨ hkΨ
        _ = localPullMetric ((H.stageMetric last t.val).restrictOpen G.terminalRegularOpen)
            (k ∘ Ψ) hkΨ :=
          congrArg (fun g => localPullMetric g (k ∘ Ψ) hkΨ) hend
        _ = localPullMetric (H.stageMetric last t.val) (Subtype.val ∘ (k ∘ Ψ)) hc := by
          rw [← localPullMetric_subtype_val]
          exact localPullMetric_comp _ Subtype.val (k ∘ Ψ) hv hkΨ hc
        _ = localPullMetric (H.stageMetric last t.val) (f ⟨last, hle, le_rfl⟩)
            (hf ⟨last, hle, le_rfl⟩) :=
          hpull _ _ hc (hf ⟨last, hle, le_rfl⟩) hfend.symm
  refine ⟨a, hat, ha, U, rfl, f, hf, ?_, ?_, hflast, S, hS, hmetric, ?_⟩
  · intro j
    exact (H.backwardSurvivorMap_injective first last hle j.val j.property.1 j.property.2).comp
      (fun x y hxy => Subtype.ext (congrArg (fun z : H.backwardSurvivorDomain first last hle => z.val) hxy))
  · intro i hi hl x
    exact H.backwardSurvivorMap_crossing first last hle i hi hl (Ψ₀ x)
  · intro v hv x
    let v' : Icc (0 : ℝ) H.horizon := ⟨v, a.property.1.trans hv.1, hv.2.trans t.property.2⟩
    have hav : a ≤ v' := hv.1
    have hvt : v' ≤ t := hv.2
    let j : H.StageInterval first last :=
      ⟨H.activeStage v', H.activeStage_mono hav, H.activeStage_mono hvt⟩
    change r ^ 4 * normSq0S (S.base.metric v) x 4 (metricRm04At (S.base.metric v) x) ≤ 1
    have hnorm := (congrArg
      (fun g => normSq0S g x 4 (metricRm04At g x))
      (hmetric j v hv (H.activeStage_mem v'))).trans
        (normSq0S_metricRm04At_localPullMetric (H.stageMetric j.val v) (f j) (hf j) x)
    obtain ⟨A, hA⟩ := htraces x.val x.property
    have hpoint : f j x = A.point j.val j.property.1 j.property.2 :=
      H.backwardSurvivorMap_eq_point first last hle j.val j.property.1 j.property.2 (Ψ₀ x) A
    have hnormpoint := congrArg (fun y => normSq0S (H.stageMetric j.val v) y 4
      (metricRm04At (H.stageMetric j.val v) y)) hpoint
    exact (congrArg (fun c : ℝ => r ^ 4 * c) (hnorm.trans hnormpoint)).le.trans
      (hA.1 v' hav hvt)

open _root_.Manifold TopologicalSpace in
theorem exists_common_flow_of_parabolicallyRmControlledBall
    (H : ObservedHistory.{u}) (t : Icc (0 : ℝ) H.horizon)
    (p : (H.stageAt t).Carrier) (r : ℝ)
    (hball : H.isParabolicallyRmControlledBall t p r) :
    ∃ (a : Icc (0 : ℝ) H.horizon) (hat : a ≤ t), a.val = t.val - r ^ 2 ∧
      ∃ U : Opens (H.stageAt t).Carrier,
        (U : Set (H.stageAt t).Carrier) = riemannianBallOf (H.stageMetric (H.activeStage t) t) p r ∧
        ∃ f : (j : H.StageInterval (H.activeStage a) (H.activeStage t)) → U → (H.stage j.val).Carrier,
          ∃ hf : ∀ j, IsLocalDiffeomorph ThreeModel ThreeModel ∞ (f j),
            (∀ j, Function.Injective (f j)) ∧
            (∀ (i : Fin H.eventCount) (hi : H.activeStage a ≤ i.castSucc)
                (hl : i.succ ≤ H.activeStage t), ∀ x : U,
              (H.event i).RegularCrossing
                (f ⟨i.castSucc, hi, i.castSucc_lt_succ.le.trans hl⟩ x)
                (f ⟨i.succ, hi.trans i.castSucc_lt_succ.le, hl⟩ x)) ∧
            (∀ x : U, f ⟨H.activeStage t, H.activeStage_mono hat, le_rfl⟩ x = x.val) ∧
            ∃ S : SolutionOn (I := ThreeModel) (M := U) (RealTimeInterval.closed a.val t.val hat),
              IsSolutionOn S ∧
              (∀ j : H.StageInterval (H.activeStage a) (H.activeStage t),
                ∀ v ∈ Icc a.val t.val, v ∈ H.stageDomain j.val →
                  S.base.metric v = localPullMetric (H.stageMetric j.val v) (f j) (hf j)) ∧
              (∀ v ∈ Icc a.val t.val, ∀ x : U,
                r ^ 4 * normSq0S (S.base.metric v) x 4 (S.base.rm04 v x) ≤ 1) := by
  classical
  rcases lt_or_eq_of_le (H.activeStage_time_le t) with ht | ht
  · exact H.exists_common_flow_of_parabolicallyRmControlledBall_of_time_gt t ht p r hball
  obtain ⟨hr, a, hat, ha, htraces⟩ := hball
  have hatlt : a.val < t.val := by nlinarith [sq_pos_of_pos hr]
  let first := H.activeStage a
  let last := H.activeStage t
  have hle : first ≤ last := H.activeStage_mono hat
  have hlt : first < last := lt_of_le_of_ne hle (by
    intro he
    have hleft := H.activeStage_time_le a
    change H.time first ≤ a.val at hleft
    rw [he, ht] at hleft
    exact (not_le_of_gt hatlt) hleft)
  let U : Opens (H.stageAt t).Carrier :=
    ⟨riemannianBallOf (H.stageMetric (H.activeStage t) t) p r,
      isOpen_lt (Geometry.Riemannian.continuous_riemannianEDist _ p) continuous_const⟩
  have hsurv (x : U) : x.val ∈ H.backwardSurvivorDomain first last hle :=
    ⟨(htraces x.val x.property).choose⟩
  let Ψ : U → H.backwardSurvivorDomain first last hle := fun x => ⟨x.val, hsurv x⟩
  have hΨ : IsLocalDiffeomorph ThreeModel ThreeModel ∞ Ψ := fun x =>
    isLocalDiffeomorphAt_subtypeCodRestrict hsurv (isLocalDiffeomorph_subtype_val U x)
  let f (j : H.StageInterval first last) : U → (H.stage j.val).Carrier :=
    H.backwardSurvivorMap first last hle j.val j.property.1 j.property.2 ∘ Ψ
  have hf (j : H.StageInterval first last) : IsLocalDiffeomorph ThreeModel ThreeModel ∞ (f j) :=
    isLocalDiffeomorph_comp
      (H.backwardSurvivorMap_isLocalDiffeomorph first last hle j.val j.property.1 j.property.2) hΨ
  have hflast (x : U) : f ⟨last, hle, le_rfl⟩ x = x.val :=
    H.backwardSurvivorMap_last first last hle (Ψ x)
  obtain ⟨gflow, hslabs, hstages, _, hsol⟩ :=
    H.exists_backwardSurvivor_isSolutionOn first last hlt
  let S₀ : SolutionOn (I := ThreeModel) (M := H.backwardSurvivorDomain first last hle)
      (RealTimeInterval.closed (H.time first) (H.time last) (H.time_strictMono hlt).le) :=
    { base := { metric := gflow } }
  let : SigmaCompactSpace (H.backwardSurvivorDomain first last hle) :=
    isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen ThreeModel
        (H.backwardSurvivorDomain first last hle).isOpen)
  let S := (S₀.localPullback Ψ hΨ).timeRestrict (RealTimeInterval.closed a.val t.val hat)
  have hS : IsSolutionOn S := isSolutionOn_timeRestrict (hsol.localPullback Ψ hΨ)
    (Icc_subset_Icc (H.activeStage_time_le a) ht.ge)
    (Ioo_subset_Ioo (H.activeStage_time_le a) ht.ge)
  have hmetric (j : H.StageInterval first last) (v : ℝ) (hv : v ∈ Icc a.val t.val)
      (hjv : v ∈ H.stageDomain j.val) :
      S.base.metric v = localPullMetric (H.stageMetric j.val v) (f j) (hf j) := by
    change localPullMetric (gflow v) Ψ hΨ = _
    let q := H.backwardSurvivorMap first last hle j.val j.property.1 j.property.2
    have hq := H.backwardSurvivorMap_isLocalDiffeomorph first last hle
      j.val j.property.1 j.property.2
    by_cases hj : j.val = last
    · have hvlast : v = H.time last :=
        le_antisymm (hv.2.trans ht.ge) (hj ▸ H.time_le_of_mem_stageDomain hjv)
      have hvj : v = H.time j.val := hvlast.trans (congrArg H.time hj).symm
      rw [hvj, hstages j.val j.property.1 j.property.2]
      rw [ObservedHistory.backwardSurvivorInitialMetric, ← H.stageMetric_initial]
      exact localPullMetric_comp _ q Ψ hq hΨ (hf j)
    · have hjlt : j.val < last := lt_of_le_of_ne j.property.2 hj
      rcases j with ⟨j, hjfirst, hjlast⟩
      cases j using Fin.lastCases with
      | last => exact False.elim ((not_lt_of_ge (Fin.le_last last)) hjlt)
      | cast i =>
        have hil : i.succ ≤ last := hjlt
        have htt : v ∈ Ico (H.time i.castSucc) (H.time i.succ) := by
          simpa only [ObservedHistory.stageDomain, Fin.lastCases_castSucc] using hjv
        rw [hslabs i hjfirst hil v (Ico_subset_Icc_self htt),
          ObservedHistory.backwardSurvivorSlabMetric,
          (H.event i).terminal.extendedMetric_before htt.2]
        have hinner :
            localPullMetric (((H.event i).incoming.flow.base.metric v).restrictOpen
              (H.event i).incoming.terminalRegularOpen)
              (H.backwardSurvivorTerminalMap first last hle i hjfirst hil)
              (H.backwardSurvivorTerminalMap_isLocalDiffeomorph first last hle i hjfirst hil) =
            localPullMetric ((H.event i).incoming.flow.base.metric v) q hq := by
          rw [← localPullMetric_subtype_val]
          exact localPullMetric_comp _ _ _ _ _ hq
        rw [hinner]
        simpa only [ObservedHistory.stageMetric, Fin.lastCases_castSucc] using
          (localPullMetric_comp ((H.event i).incoming.flow.base.metric v) q Ψ hq hΨ
            (hf ⟨i.castSucc, hjfirst, hjlast⟩))
  refine ⟨a, hat, ha, U, rfl, f, hf, ?_, ?_, hflast, S, hS, hmetric, ?_⟩
  · intro j
    exact (H.backwardSurvivorMap_injective first last hle j.val j.property.1 j.property.2).comp
      (fun x y hxy => Subtype.ext (congrArg (fun z : H.backwardSurvivorDomain first last hle => z.val) hxy))
  · intro i hi hl x
    exact H.backwardSurvivorMap_crossing first last hle i hi hl (Ψ x)
  · intro v hv x
    let v' : Icc (0 : ℝ) H.horizon := ⟨v, a.property.1.trans hv.1, hv.2.trans t.property.2⟩
    have hav : a ≤ v' := hv.1
    have hvt : v' ≤ t := hv.2
    let j : H.StageInterval first last :=
      ⟨H.activeStage v', H.activeStage_mono hav, H.activeStage_mono hvt⟩
    change r ^ 4 * normSq0S (S.base.metric v) x 4 (metricRm04At (S.base.metric v) x) ≤ 1
    rw [hmetric j v hv (H.activeStage_mem v'), normSq0S_metricRm04At_localPullMetric]
    obtain ⟨A, hA⟩ := htraces x.val x.property
    have hpoint : f j x = A.point j.val j.property.1 j.property.2 :=
      H.backwardSurvivorMap_eq_point first last hle j.val j.property.1 j.property.2 (Ψ x) A
    rw [hpoint]
    exact hA.1 v' hav hvt

open _root_.Manifold TopologicalSpace in
theorem exists_common_flow_with_compact_neighborhood_of_parabolicallyRmControlledBall
    (H : ObservedHistory.{u}) (t : Icc (0 : ℝ) H.horizon)
    (p : (H.stageAt t).Carrier) (r : ℝ)
    (hball : H.isParabolicallyRmControlledBall t p r) :
    ∃ (a : Icc (0 : ℝ) H.horizon) (hat : a ≤ t), a.val = t.val - r ^ 2 ∧
      ∃ U : Opens (H.stageAt t).Carrier,
        (U : Set (H.stageAt t).Carrier) = riemannianBallOf (H.stageMetric (H.activeStage t) t) p r ∧
        ∃ f : (j : H.StageInterval (H.activeStage a) (H.activeStage t)) → U → (H.stage j.val).Carrier,
          ∃ hf : ∀ j, IsLocalDiffeomorph ThreeModel ThreeModel ∞ (f j),
            (∀ j, Function.Injective (f j)) ∧
            (∀ (i : Fin H.eventCount) (hi : H.activeStage a ≤ i.castSucc)
                (hl : i.succ ≤ H.activeStage t), ∀ x : U,
              (H.event i).RegularCrossing
                (f ⟨i.castSucc, hi, i.castSucc_lt_succ.le.trans hl⟩ x)
                (f ⟨i.succ, hi.trans i.castSucc_lt_succ.le, hl⟩ x)) ∧
            (∀ x : U, f ⟨H.activeStage t, H.activeStage_mono hat, le_rfl⟩ x = x.val) ∧
            ∃ S : SolutionOn (I := ThreeModel) (M := U) (RealTimeInterval.closed a.val t.val hat),
              IsSolutionOn S ∧
              (∀ j : H.StageInterval (H.activeStage a) (H.activeStage t),
                ∀ v ∈ Icc a.val t.val, v ∈ H.stageDomain j.val →
                  S.base.metric v = localPullMetric (H.stageMetric j.val v) (f j) (hf j)) ∧
              (∀ v ∈ Icc a.val t.val, ∀ x : U,
                r ^ 4 * normSq0S (S.base.metric v) x 4 (S.base.rm04 v x) ≤ 1) ∧
              S.base.metric t = (H.stageMetric (H.activeStage t) t).restrictOpen U ∧
              ∃ (pU : U) (K : Set U), pU.val = p ∧
                Subtype.val '' K = riemannianClosedBallOf (H.stageMetric (H.activeStage t) t) p (r / 2) ∧
                IsCompact K ∧ pU ∈ interior K ∧
                ∀ x ∈ frontier K,
                  ENNReal.ofReal (r / 2) ≤ riemannianEDistOf (S.base.metric t) pU x := by
  classical
  have hr : 0 < r := hball.1
  obtain ⟨a, hat, ha, U, hU, f, hf, hinj, hcross, hlast, S, hS, hmetric, hRm⟩ :=
    H.exists_common_flow_of_parabolicallyRmControlledBall t p r hball
  have hterminal : S.base.metric t = (H.stageMetric (H.activeStage t) t).restrictOpen U := by
    have h := hmetric ⟨H.activeStage t, H.activeStage_mono hat, le_rfl⟩ t
      ⟨hat, le_rfl⟩ (H.activeStage_mem t)
    have heq : f ⟨H.activeStage t, H.activeStage_mono hat, le_rfl⟩ = Subtype.val :=
      funext hlast
    simpa only [heq, localPullMetric_subtype_val] using h
  have hpU : p ∈ U := by
    change p ∈ (U : Set (H.stageAt t).Carrier)
    rw [hU]
    change riemannianEDistOf (H.stageMetric (H.activeStage t) t) p p < ENNReal.ofReal r
    rw [riemannianEDistOf_self]
    exact ENNReal.ofReal_pos.mpr hr
  let pU : U := ⟨p, hpU⟩
  let K : Set U := Subtype.val ⁻¹'
    riemannianClosedBallOf (H.stageMetric (H.activeStage t) t) p (r / 2)
  have hclosed : IsClosed (riemannianClosedBallOf (H.stageMetric (H.activeStage t) t) p (r / 2)) :=
    Geometry.Metric.isClosed_riemannianClosedBallOf _ _ _
  have hsubset : riemannianClosedBallOf (H.stageMetric (H.activeStage t) t) p (r / 2) ⊆
      range (Subtype.val : U → (H.stageAt t).Carrier) := by
    rw [Subtype.range_coe, hU]
    intro x hx
    exact hx.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hr).mpr (by linarith))
  have hK : IsCompact K :=
    U.isOpenEmbedding'.isEmbedding.isInducing.isCompact_preimage' hclosed.isCompact hsubset
  have himage : Subtype.val '' K =
      riemannianClosedBallOf (H.stageMetric (H.activeStage t) t) p (r / 2) :=
    image_preimage_eq_of_subset hsubset
  have hpinterior : pU ∈ interior K := by
    have h := Geometry.Metric.mem_interior_riemannianClosedBallOf
      (H.stageMetric (H.activeStage t) t) p (by linarith : 0 < r / 2)
    rw [← himage,
      ← DifferentialGeometry.Topology.Embedding.image_interior_of_isOpenEmbedding
        U.isOpenEmbedding' K] at h
    obtain ⟨x, hx, hxp⟩ := h
    exact (show x = pU from Subtype.ext hxp) ▸ hx
  refine ⟨a, hat, ha, U, hU, f, hf, hinj, hcross, hlast, S, hS, hmetric, hRm,
    hterminal, pU, K, rfl, himage, hK, hpinterior, ?_⟩
  intro x hx
  have hfrontier : x.val ∈ frontier
      (riemannianClosedBallOf (H.stageMetric (H.activeStage t) t) p (r / 2)) := by
    rw [← himage,
      ← DifferentialGeometry.Topology.Embedding.image_frontier_of_isOpenEmbedding_of_isCompact
        U.isOpenEmbedding' hK]
    exact ⟨x, hx, rfl⟩
  have hdist := Geometry.Metric.riemannianEDistOf_eq_of_mem_frontier_riemannianClosedBallOf
    (H.stageMetric (H.activeStage t) t) p hfrontier
  rw [hterminal, ← hdist]
  exact riemannianEDistOf_le_restrictOpen
    (H.stageMetric (H.activeStage t) t) U pU x

end DifferentialGeometry.RicciFlow.Surgery.Topology.ObservedHistory

end

noncomputable section
namespace DifferentialGeometry.RicciFlow.Surgery.Topology.ObservedHistory
universe u

open scoped BigOperators in
open _root_.Manifold TopologicalSpace _root_.MeasureTheory in
theorem exists_uniform_time_sum_stageRegularizedAction_gt_of_parabolicallyRmControlledBall
    (A B E r : ℝ) (hB : 0 ≤ B) (hE : 0 ≤ E) (hr : 0 < r) :
    ∃ w : ℝ, 0 < w ∧ w ≤ r ∧
      ∀ (H : ObservedHistory.{u}) (t : Icc (0 : ℝ) H.horizon) (p : (H.stageAt t).Carrier),
      H.isParabolicallyRmControlledBall t p r →
      ∃ (a : Icc (0 : ℝ) H.horizon) (hat : a ≤ t), a.val = t.val - r ^ 2 ∧
        ∃ U : Opens (H.stageAt t).Carrier,
          (U : Set (H.stageAt t).Carrier) = riemannianBallOf (H.stageMetric (H.activeStage t) t) p r ∧
          ∃ f : (j : H.StageInterval (H.activeStage a) (H.activeStage t)) → U → (H.stage j.val).Carrier,
            ∃ hf : ∀ j, IsLocalDiffeomorph ThreeModel ThreeModel ∞ (f j),
              (∀ j, Function.Injective (f j)) ∧
              (∀ (i : Fin H.eventCount) (hi : H.activeStage a ≤ i.castSucc)
                  (hl : i.succ ≤ H.activeStage t), ∀ x : U,
                (H.event i).RegularCrossing
                  (f ⟨i.castSucc, hi, i.castSucc_lt_succ.le.trans hl⟩ x)
                  (f ⟨i.succ, hi.trans i.castSucc_lt_succ.le, hl⟩ x)) ∧
              (∀ x : U, f ⟨H.activeStage t, H.activeStage_mono hat, le_rfl⟩ x = x.val) ∧
              ∃ S : SolutionOn (I := ThreeModel) (M := U) (RealTimeInterval.closed a.val t.val hat),
                IsSolutionOn S ∧
                (∀ j : H.StageInterval (H.activeStage a) (H.activeStage t),
                  ∀ v ∈ Icc a.val t.val, v ∈ H.stageDomain j.val →
                    S.base.metric v = localPullMetric (H.stageMetric j.val v) (f j) (hf j)) ∧
                (∀ v ∈ Icc a.val t.val, ∀ x : U,
                  r ^ 4 * normSq0S (S.base.metric v) x 4 (S.base.rm04 v x) ≤ 1) ∧
                S.base.metric t = (H.stageMetric (H.activeStage t) t).restrictOpen U ∧
                ∃ (pU : U) (K : Set U), pU.val = p ∧
                  Subtype.val '' K = riemannianClosedBallOf (H.stageMetric (H.activeStage t) t) p (r / 2) ∧
                  IsCompact K ∧ pU ∈ interior K ∧
                  (∀ x ∈ frontier K,
                    ENNReal.ofReal (r / 2) ≤ riemannianEDistOf (S.base.metric t) pU x) ∧
                  ∀ (first : Fin (H.eventCount + 1)) (v τ : ℝ),
                    0 < τ → τ ≤ w → τ ≤ v → v ≤ E →
                    ∀ (j : H.StageInterval (H.activeStage a) (H.activeStage t))
                      (hfirst : first ≤ j.val),
                    t.val - v ^ 2 ∈ H.stageDomain first →
                    t.val - τ ^ 2 ∈ H.stageDomain j.val →
                    ∀ α : (k : H.StageInterval first (H.activeStage t)) → ℝ → (H.stage k.val).Carrier,
                    (∀ k, ContMDiff 𝓘(ℝ, ℝ) ThreeModel 1 (α k)) →
                    (∀ k, IntervalIntegrable (H.stageRegularizedLagrangian k.val t (α k)) volume
                      (H.regularizedStageStart t 0 k.val) (H.regularizedStageEnd t v k.val)) →
                    (∀ k, ∀ s ∈ Ioo
                      (H.regularizedStageStart t 0 k.val) (H.regularizedStageEnd t v k.val),
                      -B ≤ metricScalarAt (H.stageMetric k.val (t.val - s ^ 2)) (α k s)) →
                    α ⟨H.activeStage t, hfirst.trans j.property.2, le_rfl⟩ 0 = p →
                    (∀ (i : Fin H.eventCount) (hi : first ≤ i.castSucc) (hl : i.succ ≤ H.activeStage t),
                      ∃ z : (H.event i).old,
                        z.val.val = α ⟨i.castSucc, hi, i.castSucc_lt_succ.le.trans hl⟩
                          (Real.sqrt (t.val - H.time i.succ)) ∧
                        (H.event i).oldOutput z = α ⟨i.succ, hi.trans i.castSucc_lt_succ.le, hl⟩
                          (Real.sqrt (t.val - H.time i.succ))) →
                    α ⟨j.val, hfirst, j.property.2⟩ τ ∉ f j '' K →
                    A < ∑ k : H.StageInterval first (H.activeStage t),
                      H.stageRegularizedAction k.val t (α k)
                        (H.regularizedStageStart t 0 k.val) (H.regularizedStageEnd t v k.val) := by
  obtain ⟨w₁, hw₁, hmodel⟩ :=
    exists_uniform_time_sum_stageRegularizedAction_gt_of_point_outside_controlled_image.{u, u}
      A B E (1 / r ^ 4) (r / 2) hB hE (by linarith)
  refine ⟨min r w₁, lt_min hr hw₁, min_le_left _ _, ?_⟩
  intro H t p hball
  obtain ⟨a, hat, ha, U, hU, f, hf, hinj, hcross, hlast, S, hS, hmetric, hRm,
      hterminal, pU, K, hpU, himage, hK, hpinterior, hseparation⟩ :=
    H.exists_common_flow_with_compact_neighborhood_of_parabolicallyRmControlledBall t p r hball
  refine ⟨a, hat, ha, U, hU, f, hf, hinj, hcross, hlast, S, hS, hmetric, hRm,
    hterminal, pU, K, hpU, himage, hK, hpinterior, hseparation, ?_⟩
  intro first v τ hτ hτw hτv hvE j hfirst hlower hphysical α hα hint hscalar hrecent hnode hout
  let S' := S.timeRestrict
    (RealTimeInterval.closed (t.val - r ^ 2) t.val (sub_le_self _ (sq_nonneg r)))
  have hS' : IsSolutionOn S' := isSolutionOn_timeRestrict hS
    (Icc_subset_Icc ha.le le_rfl) (Ioo_subset_Ioo ha.le le_rfl)
  have hupper : t.val ∈ Icc (H.time (H.activeStage t)) (H.stageEndTime (H.activeStage t)) :=
    ⟨H.activeStage_time_le t, H.le_stageEndTime_of_mem_stageDomain (H.activeStage_mem t)⟩
  apply hmodel U H first (H.activeStage a) (H.activeStage t) (H.activeStage_mono hat)
    f hf hinj hcross t r v τ hτ (hτw.trans (min_le_right _ _))
    (hτw.trans (min_le_left _ _)) hτv hvE j hfirst S' hS' hupper hlower hphysical
    (fun k s hs hstage => hmetric k s ⟨ha.le.trans hs.1, hs.2.le⟩ hstage)
    (fun s hs x => by
      change normSq0S (S.base.metric s) x 4 (S.base.rm04 s x) ≤ 1 / r ^ 4
      apply (le_div_iff₀ (pow_pos hr 4)).mpr
      simpa only [mul_comm] using hRm s ⟨ha.le.trans hs.1, hs.2⟩ x)
    K hK pU hpinterior hseparation α hα hint hscalar ?_ hnode hout
  rw [hlast, hpU]
  exact hrecent

end DifferentialGeometry.RicciFlow.Surgery.Topology.ObservedHistory

end

noncomputable section
open Set Filter
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.RicciFlow.Surgery.Topology.ObservedHistory
universe u
variable (H : ObservedHistory.{u})

theorem isParabolicallyRmControlledBall.exists_regularCrossing_at_event_time
    {t : Icc (0 : ℝ) H.horizon} {p : (H.stageAt t).Carrier} {r : ℝ}
    (hball : H.isParabolicallyRmControlledBall t p r)
    (i : Fin H.eventCount) (ht : t.val = H.time i.succ) :
    let hi : H.activeStage t = i.succ := H.activeStage_eq_of_maximal t i.succ
      (by rw [ht]) (fun k hk => H.time_strictMono.le_iff_le.mp (by simpa only [ht] using hk))
    ∃ x : (H.event i).incoming.terminalRegularOpen,
      (H.event i).RegularCrossing x.val (hi ▸ p) := by
  intro hi
  obtain ⟨hr, a, hat, ha, htrace⟩ := hball
  have hmem : p ∈ riemannianBallOf (H.stageMetric (H.activeStage t) t) p r := by
    change riemannianEDistOf _ p p < ENNReal.ofReal r
    rw [riemannianEDistOf_self]
    exact ENNReal.ofReal_pos.mpr hr
  obtain ⟨A, _⟩ := htrace p hmem
  have hafirst : H.activeStage a ≤ i.castSucc := by
    have htime : H.time (H.activeStage a) < H.time i.succ :=
      (H.activeStage_time_le a).trans_lt (by rw [ha, ht]; exact sub_lt_self _ (sq_pos_of_pos hr))
    have hlt := H.time_strictMono.lt_iff_lt.mp htime
    exact Fin.le_iff_val_le_val.mpr (Nat.le_of_lt_succ hlt)
  have hlast (last : Fin (H.eventCount + 1)) (heq : last = i.succ)
      (y : (H.stage last).Carrier) (hle : H.activeStage a ≤ last)
      (B : BackwardPointTrace H (H.activeStage a) last hle y) :
      ∃ x : (H.event i).incoming.terminalRegularOpen,
        (H.event i).RegularCrossing x.val (heq ▸ y) := by
    subst last
    have hcross := B.crossing i hafirst le_rfl
    rw [B.endpoint_eq] at hcross
    exact ⟨⟨_, hcross.mem_terminalRegularRegion (H.event i)⟩, hcross⟩
  exact hlast _ hi p (H.activeStage_mono hat) A

theorem isParabolicallyRmControlledBall.regularCrossing_of_oldOutput_at_event_time
    {t : Icc (0 : ℝ) H.horizon} {p : (H.stageAt t).Carrier} {r : ℝ}
    (hball : H.isParabolicallyRmControlledBall t p r)
    (i : Fin H.eventCount) (ht : t.val = H.time i.succ) :
    let hi : H.activeStage t = i.succ := H.activeStage_eq_of_maximal t i.succ
      (by rw [ht]) (fun k hk => H.time_strictMono.le_iff_le.mp (by simpa only [ht] using hk))
    ∀ z : (H.event i).old, (H.event i).oldOutput z = (hi ▸ p) →
      (H.event i).RegularCrossing z.val.val (hi ▸ p) := by
  intro hi z hz
  obtain ⟨x, hx⟩ := hball.exists_regularCrossing_at_event_time H i ht
  rw [(H.event i).oldOutput_eq_iff_of_regularCrossing z hx |>.mp hz]
  exact hx

end DifferentialGeometry.RicciFlow.Surgery.Topology.ObservedHistory

end
end
end HistoryParabolicBallSource

section EventTimeTranslationSource

set_option autoImplicit false
noncomputable section
open Set Manifold
open scoped Manifold ContDiff
namespace DifferentialGeometry.RicciFlow.Surgery
open DifferentialGeometry
open DifferentialGeometry.RicciFlow.Surgery.Topology
universe u

theorem transfer_old_metric {P Q D N : OrientedThreeStage.{u}}
    (X : SmoothCutCapTransition P Q D N)
    (U V : TopologicalSpace.Opens P.Carrier) (hUV : U = V)
    (m : SmoothRiemannianMetric ThreeModel U) (g : Q.Metric)
    (f : C((X.retainedCoreOpens : Type u), U))
    (o : C((X.retainedCoreOpens : Type u), Q.Carrier))
    (hf : ∀ x, (f x).1 = x.1.1)
    (heq : letI := X.coreOpensCharts X.retainedCoreOpens
      ∀ (x : X.retainedCoreOpens) (v w : TangentSpace (𝓡∂ 3) x),
        m.inner (f x) (mfderiv (𝓡∂ 3) ThreeModel f x v)
          (mfderiv (𝓡∂ 3) ThreeModel f x w) =
        g.inner (o x) (mfderiv (𝓡∂ 3) ThreeModel o x v)
          (mfderiv (𝓡∂ 3) ThreeModel o x w)) :
    ∃ f' : C((X.retainedCoreOpens : Type u), V), (∀ x, (f' x).1 = x.1.1) ∧
      (letI := X.coreOpensCharts X.retainedCoreOpens
      ∀ (x : X.retainedCoreOpens) (v w : TangentSpace (𝓡∂ 3) x),
        (hUV ▸ m).inner (f' x) (mfderiv (𝓡∂ 3) ThreeModel f' x v)
          (mfderiv (𝓡∂ 3) ThreeModel f' x w) =
        g.inner (o x) (mfderiv (𝓡∂ 3) ThreeModel o x v)
          (mfderiv (𝓡∂ 3) ThreeModel o x w)) := by
  cases hUV
  exact ⟨f,hf,heq⟩

def translate_retained_event {P Q : OrientedThreeStage.{u}} {a s : ℝ}
    (E : RetainedCoreEvent P Q a s) (c : ℝ) :
    RetainedCoreEvent P Q (a+c) (s+c) := by
  let data := transfer_old_metric E.transition E.incoming.terminalRegularOpen
    (E.incoming.timeTranslate c).terminalRegularOpen
    (translated_terminal_open E.incoming c).symm E.terminal.metric E.outputMetric
    E.oldTerminal E.oldOutput E.oldTerminal_eq E.old_metric_eq
  exact {
    discarded := E.discarded
    capped := E.capped
    transition := E.transition
    incoming := E.incoming.timeTranslate c
    terminal := translateTerminalLimitMetric E.terminal c
    outputMetric := E.outputMetric
    oldTerminal := Classical.choose data
    oldTerminal_eq := (Classical.choose_spec data).1
    oldOutput := E.oldOutput
    oldOutput_eq := E.oldOutput_eq
    old_metric_eq := (Classical.choose_spec data).2
    every_child_meets_old := E.every_child_meets_old }

theorem translated_terminal_metric_heq
    {P Q : OrientedThreeStage.{u}} {a s : ℝ}
    (E : RetainedCoreEvent P Q a s) (c : ℝ) :
    HEq (translate_retained_event E c).terminal.metric E.terminal.metric := by
  have hcast : ∀ {U V : TopologicalSpace.Opens P.Carrier} (hUV : U = V)
      (g : SmoothRiemannianMetric ThreeModel U), HEq (hUV ▸ g) g := by
    intro U V hUV g
    cases hUV
    exact HEq.rfl
  exact hcast (translated_terminal_open E.incoming c).symm E.terminal.metric

@[simp] theorem translated_event_transition {P Q : OrientedThreeStage.{u}} {a s : ℝ}
    (E : RetainedCoreEvent P Q a s) (c : ℝ) :
    (translate_retained_event E c).transition = E.transition := rfl

@[simp] theorem translated_event_output {P Q : OrientedThreeStage.{u}} {a s : ℝ}
    (E : RetainedCoreEvent P Q a s) (c : ℝ) :
    (translate_retained_event E c).outputMetric = E.outputMetric := rfl

theorem translated_event_initial {P Q : OrientedThreeStage.{u}} {a s : ℝ}
    (E : RetainedCoreEvent P Q a s) (c : ℝ) :
    (translate_retained_event E c).incoming.flow.base.metric (a+c) =
      E.incoming.flow.base.metric a :=
  E.incoming.timeTranslate_initial_metric c

theorem translated_event_singular {P Q : OrientedThreeStage.{u}} {a s : ℝ}
    (E : RetainedCoreEvent P Q a s) (c : ℝ) :
    (translate_retained_event E c).incoming.SingularEndpoint ↔ E.incoming.SingularEndpoint :=
  E.incoming.timeTranslate_singularEndpoint_iff c

theorem translated_event_geometry {P Q : OrientedThreeStage.{u}} {a s : ℝ}
    (E : RetainedCoreEvent P Q a s) (c : ℝ)
    (hb : E.transition.boundaryFrameReversing)
    (hd : E.toMetricCutCapEvent.poincareStandardDiscarded) :
    DifferentialGeometry.RicciFlow.Surgery.MetricEventGeometry (translate_retained_event E c).toMetricCutCapEvent :=
  DifferentialGeometry.RicciFlow.Surgery.metric_event_geometry (translate_retained_event E c).toMetricCutCapEvent hb hd

end DifferentialGeometry.RicciFlow.Surgery
end
end EventTimeTranslationSource

section HistoryCapPreservationSource

noncomputable section

open DifferentialGeometry.Geometry.Curvature

namespace DifferentialGeometry.RicciFlow.Surgery.Topology.MetricCutCapEvent

universe u

namespace SamePresentation

variable {P Q P' Q' : OrientedThreeStage.{u}} {a s a' s' : ℝ}
  {E : MetricCutCapEvent P Q a s} {F : MetricCutCapEvent P' Q' a' s'}

theorem cap_scalar_lower_iff (R : E.SamePresentation F) (B : ℝ) :
    (∀ q ∈ E.capRegion, B ≤ metricScalarAt E.outputMetric q) ↔
      ∀ q ∈ F.capRegion, B ≤ metricScalarAt F.outputMetric q := by
  cases R.incomingStage_eq
  cases R.outgoingStage_eq
  cases R.leftTime_eq
  cases R.eventTime_eq
  cases E
  cases F
  cases R.discarded_eq
  cases R.capped_eq
  cases eq_of_heq R.transition_heq
  cases eq_of_heq R.outputMetric_heq
  rfl

theorem old_eq_retainedCore_iff (R : E.SamePresentation F) :
    E.old = E.transition.trace.retainedCore ↔ F.old = F.transition.trace.retainedCore := by
  cases R.incomingStage_eq
  cases R.outgoingStage_eq
  cases R.leftTime_eq
  cases R.eventTime_eq
  cases E
  cases F
  cases R.discarded_eq
  cases R.capped_eq
  cases eq_of_heq R.transition_heq
  cases eq_of_heq R.old_heq
  rfl

end SamePresentation

end DifferentialGeometry.RicciFlow.Surgery.Topology.MetricCutCapEvent

end

set_option autoImplicit false
noncomputable section
open Set
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff NNReal

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

private theorem cap_scalar_lower_bound_transport
    {P Q P' Q' : OrientedThreeStage.{u}} {a s a' s' B : ℝ}
    (hP : P = P') (hQ : Q = Q') (ha : a = a') (hs : s = s')
    (E : MetricCutCapEvent P Q a s)
    (hcap : ∀ x ∈ E.capRegion, B ≤ metricScalarAt E.outputMetric x) :
    ∀ x ∈ (MetricCutCapEvent.transport hP hQ ha hs E).capRegion,
      B ≤ metricScalarAt (MetricCutCapEvent.transport hP hQ ha hs E).outputMetric x := by
  cases hP
  cases hQ
  cases ha
  cases hs
  exact hcap

private theorem old_eq_retainedCore_transport
    {P Q P' Q' : OrientedThreeStage.{u}} {a s a' s' : ℝ}
    (hP : P = P') (hQ : Q = Q') (ha : a = a') (hs : s = s')
    (E : MetricCutCapEvent P Q a s) (hOld : E.old = E.transition.trace.retainedCore) :
    (MetricCutCapEvent.transport hP hQ ha hs E).old =
      (MetricCutCapEvent.transport hP hQ ha hs E).transition.trace.retainedCore := by
  cases hP
  cases hQ
  cases ha
  cases hs
  exact hOld

theorem retainedCoreEvent_transport_heq
    {P Q P' Q' : OrientedThreeStage.{u}} {a s a' s' : ℝ}
    (hP : P = P') (hQ : Q = Q') (ha : a = a') (hs : s = s')
    (E : RetainedCoreEvent P Q a s) :
    HEq (RetainedCoreEvent.transport hP hQ ha hs E) E := by
  cases hP
  cases hQ
  cases ha
  cases hs
  exact HEq.rfl

namespace ObservedHistory

variable (H : ObservedHistory.{u}) {Q : OrientedThreeStage.{u}} {s : ℝ}
  (hs : H.time (Fin.last H.eventCount) < s)
  (E : MetricCutCapEvent (H.stage (Fin.last H.eventCount)) Q
    (H.time (Fin.last H.eventCount)) s)
  (hinit : E.incoming.flow.base.metric (H.time (Fin.last H.eventCount)) =
    H.initialMetric (Fin.last H.eventCount))

theorem appendEvent_event_castSucc_heq (j : Fin H.eventCount) :
    HEq ((H.appendEvent hs E hinit).event j.castSucc) (H.event j) := by
  rw [H.appendEvent_event_apply, H.extendEventFamily_castSucc]
  exact MetricCutCapEvent.heq_transport _ _ _ _ _

theorem appendEvent_event_last_heq :
    HEq ((H.appendEvent hs E hinit).event (Fin.last H.eventCount)) E := by
  rw [H.appendEvent_event_last]
  exact MetricCutCapEvent.heq_transport _ _ _ _ _

theorem appendEvent_event_castSucc_samePresentation (j : Fin H.eventCount) :
    ((H.appendEvent hs E hinit).event j.castSucc).SamePresentation (H.event j) := by
  apply MetricCutCapEvent.SamePresentation.of_heq_of_eq
    (H.appendEvent_stage_castSucc hs E hinit j.castSucc)
    (H.appendEvent_stage_castSucc hs E hinit j.succ)
    (H.appendEvent_time_castSucc hs E hinit j.castSucc)
    (H.appendEvent_time_castSucc hs E hinit j.succ)
  exact H.appendEvent_event_castSucc_heq hs E hinit j

theorem appendEvent_event_last_samePresentation :
    ((H.appendEvent hs E hinit).event (Fin.last H.eventCount)).SamePresentation E := by
  apply MetricCutCapEvent.SamePresentation.of_heq_of_eq
    (H.appendEvent_stage_castSucc hs E hinit (Fin.last H.eventCount))
    (H.extendStage_last Q E.outputMetric)
    (H.appendEvent_time_castSucc hs E hinit (Fin.last H.eventCount))
    (H.appendEvent_time_last hs E hinit)
  exact H.appendEvent_event_last_heq hs E hinit

theorem appendEvent_isPrefixOf_of_time_eq_horizon
    (htime : H.time (Fin.last H.eventCount) = H.horizon) :
    H.IsPrefixOf (H.appendEvent hs E hinit) := by
  apply H.appendEvent_isPrefixOf hs E hinit (htime ▸ hs)
  intro h
  exact (ne_of_lt h htime).elim

theorem appendEvent_cap_scalar_lower_bound
    {c b B : ℝ}
    (hcap : ∀ j : Fin H.eventCount, H.time j.succ ∈ Ioc c b →
      ∀ x ∈ (H.event j).capRegion, B ≤ metricScalarAt (H.event j).outputMetric x)
    (hE : s ∈ Ioc c b → ∀ x ∈ E.capRegion, B ≤ metricScalarAt E.outputMetric x) :
    ∀ j : Fin (H.appendEvent hs E hinit).eventCount,
      (H.appendEvent hs E hinit).time j.succ ∈ Ioc c b →
      ∀ x ∈ ((H.appendEvent hs E hinit).event j).capRegion,
        B ≤ metricScalarAt ((H.appendEvent hs E hinit).event j).outputMetric x := by
  intro j
  refine Fin.lastCases ?_ (fun k => ?_) j
  · intro ht
    have hcs : s ∈ Ioc c b := by
      change (H.appendEvent hs E hinit).time (Fin.last (H.eventCount + 1)) ∈ Ioc c b at ht
      rwa [H.appendEvent_time_last] at ht
    rw [H.appendEvent_event_last]
    exact cap_scalar_lower_bound_transport _ _ _ _ E (hE hcs)
  · intro ht
    have hck : H.time k.succ ∈ Ioc c b := by
      change (H.appendEvent hs E hinit).time k.succ.castSucc ∈ Ioc c b at ht
      rwa [H.appendEvent_time_castSucc] at ht
    rw [H.appendEvent_event_apply, H.extendEventFamily_castSucc]
    exact cap_scalar_lower_bound_transport _ _ _ _ (H.event k) (hcap k hck)

theorem appendEvent_old_eq_retainedCore
    {c b : ℝ}
    (hOld : ∀ j : Fin H.eventCount, H.time j.succ ∈ Ioc c b →
      (H.event j).old = (H.event j).transition.trace.retainedCore)
    (hE : s ∈ Ioc c b → E.old = E.transition.trace.retainedCore) :
    ∀ j : Fin (H.appendEvent hs E hinit).eventCount,
      (H.appendEvent hs E hinit).time j.succ ∈ Ioc c b →
      ((H.appendEvent hs E hinit).event j).old =
        ((H.appendEvent hs E hinit).event j).transition.trace.retainedCore := by
  intro j
  refine Fin.lastCases ?_ (fun k => ?_) j
  · intro ht
    have hcs : s ∈ Ioc c b := by
      change (H.appendEvent hs E hinit).time (Fin.last (H.eventCount + 1)) ∈ Ioc c b at ht
      rwa [H.appendEvent_time_last] at ht
    rw [H.appendEvent_event_last]
    exact old_eq_retainedCore_transport _ _ _ _ E (hE hcs)
  · intro ht
    have hck : H.time k.succ ∈ Ioc c b := by
      change (H.appendEvent hs E hinit).time k.succ.castSucc ∈ Ioc c b at ht
      rwa [H.appendEvent_time_castSucc] at ht
    rw [H.appendEvent_event_apply, H.extendEventFamily_castSucc]
    exact old_eq_retainedCore_transport _ _ _ _ (H.event k) (hOld k hck)

end ObservedHistory

namespace RetainedCoreHistory

variable (H : RetainedCoreHistory.{u})
  {Q : OrientedThreeStage.{u}} {s : ℝ}
  (E : MetricCutCapEvent (H.stage (Fin.last H.eventCount)) Q
    (H.time (Fin.last H.eventCount)) s)
  (hOld : E.old = E.transition.trace.retainedCore)
  (hinit : E.incoming.flow.base.metric (H.time (Fin.last H.eventCount)) =
    H.initialMetric (Fin.last H.eventCount))

theorem appendMetricCutCapEvent_isPrefixOf
    (htime : H.time (Fin.last H.eventCount) = H.horizon) :
    H.toHistory.IsPrefixOf
      (H.appendEvent E.incoming.lt (E.toRetainedCoreEvent hOld) hinit).toHistory :=
  H.appendEvent_isPrefixOf E.incoming.lt (E.toRetainedCoreEvent hOld) hinit
    (htime ▸ E.incoming.lt)
    (H.appendEventCompatible_of_time_eq_horizon (E.toRetainedCoreEvent hOld) htime)

theorem appendMetricCutCapEvent_cap_scalar_lower_bound
    {c b B : ℝ}
    (hcap : ∀ j : Fin H.eventCount, H.time j.succ ∈ Ioc c b →
      ∀ x ∈ (H.toHistory.event j).capRegion,
        B ≤ metricScalarAt (H.toHistory.event j).outputMetric x)
    (hE : s ∈ Ioc c b → ∀ x ∈ E.capRegion, B ≤ metricScalarAt E.outputMetric x) :
    let K := H.appendEvent E.incoming.lt (E.toRetainedCoreEvent hOld) hinit
    ∀ j : Fin K.eventCount, K.time j.succ ∈ Ioc c b →
      ∀ x ∈ (K.toHistory.event j).capRegion,
        B ≤ metricScalarAt (K.toHistory.event j).outputMetric x := by
  intro K
  have h := H.toHistory.appendEvent_cap_scalar_lower_bound E.incoming.lt
    (E.toRetainedCoreEvent hOld).toMetricCutCapEvent hinit hcap hE
  intro j hj
  have hsame := H.appendEvent_toHistory_samePresentation E.incoming.lt
    (E.toRetainedCoreEvent hOld) hinit
  exact ((hsame.event_eq j).cap_scalar_lower_iff B).mpr (h _ hj)

theorem appendMetricCutCapEvent_old_eq_retainedCore :
    let K := H.appendEvent E.incoming.lt (E.toRetainedCoreEvent hOld) hinit
    ∀ j : Fin K.eventCount,
      (K.toHistory.event j).old = (K.toHistory.event j).transition.trace.retainedCore := by
  intro K j
  rfl

theorem exists_extension_after_metricCutCapEvent_preserving_cap_scalar_lower_bound
    (htime : H.time (Fin.last H.eventCount) = H.horizon) {c b B : ℝ}
    (hcap : ∀ j : Fin H.eventCount, H.time j.succ ∈ Ioc c b →
      ∀ x ∈ (H.toHistory.event j).capRegion,
        B ≤ metricScalarAt (H.toHistory.event j).outputMetric x)
    (hE : s ∈ Ioc c b → ∀ x ∈ E.capRegion, B ≤ metricScalarAt E.outputMetric x) :
    ∃ K : RetainedCoreHistory.{u},
      (H.appendEvent E.incoming.lt (E.toRetainedCoreEvent hOld) hinit).toHistory.IsPrefixOf
        K.toHistory ∧ H.toHistory.IsPrefixOf K.toHistory ∧
      s < K.horizon ∧ K.eventCount = H.eventCount + 1 ∧
      (∀ j : Fin K.eventCount, K.time j.succ ∈ Ioc c b →
        ∀ x ∈ (K.toHistory.event j).capRegion,
          B ≤ metricScalarAt (K.toHistory.event j).outputMetric x) ∧
      (∀ j : Fin K.eventCount,
        (K.toHistory.event j).old = (K.toHistory.event j).transition.trace.retainedCore) ∧
      ∃ j : Fin K.eventCount, j.val = H.eventCount ∧
        K.stage j.castSucc = H.stage (Fin.last H.eventCount) ∧
        K.time j.castSucc = H.time (Fin.last H.eventCount) ∧
        K.stage j.succ = Q ∧ K.time j.succ = s ∧
        HEq (K.coreEvent j) (E.toRetainedCoreEvent hOld) := by
  let F : RetainedCoreEvent (H.stage (Fin.last H.eventCount)) Q
      (H.time (Fin.last H.eventCount)) s := E.toRetainedCoreEvent hOld
  have hinitF : F.toMetricCutCapEvent.incoming.flow.base.metric
      (H.time (Fin.last H.eventCount)) = H.initialMetric (Fin.last H.eventCount) := hinit
  let J : RetainedCoreHistory.{u} := H.appendEvent E.incoming.lt F hinitF
  have hJs : J.time (Fin.last J.eventCount) = s := H.appendEvent_time_last E.incoming.lt F hinit
  have hJtime : J.time (Fin.last J.eventCount) = J.horizon := hJs
  obtain ⟨T, hsT, S, hS⟩ := exists_closedSlab_of_metric
    (J.stage (Fin.last J.eventCount)) (J.initialMetric (Fin.last J.eventCount))
    (J.time (Fin.last J.eventCount))
  let K : RetainedCoreHistory.{u} := J.extendHorizon T (hJtime ▸ hsT.le) S hS
  have hprefix : J.toHistory.IsPrefixOf K.toHistory :=
    J.extendHorizon_isPrefixOf_of_time_eq_horizon T (hJtime ▸ hsT.le) S hS hJtime
  have hcapK : ∀ j : Fin J.eventCount, J.time j.succ ∈ Ioc c b →
      ∀ x ∈ (J.toHistory.event j).capRegion,
        B ≤ metricScalarAt (J.toHistory.event j).outputMetric x :=
    H.appendMetricCutCapEvent_cap_scalar_lower_bound E hOld hinit hcap hE
  refine ⟨K,hprefix,(H.appendMetricCutCapEvent_isPrefixOf E hOld hinit htime).trans hprefix,
    hJs ▸ hsT,rfl,hcapK,?_,Fin.last H.eventCount,rfl,?_,?_,?_,?_,?_⟩
  · intro j
    rfl
  · exact H.appendEvent_stage_castSucc E.incoming.lt F hinit (Fin.last H.eventCount)
  · exact H.appendEvent_time_castSucc E.incoming.lt F hinit (Fin.last H.eventCount)
  · exact H.appendEvent_stage_last E.incoming.lt F hinit
  · exact H.appendEvent_time_last E.incoming.lt F hinit
  · change HEq ((H.appendEvent E.incoming.lt F hinitF).coreEvent (Fin.last H.eventCount)) F
    rw [H.appendEvent_coreEvent_last]
    unfold extendCoreEventLast
    exact retainedCoreEvent_transport_heq _ _ _ _ F

omit E hOld hinit in
theorem exists_backwardPointTrace_on_time_window
    (i first : Fin H.eventCount) (hle : first.castSucc ≤ i.castSucc)
    (x : (H.toHistory.event i).incoming.terminalRegularOpen) {q Qend Qcap c b : ℝ} {C : ℝ≥0}
    (hq : 0 < q) (hqend : q ≤ Qend) (hendcap : Qend < Qcap)
    (hscalar : metricScalarAt (H.toHistory.event i).terminal.metric x ≤ Qend)
    (hc : c ∈ Ico (H.time first.castSucc) (H.time first.succ))
    (htime : C * (H.time i.succ - c) ≤ Qend⁻¹ - Qcap⁻¹)
    (hib : H.time i.castSucc ≤ b)
    (hderiv : ∀ j : Fin H.eventCount, first.castSucc ≤ j.castSucc → j.castSucc ≤ i.castSucc →
      ∀ y : (H.stage j.castSucc).Carrier, ∀ t ∈ Ioo (H.time j.castSucc) (H.time j.succ),
      q < (H.toHistory.event j).incoming.flow.scalar t y →
      |derivWithin (fun v => (H.toHistory.event j).incoming.flow.scalar v y) (Iic t) t| ≤
        C * (H.toHistory.event j).incoming.flow.scalar t y ^ 2)
    (hcap : ∀ j : Fin H.eventCount, H.time j.succ ∈ Ioc c b →
      ∀ y ∈ (H.toHistory.event j).capRegion,
        Qcap ≤ metricScalarAt (H.toHistory.event j).outputMetric y) :
    ∃ A : BackwardPointTrace H.toHistory first.castSucc i.castSucc hle x.val,
      ∀ (j : Fin H.eventCount) (hf : first.castSucc ≤ j.castSucc)
        (hl : j.castSucc ≤ i.castSucc),
        ∀ t ∈ Ico (H.time j.castSucc) (H.time j.succ), c ≤ t →
          (H.toHistory.event j).incoming.flow.scalar t (A.point j.castSucc hf hl) ≤ Qcap := by
  apply H.toHistory.exists_backwardPointTrace_to_terminal_on_time_window
    i first hle x hq hqend hendcap hscalar hc htime hderiv
  · intro j hf hl
    rfl
  · intro j hf hl boundary z y hpres
    apply hcap j _ y ⟨boundary.val, z, hpres⟩
    exact ⟨hc.2.trans_le (H.time_strictMono.monotone
      (by change first.val + 1 ≤ j.val + 1; exact Nat.succ_le_succ hf)),
      (H.time_strictMono.monotone hl).trans hib⟩

end RetainedCoreHistory

end DifferentialGeometry.RicciFlow.Surgery.Topology

end

noncomputable section
open Set
open scoped Manifold ContDiff
namespace DifferentialGeometry.RicciFlow.Surgery.Topology
universe u

private theorem frame_and_discard_transport
    {P Q P' Q' : OrientedThreeStage.{u}} {a s a' s' : ℝ}
    (hP : P = P') (hQ : Q = Q') (ha : a = a') (hs : s = s')
    (E : MetricCutCapEvent P Q a s)
    (hbfr : E.transition.boundaryFrameReversing)
    (hctrl : E.poincareStandardDiscarded) :
    (MetricCutCapEvent.transport hP hQ ha hs E).transition.boundaryFrameReversing ∧
      (MetricCutCapEvent.transport hP hQ ha hs E).poincareStandardDiscarded := by
  cases hP
  cases hQ
  cases ha
  cases hs
  exact ⟨hbfr, hctrl⟩

theorem RetainedCoreHistory.appendEvent_boundaryFrameReversing_and_poincareStandardDiscarded
    {Q : OrientedThreeStage.{u}} (H : RetainedCoreHistory.{u}) {s : ℝ}
    (hs : H.time (Fin.last H.eventCount) < s)
    (E : RetainedCoreEvent (H.stage (Fin.last H.eventCount)) Q
      (H.time (Fin.last H.eventCount)) s)
    (hinit : E.toMetricCutCapEvent.incoming.flow.base.metric (H.time (Fin.last H.eventCount)) =
      H.initialMetric (Fin.last H.eventCount))
    (hbfr : ∀ i : Fin H.eventCount, (H.coreEvent i).transition.boundaryFrameReversing)
    (hctrl : ∀ i : Fin H.eventCount,
      (H.coreEvent i).toMetricCutCapEvent.poincareStandardDiscarded)
    (hbfrE : E.transition.boundaryFrameReversing)
    (hctrlE : E.toMetricCutCapEvent.poincareStandardDiscarded) :
    ∀ i : Fin (H.appendEvent hs E hinit).eventCount,
      ((H.appendEvent hs E hinit).coreEvent i).transition.boundaryFrameReversing ∧
      ((H.appendEvent hs E hinit).coreEvent i).toMetricCutCapEvent.poincareStandardDiscarded := by
  change ∀ i : Fin (H.eventCount + 1), _
  intro i
  change (H.extendCoreEventFamily E i).toMetricCutCapEvent.transition.boundaryFrameReversing ∧
    (H.extendCoreEventFamily E i).toMetricCutCapEvent.poincareStandardDiscarded
  rw [H.extendCoreEventFamily_toMetricCutCapEvent]
  cases i using Fin.lastCases with
  | cast i =>
    rw [ObservedHistory.extendEventFamily_castSucc]
    exact frame_and_discard_transport _ _ _ _ _ (hbfr i) (hctrl i)
  | last =>
    rw [ObservedHistory.extendEventFamily_last]
    exact frame_and_discard_transport _ _ _ _ _ hbfrE hctrlE

end DifferentialGeometry.RicciFlow.Surgery.Topology

noncomputable section
open Set
open scoped Manifold ContDiff

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

private theorem scalar_time_derivative_bound_transport
    {P Q P' Q' : OrientedThreeStage.{u}} {a s a' s' q C : ℝ}
    (hP : P = P') (hQ : Q = Q') (ha : a = a') (hs : s = s')
    (E : RetainedCoreEvent P Q a s)
    (hbound : ∀ t ∈ Ioo a s, ∀ x : P.Carrier, q < E.incoming.flow.scalar t x →
      |derivWithin (fun v => E.incoming.flow.scalar v x) (Iic t) t| ≤
        C * E.incoming.flow.scalar t x ^ 2) :
    ∀ t ∈ Ioo a' s', ∀ x : P'.Carrier,
      q < (RetainedCoreEvent.transport hP hQ ha hs E).incoming.flow.scalar t x →
      |derivWithin (fun v => (RetainedCoreEvent.transport hP hQ ha hs E).incoming.flow.scalar v x)
        (Iic t) t| ≤ C * (RetainedCoreEvent.transport hP hQ ha hs E).incoming.flow.scalar t x ^ 2 := by
  cases hP
  cases hQ
  cases ha
  cases hs
  exact hbound

theorem RetainedCoreHistory.appendEvent_scalar_time_derivative_bound
    {Q : OrientedThreeStage.{u}} (H : RetainedCoreHistory.{u}) {s : ℝ}
    (hs : H.time (Fin.last H.eventCount) < s)
    (E : RetainedCoreEvent (H.stage (Fin.last H.eventCount)) Q
      (H.time (Fin.last H.eventCount)) s)
    (hinit : E.toMetricCutCapEvent.incoming.flow.base.metric (H.time (Fin.last H.eventCount)) =
      H.initialMetric (Fin.last H.eventCount))
    {q C : ℝ}
    (hbound : ∀ i : Fin H.eventCount, ∀ t ∈ Ioo (H.time i.castSucc) (H.time i.succ),
      ∀ x : (H.stage i.castSucc).Carrier, q < (H.coreEvent i).incoming.flow.scalar t x →
        |derivWithin (fun v => (H.coreEvent i).incoming.flow.scalar v x) (Iic t) t| ≤
          C * (H.coreEvent i).incoming.flow.scalar t x ^ 2)
    (hE : ∀ t ∈ Ioo (H.time (Fin.last H.eventCount)) s,
      ∀ x : (H.stage (Fin.last H.eventCount)).Carrier, q < E.incoming.flow.scalar t x →
        |derivWithin (fun v => E.incoming.flow.scalar v x) (Iic t) t| ≤
          C * E.incoming.flow.scalar t x ^ 2) :
    ∀ i : Fin (H.appendEvent hs E hinit).eventCount,
      ∀ t ∈ Ioo ((H.appendEvent hs E hinit).time i.castSucc) ((H.appendEvent hs E hinit).time i.succ),
      ∀ x : ((H.appendEvent hs E hinit).stage i.castSucc).Carrier,
        q < ((H.appendEvent hs E hinit).coreEvent i).incoming.flow.scalar t x →
        |derivWithin (fun v => ((H.appendEvent hs E hinit).coreEvent i).incoming.flow.scalar v x)
          (Iic t) t| ≤ C * ((H.appendEvent hs E hinit).coreEvent i).incoming.flow.scalar t x ^ 2 := by
  change ∀ i : Fin (H.eventCount + 1), _
  intro i
  cases i using Fin.lastCases with
  | cast i =>
    rw [H.appendEvent_coreEvent_castSucc]
    exact scalar_time_derivative_bound_transport _ _ _ _ _ (hbound i)
  | last =>
    rw [H.appendEvent_coreEvent_last]
    exact scalar_time_derivative_bound_transport _ _ _ _ _ hE

end DifferentialGeometry.RicciFlow.Surgery.Topology

end
end
end HistoryCapPreservationSource

section HistoryMetricEventMetricAlignmentSource

set_option autoImplicit false
noncomputable section

open Set
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Integral.Measure
open scoped ENNReal

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

theorem incoming_metric_heq_of_retainedCoreEvent_heq
    {P Q P' Q' : OrientedThreeStage.{u}} {a s a' s' : ℝ}
    (hP : P = P') (hQ : Q = Q') (ha : a = a') (hs : s = s')
    {E : RetainedCoreEvent P Q a s} {F : RetainedCoreEvent P' Q' a' s'}
    (h : HEq E F) (t : ℝ) :
    HEq (E.incoming.flow.base.metric t) (F.incoming.flow.base.metric t) := by
  cases hP
  cases hQ
  cases ha
  cases hs
  have hEq : E = F := eq_of_heq h
  cases hEq
  exact HEq.rfl

private theorem heq_retainedCoreEvent_outputMetric
    {P Q P' Q' : OrientedThreeStage.{u}} {a s a' s' : ℝ}
    (hP : P = P') (hQ : Q = Q') (ha : a = a') (hs : s = s')
    {E : RetainedCoreEvent P Q a s} {F : RetainedCoreEvent P' Q' a' s'}
    (h : HEq E F) : HEq E.outputMetric F.outputMetric := by
  cases hP
  cases hQ
  cases ha
  cases hs
  have hEq : E = F := eq_of_heq h
  cases hEq
  exact HEq.rfl

namespace RetainedCoreHistory

open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

variable {P : OrientedThreeStage.{u}} {g : P.Metric}

theorem exists_extension_after_metricCutCapEvent_preserving_debit_with_metric_alignment
    (H : RetainedCoreHistory.{u}) (A : InitialIdentification P g H.toHistory)
    (htime : H.time (Fin.last H.eventCount) = H.horizon)
    {Q : OrientedThreeStage.{u}} {s : ℝ}
    (E : MetricCutCapEvent (H.stage (Fin.last H.eventCount)) Q
      (H.time (Fin.last H.eventCount)) s)
    (hOld : E.old = E.transition.trace.retainedCore)
    (hinit : E.incoming.flow.base.metric (H.time (Fin.last H.eventCount)) =
      H.initialMetric (Fin.last H.eventCount))
    (v : ℝ) (F : Set E.incoming.terminalRegularOpen) (hF : IsCompact F)
    (hdebit : riemannianVolumeMeasure ThreeModel Q.Carrier E.outputMetric univ +
      ENNReal.ofReal ((Nat.card E.transition.trace.tubes.Index : ℝ) * v) ≤
      riemannianVolumeMeasure ThreeModel E.incoming.terminalRegularOpen E.terminal.metric F)
    (hcurvature : ∀ b : ℝ, 0 < b →
      (∀ x, InFixedHamiltonIveyRegion E.terminal.metric b x) →
      ∀ x, InFixedHamiltonIveyRegion E.outputMetric b x)
    (hscalar : ∀ B : ℝ, B ≤ 0 →
      (∀ x, B ≤ metricScalarAt E.terminal.metric x) →
      ∀ x, B ≤ metricScalarAt E.outputMetric x) :
    ∃ (K : RetainedCoreHistory.{u}) (B : InitialIdentification P g K.toHistory)
      (i : Fin K.eventCount),
      A.IsPrefixOf B ∧ s < K.horizon ∧ K.eventCount = H.eventCount + 1 ∧
      K.time (Fin.last K.eventCount) = s ∧ K.stage (Fin.last K.eventCount) = Q ∧
      HEq (K.initialMetric (Fin.last K.eventCount)) E.outputMetric ∧
      i.val = H.eventCount ∧
      K.stage i.castSucc = H.stage (Fin.last H.eventCount) ∧
      K.time i.castSucc = H.time (Fin.last H.eventCount) ∧
      K.stage i.succ = Q ∧ K.time i.succ = s ∧
      HEq (K.coreEvent i) (E.toRetainedCoreEvent hOld) ∧
      HEq (K.initialMetric i.castSucc)
        (E.incoming.flow.base.metric (H.time (Fin.last H.eventCount))) ∧
      HEq (K.initialMetric i.succ) E.outputMetric ∧
      ∃ F' : Set (K.coreEvent i).incoming.terminalRegularOpen,
        HEq F' F ∧ IsCompact F' ∧
        riemannianVolumeMeasure ThreeModel (K.stage i.succ).Carrier
            (K.coreEvent i).outputMetric univ +
          ENNReal.ofReal ((Nat.card (K.coreEvent i).transition.trace.tubes.Index : ℝ) * v) ≤
        riemannianVolumeMeasure ThreeModel (K.coreEvent i).incoming.terminalRegularOpen
            (K.coreEvent i).terminal.metric F' ∧
        (∀ b : ℝ, 0 < b →
          (∀ x, InFixedHamiltonIveyRegion (K.coreEvent i).terminal.metric b x) →
          ∀ x, InFixedHamiltonIveyRegion (K.coreEvent i).outputMetric b x) ∧
        (∀ B₀ : ℝ, B₀ ≤ 0 →
          (∀ x, B₀ ≤ metricScalarAt (K.coreEvent i).terminal.metric x) →
          ∀ x, B₀ ≤ metricScalarAt (K.coreEvent i).outputMetric x) := by
  obtain ⟨K, B, hprefix, hhorizon, hcount, hend, hstage, hmetric,
    i, hi, hP, ha, hQ, hs, hE, hdebit'⟩ :=
    H.exists_extension_after_metricCutCapEvent_preserving_debit A htime E hOld hinit
      v F hF hdebit hcurvature hscalar
  refine ⟨K, B, i, hprefix, hhorizon, hcount, hend, hstage, hmetric,
    hi, hP, ha, hQ, hs, hE, ?_, ?_, hdebit'⟩
  · let D := E.toRetainedCoreEvent hOld
    have hsrcKD : HEq
        ((K.coreEvent i).incoming.flow.base.metric (K.time i.castSucc))
        (D.incoming.flow.base.metric (K.time i.castSucc)) :=
      incoming_metric_heq_of_retainedCoreEvent_heq hP hQ ha hs hE _
    have hsrcTime : HEq
        (D.incoming.flow.base.metric (K.time i.castSucc))
        (D.incoming.flow.base.metric (H.time (Fin.last H.eventCount))) :=
      heq_of_eq (congrArg (fun t : ℝ => D.incoming.flow.base.metric t) ha)
    have hsrc' : HEq
        ((K.coreEvent i).incoming.flow.base.metric (K.time i.castSucc))
        (E.incoming.flow.base.metric (H.time (Fin.last H.eventCount))) := by
      exact hsrcKD.trans (hsrcTime.trans HEq.rfl)
    have hsrcK : (K.coreEvent i).incoming.flow.base.metric (K.time i.castSucc) =
        K.initialMetric i.castSucc := K.event_initial i
    exact (heq_of_eq hsrcK.symm).trans hsrc'
  · have hout' : HEq (K.coreEvent i).outputMetric E.outputMetric :=
      heq_retainedCoreEvent_outputMetric hP hQ ha hs hE
    have houtK : (K.coreEvent i).outputMetric = K.initialMetric i.succ :=
      K.event_output i
    exact (heq_of_eq houtK.symm).trans hout'

end RetainedCoreHistory

end DifferentialGeometry.RicciFlow.Surgery.Topology
end
end HistoryMetricEventMetricAlignmentSource

section HistoryStrongNeckSurvivorSlabSource

set_option autoImplicit false

noncomputable section

open Set Filter Bundle
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow.Surgery.Topology.ObservedHistory

universe u

variable (H : ObservedHistory.{u}) (first k : Fin (H.eventCount + 1)) (hle : first ≤ k)

private local instance : SigmaCompactSpace (H.backwardSurvivorDomain first k hle) :=
  isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen ThreeModel (H.backwardSurvivorDomain first k hle).isOpen)

theorem exists_backwardSurvivor_incomingSlab_flow {s : ℝ}
    (G : (H.stage k).IncomingSlab (H.time k) s)
    (hinit : G.flow.base.metric (H.time k) = H.initialMetric k) :
    ∃ gflow : ℝ → SmoothRiemannianMetric ThreeModel (H.backwardSurvivorDomain first k hle),
      (∀ (j : Fin H.eventCount) (hf : first ≤ j.castSucc) (hl : j.succ ≤ k),
        ∀ τ ∈ Icc (H.time j.castSucc) (H.time j.succ),
          gflow τ = H.backwardSurvivorSlabMetric first k hle j hf hl τ) ∧
      (∀ τ ∈ Ico (H.time k) s,
        gflow τ = (G.flow.base.metric τ).restrictOpen (H.backwardSurvivorDomain first k hle)) ∧
      IsSolutionOn ({ base := { metric := gflow } } :
        SolutionOn (I := ThreeModel) (M := H.backwardSurvivorDomain first k hle)
          (RealTimeInterval.closedOpen (H.time first) s
            ((H.time_strictMono.monotone hle).trans_lt G.lt))) := by
  rcases eq_or_lt_of_le hle with he | hlt
  · subst he
    refine ⟨fun τ => (G.flow.base.metric τ).restrictOpen (H.backwardSurvivorDomain first first hle),
      ?_, fun _ _ => rfl, ?_⟩
    · intro j hf hl
      exact absurd (hl.trans hf) (not_le.mpr j.castSucc_lt_succ)
    · exact DifferentialGeometry.CheegerGromovCompactness.isSolutionOn_restrictOpen G.flow
        G.equation _
  obtain ⟨F, hslabs, hstages, hsm, hsol⟩ := H.exists_backwardSurvivor_isSolutionOn first k hlt
  let gR : ℝ → SmoothRiemannianMetric ThreeModel (H.backwardSurvivorDomain first k hlt.le) :=
    fun τ => (G.flow.base.metric τ).restrictOpen (H.backwardSurvivorDomain first k hlt.le)
  have ha : H.time first < H.time k := H.time_strictMono hlt
  have hb : H.time k < s := G.lt
  have hR : ContMDiffOn (𝓘(ℝ, ℝ).prod ThreeModel)
      (ThreeModel.prod 𝓘(ℝ, ThreeSpace →L[ℝ] ThreeSpace →L[ℝ] ℝ)) ∞
      (fun q : ℝ × H.backwardSurvivorDomain first k hlt.le => (⟨q.2, (gR q.1).inner q.2⟩ :
        TotalSpace (ThreeSpace →L[ℝ] ThreeSpace →L[ℝ] ℝ)
          (fun x => TangentSpace ThreeModel x →L[ℝ] TangentSpace ThreeModel x →L[ℝ] ℝ)))
      (Ico (H.time k) s ×ˢ univ) :=
    G.smoothUpTo.restrictOpen_jointContMDiffOn (H.backwardSurvivorDomain first k hlt.le)
  have hpdeL : ∀ τ ∈ Ioo (H.time first) (H.time k), ∀ x : H.backwardSurvivorDomain first k hlt.le,
      ∀ v w : TangentSpace ThreeModel x,
      HasDerivAt (fun σ => (F σ).inner x v w) (-2 * ricciTensor (F τ) x v w) τ := by
    intro τ hτ x v w
    have hd := (hsol.equation ⟨τ, hτ⟩ x v w).hasDerivAt (Icc_mem_nhds hτ.1 hτ.2)
    change HasDerivAt (fun σ => (F σ).inner x v w) (-2 * metricRicciAt (F τ) x (vec2 v w)) τ at hd
    erw [metricRicciAt_apply_eq_ricciTensor (F τ) x v w] at hd
    exact hd
  have hpdeR : ∀ τ ∈ Ioo (H.time k) s, ∀ x : H.backwardSurvivorDomain first k hlt.le,
      ∀ v w : TangentSpace ThreeModel x,
      HasDerivAt (fun σ => (gR σ).inner x v w) (-2 * ricciTensor (gR τ) x v w) τ := by
    intro τ hτ x v w
    have hd := (G.equation.equation ⟨τ, hτ⟩ x.val v w).hasDerivAt (Ico_mem_nhds hτ.1 hτ.2)
    change HasDerivAt (fun σ => (G.flow.base.metric σ).inner x.val v w)
      (-2 * metricRicciAt (G.flow.base.metric τ) x.val (vec2 v w)) τ at hd
    erw [metricRicciAt_apply_eq_ricciTensor (G.flow.base.metric τ) x.val v w] at hd
    dsimp only [gR]
    rw [Geometry.Curvature.ricciTensor_restrictOpen]
    simpa only [SmoothRiemannianMetric.restrictOpen_inner, mfderiv_subtype_val_apply] using hd
  have hmatch : F (H.time k) = gR (H.time k) := by
    rw [hstages k hlt.le le_rfl, H.backwardSurvivorInitialMetric_last]
    dsimp only [gR]
    rw [hinit]
  let gflow : ℝ → SmoothRiemannianMetric ThreeModel (H.backwardSurvivorDomain first k hlt.le) :=
    fun τ => if τ ≤ H.time k then F τ else gR τ
  have hseam : ∀ b' : ℝ, (hb'1 : H.time k < b') → b' < s →
      IsSolutionOn ({ base := { metric := gflow } } :
        SolutionOn (I := ThreeModel) (M := H.backwardSurvivorDomain first k hlt.le)
          (RealTimeInterval.closed (H.time first) b' (ha.trans hb'1).le)) := by
    intro b' hb'1 hb'2
    exact isSolutionOn_ite_of_ricciFlow F gR ha hb'1 hsm
      (hR.mono (prod_mono (Icc_subset_Ico_right hb'2) subset_rfl)) hpdeL
      (fun τ hτ => hpdeR τ ⟨hτ.1, hτ.2.trans hb'2⟩) hmatch
  refine ⟨gflow, ?_, ?_, ?_⟩
  · intro j hf hl τ hτ
    have hτk : τ ≤ H.time k := hτ.2.trans (H.time_strictMono.monotone hl)
    simp only [gflow, ite_eq_left hτk]
    exact hslabs j hf hl τ hτ
  · intro τ hτ
    by_cases hc : τ ≤ H.time k
    · have he : τ = H.time k := le_antisymm hc hτ.1
      subst he
      simp only [gflow, ite_eq_left le_rfl]
      exact hmatch
    · simp only [gflow, ite_eq_right hc]
      rfl
  · apply isSolutionOn_of_local_time_restrictions
      ({ base := { metric := gflow } } : SolutionOn (I := ThreeModel)
        (M := H.backwardSurvivorDomain first k hlt.le)
        (RealTimeInterval.closedOpen (H.time first) s
          ((H.time_strictMono.monotone hle).trans_lt G.lt)))
    intro t ht
    obtain ⟨b', htb', hb's⟩ : ∃ b', max t (H.time k) < b' ∧ b' < s :=
      exists_between (max_lt ht.2 hb)
    have ht_lt : t < b' := (le_max_left _ _).trans_lt htb'
    have hk_lt : H.time k < b' := (le_max_right _ _).trans_lt htb'
    have hfirstb' : H.time first < b' := lt_of_le_of_lt ht.1 ht_lt
    refine ⟨Iio b', isOpen_Iio, ht_lt,
      RealTimeInterval.closedOpen (H.time first) b' hfirstb', ?_, ?_, ?_⟩
    · intro τ hτ
      exact ⟨hτ.1.1, hτ.2⟩
    · intro τ hτ
      exact ⟨hτ.1.1, hτ.2⟩
    · exact isSolutionOn_timeRestrict
        (S := ({ base := { metric := gflow } } : SolutionOn (I := ThreeModel)
          (M := H.backwardSurvivorDomain first k hlt.le)
          (RealTimeInterval.closed (H.time first) b' (ha.trans hk_lt).le)))
        (D' := RealTimeInterval.closedOpen (H.time first) b' hfirstb')
        (hseam b' hk_lt hb's)
        (fun τ hτ => ⟨hτ.1, hτ.2.le⟩) subset_rfl

end DifferentialGeometry.RicciFlow.Surgery.Topology.ObservedHistory

end
end HistoryStrongNeckSurvivorSlabSource

section HistorySurvivorFirstLossIncomingSource

noncomputable section
open Set Filter Manifold
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff NNReal Topology

namespace DifferentialGeometry.RicciFlow.Surgery.Topology.ObservedHistory

universe u v
variable (H : ObservedHistory.{u}) (first last : Fin (H.eventCount + 1)) (hle : first ≤ last)
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Y : Type*} [TopologicalSpace Y] {I : ModelWithCorners ℝ E Y} [I.Boundaryless]
  {X : Type v} [TopologicalSpace X] [ChartedSpace Y X] [IsManifold I ∞ X]

theorem exists_first_event_incoming_chart_of_frequently_scalar_le_after_survival
    (J : X → (H.stage first).Carrier) (hJ : IsSmoothEmbedding I ThreeModel ∞ J)
    (next : Fin (H.eventCount + 1)) (hnext : first ≤ next)
    (hsurvived : range J ⊆ range (H.backwardSurvivorMap first next hnext first le_rfl hnext))
    {q : ℝ} {C : ℝ≥0} (hq : 0 < q)
    (hderiv : ∀ j : Fin H.eventCount, next ≤ j.castSucc → j.succ ≤ last →
      ∀ x : (H.stage j.castSucc).Carrier, ∀ t ∈ Ioo (H.time j.castSucc) (H.time j.succ),
        q < (H.event j).incoming.flow.scalar t x →
        |derivWithin (fun v => (H.event j).incoming.flow.scalar v x) (Iic t) t| ≤
          C * (H.event j).incoming.flow.scalar t x ^ 2)
    (hscalar : ∀ (j : Fin H.eventCount) (hf : first ≤ j.castSucc), next ≤ j.castSucc → j.succ ≤ last →
      ∀ (x : (H.stage j.castSucc).Carrier) (A : BackwardPointTrace H first j.castSucc hf x),
        A.point first le_rfl hf ∈ range J →
        ∃ B : ℝ, ∃ᶠ t in 𝓝[<] H.time j.succ, (H.event j).incoming.flow.scalar t x ≤ B)
    (hnot : ¬ range J ⊆ range (H.backwardSurvivorMap first last hle first le_rfl hle)) :
    ∃ (i : Fin H.eventCount) (hf : first ≤ i.castSucc), next ≤ i.castSucc ∧ i.succ ≤ last ∧
      (∀ (k : Fin (H.eventCount + 1)) (hk : first ≤ k), k ≤ i.castSucc →
        range J ⊆ range (H.backwardSurvivorMap first k hk first le_rfl hk)) ∧
      ∃ Ξ : X → H.backwardSurvivorTerminalFace first i hf,
        IsSmoothEmbedding I ThreeModel ∞ Ξ ∧
        (∀ x, H.backwardSurvivorMap first i.castSucc hf first le_rfl hf (Ξ x).val = J x) ∧
        ∃ x : X, ∀ y : (H.stage i.succ).Carrier,
          ¬ (H.event i).RegularCrossing
            (H.backwardSurvivorTerminalFaceMap first i hf (Ξ x)).val y := by
  obtain ⟨i, hf, hl, hpast, Φ, hΦ, hbirth, x, hx⟩ :=
    H.exists_first_event_without_regularCrossing first last hle J hJ hnot
  have hnexti : next ≤ i.castSucc := le_of_not_gt fun hi => by
    have hinext : i.succ ≤ next := hi
    obtain ⟨z, hz⟩ := hsurvived (mem_range_self x)
    let A : BackwardPointTrace H first next hnext z.val := Classical.choice z.property
    let B : BackwardPointTrace H first i.castSucc hf (Φ x).val := Classical.choice (Φ x).property
    have hfirst : A.point first le_rfl hnext = B.point first le_rfl hf :=
      (H.backwardSurvivorMap_eq_point first next hnext first le_rfl hnext z A).symm.trans
        (hz.trans ((hbirth x).symm.trans
          (H.backwardSurvivorMap_eq_point first i.castSucc hf first le_rfl hf (Φ x) B)))
    have hpoint : A.point i.castSucc hf (i.castSucc_lt_succ.le.trans hinext) = (Φ x).val :=
      (A.restrictLast hf (i.castSucc_lt_succ.le.trans hinext)).endpoint_eq_of_point_first_eq B hfirst
    have hcross := A.crossing i hf hinext
    rw [hpoint] at hcross
    exact hx _ hcross
  have hterminal (z : X) : (Φ z).val ∈ (H.event i).incoming.terminalRegularRegion := by
    let A : BackwardPointTrace H first i.castSucc hf (Φ z).val := Classical.choice (Φ z).property
    have hA : A.point first le_rfl hf ∈ range J := by
      rw [← H.backwardSurvivorMap_eq_point first i.castSucc hf first le_rfl hf (Φ z) A,
        hbirth]
      exact mem_range_self z
    obtain ⟨B, hB⟩ := hscalar i hf hnexti hl (Φ z).val A hA
    exact (H.event i).incoming.mem_terminalRegularRegion_of_frequently_scalar_le
      hq (hderiv i hnexti hl) hB
  let Ξ : X → H.backwardSurvivorTerminalFace first i hf := fun z => ⟨Φ z, hterminal z⟩
  have hΞ : IsSmoothEmbedding I ThreeModel ∞ Ξ :=
    DifferentialGeometry.Topology.Manifold.isSmoothEmbedding_intoOpen I ThreeModel
      (H.backwardSurvivorTerminalFace first i hf) Ξ hΦ
  exact ⟨i, hf, hnexti, hl, hpast, Ξ, hΞ, hbirth, x, hx⟩

theorem exists_first_event_incoming_chart_of_frequently_scalar_le
    (J : X → (H.stage first).Carrier) (hJ : IsSmoothEmbedding I ThreeModel ∞ J)
    {q : ℝ} {C : ℝ≥0} (hq : 0 < q)
    (hderiv : ∀ j : Fin H.eventCount, first ≤ j.castSucc → j.succ ≤ last →
      ∀ x : (H.stage j.castSucc).Carrier, ∀ t ∈ Ioo (H.time j.castSucc) (H.time j.succ),
        q < (H.event j).incoming.flow.scalar t x →
        |derivWithin (fun v => (H.event j).incoming.flow.scalar v x) (Iic t) t| ≤
          C * (H.event j).incoming.flow.scalar t x ^ 2)
    (hscalar : ∀ (j : Fin H.eventCount) (hf : first ≤ j.castSucc), j.succ ≤ last →
      ∀ (x : (H.stage j.castSucc).Carrier) (A : BackwardPointTrace H first j.castSucc hf x),
        A.point first le_rfl hf ∈ range J →
        ∃ B : ℝ, ∃ᶠ t in 𝓝[<] H.time j.succ, (H.event j).incoming.flow.scalar t x ≤ B)
    (hnot : ¬ range J ⊆ range (H.backwardSurvivorMap first last hle first le_rfl hle)) :
    ∃ (i : Fin H.eventCount) (hf : first ≤ i.castSucc), i.succ ≤ last ∧
      (∀ (k : Fin (H.eventCount + 1)) (hk : first ≤ k), k ≤ i.castSucc →
        range J ⊆ range (H.backwardSurvivorMap first k hk first le_rfl hk)) ∧
      ∃ Ξ : X → H.backwardSurvivorTerminalFace first i hf,
        IsSmoothEmbedding I ThreeModel ∞ Ξ ∧
        (∀ x, H.backwardSurvivorMap first i.castSucc hf first le_rfl hf (Ξ x).val = J x) ∧
        ∃ x : X, ∀ y : (H.stage i.succ).Carrier,
          ¬ (H.event i).RegularCrossing
            (H.backwardSurvivorTerminalFaceMap first i hf (Ξ x)).val y := by
  have hself : range J ⊆ range (H.backwardSurvivorMap first first le_rfl first le_rfl le_rfl) := by
    rintro _ ⟨x, rfl⟩
    let z : H.backwardSurvivorDomain first first le_rfl :=
      ⟨J x, ⟨BackwardPointTrace.singleton H first (J x)⟩⟩
    exact ⟨z, H.backwardSurvivorMap_last first first le_rfl z⟩
  obtain ⟨i, hf, _, hl, hrest⟩ :=
    H.exists_first_event_incoming_chart_of_frequently_scalar_le_after_survival first last hle J hJ
      first le_rfl hself hq hderiv (fun j hf _ hl => hscalar j hf hl) hnot
  exact ⟨i, hf, hl, hrest⟩

theorem exists_first_event_incoming_chart_of_scalar_bound_at_later_time
    (J : X → (H.stage first).Carrier) (hJ : IsSmoothEmbedding I ThreeModel ∞ J)
    (next : Fin H.eventCount) (hnext : first ≤ next.castSucc)
    (hsurvived : range J ⊆ range
      (H.backwardSurvivorMap first next.castSucc hnext first le_rfl hnext))
    {q Q τ : ℝ} {C : ℝ≥0} (hq : 0 < q) (hqQ : q ≤ Q)
    (hτ : τ ∈ Ico (H.time next.castSucc) (H.time next.succ))
    (hscalar : ∀ (x : (H.stage next.castSucc).Carrier)
      (A : BackwardPointTrace H first next.castSucc hnext x),
      A.point first le_rfl hnext ∈ range J → (H.event next).incoming.flow.scalar τ x ≤ Q)
    (hderiv : ∀ j : Fin H.eventCount, next.castSucc ≤ j.castSucc → j.succ ≤ last →
      ∀ x : (H.stage j.castSucc).Carrier, ∀ t ∈ Ioo (H.time j.castSucc) (H.time j.succ),
        q < (H.event j).incoming.flow.scalar t x →
        |derivWithin (fun v => (H.event j).incoming.flow.scalar v x) (Iic t) t| ≤
          C * (H.event j).incoming.flow.scalar t x ^ 2)
    (htime : 2 * C * (H.time last - τ) * Q ≤ 1)
    (hnot : ¬ range J ⊆ range (H.backwardSurvivorMap first last hle first le_rfl hle)) :
    ∃ (i : Fin H.eventCount) (hf : first ≤ i.castSucc), next.castSucc ≤ i.castSucc ∧ i.succ ≤ last ∧
      (∀ (k : Fin (H.eventCount + 1)) (hk : first ≤ k), k ≤ i.castSucc →
        range J ⊆ range (H.backwardSurvivorMap first k hk first le_rfl hk)) ∧
      ∃ Ξ : X → H.backwardSurvivorTerminalFace first i hf,
        IsSmoothEmbedding I ThreeModel ∞ Ξ ∧
        (∀ x, H.backwardSurvivorMap first i.castSucc hf first le_rfl hf (Ξ x).val = J x) ∧
        ∃ x : X, ∀ y : (H.stage i.succ).Carrier,
          ¬ (H.event i).RegularCrossing
            (H.backwardSurvivorTerminalFaceMap first i hf (Ξ x)).val y := by
  apply H.exists_first_event_incoming_chart_of_frequently_scalar_le_after_survival
    first last hle J hJ next.castSucc hnext hsurvived hq hderiv ?_ hnot
  intro j hf hnj hl x A hx
  have hj : next ≤ j := Fin.castSucc_le_castSucc_iff.mp hnj
  have htauj : τ < H.time j.succ := hτ.2.trans_le
    (H.time_strictMono.monotone (Fin.succ_le_succ_iff.mpr hj))
  have hAτ : (H.event next).incoming.flow.scalar τ (A.point next.castSucc hnext hnj) ≤ Q :=
    hscalar _ (A.restrictLast hnext hnj) hx
  refine ⟨2 * Q, Filter.Eventually.frequently ?_⟩
  filter_upwards [Ioo_mem_nhdsLT htauj, Ioo_mem_nhdsLT (H.event j).incoming.lt] with t htτ ht
  have hb := A.scalar_le_two_mul_of_earlier_scalar_le_at_time hq next j hnext hj le_rfl
    (fun k hk hkj => hderiv k hk
      ((Fin.succ_le_succ_iff.mpr (Fin.castSucc_le_castSucc_iff.mp hkj)).trans hl) _)
    hτ ⟨ht.1.le, ht.2⟩ htτ.1.le hqQ hAτ ?_
  · simpa only [A.endpoint_eq] using hb
  have hQ : 0 < Q := hq.trans_le hqQ
  exact (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left
      (sub_le_sub_right (ht.2.le.trans (H.time_strictMono.monotone hl)) τ)
      (by positivity : 0 ≤ 2 * (C : ℝ))) hQ.le).trans htime

theorem exists_first_event_incoming_chart_of_scalar_bound_at_time
    (first : Fin H.eventCount) (last : Fin (H.eventCount + 1)) (hle : first.castSucc ≤ last)
    (J : X → (H.stage first.castSucc).Carrier) (hJ : IsSmoothEmbedding I ThreeModel ∞ J)
    {q Q τ : ℝ} {C : ℝ≥0} (hq : 0 < q) (hqQ : q ≤ Q)
    (hτ : τ ∈ Ico (H.time first.castSucc) (H.time first.succ))
    (hscalar : ∀ x, (H.event first).incoming.flow.scalar τ (J x) ≤ Q)
    (hderiv : ∀ j : Fin H.eventCount, first.castSucc ≤ j.castSucc → j.succ ≤ last →
      ∀ x : (H.stage j.castSucc).Carrier, ∀ t ∈ Ioo (H.time j.castSucc) (H.time j.succ),
        q < (H.event j).incoming.flow.scalar t x →
        |derivWithin (fun v => (H.event j).incoming.flow.scalar v x) (Iic t) t| ≤
          C * (H.event j).incoming.flow.scalar t x ^ 2)
    (htime : 2 * C * (H.time last - τ) * Q ≤ 1)
    (hnot : ¬ range J ⊆ range
      (H.backwardSurvivorMap first.castSucc last hle first.castSucc le_rfl hle)) :
    ∃ (i : Fin H.eventCount) (hf : first.castSucc ≤ i.castSucc), i.succ ≤ last ∧
      (∀ (k : Fin (H.eventCount + 1)) (hk : first.castSucc ≤ k), k ≤ i.castSucc →
        range J ⊆ range (H.backwardSurvivorMap first.castSucc k hk first.castSucc le_rfl hk)) ∧
      ∃ Ξ : X → H.backwardSurvivorTerminalFace first.castSucc i hf,
        IsSmoothEmbedding I ThreeModel ∞ Ξ ∧
        (∀ x, H.backwardSurvivorMap first.castSucc i.castSucc hf first.castSucc le_rfl hf
          (Ξ x).val = J x) ∧
        ∃ x : X, ∀ y : (H.stage i.succ).Carrier,
          ¬ (H.event i).RegularCrossing
            (H.backwardSurvivorTerminalFaceMap first.castSucc i hf (Ξ x)).val y := by
  have hself : range J ⊆ range
      (H.backwardSurvivorMap first.castSucc first.castSucc le_rfl first.castSucc le_rfl le_rfl) := by
    rintro _ ⟨x, rfl⟩
    let z : H.backwardSurvivorDomain first.castSucc first.castSucc le_rfl :=
      ⟨J x, ⟨BackwardPointTrace.singleton H first.castSucc (J x)⟩⟩
    exact ⟨z, H.backwardSurvivorMap_last first.castSucc first.castSucc le_rfl z⟩
  obtain ⟨i, hf, _, hl, hrest⟩ :=
    H.exists_first_event_incoming_chart_of_scalar_bound_at_later_time first.castSucc last hle
      J hJ first le_rfl hself hq hqQ hτ (by
        intro x A hx
        rw [A.endpoint_eq] at hx
        obtain ⟨z, rfl⟩ := hx
        exact hscalar z) hderiv htime hnot
  exact ⟨i, hf, hl, hrest⟩

theorem exists_first_event_incoming_chart_of_initial_scalar_bound
    (J : X → (H.stage first).Carrier) (hJ : IsSmoothEmbedding I ThreeModel ∞ J)
    {q Q : ℝ} {C : ℝ≥0} (hq : 0 < q) (hqQ : q ≤ Q)
    (hscalar : ∀ x, metricScalarAt (H.initialMetric first) (J x) ≤ Q)
    (hderiv : ∀ j : Fin H.eventCount, first ≤ j.castSucc → j.succ ≤ last →
      ∀ x : (H.stage j.castSucc).Carrier, ∀ t ∈ Ioo (H.time j.castSucc) (H.time j.succ),
        q < (H.event j).incoming.flow.scalar t x →
        |derivWithin (fun v => (H.event j).incoming.flow.scalar v x) (Iic t) t| ≤
          C * (H.event j).incoming.flow.scalar t x ^ 2)
    (htime : 8 * C * (H.time last - H.time first) * Q ≤ 1)
    (hnot : ¬ range J ⊆ range (H.backwardSurvivorMap first last hle first le_rfl hle)) :
    ∃ (i : Fin H.eventCount) (hf : first ≤ i.castSucc), i.succ ≤ last ∧
      (∀ (k : Fin (H.eventCount + 1)) (hk : first ≤ k), k ≤ i.castSucc →
        range J ⊆ range (H.backwardSurvivorMap first k hk first le_rfl hk)) ∧
      ∃ Ξ : X → H.backwardSurvivorTerminalFace first i hf,
        IsSmoothEmbedding I ThreeModel ∞ Ξ ∧
        (∀ x, H.backwardSurvivorMap first i.castSucc hf first le_rfl hf (Ξ x).val = J x) ∧
        ∃ x : X, ∀ y : (H.stage i.succ).Carrier,
          ¬ (H.event i).RegularCrossing
            (H.backwardSurvivorTerminalFaceMap first i hf (Ξ x)).val y := by
  apply H.exists_first_event_incoming_chart_of_frequently_scalar_le
    first last hle J hJ hq hderiv ?_ hnot
  intro j hf hl x A hx
  obtain ⟨z, hz⟩ := hx
  refine ⟨2 * Q, ?_⟩
  apply Filter.Eventually.frequently
  filter_upwards [Ioo_mem_nhdsLT (H.event j).incoming.lt] with t ht
  apply A.scalar_incoming_le_two_mul_initial_of_time_sub_le
    (H.event j).incoming (H.event_initial j) x hq hqQ
    (fun k hk hkj => hderiv k hk (hkj.trans (j.castSucc_lt_succ.le.trans hl)) _)
    (hderiv j hf hl x) ?_ ⟨ht.1.le,ht.2⟩ ?_
  · rw [← hz]
    exact hscalar z
  · have hQ : 0 < Q := hq.trans_le hqQ
    have hdt : t - H.time first ≤ H.time last - H.time first :=
      sub_le_sub_right (ht.2.le.trans (H.time_strictMono.monotone hl)) _
    have hnonneg : 0 ≤ (C : ℝ) * Q := mul_nonneg C.coe_nonneg hQ.le
    have ht0 : 0 ≤ H.time last - H.time first := sub_nonneg.mpr (H.time_strictMono.monotone hle)
    nlinarith [mul_le_mul_of_nonneg_right hdt hnonneg, mul_nonneg hnonneg ht0]

end DifferentialGeometry.RicciFlow.Surgery.Topology.ObservedHistory
end
end HistorySurvivorFirstLossIncomingSource

