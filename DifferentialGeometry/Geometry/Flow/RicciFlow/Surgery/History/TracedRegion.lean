module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.HistoryParabolicBall
import all Mathlib.Geometry.Manifold.LocalDiffeomorph

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open scoped ContDiff NNReal

namespace DifferentialGeometry.RicciFlow.Surgery.History
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

namespace BackwardPointTrace
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

variable {H : EventData.ObservedHistory.{u}} {a t : Icc (0 : ℝ) H.horizon} {hat : a ≤ t}
    {p : (H.stageAt t).Carrier}

def _root_.DifferentialGeometry.RicciFlow.Surgery.Topology.BackwardPointTrace.isRmBoundedBy (A : Surgery.Topology.BackwardPointTrace H (H.activeStage a) (H.activeStage t)
    (H.activeStage_mono hat) p) (K : ℝ) : Prop :=
  (∀ (s : Icc (0 : ℝ) H.horizon) (has : a ≤ s) (hst : s ≤ t),
    normSq0S (H.stageMetric (H.activeStage s) s)
      (A.point (H.activeStage s) (H.activeStage_mono has) (H.activeStage_mono hst)) 4
      (metricRm04At (H.stageMetric (H.activeStage s) s)
        (A.point (H.activeStage s) (H.activeStage_mono has) (H.activeStage_mono hst))) ≤
      K ^ 2) ∧
  ∀ (i : Fin H.eventCount) (hf : H.activeStage a ≤ i.castSucc) (hl : i.succ ≤ H.activeStage t),
    let x : (H.event i).incoming.terminalRegularOpen :=
      ⟨A.point i.castSucc hf (i.castSucc_lt_succ.le.trans hl),
        (A.crossing i hf hl).mem_terminalRegularRegion (H.event i)⟩
    normSq0S (H.event i).terminal.metric x 4 (metricRm04At (H.event i).terminal.metric x) ≤
      K ^ 2

private theorem _root_.DifferentialGeometry.RicciFlow.Surgery.Topology.BackwardPointTrace.pow_four_mul_le_one_iff {r N : ℝ} (hr : 0 < r) :
    r ^ 4 * N ≤ 1 ↔ N ≤ ((r ^ 2)⁻¹) ^ 2 := by
  have h4 : 0 < r ^ 4 := by positivity
  have hK : ((r ^ 2)⁻¹) ^ 2 = 1 / r ^ 4 := by
    rw [inv_pow, ← pow_mul, one_div]
  rw [hK, le_div_iff₀ h4, mul_comm]

theorem _root_.DifferentialGeometry.RicciFlow.Surgery.Topology.BackwardPointTrace.isRmControlled_iff_isRmBoundedBy
    (A : Surgery.Topology.BackwardPointTrace H (H.activeStage a) (H.activeStage t) (H.activeStage_mono hat) p)
    {r : ℝ} (hr : 0 < r) :
    A.isRmControlled (hat := hat) r ↔ A.isRmBoundedBy (hat := hat) (r ^ 2)⁻¹ := by
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨fun s has hst => (Surgery.Topology.BackwardPointTrace.pow_four_mul_le_one_iff hr).1 (h1 s has hst),
      fun i hf hl => (Surgery.Topology.BackwardPointTrace.pow_four_mul_le_one_iff hr).1 (h2 i hf hl)⟩
  · rintro ⟨h1, h2⟩
    exact ⟨fun s has hst => (Surgery.Topology.BackwardPointTrace.pow_four_mul_le_one_iff hr).2 (h1 s has hst),
      fun i hf hl => (Surgery.Topology.BackwardPointTrace.pow_four_mul_le_one_iff hr).2 (h2 i hf hl)⟩

theorem _root_.DifferentialGeometry.RicciFlow.Surgery.Topology.BackwardPointTrace.isRmBoundedBy.mono
    {A : Surgery.Topology.BackwardPointTrace H (H.activeStage a) (H.activeStage t) (H.activeStage_mono hat) p}
    {K K' : ℝ} (hA : A.isRmBoundedBy (hat := hat) K) (hK : 0 ≤ K) (hKK' : K ≤ K') :
    A.isRmBoundedBy (hat := hat) K' := by
  have hpow := pow_le_pow_left₀ hK hKK' 2
  exact ⟨fun s has hst => (hA.1 s has hst).trans hpow, fun i hf hl => (hA.2 i hf hl).trans hpow⟩

theorem _root_.DifferentialGeometry.RicciFlow.Surgery.Topology.BackwardPointTrace.isRmBoundedBy.restrictFirst
    (A : Surgery.Topology.BackwardPointTrace H (H.activeStage a) (H.activeStage t) (H.activeStage_mono hat) p)
    {K : ℝ} (hA : A.isRmBoundedBy (hat := hat) K)
    {b : Icc (0 : ℝ) H.horizon} (hab : a ≤ b) (hbt : b ≤ t) :
    (A.restrictFirst (H.activeStage_mono hab) (H.activeStage_mono hbt)).isRmBoundedBy
      (hat := hbt) K :=
  ⟨fun s hbs hst => hA.1 s (hab.trans hbs) hst,
    fun i hf hl => hA.2 i ((H.activeStage_mono hab).trans hf) hl⟩

end BackwardPointTrace

namespace ObservedHistory
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

variable (H : EventData.ObservedHistory.{u})

def _root_.DifferentialGeometry.RicciFlow.EventData.ObservedHistory.isTracedRegion (t : Icc (0 : ℝ) H.horizon) (p : (H.stageAt t).Carrier) (ρ τ K : ℝ) :
    Prop :=
  0 < ρ ∧ 0 < τ ∧ ∃ (a : Icc (0 : ℝ) H.horizon) (hat : a ≤ t), (a : ℝ) = (t : ℝ) - τ ∧
    ∀ x ∈ riemannianBallOf (H.stageMetric (H.activeStage t) t) p ρ,
      ∃ A : Surgery.Topology.BackwardPointTrace H (H.activeStage a) (H.activeStage t) (H.activeStage_mono hat) x,
        A.isRmBoundedBy (hat := hat) K

variable {H}

theorem _root_.DifferentialGeometry.RicciFlow.EventData.ObservedHistory.isTracedRegion.depth_pos {t : Icc (0 : ℝ) H.horizon} {p : (H.stageAt t).Carrier}
    {ρ τ K : ℝ} (h : H.isTracedRegion t p ρ τ K) : 0 < τ :=
  h.2.1

theorem _root_.DifferentialGeometry.RicciFlow.EventData.ObservedHistory.isTracedRegion.depth_le_time {t : Icc (0 : ℝ) H.horizon} {p : (H.stageAt t).Carrier}
    {ρ τ K : ℝ} (h : H.isTracedRegion t p ρ τ K) : τ ≤ (t : ℝ) := by
  obtain ⟨_, _, a, _, heq, _⟩ := h
  have := a.property.1
  rw [heq] at this
  linarith

theorem _root_.DifferentialGeometry.RicciFlow.EventData.ObservedHistory.isParabolicallyRmControlledBall_iff_isTracedRegion (t : Icc (0 : ℝ) H.horizon)
    (p : (H.stageAt t).Carrier) (r : ℝ) :
    H.isParabolicallyRmControlledBall t p r ↔ H.isTracedRegion t p r (r ^ 2) (r ^ 2)⁻¹ := by
  constructor
  · rintro ⟨hr, a, hat, ha, htr⟩
    refine ⟨hr, by positivity, a, hat, ha, fun x hx => ?_⟩
    obtain ⟨A, hA⟩ := htr x hx
    exact ⟨A, (A.isRmControlled_iff_isRmBoundedBy hr).1 hA⟩
  · rintro ⟨hr, -, a, hat, ha, htr⟩
    refine ⟨hr, a, hat, ha, fun x hx => ?_⟩
    obtain ⟨A, hA⟩ := htr x hx
    exact ⟨A, (A.isRmControlled_iff_isRmBoundedBy hr).2 hA⟩

theorem _root_.DifferentialGeometry.RicciFlow.EventData.ObservedHistory.isTracedRegion.mono {t : Icc (0 : ℝ) H.horizon} {p : (H.stageAt t).Carrier}
    {ρ τ K ρ' τ' K' : ℝ} (h : H.isTracedRegion t p ρ τ K) (hρ' : 0 < ρ') (hρρ' : ρ' ≤ ρ)
    (hτ' : 0 < τ') (hττ' : τ' ≤ τ) (hK : 0 ≤ K) (hKK' : K ≤ K') :
    H.isTracedRegion t p ρ' τ' K' := by
  obtain ⟨_, _, a, hat, heq, htrace⟩ := h
  let b : Icc (0 : ℝ) H.horizon :=
    ⟨(t : ℝ) - τ', by have := a.property.1; rw [heq] at this; linarith,
      (sub_le_self _ hτ'.le).trans t.property.2⟩
  have hab : a ≤ b := by change (a : ℝ) ≤ (t : ℝ) - τ'; rw [heq]; linarith
  have hbt : b ≤ t := show (t : ℝ) - τ' ≤ t from sub_le_self _ hτ'.le
  refine ⟨hρ', hτ', b, hbt, rfl, fun x hx => ?_⟩
  obtain ⟨A, hA⟩ := htrace x (riemannianBallOf_mono _ _ hρρ' hx)
  exact ⟨A.restrictFirst (H.activeStage_mono hab) (H.activeStage_mono hbt),
    (hA.restrictFirst A hab hbt).mono hK hKK'⟩

theorem _root_.DifferentialGeometry.RicciFlow.EventData.ObservedHistory.isTracedRegion.mono_radius {t : Icc (0 : ℝ) H.horizon} {p : (H.stageAt t).Carrier}
    {ρ τ K ρ' : ℝ} (h : H.isTracedRegion t p ρ τ K) (hρ' : 0 < ρ') (hρρ' : ρ' ≤ ρ) :
    H.isTracedRegion t p ρ' τ K := by
  obtain ⟨hρ, hτ, a, hat, heq, htrace⟩ := h
  exact ⟨hρ', hτ, a, hat, heq, fun x hx => htrace x (riemannianBallOf_mono _ _ hρρ' hx)⟩

theorem _root_.DifferentialGeometry.RicciFlow.EventData.ObservedHistory.isTracedRegion.mono_depth {t : Icc (0 : ℝ) H.horizon} {p : (H.stageAt t).Carrier}
    {ρ τ K τ' : ℝ} (h : H.isTracedRegion t p ρ τ K) (hτ' : 0 < τ') (hττ' : τ' ≤ τ) :
    H.isTracedRegion t p ρ τ' K := by
  obtain ⟨hρ, _, a, hat, heq, htrace⟩ := h
  let b : Icc (0 : ℝ) H.horizon :=
    ⟨(t : ℝ) - τ', by have := a.property.1; rw [heq] at this; linarith,
      (sub_le_self _ hτ'.le).trans t.property.2⟩
  have hab : a ≤ b := by change (a : ℝ) ≤ (t : ℝ) - τ'; rw [heq]; linarith
  have hbt : b ≤ t := show (t : ℝ) - τ' ≤ t from sub_le_self _ hτ'.le
  refine ⟨hρ, hτ', b, hbt, rfl, fun x hx => ?_⟩
  obtain ⟨A, hA⟩ := htrace x hx
  exact ⟨A.restrictFirst (H.activeStage_mono hab) (H.activeStage_mono hbt),
    hA.restrictFirst A hab hbt⟩

theorem _root_.DifferentialGeometry.RicciFlow.EventData.ObservedHistory.isTracedRegion.mono_bound {t : Icc (0 : ℝ) H.horizon} {p : (H.stageAt t).Carrier}
    {ρ τ K K' : ℝ} (h : H.isTracedRegion t p ρ τ K) (hK : 0 ≤ K) (hKK' : K ≤ K') :
    H.isTracedRegion t p ρ τ K' := by
  obtain ⟨hρ, hτ, a, hat, heq, htrace⟩ := h
  refine ⟨hρ, hτ, a, hat, heq, fun x hx => ?_⟩
  obtain ⟨A, hA⟩ := htrace x hx
  exact ⟨A, hA.mono hK hKK'⟩

theorem _root_.DifferentialGeometry.RicciFlow.EventData.ObservedHistory.isTracedRegion.normSq_le {t : Icc (0 : ℝ) H.horizon} {p : (H.stageAt t).Carrier}
    {ρ τ K : ℝ} (h : H.isTracedRegion t p ρ τ K) (x : (H.stageAt t).Carrier)
    (hx : x ∈ riemannianBallOf (H.stageMetric (H.activeStage t) t) p ρ) :
    normSq0S (H.stageMetric (H.activeStage t) t) x 4
      (metricRm04At (H.stageMetric (H.activeStage t) t) x) ≤ K ^ 2 := by
  obtain ⟨_, _, a, hat, _, htrace⟩ := h
  obtain ⟨A, hA⟩ := htrace x hx
  have hbound := hA.1 t hat le_rfl
  have he : A.point (H.activeStage t) (H.activeStage_mono hat) (H.activeStage_mono le_rfl) = x :=
    A.endpoint_eq
  rw [he] at hbound
  exact hbound

end ObservedHistory

end DifferentialGeometry.RicciFlow.Surgery.History

namespace DifferentialGeometry.RicciFlow.Surgery.History
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

open DifferentialGeometry.RicciFlow DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

namespace ObservedHistory
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

open TopologicalSpace in
private theorem _root_.DifferentialGeometry.RicciFlow.EventData.ObservedHistory.exists_common_flow_of_isTracedRegion_of_time_gt
    (H : EventData.ObservedHistory.{u}) (t : Icc (0 : ℝ) H.horizon)
    (ht : H.time (H.activeStage t) < t.val) (p : (H.stageAt t).Carrier) {ρ τ K : ℝ}
    (h : H.isTracedRegion t p ρ τ K) :
    ∃ (a : Icc (0 : ℝ) H.horizon) (hat : a ≤ t), a.val = t.val - τ ∧
      ∃ U : Opens (H.stageAt t).Carrier,
        (U : Set (H.stageAt t).Carrier) =
          riemannianBallOf (H.stageMetric (H.activeStage t) t) p ρ ∧
        ∃ f : (j : H.StageInterval (H.activeStage a) (H.activeStage t)) → U →
            (H.stage j.val).Carrier,
          ∃ hf : ∀ j, IsLocalDiffeomorph DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ (f j),
            (∀ j, Function.Injective (f j)) ∧
            (∀ (i : Fin H.eventCount) (hi : H.activeStage a ≤ i.castSucc)
                (hl : i.succ ≤ H.activeStage t), ∀ x : U,
              (H.event i).RegularCrossing
                (f ⟨i.castSucc, hi, i.castSucc_lt_succ.le.trans hl⟩ x)
                (f ⟨i.succ, hi.trans i.castSucc_lt_succ.le, hl⟩ x)) ∧
            (∀ x : U, f ⟨H.activeStage t, H.activeStage_mono hat, le_rfl⟩ x = x.val) ∧
            ∃ S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (M := U),
              IsSolutionOn S (Analysis.TimeInterval.RealTimeInterval.closed a.val t.val hat) ∧
              (∀ j : H.StageInterval (H.activeStage a) (H.activeStage t),
                ∀ v ∈ Icc a.val t.val, v ∈ H.stageDomain j.val →
                  S.metric v = localPullMetric (H.stageMetric j.val v) (f j) (hf j)) ∧
              (∀ v ∈ Icc a.val t.val, ∀ x : U,
                normSq0S (S.metric v) x 4 (S.rm04 v x) ≤ K ^ 2) := by
  classical
  obtain ⟨hρ, -, a, hat, ha, htraces⟩ := h
  let U : Opens (H.stageAt t).Carrier :=
    ⟨riemannianBallOf (H.stageMetric (H.activeStage t) t) p ρ,
      isOpen_lt (DifferentialGeometry.Geometry.Comparison.Distance.continuous_riemannianEDist _ p) continuous_const⟩
  let first := H.activeStage a
  let last := H.activeStage t
  have hle : first ≤ last := H.activeStage_mono hat
  let G := (H.closedPrefixAt t ht).restrictIncoming le_rfl (H.closedPrefixAt t ht).lt le_rfl
  let L := (H.closedPrefixAt t ht).endpointTerminalLimitMetric (H.stageAt t)
  have hG (v : ℝ) : G.flow.metric v = H.stageMetric last v :=
    H.closedPrefixAt_metric t ht v
  have hinit : G.flow.metric (H.time last) = H.initialMetric last :=
    H.closedPrefixAt_initial t ht
  have hsurv (x : U) : x.val ∈ H.backwardSurvivorDomain first last hle :=
    ⟨(htraces x.val x.property).choose⟩
  let Ψ₀ : U → H.backwardSurvivorDomain first last hle := fun x => ⟨x.val, hsurv x⟩
  have hΨ₀ : IsLocalDiffeomorph DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ Ψ₀ := fun x =>
    isLocalDiffeomorphAt_subtypeCodRestrict hsurv (isLocalDiffeomorph_subtype_val U x)
  have hregular (x : U) : Ψ₀ x ∈ H.backwardSurvivorIncomingDomain first last hle G := by
    change x.val ∈ G.terminalRegularRegion
    rw [(H.closedPrefixAt t ht).terminalRegularRegion_eq_univ]
    exact mem_univ _
  let Ψ : U → H.backwardSurvivorIncomingDomain first last hle G :=
    fun x => ⟨Ψ₀ x, hregular x⟩
  have hΨ : IsLocalDiffeomorph DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ Ψ := fun x =>
    isLocalDiffeomorphAt_subtypeCodRestrict hregular (hΨ₀ x)
  let f (j : H.StageInterval first last) : U → (H.stage j.val).Carrier :=
    (H.backwardSurvivorMap first last hle j.val j.property.1 j.property.2 ∘ Subtype.val) ∘ Ψ
  have hf (j : H.StageInterval first last) :
      IsLocalDiffeomorph DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ (f j) :=
    isLocalDiffeomorph_comp
      (isLocalDiffeomorph_comp
        (H.backwardSurvivorMap_isLocalDiffeomorph first last hle j.val j.property.1
          j.property.2)
        (isLocalDiffeomorph_subtype_val (H.backwardSurvivorIncomingDomain first last hle G)))
      hΨ
  have hflast (x : U) : f ⟨last, hle, le_rfl⟩ x = x.val :=
    H.backwardSurvivorMap_last first last hle (Ψ₀ x)
  obtain ⟨gflow, hslabs, hlast, _, hsol⟩ :=
    H.exists_backwardSurvivorIncoming_isSolutionOn first last hle G L hinit
  let S₀ : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel)
      (M := H.backwardSurvivorIncomingDomain first last hle G) := { metric := gflow }
  let : SigmaCompactSpace (H.backwardSurvivorDomain first last hle) :=
    isSigmaCompact_iff_sigmaCompactSpace.mp
      (DifferentialGeometry.Topology.Compactness.isSigmaCompact_of_isOpen DifferentialGeometry.Topology.Manifold.Background.ThreeModel
        (H.backwardSurvivorDomain first last hle).isOpen)
  let : SigmaCompactSpace (H.backwardSurvivorIncomingDomain first last hle G) :=
    isSigmaCompact_iff_sigmaCompactSpace.mp
      (DifferentialGeometry.Topology.Compactness.isSigmaCompact_of_isOpen DifferentialGeometry.Topology.Manifold.Background.ThreeModel
        (H.backwardSurvivorIncomingDomain first last hle G).isOpen)
  let S := (S₀.localPullback Ψ hΨ)
  have hS : IsSolutionOn S (Analysis.TimeInterval.RealTimeInterval.closed a.val t.val hat) := isSolutionOn_timeRestrict (hsol.localPullback Ψ hΨ)
    (Icc_subset_Icc (H.activeStage_time_le a) le_rfl)
    (Ioo_subset_Ioo (H.activeStage_time_le a) le_rfl)
  have hmetric (j : H.StageInterval first last) (v : ℝ) (hv : v ∈ Icc a.val t.val)
      (hjv : v ∈ H.stageDomain j.val) :
      S.metric v = localPullMetric (H.stageMetric j.val v) (f j) (hf j) := by
    change localPullMetric (gflow v) Ψ hΨ = _
    rcases lt_or_eq_of_le hv.2 with hvt | rfl
    · rw [H.metric_eq_stage_pullback_of_backwardSurvivorIncoming first last hle t.val G L gflow
        (fun i hi hl v hv => hslabs i hi hl v (Ico_subset_Icc_self hv))
        (fun v hv => hlast v (Ico_subset_Icc_self hv)) (fun v _ => hG v)
        j.val j.property.1 j.property.2 hjv hvt]
      exact localPullMetric_comp (H.stageMetric j.val v)
        (H.backwardSurvivorMap first last hle j.val j.property.1 j.property.2 ∘ Subtype.val) Ψ
        (isLocalDiffeomorph_comp
          (H.backwardSurvivorMap_isLocalDiffeomorph first last hle j.val j.property.1
            j.property.2)
          (isLocalDiffeomorph_subtype_val (H.backwardSurvivorIncomingDomain first last hle G)))
        hΨ (hf j)
    · have hj : j = ⟨last, hle, le_rfl⟩ :=
        Subtype.ext ((H.mem_stageDomain_iff t j.val).mp hjv).symm
      subst j
      rw [hlast _ ⟨ht.le, le_rfl⟩, EventData.ObservedHistory.backwardSurvivorIncomingMetric]
      have hend : L.extendedMetric t.val =
          (H.stageMetric last t.val).restrictOpen G.terminalRegularOpen :=
        H.closedPrefixAt_endpointTerminalLimitMetric_extendedMetric t ht le_rfl
      rw [hend, ← localPullMetric_subtype_val]
      let k := H.backwardSurvivorIncomingMap first last hle G
      have hk := H.backwardSurvivorIncomingMap_isLocalDiffeomorph first last hle G
      have hv := isLocalDiffeomorph_subtype_val (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) G.terminalRegularOpen
      have hc := isLocalDiffeomorph_comp hv (isLocalDiffeomorph_comp hk hΨ)
      rw [localPullMetric_comp _ k Ψ hk hΨ (isLocalDiffeomorph_comp hk hΨ),
        localPullMetric_comp _ Subtype.val (k ∘ Ψ) hv (isLocalDiffeomorph_comp hk hΨ) hc]
      congr 1
      funext y
      exact (H.backwardSurvivorMap_last first last hle (Ψ y).val).symm
  refine ⟨a, hat, ha, U, rfl, f, hf, ?_, ?_, hflast, S, hS, hmetric, ?_⟩
  · intro j
    exact (H.backwardSurvivorMap_injective first last hle j.val j.property.1 j.property.2).comp
      (fun x y hxy => Subtype.ext
        (congrArg (fun z : H.backwardSurvivorDomain first last hle => z.val) hxy))
  · intro i hi hl x
    exact H.backwardSurvivorMap_crossing first last hle i hi hl (Ψ₀ x)
  · intro v hv x
    let v' : Icc (0 : ℝ) H.horizon := ⟨v, a.property.1.trans hv.1, hv.2.trans t.property.2⟩
    have hav : a ≤ v' := hv.1
    have hvt : v' ≤ t := hv.2
    let j : H.StageInterval first last :=
      ⟨H.activeStage v', H.activeStage_mono hav, H.activeStage_mono hvt⟩
    change normSq0S (S.metric v) x 4 (metricRm04At (S.metric v) x) ≤ K ^ 2
    rw [hmetric j v hv (H.activeStage_mem v'), normSq0S_metricRm04At_localPullMetric]
    obtain ⟨A, hA⟩ := htraces x.val x.property
    have hpoint : f j x = A.point j.val j.property.1 j.property.2 :=
      H.backwardSurvivorMap_eq_point first last hle j.val j.property.1 j.property.2 (Ψ₀ x) A
    rw [hpoint]
    exact hA.1 v' hav hvt

end ObservedHistory

open TopologicalSpace in
theorem exists_common_flow_of_backwardTraces
    (H : EventData.ObservedHistory.{u}) (t : Icc (0 : ℝ) H.horizon)
    (p : (H.stageAt t).Carrier) {ρ τ K : ℝ} (h : H.isTracedRegion t p ρ τ K) :
    ∃ (a : Icc (0 : ℝ) H.horizon) (hat : a ≤ t), a.val = t.val - τ ∧
      ∃ U : Opens (H.stageAt t).Carrier,
        (U : Set (H.stageAt t).Carrier) =
          riemannianBallOf (H.stageMetric (H.activeStage t) t) p ρ ∧
        ∃ f : (j : H.StageInterval (H.activeStage a) (H.activeStage t)) → U →
            (H.stage j.val).Carrier,
          ∃ hf : ∀ j, IsLocalDiffeomorph DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ (f j),
            (∀ j, Function.Injective (f j)) ∧
            (∀ (i : Fin H.eventCount) (hi : H.activeStage a ≤ i.castSucc)
                (hl : i.succ ≤ H.activeStage t), ∀ x : U,
              (H.event i).RegularCrossing
                (f ⟨i.castSucc, hi, i.castSucc_lt_succ.le.trans hl⟩ x)
                (f ⟨i.succ, hi.trans i.castSucc_lt_succ.le, hl⟩ x)) ∧
            (∀ x : U, f ⟨H.activeStage t, H.activeStage_mono hat, le_rfl⟩ x = x.val) ∧
            ∃ S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (M := U),
              IsSolutionOn S (Analysis.TimeInterval.RealTimeInterval.closed a.val t.val hat) ∧
              (∀ j : H.StageInterval (H.activeStage a) (H.activeStage t),
                ∀ v ∈ Icc a.val t.val, v ∈ H.stageDomain j.val →
                  S.metric v = localPullMetric (H.stageMetric j.val v) (f j) (hf j)) ∧
              (∀ v ∈ Icc a.val t.val, ∀ x : U,
                normSq0S (S.metric v) x 4 (S.rm04 v x) ≤ K ^ 2) := by
  classical
  rcases lt_or_eq_of_le (H.activeStage_time_le t) with ht | ht
  · exact EventData.ObservedHistory.exists_common_flow_of_isTracedRegion_of_time_gt H t ht p h
  obtain ⟨hρ, hτ, a, hat, ha, htraces⟩ := h
  have hatlt : a.val < t.val := by rw [ha]; linarith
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
    ⟨riemannianBallOf (H.stageMetric (H.activeStage t) t) p ρ,
      isOpen_lt (DifferentialGeometry.Geometry.Comparison.Distance.continuous_riemannianEDist _ p) continuous_const⟩
  have hsurv (x : U) : x.val ∈ H.backwardSurvivorDomain first last hle :=
    ⟨(htraces x.val x.property).choose⟩
  let Ψ : U → H.backwardSurvivorDomain first last hle := fun x => ⟨x.val, hsurv x⟩
  have hΨ : IsLocalDiffeomorph DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ Ψ := fun x =>
    isLocalDiffeomorphAt_subtypeCodRestrict hsurv (isLocalDiffeomorph_subtype_val U x)
  let f (j : H.StageInterval first last) : U → (H.stage j.val).Carrier :=
    H.backwardSurvivorMap first last hle j.val j.property.1 j.property.2 ∘ Ψ
  have hf (j : H.StageInterval first last) :
      IsLocalDiffeomorph DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ (f j) :=
    isLocalDiffeomorph_comp
      (H.backwardSurvivorMap_isLocalDiffeomorph first last hle j.val j.property.1
        j.property.2) hΨ
  have hflast (x : U) : f ⟨last, hle, le_rfl⟩ x = x.val :=
    H.backwardSurvivorMap_last first last hle (Ψ x)
  obtain ⟨gflow, hslabs, hstages, _, hsol⟩ :=
    H.exists_backwardSurvivor_isSolutionOn first last hlt
  let S₀ : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (M := H.backwardSurvivorDomain first last hle) :=
    { metric := gflow }
  let : SigmaCompactSpace (H.backwardSurvivorDomain first last hle) :=
    isSigmaCompact_iff_sigmaCompactSpace.mp
      (DifferentialGeometry.Topology.Compactness.isSigmaCompact_of_isOpen DifferentialGeometry.Topology.Manifold.Background.ThreeModel
        (H.backwardSurvivorDomain first last hle).isOpen)
  let S := (S₀.localPullback Ψ hΨ)
  have hS : IsSolutionOn S (Analysis.TimeInterval.RealTimeInterval.closed a.val t.val hat) := isSolutionOn_timeRestrict (hsol.localPullback Ψ hΨ)
    (Icc_subset_Icc (H.activeStage_time_le a) ht.ge)
    (Ioo_subset_Ioo (H.activeStage_time_le a) ht.ge)
  have hmetric (j : H.StageInterval first last) (v : ℝ) (hv : v ∈ Icc a.val t.val)
      (hjv : v ∈ H.stageDomain j.val) :
      S.metric v = localPullMetric (H.stageMetric j.val v) (f j) (hf j) := by
    change localPullMetric (gflow v) Ψ hΨ = _
    let q := H.backwardSurvivorMap first last hle j.val j.property.1 j.property.2
    have hq := H.backwardSurvivorMap_isLocalDiffeomorph first last hle
      j.val j.property.1 j.property.2
    by_cases hj : j.val = last
    · have hvlast : v = H.time last :=
        le_antisymm (hv.2.trans ht.ge) (hj ▸ H.time_le_of_mem_stageDomain hjv)
      have hvj : v = H.time j.val := hvlast.trans (congrArg H.time hj).symm
      rw [hvj, hstages j.val j.property.1 j.property.2]
      rw [EventData.ObservedHistory.backwardSurvivorInitialMetric, ← H.stageMetric_initial]
      exact localPullMetric_comp _ q Ψ hq hΨ (hf j)
    · have hjlt : j.val < last := lt_of_le_of_ne j.property.2 hj
      rcases j with ⟨j, hjfirst, hjlast⟩
      cases j using Fin.lastCases with
      | last => exact False.elim ((not_lt_of_ge (Fin.le_last last)) hjlt)
      | cast i =>
        have hil : i.succ ≤ last := hjlt
        have htt : v ∈ Ico (H.time i.castSucc) (H.time i.succ) := by
          simpa only [EventData.ObservedHistory.stageDomain, Fin.lastCases_castSucc] using hjv
        rw [hslabs i hjfirst hil v (Ico_subset_Icc_self htt),
          EventData.ObservedHistory.backwardSurvivorSlabMetric,
          (H.event i).terminal.extendedMetric_before htt.2]
        have hinner :
            localPullMetric (((H.event i).incoming.flow.metric v).restrictOpen
              (H.event i).incoming.terminalRegularOpen)
              (H.backwardSurvivorTerminalMap first last hle i hjfirst hil)
              (H.backwardSurvivorTerminalMap_isLocalDiffeomorph first last hle i hjfirst hil) =
            localPullMetric ((H.event i).incoming.flow.metric v) q hq := by
          rw [← localPullMetric_subtype_val]
          exact localPullMetric_comp _ _ _ _ _ hq
        rw [hinner]
        simpa only [EventData.ObservedHistory.stageMetric, Fin.lastCases_castSucc] using
          (localPullMetric_comp ((H.event i).incoming.flow.metric v) q Ψ hq hΨ
            (hf ⟨i.castSucc, hjfirst, hjlast⟩))
  refine ⟨a, hat, ha, U, rfl, f, hf, ?_, ?_, hflast, S, hS, hmetric, ?_⟩
  · intro j
    exact (H.backwardSurvivorMap_injective first last hle j.val j.property.1 j.property.2).comp
      (fun x y hxy => Subtype.ext
        (congrArg (fun z : H.backwardSurvivorDomain first last hle => z.val) hxy))
  · intro i hi hl x
    exact H.backwardSurvivorMap_crossing first last hle i hi hl (Ψ x)
  · intro v hv x
    let v' : Icc (0 : ℝ) H.horizon := ⟨v, a.property.1.trans hv.1, hv.2.trans t.property.2⟩
    have hav : a ≤ v' := hv.1
    have hvt : v' ≤ t := hv.2
    let j : H.StageInterval first last :=
      ⟨H.activeStage v', H.activeStage_mono hav, H.activeStage_mono hvt⟩
    change normSq0S (S.metric v) x 4 (metricRm04At (S.metric v) x) ≤ K ^ 2
    rw [hmetric j v hv (H.activeStage_mem v'), normSq0S_metricRm04At_localPullMetric]
    obtain ⟨A, hA⟩ := htraces x.val x.property
    have hpoint : f j x = A.point j.val j.property.1 j.property.2 :=
      H.backwardSurvivorMap_eq_point first last hle j.val j.property.1 j.property.2 (Ψ x) A
    rw [hpoint]
    exact hA.1 v' hav hvt



end DifferentialGeometry.RicciFlow.Surgery.History
