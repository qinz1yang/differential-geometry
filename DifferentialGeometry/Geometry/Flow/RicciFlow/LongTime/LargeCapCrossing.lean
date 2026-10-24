import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.OfNarrowTuple
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.EnhancedProfileDefs
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.P6SurgeryNoShortcutDisjC11SP
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.P6TraceLeftWindowCXSP
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.History.PreparedSpatialChain
import DifferentialGeometry.Topology.ThreeManifold.EventData
import DifferentialGeometry.Analysis.ODE.CrossingComparison
import DifferentialGeometry.Topology.Order.LeftLimit

set_option autoImplicit false

noncomputable section

open Set Filter DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Metric DifferentialGeometry.RicciFlow.Surgery
open scoped Manifold ContDiff Topology ENNReal NNReal

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

variable {H : ObservedHistory.{u}} {a t : Icc (0 : ℝ) H.horizon} {hat : a ≤ t}
  {p q : (H.stageAt t).Carrier}

theorem pairEDist_eq_of_activeStage
    (A : BackwardPointTrace H (H.activeStage a) (H.activeStage t) (H.activeStage_mono hat) p)
    (B : BackwardPointTrace H (H.activeStage a) (H.activeStage t) (H.activeStage_mono hat) q)
    (v : Icc (0 : ℝ) H.horizon) (hav : a ≤ v) (hvt : v ≤ t) (j : Fin (H.eventCount + 1))
    (hj : H.activeStage v = j) (hf : H.activeStage a ≤ j) (hl : j ≤ H.activeStage t) :
    A.pairEDist (hat := hat) B v hav hvt =
      riemannianEDistOf (H.stageMetric j v) (A.point j hf hl) (B.point j hf hl) := by
  subst hj
  rfl

theorem pairEDist_le_pow_mul_of_crossings
    (A : BackwardPointTrace H (H.activeStage a) (H.activeStage t) (H.activeStage_mono hat) p)
    (B : BackwardPointTrace H (H.activeStage a) (H.activeStage t) (H.activeStage_mono hat) q)
    {Λ : ℝ} (hΛ : 0 ≤ Λ) {C X : ℝ≥0∞} (hC : 1 ≤ C) (K : Set (Fin H.eventCount)) (n : ℕ)
    (hKn : (K ∩ {e | H.time e.succ ∈ Ioc (a : ℝ) t}).ncard ≤ n)
    (hslab : ∀ (v w : Icc (0 : ℝ) H.horizon) (hav : a ≤ v) (hvt : v ≤ t) (haw : a ≤ w)
      (hwt : w ≤ t), v ≤ w → H.activeStage v = H.activeStage w →
      (∀ (s : Icc (0 : ℝ) H.horizon) (has : a ≤ s) (hst : s ≤ t), v < s →
        A.pairEDist (hat := hat) B s has hst < X) →
      A.pairEDist (hat := hat) B v hav hvt ≤
        A.pairEDist (hat := hat) B w haw hwt + ENNReal.ofReal (Λ * ((w : ℝ) - v)))
    (hjumpK : ∀ e ∈ K, ∀ (v w : Icc (0 : ℝ) H.horizon) (hav : a ≤ v) (hvt : v ≤ t)
      (haw : a ≤ w) (hwt : w ≤ t), (w : ℝ) = H.time e.succ → H.activeStage v = e.castSucc →
      (∀ (s : Icc (0 : ℝ) H.horizon) (has : a ≤ s) (hst : s ≤ t), v < s →
        A.pairEDist (hat := hat) B s has hst < X) →
      A.pairEDist (hat := hat) B v hav hvt ≤
        C * A.pairEDist (hat := hat) B w haw hwt + ENNReal.ofReal (Λ * ((w : ℝ) - v)))
    (hjump1 : ∀ e ∉ K, ∀ (v w : Icc (0 : ℝ) H.horizon) (hav : a ≤ v) (hvt : v ≤ t)
      (haw : a ≤ w) (hwt : w ≤ t), (w : ℝ) = H.time e.succ → H.activeStage v = e.castSucc →
      (∀ (s : Icc (0 : ℝ) H.horizon) (has : a ≤ s) (hst : s ≤ t), v < s →
        A.pairEDist (hat := hat) B s has hst < X) →
      A.pairEDist (hat := hat) B v hav hvt ≤
        A.pairEDist (hat := hat) B w haw hwt + ENNReal.ofReal (Λ * ((w : ℝ) - v))) :
    ∀ (v : Icc (0 : ℝ) H.horizon) (hav : a ≤ v) (hvt : v ≤ t),
      (∀ (s : Icc (0 : ℝ) H.horizon) (has : a ≤ s) (hst : s ≤ t), v < s →
        A.pairEDist (hat := hat) B s has hst < X) →
      A.pairEDist (hat := hat) B v hav hvt ≤
        C ^ n * (A.pairEDist (hat := hat) B t hat le_rfl +
          ENNReal.ofReal (Λ * ((t : ℝ) - v))) := by
  classical
  intro v hav hvt hG
  let mk (s : ℝ) (has : (a : ℝ) ≤ s) (hst : s ≤ (t : ℝ)) : Icc (0 : ℝ) H.horizon :=
    ⟨s, le_trans a.2.1 has, le_trans hst t.2.2⟩
  let d : ℝ → ℝ≥0∞ := fun s =>
    if h : s ∈ Icc (a : ℝ) (t : ℝ) then
      A.pairEDist (hat := hat) B (mk s h.1 h.2) h.1 h.2
    else 0
  have hd_eq : ∀ (s : Icc (0 : ℝ) H.horizon) (has : (a : ℝ) ≤ s) (hst : (s : ℝ) ≤ (t : ℝ)),
      d s = A.pairEDist (hat := hat) B s has hst := by
    intro s has hst
    dsimp [d, mk]
    rw [dite_eq_left (show (s : ℝ) ∈ Icc (a : ℝ) (t : ℝ) from ⟨has, hst⟩)]
  let S : Finset ℝ := (Finset.univ.image (fun j : Fin (H.eventCount + 1) => H.time j)).filter
    (fun s => s ∈ Ioc (a : ℝ) (t : ℝ))
  let J : Finset ℝ := (Finset.univ.filter (fun e : Fin H.eventCount =>
    e ∈ K ∧ H.time e.succ ∈ Ioc (a : ℝ) (t : ℝ))).image (fun e => H.time e.succ)
  have hJS : J ⊆ S := by
    intro s hs
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hs
    obtain ⟨-, -, htime⟩ := Finset.mem_filter.mp he
    exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨e.succ, Finset.mem_univ _, rfl⟩, htime⟩
  have hS : ∀ s ∈ S, (a : ℝ) < s ∧ s ≤ (t : ℝ) := by
    intro s hs
    exact (Finset.mem_filter.mp hs).2
  have hcard : J.card ≤ n := by
    have hcard_eq : J.card = (Finset.univ.filter (fun e : Fin H.eventCount =>
        e ∈ K ∧ H.time e.succ ∈ Ioc (a : ℝ) (t : ℝ))).card :=
      Finset.card_image_of_injective _ (fun e f h => (Fin.succ_injective _) (H.time_strictMono.injective h))
    rw [hcard_eq, ← Set.ncard_coe_finset]
    refine (Set.ncard_le_ncard ?_ (Set.toFinite _)).trans hKn
    intro e he
    obtain ⟨-, heK, htime⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp he)
    exact ⟨heK, htime⟩
  have stage_before : ∀ (v s : ℝ) (e : Fin H.eventCount) (hav : (a : ℝ) ≤ v)
      (hvs : v < s) (hst : s = H.time e.succ) (hvt : v ≤ (t : ℝ)) (hst_le : s ≤ (t : ℝ))
      (hno : ∀ r ∈ S, ¬ (v < r ∧ r < s)),
      H.activeStage (mk v hav hvt) = e.castSucc := by
    intro v s e hav hvs hst hvt hst_le hno
    let vI : Icc (0 : ℝ) H.horizon := mk v hav hvt
    have hvge : H.time e.castSucc ≤ v := by
      by_contra hlt
      have hlt' : v < H.time e.castSucc := lt_of_not_ge hlt
      have haτ : (a : ℝ) < H.time e.castSucc := lt_of_le_of_lt hav hlt'
      have hτt : H.time e.castSucc ≤ (t : ℝ) := by
        have hτs : H.time e.castSucc < s := by rw [hst]; exact H.time_strictMono e.castSucc_lt_succ
        exact hτs.le.trans hst_le
      have hτS : H.time e.castSucc ∈ S :=
        Finset.mem_filter.mpr ⟨Finset.mem_image.mpr
          ⟨e.castSucc, Finset.mem_univ _, rfl⟩, haτ, hτt⟩
      exact hno _ hτS ⟨hlt', by rw [hst]; exact H.time_strictMono e.castSucc_lt_succ⟩
    have hstage_ge : e.castSucc ≤ H.activeStage vI := by
      have h_at : H.activeStage ⟨H.time e.castSucc, H.time_nonneg _, H.time_le_horizon_at _⟩ =
          e.castSucc := H.activeStage_at_time e.castSucc
      have hle : (⟨H.time e.castSucc, H.time_nonneg _, H.time_le_horizon_at _⟩ : Icc (0 : ℝ) H.horizon) ≤ vI :=
        Subtype.mk_le_mk.mpr hvge
      simpa [h_at, vI, mk] using H.activeStage_mono hle
    have hstage_le : H.activeStage vI ≤ e.castSucc := by
      by_contra hcon
      have h1 : e.succ ≤ H.activeStage vI := Fin.castSucc_lt_iff_succ_le.mp (lt_of_not_ge hcon)
      have h2 := (H.time_strictMono.monotone h1).trans (H.activeStage_time_le vI)
      exact absurd hvs (not_lt_of_ge (by simpa [hst, vI, mk] using h2))
    exact le_antisymm hstage_le hstage_ge
  let d' : ℝ → ℝ≥0∞ := fun s => if v ≤ s then d s else 0
  have hslab' : ∀ x w, (a : ℝ) ≤ x → x ≤ w → w ≤ (t : ℝ) →
      (∀ s ∈ S, ¬ (x < s ∧ s ≤ w)) →
      d' x ≤ d' w + ENNReal.ofReal (Λ * (w - x)) := by
    intro x w hax hxw hwt hno
    by_cases hxv : v ≤ x
    · have hdx : d' x = d x := by simp [d', hxv]
      have hdw : d' w = d w := by simp [d', hxv.trans hxw]
      rw [hdx, hdw]
      let xI : Icc (0 : ℝ) H.horizon := mk x hax (hxw.trans hwt)
      let wI : Icc (0 : ℝ) H.horizon := mk w (hax.trans hxw) hwt
      have hno_events : ∀ i : Fin H.eventCount, H.time i.succ ∉ Ioc x w := by
        intro i hi
        have hmem : H.time i.succ ∈ S :=
          Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨i.succ, Finset.mem_univ _, rfl⟩,
            ⟨hax.trans_lt hi.1, hi.2.trans hwt⟩⟩
        exact hno _ hmem hi
      have hstage := H.activeStage_eq_of_forall_time_not_mem_Ioc
        (a := xI) (b := wI) (Subtype.mk_le_mk.mpr hxw) (by
          intro i
          simpa [xI, wI, mk] using hno_events i)
      have hGlocal : ∀ (s : Icc (0 : ℝ) H.horizon) (has : a ≤ s) (hst : s ≤ t),
          xI < s → A.pairEDist (hat := hat) B s has hst < X := by
        intro s has hst hxs
        exact hG s has hst (lt_of_le_of_lt hxv (by simpa [xI, mk] using hxs))
      have hmain := hslab xI wI hax (hxw.trans hwt) (hax.trans hxw) hwt
        (Subtype.mk_le_mk.mpr hxw) hstage hGlocal
      rw [hd_eq xI hax (hxw.trans hwt), hd_eq wI (hax.trans hxw) hwt]
      simpa [xI, wI, mk] using hmain
    · rw [show d' x = 0 by simp [d', hxv]]
      exact zero_le
  have hjumpC : ∀ s ∈ J, ∀ x, (a : ℝ) ≤ x → x < s →
      (∀ r ∈ S, ¬ (x < r ∧ r < s)) →
      d' x ≤ C * d' s + ENNReal.ofReal (Λ * (s - x)) := by
    intro s hsJ x hax hxs hno
    by_cases hxv : v ≤ x
    · have hdx : d' x = d x := by simp [d', hxv]
      have hds : d' s = d s := by simp [d', hxv.trans hxs.le]
      rw [hdx, hds]
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hsJ
      obtain ⟨-, heK, htime⟩ := Finset.mem_filter.mp he
      have hxt : x ≤ (t : ℝ) := hxs.le.trans htime.2
      let xI : Icc (0 : ℝ) H.horizon := mk x hax hxt
      let sI : Icc (0 : ℝ) H.horizon := mk (H.time e.succ) (hax.trans hxs.le) htime.2
      have hstage := stage_before x (H.time e.succ) e hax hxs rfl hxt htime.2 hno
      have hGlocal : ∀ (r : Icc (0 : ℝ) H.horizon) (has : a ≤ r) (hst : r ≤ t),
          xI < r → A.pairEDist (hat := hat) B r has hst < X := by
        intro r has hst hxr
        exact hG r has hst (lt_of_le_of_lt hxv (by simpa [xI, mk] using hxr))
      rw [hd_eq xI hax hxt, hd_eq sI (hax.trans hxs.le) htime.2]
      exact hjumpK e heK xI sI hax hxt (hax.trans hxs.le) htime.2 rfl hstage hGlocal
    · rw [show d' x = 0 by simp [d', hxv]]
      exact zero_le
  have hjump1' : ∀ s ∈ S, s ∉ J → ∀ x, (a : ℝ) ≤ x → x < s →
      (∀ r ∈ S, ¬ (x < r ∧ r < s)) →
      d' x ≤ d' s + ENNReal.ofReal (Λ * (s - x)) := by
    intro s hsS hsJ x hax hxs hno
    by_cases hxv : v ≤ x
    · have hdx : d' x = d x := by simp [d', hxv]
      have hds : d' s = d s := by simp [d', hxv.trans hxs.le]
      rw [hdx, hds]
      obtain ⟨himg, hjIoc⟩ := Finset.mem_filter.mp hsS
      obtain ⟨j, -, htimej⟩ := Finset.mem_image.mp himg
      rw [← htimej] at hsJ hjIoc hxs hno ⊢
      have hjne : j ≠ 0 := by
        intro hj0
        have hzero : H.time j = 0 := by rw [hj0, H.time_zero]
        have : (a : ℝ) < 0 := by simpa [hzero] using hjIoc.1
        linarith [a.2.1]
      obtain ⟨e, rfl⟩ := Fin.exists_succ_eq_of_ne_zero hjne
      have heK : e ∉ K := by
        intro heK
        have hmem : H.time e.succ ∈ J :=
          Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, heK, ⟨hjIoc.1, hjIoc.2⟩⟩, rfl⟩
        exact hsJ hmem
      have hxt : x ≤ (t : ℝ) := hxs.le.trans hjIoc.2
      let xI : Icc (0 : ℝ) H.horizon := mk x hax hxt
      let sI : Icc (0 : ℝ) H.horizon := mk (H.time e.succ) (hax.trans hxs.le) hjIoc.2
      have hstage := stage_before x (H.time e.succ) e hax hxs rfl hxt hjIoc.2 hno
      have hGlocal : ∀ (r : Icc (0 : ℝ) H.horizon) (has : a ≤ r) (hst : r ≤ t),
          xI < r → A.pairEDist (hat := hat) B r has hst < X := by
        intro r has hst hxr
        exact hG r has hst (lt_of_le_of_lt hxv (by simpa [xI, mk] using hxr))
      rw [hd_eq xI hax hxt, hd_eq sI (hax.trans hxs.le) hjIoc.2]
      exact hjump1 e heK xI sI hax hxt (hax.trans hxs.le) hjIoc.2 rfl hstage hGlocal
    · rw [show d' x = 0 by simp [d', hxv]]
      exact zero_le
  have hmain := DifferentialGeometry.Analysis.ODE.le_pow_mul_of_finset_jumps
    (d := d') (a := (a : ℝ)) (t := (t : ℝ)) (hat := hat) (Λ := Λ) hΛ (C := C) hC n S J
    hJS hS hcard hslab' hjumpC hjump1'
  have hmain' := hmain v hav hvt
  have hdv : d' v = d v := by simp [d']
  have hdt : d' t = d t := by simp [d', hvt]
  rw [hdv, hdt] at hmain'
  let tI : Icc (0 : ℝ) H.horizon := mk (t : ℝ) hat le_rfl
  have ht_eq : d t = A.pairEDist (hat := hat) B tI hat le_rfl :=
    hd_eq tI hat le_rfl
  let vI : Icc (0 : ℝ) H.horizon := mk v hav hvt
  have hv_eq : d v = A.pairEDist (hat := hat) B vI hav hvt := hd_eq vI hav hvt
  rw [hv_eq, ht_eq] at hmain'
  simpa [d, mk, vI, tI] using hmain'

theorem jump_of_eventually
    (A : BackwardPointTrace H (H.activeStage a) (H.activeStage t) (H.activeStage_mono hat) p)
    (B : BackwardPointTrace H (H.activeStage a) (H.activeStage t) (H.activeStage_mono hat) q)
    {Λ : ℝ} (hΛ : 0 ≤ Λ) {c X : ℝ≥0∞}
    (hslab : ∀ (v w : Icc (0 : ℝ) H.horizon) (hav : a ≤ v) (hvt : v ≤ t) (haw : a ≤ w)
      (hwt : w ≤ t), v ≤ w → H.activeStage v = H.activeStage w →
      (∀ (s : Icc (0 : ℝ) H.horizon) (has : a ≤ s) (hst : s ≤ t), v < s →
        A.pairEDist (hat := hat) B s has hst < X) →
      A.pairEDist (hat := hat) B v hav hvt ≤
        A.pairEDist (hat := hat) B w haw hwt + ENNReal.ofReal (Λ * ((w : ℝ) - v)))
    (e : Fin H.eventCount) (hf : H.activeStage a ≤ e.castSucc) (hl : e.succ ≤ H.activeStage t)
    (hev : ∀ δ : ℝ, 0 < δ → ∀ᶠ s in 𝓝[<] H.time e.succ,
      riemannianEDistOf (H.stageMetric e.castSucc s)
          (A.point e.castSucc hf (e.castSucc_lt_succ.le.trans hl))
          (B.point e.castSucc hf (e.castSucc_lt_succ.le.trans hl)) ≤
        c * riemannianEDistOf (H.stageMetric e.succ (H.time e.succ))
          (A.point e.succ (hf.trans e.castSucc_lt_succ.le) hl)
          (B.point e.succ (hf.trans e.castSucc_lt_succ.le) hl) + ENNReal.ofReal δ) :
    ∀ (v w : Icc (0 : ℝ) H.horizon) (hav : a ≤ v) (hvt : v ≤ t) (haw : a ≤ w) (hwt : w ≤ t),
      (w : ℝ) = H.time e.succ → H.activeStage v = e.castSucc →
      (∀ (s : Icc (0 : ℝ) H.horizon) (has : a ≤ s) (hst : s ≤ t), v < s →
        A.pairEDist (hat := hat) B s has hst < X) →
      A.pairEDist (hat := hat) B v hav hvt ≤
        c * A.pairEDist (hat := hat) B w haw hwt + ENNReal.ofReal (Λ * ((w : ℝ) - v)) := by
  intro v w hav hvt haw hwt hw hv hG
  have hwstage : H.activeStage w = e.succ := by
    have hweq : w = ⟨H.time e.succ, H.time_nonneg _, H.time_le_horizon_at _⟩ := Subtype.ext hw
    rw [hweq]
    exact H.activeStage_at_time e.succ
  have hvT : (v : ℝ) < H.time e.succ := by
    by_contra hcon
    have hle := H.le_activeStage v e.succ (le_of_not_gt hcon)
    rw [hv] at hle
    exact absurd hle (not_le_of_gt e.castSucc_lt_succ)
  have hTt : H.time e.succ ≤ (t : ℝ) := hw ▸ hwt
  set τ : ℝ := H.time e.succ with hτ
  have hvτ : (v : ℝ) < τ := hvT
  have hτt : τ ≤ (t : ℝ) := hTt
  let d : ℝ → ℝ≥0∞ := fun s =>
    if h : s ∈ Icc (v : ℝ) τ then
      A.pairEDist (hat := hat) B
        ⟨s, le_trans v.2.1 h.1, le_trans h.2 (by rw [hτ]; exact H.time_le_horizon_at _)⟩
        (hav.trans h.1) (h.2.trans hτt)
    else 0
  have hd_eq : ∀ (s : Icc (0 : ℝ) H.horizon) (hvs : (v : ℝ) ≤ s) (hst : (s : ℝ) ≤ τ),
      d s = A.pairEDist (hat := hat) B s (hav.trans hvs) (hst.trans hτt) := by
    intro s hvs hst
    dsimp [d]
    rw [dite_eq_left (show (s : ℝ) ∈ Icc (v : ℝ) τ from ⟨hvs, hst⟩)]
  have hslab' : ∀ s, (v : ℝ) < s → s < τ →
      d v ≤ d s + ENNReal.ofReal (Λ * (s - v)) := by
    intro s hvs hst
    let hsI : Icc (0 : ℝ) H.horizon :=
      ⟨s, le_trans v.2.1 hvs.le, le_trans hst.le (by rw [hτ]; exact H.time_le_horizon_at _)⟩
    have hvsI : v ≤ hsI := Subtype.mk_le_mk.mpr hvs.le
    have hstI : hsI ≤ t := Subtype.mk_le_mk.mpr (hst.le.trans hτt)
    have hstage_s : H.activeStage hsI = e.castSucc := by
      apply le_antisymm
      · by_contra hcon
        have h1 : e.succ ≤ H.activeStage hsI :=
          Fin.castSucc_lt_iff_succ_le.mp (lt_of_not_ge hcon)
        have h2 := (H.time_strictMono.monotone h1).trans (H.activeStage_time_le hsI)
        exact absurd hst (not_lt_of_ge (by simpa [hsI, hτ] using h2))
      · rw [← hv]
        exact H.activeStage_mono hvsI
    have hv_eq : d v = A.pairEDist (hat := hat) B v hav hvt := by
      simpa using hd_eq v le_rfl hvτ.le
    have hs_eq : d s =
        A.pairEDist (hat := hat) B hsI (hav.trans hvsI) hstI :=
      hd_eq hsI hvs.le hst.le
    rw [hv_eq, hs_eq]
    simpa [hsI] using (hslab v hsI hav hvt (hav.trans hvsI) hstI hvsI
      (hv.trans hstage_s.symm) hG)
  have hlim' : ∀ ε > 0, ∀ᶠ s in 𝓝[<] τ,
      d s ≤ c * d τ + ENNReal.ofReal ε := by
    intro ε hε
    filter_upwards [hev ε hε, Ioo_mem_nhdsLT hvτ] with s hs_hev hs_Ioo
    let hsI : Icc (0 : ℝ) H.horizon :=
      ⟨s, le_trans v.2.1 hs_Ioo.1.le, le_trans hs_Ioo.2.le (by rw [hτ]; exact H.time_le_horizon_at _)⟩
    have hvsI : v ≤ hsI := Subtype.mk_le_mk.mpr hs_Ioo.1.le
    have hstI : hsI ≤ t := Subtype.mk_le_mk.mpr (hs_Ioo.2.le.trans hτt)
    have hstage_s : H.activeStage hsI = e.castSucc := by
      apply le_antisymm
      · by_contra hcon
        have h1 : e.succ ≤ H.activeStage hsI :=
          Fin.castSucc_lt_iff_succ_le.mp (lt_of_not_ge hcon)
        have h2 := (H.time_strictMono.monotone h1).trans (H.activeStage_time_le hsI)
        exact absurd hs_Ioo.2 (not_lt_of_ge (by simpa [hsI, hτ] using h2))
      · rw [← hv]
        exact H.activeStage_mono hvsI
    have hs_eq : d s = riemannianEDistOf (H.stageMetric e.castSucc s)
        (A.point e.castSucc hf (e.castSucc_lt_succ.le.trans hl))
        (B.point e.castSucc hf (e.castSucc_lt_succ.le.trans hl)) := by
      rw [hd_eq hsI hs_Ioo.1.le hs_Ioo.2.le]
      rw [pairEDist_eq_of_activeStage A B hsI (hav.trans hvsI) hstI
        e.castSucc hstage_s hf (e.castSucc_lt_succ.le.trans hl)]
    have hτ_eq : d τ = riemannianEDistOf (H.stageMetric e.succ (H.time e.succ))
        (A.point e.succ (hf.trans e.castSucc_lt_succ.le) hl)
        (B.point e.succ (hf.trans e.castSucc_lt_succ.le) hl) := by
      let τI : Icc (0 : ℝ) H.horizon :=
        ⟨τ, H.time_nonneg _, by rw [hτ]; exact H.time_le_horizon_at _⟩
      have hvτI : a ≤ τI := by
        change (a : ℝ) ≤ (τI : ℝ)
        exact hav.trans hvτ.le
      have hτIt : τI ≤ t := by
        change (τI : ℝ) ≤ (t : ℝ)
        exact hτt
      have hdτ : d τ = A.pairEDist (hat := hat) B τI hvτI hτIt :=
        hd_eq τI hvτ.le le_rfl
      rw [hdτ]
      rw [pairEDist_eq_of_activeStage A B τI hvτI hτIt e.succ
        (by simpa [hτ] using H.activeStage_at_time e.succ)
        (hf.trans e.castSucc_lt_succ.le) hl]
    rw [hs_eq, hτ_eq]
    exact hs_hev
  have hmain := DifferentialGeometry.Topology.le_mul_add_of_tendsto_left (d := d) (v := (v : ℝ)) (τ := τ)
    hvτ hΛ hslab' hlim'
  have hτw : d τ = A.pairEDist (hat := hat) B w haw hwt := by
    calc d τ = d (w : ℝ) := by rw [hw]
      _ = A.pairEDist (hat := hat) B w haw hwt := by
        simpa using hd_eq w (by rw [hw]; exact hvτ.le) (by rw [hw])
  calc A.pairEDist (hat := hat) B v hav hvt
      = d v := (hd_eq v le_rfl hvτ.le).symm
    _ ≤ c * d τ + ENNReal.ofReal (Λ * (τ - v)) := hmain
    _ = c * A.pairEDist (hat := hat) B w haw hwt +
          ENNReal.ofReal (Λ * ((w : ℝ) - v)) := by rw [hτw, hw]

theorem activeStage_eq_succ_of_time (e : Fin H.eventCount) (w : Icc (0 : ℝ) H.horizon)
    (hw : (w : ℝ) = H.time e.succ) : H.activeStage w = e.succ := by
  have hweq : w = ⟨H.time e.succ, H.time_nonneg _, H.time_le_horizon_at _⟩ := Subtype.ext hw
  rw [hweq]
  exact H.activeStage_at_time e.succ

theorem pairEDist_window_of_largeCap_count
    {params : CutoffParameters}
    (records : ∀ e : Fin H.eventCount, GeometricCutoffRecord H e params)
    (hOld : ∀ e, (H.event e).old = (H.event e).transition.trace.retainedCore)
    (hcan : ∀ e b, ((records e).static b).hasCanonicalWindow)
    (hε : params.modelAccuracy ≤ 1 / 2)
    (hD : StandardCap.transitionEnd + 10 < params.modelRadius)
    (hdisj : ∀ (e : Fin H.eventCount) (b b' : (H.event e).RetainedBoundaryIndex), b ≠ b' →
      ∀ y z : standardCapWindow params.modelRadius,
        ‖z.val‖ ≤ StandardCap.transitionEnd + 10 →
        ((records e).static b).window y ≠ ((records e).static b').window z)
    (A : BackwardPointTrace H (H.activeStage a) (H.activeStage t) (H.activeStage_mono hat) p)
    (B : BackwardPointTrace H (H.activeStage a) (H.activeStage t) (H.activeStage_mono hat) q)
    {Λ : ℝ} (hΛ : 0 ≤ Λ) {X : ℝ≥0∞} {M : ℝ} (n₀ : ℕ)
    (hclassA : ∀ (e : Fin H.eventCount) (hf : H.activeStage a ≤ e.castSucc)
      (hl : e.succ ≤ H.activeStage t),
      (∀ b, A.point e.succ (hf.trans e.castSucc_lt_succ.le) hl ∉ ((records e).static b).window ''
        {y : standardCapWindow params.modelRadius | ‖y.val‖ ≤ StandardCap.transitionEnd + 10}) ∨
      ∃ (b : (H.event e).RetainedBoundaryIndex) (z : standardCapWindow params.modelRadius),
        StandardCap.transitionEnd < ‖z.val‖ ∧ ‖z.val‖ ≤ StandardCap.transitionEnd + 10 ∧
        ((records e).static b).window z = A.point e.succ (hf.trans e.castSucc_lt_succ.le) hl ∧
        ((records e).static b).neck.scale ≤ M)
    (hclassB : ∀ (e : Fin H.eventCount) (hf : H.activeStage a ≤ e.castSucc)
      (hl : e.succ ≤ H.activeStage t),
      (∀ b, B.point e.succ (hf.trans e.castSucc_lt_succ.le) hl ∉ ((records e).static b).window ''
        {y : standardCapWindow params.modelRadius | ‖y.val‖ ≤ StandardCap.transitionEnd + 10}) ∨
      ∃ (b : (H.event e).RetainedBoundaryIndex) (z : standardCapWindow params.modelRadius),
        StandardCap.transitionEnd < ‖z.val‖ ∧ ‖z.val‖ ≤ StandardCap.transitionEnd + 10 ∧
        ((records e).static b).window z = B.point e.succ (hf.trans e.castSucc_lt_succ.le) hl ∧
        ((records e).static b).neck.scale ≤ M)
    (hCCA : Set.ncard {e : Fin H.eventCount | ∃ (hf : H.activeStage a ≤ e.castSucc)
        (hl : e.succ ≤ H.activeStage t) (b : (H.event e).RetainedBoundaryIndex)
        (z : standardCapWindow params.modelRadius),
        StandardCap.transitionEnd < ‖z.val‖ ∧ ‖z.val‖ ≤ StandardCap.transitionEnd + 10 ∧
        ((records e).static b).window z = A.point e.succ (hf.trans e.castSucc_lt_succ.le) hl ∧
        ((records e).static b).neck.scale ≤ M} ≤ n₀)
    (hCCB : Set.ncard {e : Fin H.eventCount | ∃ (hf : H.activeStage a ≤ e.castSucc)
        (hl : e.succ ≤ H.activeStage t) (b : (H.event e).RetainedBoundaryIndex)
        (z : standardCapWindow params.modelRadius),
        StandardCap.transitionEnd < ‖z.val‖ ∧ ‖z.val‖ ≤ StandardCap.transitionEnd + 10 ∧
        ((records e).static b).window z = B.point e.succ (hf.trans e.castSucc_lt_succ.le) hl ∧
        ((records e).static b).neck.scale ≤ M} ≤ n₀)
    (hslab : ∀ (v w : Icc (0 : ℝ) H.horizon) (hav : a ≤ v) (hvt : v ≤ t) (haw : a ≤ w)
      (hwt : w ≤ t), v ≤ w → H.activeStage v = H.activeStage w →
      (∀ (s : Icc (0 : ℝ) H.horizon) (has : a ≤ s) (hst : s ≤ t), v < s →
        A.pairEDist (hat := hat) B s has hst < X) →
      A.pairEDist (hat := hat) B v hav hvt ≤
        A.pairEDist (hat := hat) B w haw hwt + ENNReal.ofReal (Λ * ((w : ℝ) - v))) :
    ∀ (v : Icc (0 : ℝ) H.horizon) (hav : a ≤ v) (hvt : v ≤ t),
      (∀ (s : Icc (0 : ℝ) H.horizon) (has : a ≤ s) (hst : s ≤ t), v < s →
        A.pairEDist (hat := hat) B s has hst < X) →
      A.pairEDist (hat := hat) B v hav hvt ≤
        ENNReal.ofReal (max (1 + 4 * (22 / min (1 / (2 * (StandardCap.transitionEnd + 11)))
            ((params.modelRadius - (StandardCap.transitionEnd + 10)) /
              (StandardCap.transitionEnd + 11) ^ 2)))
            (4 * (StandardCap.transitionEnd + 11) * (StandardCap.transitionEnd + 13))) ^ (2 * n₀) *
          (A.pairEDist (hat := hat) B t hat le_rfl +
            ENNReal.ofReal (Λ * ((t : ℝ) - v))) := by
  have hTE := StandardCap.transitionEnd_pos
  have hc : 0 < min (1 / (2 * (StandardCap.transitionEnd + 11)))
      ((params.modelRadius - (StandardCap.transitionEnd + 10)) /
        (StandardCap.transitionEnd + 11) ^ 2) :=
    lt_min (by positivity) (div_pos (by linarith) (by positivity))
  have hC : 1 ≤ ENNReal.ofReal (max (1 + 4 * (22 / min (1 / (2 * (StandardCap.transitionEnd + 11)))
        ((params.modelRadius - (StandardCap.transitionEnd + 10)) /
          (StandardCap.transitionEnd + 11) ^ 2)))
        (4 * (StandardCap.transitionEnd + 11) * (StandardCap.transitionEnd + 13))) := by
    refine ENNReal.one_le_ofReal.mpr (le_max_of_le_left ?_)
    have h4 : 0 ≤ 4 * (22 / min (1 / (2 * (StandardCap.transitionEnd + 11)))
        ((params.modelRadius - (StandardCap.transitionEnd + 10)) /
          (StandardCap.transitionEnd + 11) ^ 2)) := by positivity
    linarith
  have hfl : ∀ (e : Fin H.eventCount) (v w : Icc (0 : ℝ) H.horizon), a ≤ v → w ≤ t →
      (w : ℝ) = H.time e.succ → H.activeStage v = e.castSucc →
      H.activeStage a ≤ e.castSucc ∧ e.succ ≤ H.activeStage t := by
    intro e v w hav hwt hw hv
    refine ⟨hv ▸ H.activeStage_mono hav, ?_⟩
    rw [← activeStage_eq_succ_of_time e w hw]
    exact H.activeStage_mono hwt
  refine pairEDist_le_pow_mul_of_crossings A B hΛ hC
    ({e : Fin H.eventCount | ∃ (hf : H.activeStage a ≤ e.castSucc)
        (hl : e.succ ≤ H.activeStage t) (b : (H.event e).RetainedBoundaryIndex)
        (z : standardCapWindow params.modelRadius),
        StandardCap.transitionEnd < ‖z.val‖ ∧ ‖z.val‖ ≤ StandardCap.transitionEnd + 10 ∧
        ((records e).static b).window z = A.point e.succ (hf.trans e.castSucc_lt_succ.le) hl ∧
        ((records e).static b).neck.scale ≤ M} ∪
      {e : Fin H.eventCount | ∃ (hf : H.activeStage a ≤ e.castSucc)
        (hl : e.succ ≤ H.activeStage t) (b : (H.event e).RetainedBoundaryIndex)
        (z : standardCapWindow params.modelRadius),
        StandardCap.transitionEnd < ‖z.val‖ ∧ ‖z.val‖ ≤ StandardCap.transitionEnd + 10 ∧
        ((records e).static b).window z = B.point e.succ (hf.trans e.castSucc_lt_succ.le) hl ∧
        ((records e).static b).neck.scale ≤ M}) (2 * n₀) ?_ hslab ?_ ?_
  · refine (Set.ncard_le_ncard Set.inter_subset_left (Set.toFinite _)).trans
      ((Set.ncard_union_le _ _).trans ?_)
    rw [two_mul]
    exact Nat.add_le_add hCCA hCCB
  · intro e _ v w hav hvt haw hwt hw hv hG
    obtain ⟨hf, hl⟩ := hfl e v w hav hwt hw hv
    refine jump_of_eventually A B hΛ hslab e hf hl
      (fun δ hδ => ObservedHistory.surgery_no_shortcut_buffer_of_disj H e
        ((records e).static) (hOld e) (hcan e) hε hD (hdisj e)
        (A.crossing e hf hl) (B.crossing e hf hl) ?_ ?_ hδ)
      v w hav hvt haw hwt hw hv hG
    · rcases hclassA e hf hl with h | ⟨b, z, h1, h2, h3, -⟩
      · exact Or.inl h
      · exact Or.inr ⟨b, z, h1, h2, h3⟩
    · rcases hclassB e hf hl with h | ⟨b, z, h1, h2, h3, -⟩
      · exact Or.inl h
      · exact Or.inr ⟨b, z, h1, h2, h3⟩
  · intro e he v w hav hvt haw hwt hw hv hG
    obtain ⟨hf, hl⟩ := hfl e v w hav hwt hw hv
    have hpA := (hclassA e hf hl).resolve_right (by
      rintro ⟨b, z, h1, h2, h3, h4⟩
      exact he (Set.mem_union_left _ (Set.mem_ofPred_eq.mpr ⟨hf, hl, b, z, h1, h2, h3, h4⟩)))
    have hpB := (hclassB e hf hl).resolve_right (by
      rintro ⟨b, z, h1, h2, h3, h4⟩
      exact he (Set.mem_union_right _ (Set.mem_ofPred_eq.mpr ⟨hf, hl, b, z, h1, h2, h3, h4⟩)))
    have hj := jump_of_eventually A B hΛ (c := 1) hslab e hf hl
      (fun δ hδ => by
        filter_upwards [ObservedHistory.surgery_no_shortcut H e ((records e).static)
          (hOld e) (hcan e) hε hD (A.crossing e hf hl) (B.crossing e hf hl) hpA hpB hδ]
          with s hs
        rwa [one_mul])
      v w hav hvt haw hwt hw hv hG
    rwa [one_mul] at hj

theorem timeCore_absorb {C d0 Δ γ Afac : ℝ} (N : ℕ) (hC : 1 ≤ C) (hA : 1 < Afac)
    (hbud : d0 + Δ + γ ≤ Afac) :
    1 < C ^ N * Afac ∧ C ^ N * d0 + C ^ N * Δ + C ^ N * γ ≤ C ^ N * Afac := by
  have hCN : 1 ≤ C ^ N := one_le_pow₀ hC
  refine ⟨?_, ?_⟩
  · nlinarith
  · rw [← mul_add, ← mul_add]
    exact mul_le_mul_of_nonneg_left hbud (zero_le_one.trans hCN)

theorem pairEDist_window_le_of_crossing_count (P : OrientedThreeStage.{u}) (g : P.Metric)
    (hCC : ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∃ (θbar : ℝ) (n₀ : ℕ), 0 < θbar ∧
      ∀ {pBase : CutoffParameters} {Γf : ClosedBirthConstants}
        (S : PreparedSpatialChain pBase Γf P g) (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g),
        F.tower = S.tower → ∀ q : CutoffParameters,
        (∀ t : ℝ, 0 ≤ t → q.delta t = (chainDiagonal S).delta t ∧
          q.neckRadius t = (chainDiagonal S).neckRadius t) →
        pBase.modelAccuracy ≤ ε₀ → capWindowRadius + 1 ≤ pBase.modelRadius →
        2 ≤ pBase.modelOrder →
      ∀ (params : CutoffParameters)
        (records : ∀ n, ∀ e : Fin (F.tower.history n).eventCount,
          GeometricCutoffRecord (F.tower.history n).toHistory e params),
        params.modelRadius = pBase.modelRadius → params.modelOrder = pBase.modelOrder →
        params.modelAccuracy = pBase.modelAccuracy →
        (∀ t : ℝ, 0 ≤ t → params.delta t = q.delta t ∧
          params.neckRadius t = q.neckRadius t) →
        (∀ n e b, ((records n e).static b).hasCanonicalWindow) →
        (∀ n e, ((F.tower.history n).toHistory.event e).old =
          ((F.tower.history n).toHistory.event e).transition.trace.retainedCore) →
        Tendsto params.delta atTop (𝓝 0) →
        (∀ η : ℝ, 0 < η → ∃ T : ℝ, 0 < T ∧
          ∀ t : ℝ, T ≤ t → ∀ n : ℕ, ∀ e : Fin (F.tower.history n).eventCount,
            (F.tower.history n).time e.succ ∈ Icc (t / 2) t →
            ∀ h, (records n e).nominalRadius h ≤ η * params.neckRadius t) →
      ∀ B : ℝ, 0 < B → ∃ T₀ : ℝ, 0 < T₀ ∧
      ∀ (n : ℕ) (θ : ℝ), 0 < θ → θ * B ≤ θbar →
      let H := (F.tower.history n).toHistory
      ∀ (t : Icc (0 : ℝ) H.horizon), T₀ ≤ (t : ℝ) →
      ∀ Q : ℝ, (q.neckRadius t ^ 2)⁻¹ < Q →
      ∀ (a : Icc (0 : ℝ) H.horizon) (hat : a ≤ t),
        (t : ℝ) - a ≤ θ / Q →
      ∀ (y : (H.stageAt t).Carrier)
        (A : BackwardPointTrace H
          (H.activeStage a) (H.activeStage t)
          (H.activeStage_mono hat) y),
        (∀ (v : Icc (0 : ℝ) H.horizon) (hav : a ≤ v) (hvt : v ≤ t),
          metricScalarAt (H.stageMetric (H.activeStage v) v)
            (A.point (H.activeStage v) (H.activeStage_mono hav)
              (H.activeStage_mono hvt)) ≤ 2 * B * Q) →
        Set.ncard {e : Fin H.eventCount |
          ∃ (hf : H.activeStage a ≤ e.castSucc)
            (hl : e.succ ≤ H.activeStage t)
            (b : (H.event e).RetainedBoundaryIndex)
            (z : standardCapWindow params.modelRadius),
            StandardCap.transitionEnd < ‖z.val‖ ∧ ‖z.val‖ ≤ StandardCap.transitionEnd + 10 ∧
            ((records n e).static b).window z =
              A.point e.succ (hf.trans e.castSucc_lt_succ.le) hl ∧
            ((records n e).static b).neck.scale ≤ 4 * (B * Q)} ≤ n₀) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∃ (θbar : ℝ) (n₀ : ℕ), 0 < θbar ∧
      ∀ {pBase : CutoffParameters} {Γf : ClosedBirthConstants}
        (S : PreparedSpatialChain pBase Γf P g) (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g),
        F.tower = S.tower → ∀ q : CutoffParameters,
        (∀ t : ℝ, 0 ≤ t → q.delta t = (chainDiagonal S).delta t ∧
          q.neckRadius t = (chainDiagonal S).neckRadius t) →
        pBase.modelAccuracy ≤ ε₀ → capWindowRadius + 1 ≤ pBase.modelRadius →
        2 ≤ pBase.modelOrder →
      ∀ (params : CutoffParameters)
        (records : ∀ n, ∀ e : Fin (F.tower.history n).eventCount,
          GeometricCutoffRecord (F.tower.history n).toHistory e params),
        params.modelRadius = pBase.modelRadius → params.modelOrder = pBase.modelOrder →
        params.modelAccuracy = pBase.modelAccuracy →
        (∀ t : ℝ, 0 ≤ t → params.delta t = q.delta t ∧
          params.neckRadius t = q.neckRadius t) →
        (∀ n e b, ((records n e).static b).hasCanonicalWindow) →
        (∀ n e, ((F.tower.history n).toHistory.event e).old =
          ((F.tower.history n).toHistory.event e).transition.trace.retainedCore) →
        Tendsto params.delta atTop (𝓝 0) →
        (∀ η : ℝ, 0 < η → ∃ T : ℝ, 0 < T ∧
          ∀ t : ℝ, T ≤ t → ∀ n : ℕ, ∀ e : Fin (F.tower.history n).eventCount,
            (F.tower.history n).time e.succ ∈ Icc (t / 2) t →
            ∀ h, (records n e).nominalRadius h ≤ η * params.neckRadius t) →
      ∀ B : ℝ, 0 < B → ∃ T₀ : ℝ, 0 < T₀ ∧
      ∀ (n : ℕ) (θ : ℝ), 0 < θ → θ * B ≤ θbar →
      let H := (F.tower.history n).toHistory
      ∀ (t : Icc (0 : ℝ) H.horizon), T₀ ≤ (t : ℝ) →
      ∀ Q : ℝ, (q.neckRadius t ^ 2)⁻¹ < Q →
      ∀ (a : Icc (0 : ℝ) H.horizon) (hat : a ≤ t),
        (t : ℝ) - a ≤ θ / Q →
      ∀ (y x : (H.stageAt t).Carrier)
        (A : BackwardPointTrace H
          (H.activeStage a) (H.activeStage t)
          (H.activeStage_mono hat) y)
        (A' : BackwardPointTrace H
          (H.activeStage a) (H.activeStage t)
          (H.activeStage_mono hat) x),
        (∀ (v : Icc (0 : ℝ) H.horizon) (hav : a ≤ v) (hvt : v ≤ t),
          metricScalarAt (H.stageMetric (H.activeStage v) v)
            (A.point (H.activeStage v) (H.activeStage_mono hav)
              (H.activeStage_mono hvt)) ≤ 2 * B * Q) →
        (∀ (v : Icc (0 : ℝ) H.horizon) (hav : a ≤ v) (hvt : v ≤ t),
          metricScalarAt (H.stageMetric (H.activeStage v) v)
            (A'.point (H.activeStage v) (H.activeStage_mono hav)
              (H.activeStage_mono hvt)) ≤ 2 * B * Q) →
        params.modelAccuracy ≤ 1 / 2 → StandardCap.transitionEnd + 10 < params.modelRadius →
        (∀ (e : Fin H.eventCount) (b b' : (H.event e).RetainedBoundaryIndex),
          b ≠ b' → ∀ y z : standardCapWindow params.modelRadius,
            ‖z.val‖ ≤ StandardCap.transitionEnd + 10 →
            ((records n e).static b).window y ≠ ((records n e).static b').window z) →
      ∀ {Λ : ℝ}, 0 ≤ Λ → ∀ {X : ℝ≥0∞},
        (∀ (e : Fin H.eventCount) (hf : H.activeStage a ≤ e.castSucc)
          (hl : e.succ ≤ H.activeStage t),
          (∀ b, A.point e.succ (hf.trans e.castSucc_lt_succ.le) hl ∉
            ((records n e).static b).window ''
              {y : standardCapWindow params.modelRadius |
                ‖y.val‖ ≤ StandardCap.transitionEnd + 10}) ∨
          ∃ (b : (H.event e).RetainedBoundaryIndex)
            (z : standardCapWindow params.modelRadius),
            StandardCap.transitionEnd < ‖z.val‖ ∧ ‖z.val‖ ≤ StandardCap.transitionEnd + 10 ∧
            ((records n e).static b).window z =
              A.point e.succ (hf.trans e.castSucc_lt_succ.le) hl ∧
            ((records n e).static b).neck.scale ≤ 4 * (B * Q)) →
        (∀ (e : Fin H.eventCount) (hf : H.activeStage a ≤ e.castSucc)
          (hl : e.succ ≤ H.activeStage t),
          (∀ b, A'.point e.succ (hf.trans e.castSucc_lt_succ.le) hl ∉
            ((records n e).static b).window ''
              {y : standardCapWindow params.modelRadius |
                ‖y.val‖ ≤ StandardCap.transitionEnd + 10}) ∨
          ∃ (b : (H.event e).RetainedBoundaryIndex)
            (z : standardCapWindow params.modelRadius),
            StandardCap.transitionEnd < ‖z.val‖ ∧ ‖z.val‖ ≤ StandardCap.transitionEnd + 10 ∧
            ((records n e).static b).window z =
              A'.point e.succ (hf.trans e.castSucc_lt_succ.le) hl ∧
            ((records n e).static b).neck.scale ≤ 4 * (B * Q)) →
        (∀ (v w : Icc (0 : ℝ) H.horizon) (hav : a ≤ v) (hvt : v ≤ t) (haw : a ≤ w)
          (hwt : w ≤ t), v ≤ w → H.activeStage v = H.activeStage w →
          (∀ (s : Icc (0 : ℝ) H.horizon) (has : a ≤ s) (hst : s ≤ t), v < s →
            A.pairEDist (hat := hat) A' s has hst < X) →
          A.pairEDist (hat := hat) A' v hav hvt ≤
            A.pairEDist (hat := hat) A' w haw hwt + ENNReal.ofReal (Λ * ((w : ℝ) - v))) →
      ∀ (v : Icc (0 : ℝ) H.horizon) (hav : a ≤ v) (hvt : v ≤ t),
        (∀ (s : Icc (0 : ℝ) H.horizon) (has : a ≤ s) (hst : s ≤ t), v < s →
          A.pairEDist (hat := hat) A' s has hst < X) →
        A.pairEDist (hat := hat) A' v hav hvt ≤
          ENNReal.ofReal (max (1 + 4 * (22 / min (1 / (2 * (StandardCap.transitionEnd + 11)))
              ((params.modelRadius - (StandardCap.transitionEnd + 10)) /
                (StandardCap.transitionEnd + 11) ^ 2)))
              (4 * (StandardCap.transitionEnd + 11) *
                (StandardCap.transitionEnd + 13))) ^ (2 * n₀) *
            (A.pairEDist (hat := hat) A' t hat le_rfl +
              ENNReal.ofReal (Λ * ((t : ℝ) - v))) := by
  obtain ⟨ε₀, hε₀, θbar, n₀, hθbar, hCC⟩ := hCC
  refine ⟨ε₀, hε₀, θbar, n₀, hθbar, ?_⟩
  intro pBase Γf S F hT q hdiag hacc hrad hord params records h1 h2 h3 h4 h5 h6 h7 h8 B hB
  have hm := hCC S F hT q hdiag hacc hrad hord params records h1 h2 h3 h4 h5 h6 h7 h8 B hB
  obtain ⟨T₀, hT₀, hmain⟩ := hm
  refine ⟨T₀, hT₀, ?_⟩
  intro n θ hθ hθB H t ht Q hQ a hat hwin y x A A' hRA hRA' hε hD hdisj Λ hΛ X
    hclassA hclassA' hslab
  have hcA := hmain n θ hθ hθB t ht Q hQ a hat hwin y A hRA
  have hcB := hmain n θ hθ hθB t ht Q hQ a hat hwin x A' hRA'
  exact pairEDist_window_of_largeCap_count (H := H)
    (a := a) (t := t) (hat := hat) (params := params) (records n) (h6 n) (h5 n) hε hD
    hdisj A A' hΛ n₀ hclassA hclassA' hcA hcB hslab

end DifferentialGeometry.RicciFlow.LongTime
