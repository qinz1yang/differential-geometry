module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.TraceBallRicci
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.TraceLeftWindow
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.TraceCapAvoidance

public section

section

set_option autoImplicit false

noncomputable section

open Set DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry.RicciFlow.Surgery.Topology.BackwardPointTrace

universe u

theorem pair_distance_of_unexited_suffix
    {H : EventData.ObservedHistory.{u}} {a t : Icc (0 : ℝ) H.horizon} (hat : a ≤ t)
    {p q : (H.stageAt t).Carrier}
    (A : BackwardPointTrace H (H.activeStage a) (H.activeStage t) (H.activeStage_mono hat) p)
    (B : BackwardPointTrace H (H.activeStage a) (H.activeStage t) (H.activeStage_mono hat) q)
    {params : CutoffParameters}
    (records : ∀ e : Fin H.eventCount, GeometricCutoffRecord H e params)
    (hOld : ∀ e : Fin H.eventCount,
      (H.event e).old = (H.event e).transition.trace.retainedCore)
    (hcan : ∀ e b, ((records e).static b).hasCanonicalWindow)
    (hacc : params.modelAccuracy ≤ 1 / 2)
    (hD : DifferentialGeometry.Geometry.Neck.transitionEnd + 10 < params.modelRadius)
    {Λ : ℝ} (hΛ : 0 ≤ Λ) {X : ℝ≥0∞}
    (hprot : ∀ (v : Icc (0 : ℝ) H.horizon) (_hav : a < v) (_hvt : v ≤ t),
      (∀ (w : Icc (0 : ℝ) H.horizon) (haw : a ≤ w) (hwt : w ≤ t),
        v < w → w < t → A.pairEDist (hat := hat) B w haw hwt < X) →
      ∀ (e : Fin H.eventCount) (hf : H.activeStage a ≤ e.castSucc)
        (hl : e.succ ≤ H.activeStage t), H.time e.succ = (v : ℝ) → ∀ b,
      A.point e.succ (hf.trans e.castSucc_lt_succ.le) hl ∉
          ((records e).static b).window ''
            {z : DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow params.modelRadius |
              ‖z.val‖ ≤ DifferentialGeometry.Geometry.Neck.transitionEnd + 10} ∧
        B.point e.succ (hf.trans e.castSucc_lt_succ.le) hl ∉
          ((records e).static b).window ''
            {z : DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow params.modelRadius |
              ‖z.val‖ ≤ DifferentialGeometry.Geometry.Neck.transitionEnd + 10})
    (hmargin : A.pairEDist (hat := hat) B t hat le_rfl +
      ENNReal.ofReal (Λ * ((t : ℝ) - a)) < X)
    (hbound : ∀ (v : Icc (0 : ℝ) H.horizon) (hav : a ≤ v) (hvt : v ≤ t),
      (∀ (w : Icc (0 : ℝ) H.horizon) (haw : a ≤ w) (hwt : w ≤ t),
        v < w → w < t → A.pairEDist (hat := hat) B w haw hwt < X) →
      A.pairEDist (hat := hat) B v hav hvt ≤
        A.pairEDist (hat := hat) B t hat le_rfl +
          ENNReal.ofReal (Λ * ((t : ℝ) - v))) :
    ∀ (v : Icc (0 : ℝ) H.horizon) (hav : a ≤ v) (hvt : v ≤ t),
      A.pairEDist (hat := hat) B v hav hvt < X ∧
        A.pairEDist (hat := hat) B v hav hvt ≤
          A.pairEDist (hat := hat) B t hat le_rfl +
            ENNReal.ofReal (Λ * ((t : ℝ) - v)) := by
  classical
  let D : ℝ → ℝ≥0∞ := fun s => if hs : s ∈ Icc (a : ℝ) (t : ℝ) then
    A.pairEDist (hat := hat) B
      ⟨s, a.2.1.trans hs.1, hs.2.trans t.2.2⟩ hs.1 hs.2 else 0
  have hDval (v : Icc (0 : ℝ) H.horizon) (hav : a ≤ v) (hvt : v ≤ t) :
      D v = A.pairEDist (hat := hat) B v hav hvt := by
    simp only [D, dite_eq_left (show (v : ℝ) ∈ Icc (a : ℝ) (t : ℝ) from ⟨hav, hvt⟩)]
  have hmarginD : D t + ENNReal.ofReal (Λ * ((t : ℝ) - a)) < X := by
    rw [hDval t hat le_rfl]
    exact hmargin
  have hstep (s : ℝ) (hs : s ∈ Icc (a : ℝ) (t : ℝ))
      (hstay : ∀ w ∈ Ioo s (t : ℝ), D w < X) :
      D s ≤ D t + ENNReal.ofReal (Λ * ((t : ℝ) - s)) := by
    let v : Icc (0 : ℝ) H.horizon := ⟨s, a.2.1.trans hs.1, hs.2.trans t.2.2⟩
    have hb := hbound v hs.1 hs.2 (fun w haw hwt hvw hwt' => by
      rw [← hDval w haw hwt]
      exact hstay w ⟨hvw, hwt'⟩)
    simpa only [← hDval v hs.1 hs.2, ← hDval t hat le_rfl] using hb
  let S : Set ℝ := {s | a ≤ s ∧ s ≤ t ∧ ∀ w ∈ Icc s (t : ℝ), D w < X}
  have htS : (t : ℝ) ∈ S := by
    refine ⟨hat, le_rfl, ?_⟩
    intro w hw
    obtain rfl : w = (t : ℝ) := le_antisymm hw.2 hw.1
    exact le_self_add.trans_lt hmarginD
  have hne : S.Nonempty := ⟨t, htS⟩
  have hbdd : BddBelow S := ⟨a, fun s hs => hs.1⟩
  have hastar : (a : ℝ) ≤ sInf S := le_csInf hne fun s hs => hs.1
  have hstart : sInf S ≤ (t : ℝ) := csInf_le hbdd htS
  have hup : ∀ w ∈ Ioc (sInf S) (t : ℝ), D w < X := by
    intro w hw
    obtain ⟨s, hsS, hsw⟩ := exists_lt_of_csInf_lt hne hw.1
    exact hsS.2.2 w ⟨hsw.le, hw.2⟩
  have hstar_lt : D (sInf S) < X :=
    ((hstep (sInf S) ⟨hastar, hstart⟩ (fun w hw => hup w ⟨hw.1, hw.2.le⟩)).trans
      (add_le_add le_rfl (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_left (sub_le_sub_left hastar _) hΛ)))).trans_lt hmarginD
  have hstarS : sInf S ∈ S := by
    refine ⟨hastar, hstart, ?_⟩
    intro w hw
    rcases eq_or_lt_of_le hw.1 with h | h
    · rw [← h]
      exact hstar_lt
    · exact hup w ⟨h, hw.2⟩
  have hstar_eq : sInf S = (a : ℝ) := by
    by_contra hneq
    have hlt : (a : ℝ) < sInf S := lt_of_le_of_ne hastar (Ne.symm hneq)
    let v : Icc (0 : ℝ) H.horizon :=
      ⟨sInf S, a.2.1.trans hastar, hstart.trans t.2.2⟩
    have hpost : A.pairEDist (hat := hat) B v hlt.le hstart < X := by
      rw [← hDval v hlt.le hstart]
      exact hstar_lt
    obtain ⟨d, hd, hnear⟩ := A.exists_left_pair_distance_window (hat := hat) B
      records hOld hcan hacc hD v hlt hstart (hprot v hlt hstart (by
        intro w haw hwt hvw hwt'
        rw [← hDval w haw hwt]
        exact hup w ⟨hvw, hwt'.le⟩)) hpost
    let d' := (d + sInf S) / 2
    have hdd' : d < d' := by dsimp [d']; linarith [hd.2]
    have hd's : d' < sInf S := by dsimp [d']; linarith [hd.2]
    have had' : (a : ℝ) ≤ d' := hd.1.trans hdd'.le
    have hd'S : d' ∈ S := by
      refine ⟨had', hd's.le.trans hstart, ?_⟩
      intro w hw
      rcases lt_or_ge w (sInf S) with hwlt | hwge
      · let u : Icc (0 : ℝ) H.horizon :=
          ⟨w, a.2.1.trans (had'.trans hw.1), hw.2.trans t.2.2⟩
        rw [hDval u (had'.trans hw.1) hw.2]
        exact hnear u (had'.trans hw.1) hw.2 (hdd'.trans_le hw.1) hwlt
      · exact hstarS.2.2 w ⟨hwge, hw.2⟩
    have := csInf_le hbdd hd'S
    exact (not_lt_of_ge this) hd's
  intro v hav hvt
  have hstay : ∀ w ∈ Icc (a : ℝ) (t : ℝ), D w < X := by
    simpa only [hstar_eq] using hstarS.2.2
  refine ⟨?_, hbound v hav hvt ?_⟩
  · rw [← hDval v hav hvt]
    exact hstay v ⟨hav, hvt⟩
  · intro w haw hwt _ _
    rw [← hDval w haw hwt]
    exact hstay w ⟨haw, hwt⟩

end DifferentialGeometry.RicciFlow.Surgery.Topology.BackwardPointTrace
end
end

section

set_option autoImplicit false

noncomputable section

open Set DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry.RicciFlow.Surgery.Topology.BackwardPointTrace

universe u

theorem pair_distance_le_of_stage_ricci
    {H : EventData.ObservedHistory.{u}} {a t : Icc (0 : ℝ) H.horizon} (hat : a ≤ t)
    {p q : (H.stageAt t).Carrier}
    (A : BackwardPointTrace H (H.activeStage a) (H.activeStage t) (H.activeStage_mono hat) p)
    (B : BackwardPointTrace H (H.activeStage a) (H.activeStage t) (H.activeStage_mono hat) q)
    {params : CutoffParameters}
    (records : ∀ e : Fin H.eventCount, GeometricCutoffRecord H e params)
    (hOld : ∀ e : Fin H.eventCount,
      (H.event e).old = (H.event e).transition.trace.retainedCore)
    (hcan : ∀ e b, ((records e).static b).hasCanonicalWindow)
    (hacc : params.modelAccuracy ≤ 1 / 2)
    (hD : DifferentialGeometry.Geometry.Neck.transitionEnd + 10 < params.modelRadius)
    (v : Icc (0 : ℝ) H.horizon) (hav : a ≤ v) (hvt : v ≤ t)
    (hprot : ∀ (e : Fin H.eventCount) (hf : H.activeStage a ≤ e.castSucc)
      (hl : e.succ ≤ H.activeStage t), (v : ℝ) < H.time e.succ → ∀ b,
      A.point e.succ (hf.trans e.castSucc_lt_succ.le) hl ∉
          ((records e).static b).window ''
            {z : DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow params.modelRadius |
              ‖z.val‖ ≤ DifferentialGeometry.Geometry.Neck.transitionEnd + 10} ∧
        B.point e.succ (hf.trans e.castSucc_lt_succ.le) hl ∉
          ((records e).static b).window ''
            {z : DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow params.modelRadius |
              ‖z.val‖ ≤ DifferentialGeometry.Geometry.Neck.transitionEnd + 10})
    {ℓ : ℝ} (hℓ : 0 < ℓ)
    (hRic : ∀ (j : Fin (H.eventCount + 1)) (hf : H.activeStage a ≤ j)
      (hl : j ≤ H.activeStage t) (s : ℝ),
      (v : ℝ) < s → H.time j < s → s < t →
      (∀ e : Fin H.eventCount, j = e.castSucc → s < H.time e.succ) →
      ∀ z : (H.stage j).Carrier, ∀ ξ : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel z,
      (riemannianEDistOf (H.stageMetric j s) (A.point j hf hl) z < ENNReal.ofReal ℓ ∨
        riemannianEDistOf (H.stageMetric j s) (B.point j hf hl) z < ENNReal.ofReal ℓ) →
      ricciTensor (H.stageMetric j s) z ξ ξ ≤
        (3 / ℓ ^ 2) * (H.stageMetric j s).inner z ξ ξ) :
    A.pairEDist (hat := hat) B v hav hvt ≤
      A.pairEDist (hat := hat) B t hat le_rfl +
        ENNReal.ofReal ((8 / ℓ) * ((t : ℝ) - v)) := by
  have hchain := H.edist_le_of_stage_bounds (H.activeStage_mono hvt)
    (fun j hj1 hj2 => A.point j ((H.activeStage_mono hav).trans hj1) hj2)
    (fun j hj1 hj2 => B.point j ((H.activeStage_mono hav).trans hj1) hj2)
    (div_nonneg (by norm_num) hℓ.le) (H.activeStage_time_le v)
    (H.lt_time_succ_of_activeStage_eq v) hvt (H.activeStage_time_le t) (Λ := 8 / ℓ)
    (fun s hvs hjs hst => by
      apply H.smooth_distance_distortion (H.activeStage t) hℓ hst hjs
        (H.lt_time_succ_of_activeStage_eq t) t.2.2
      intro w hw z ξ hz
      exact hRic _ _ _ w (hvs.trans_lt hw.1) (hjs.trans_lt hw.1) hw.2
        (fun e he => hw.2.trans (H.lt_time_succ_of_activeStage_eq t e he)) z ξ hz)
    (fun e he1 he2 s hvs hjs hsτ => by
      let hf := (H.activeStage_mono hav).trans he1
      have hprotE := hprot e hf he2 (hvs.trans_lt hsτ)
      apply H.event_crossing_bound e (records e).static (hOld e) (hcan e) hacc hD
        (A.crossing e hf he2) (B.crossing e hf he2)
        (fun b => (hprotE b).1) (fun b => (hprotE b).2) hℓ hjs hsτ
      intro w hw z ξ hz
      have hwtop : w < (t : ℝ) := hw.2.trans_le
        ((H.time_strictMono.monotone he2).trans (H.activeStage_time_le t))
      apply hRic _ _ _ w (hvs.trans_lt hw.1) (hjs.trans_lt hw.1) hwtop ?_ z ξ hz
      intro e' he'
      obtain rfl : e = e' := Fin.castSucc_injective _ he'
      exact hw.2)
  exact hchain

theorem pair_firstExit_of_window_ricci
    {H : EventData.ObservedHistory.{u}} {a t : Icc (0 : ℝ) H.horizon} (hat : a ≤ t)
    {p q : (H.stageAt t).Carrier}
    (A : BackwardPointTrace H (H.activeStage a) (H.activeStage t) (H.activeStage_mono hat) p)
    (B : BackwardPointTrace H (H.activeStage a) (H.activeStage t) (H.activeStage_mono hat) q)
    {params : CutoffParameters}
    (records : ∀ e : Fin H.eventCount, GeometricCutoffRecord H e params)
    (hOld : ∀ e : Fin H.eventCount,
      (H.event e).old = (H.event e).transition.trace.retainedCore)
    (hcan : ∀ e b, ((records e).static b).hasCanonicalWindow)
    (hacc : params.modelAccuracy ≤ 1 / 2)
    (hD : DifferentialGeometry.Geometry.Neck.transitionEnd + 10 < params.modelRadius)
    {ℓ : ℝ} (hℓ : 0 < ℓ) {X : ℝ≥0∞}
    (hmargin : A.pairEDist (hat := hat) B t hat le_rfl +
      ENNReal.ofReal ((8 / ℓ) * ((t : ℝ) - a)) < X)
    (hprot : ∀ (v : Icc (0 : ℝ) H.horizon) (_hav : a ≤ v) (_hvt : v ≤ t),
      (∀ (w : Icc (0 : ℝ) H.horizon) (haw : a ≤ w) (hwt : w ≤ t),
        v < w → w < t → A.pairEDist (hat := hat) B w haw hwt < X) →
      ∀ (e : Fin H.eventCount) (hf : H.activeStage a ≤ e.castSucc)
        (hl : e.succ ≤ H.activeStage t), (v : ℝ) ≤ H.time e.succ → ∀ b,
      A.point e.succ (hf.trans e.castSucc_lt_succ.le) hl ∉
          ((records e).static b).window ''
            {z : DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow params.modelRadius |
              ‖z.val‖ ≤ DifferentialGeometry.Geometry.Neck.transitionEnd + 10} ∧
        B.point e.succ (hf.trans e.castSucc_lt_succ.le) hl ∉
          ((records e).static b).window ''
            {z : DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow params.modelRadius |
              ‖z.val‖ ≤ DifferentialGeometry.Geometry.Neck.transitionEnd + 10})
    (hRic : ∀ (v : Icc (0 : ℝ) H.horizon) (_hav : a ≤ v) (_hvt : v ≤ t),
      (∀ (w : Icc (0 : ℝ) H.horizon) (haw : a ≤ w) (hwt : w ≤ t),
        v < w → w < t → A.pairEDist (hat := hat) B w haw hwt < X) →
      ∀ (j : Fin (H.eventCount + 1)) (hf : H.activeStage a ≤ j)
        (hl : j ≤ H.activeStage t) (s : ℝ),
      (v : ℝ) < s → H.time j < s → s < t →
      (∀ e : Fin H.eventCount, j = e.castSucc → s < H.time e.succ) →
      ∀ z : (H.stage j).Carrier, ∀ ξ : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel z,
      (riemannianEDistOf (H.stageMetric j s) (A.point j hf hl) z < ENNReal.ofReal ℓ ∨
        riemannianEDistOf (H.stageMetric j s) (B.point j hf hl) z < ENNReal.ofReal ℓ) →
      ricciTensor (H.stageMetric j s) z ξ ξ ≤
        (3 / ℓ ^ 2) * (H.stageMetric j s).inner z ξ ξ) :
    ∀ (v : Icc (0 : ℝ) H.horizon) (hav : a ≤ v) (hvt : v ≤ t),
      A.pairEDist (hat := hat) B v hav hvt < X ∧
        A.pairEDist (hat := hat) B v hav hvt ≤
          A.pairEDist (hat := hat) B t hat le_rfl +
            ENNReal.ofReal ((8 / ℓ) * ((t : ℝ) - v)) := by
  refine A.pair_distance_of_unexited_suffix hat B records hOld hcan hacc hD
    (div_nonneg (by norm_num) hℓ.le) ?_ hmargin ?_
  · intro v hav hvt hstay e hf hl htime b
    exact hprot v hav.le hvt hstay e hf hl htime.ge b
  · intro v hav hvt hstay
    exact A.pair_distance_le_of_stage_ricci hat B records hOld hcan hacc hD v hav hvt
      (fun e hf hl he b => hprot v hav hvt hstay e hf hl he.le b) hℓ
      (hRic v hav hvt hstay)

end DifferentialGeometry.RicciFlow.Surgery.Topology.BackwardPointTrace
end
end

section

set_option autoImplicit false

noncomputable section

open Set DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff ENNReal NNReal

namespace DifferentialGeometry.RicciFlow.Surgery.Topology.BackwardPointTrace

universe u

theorem exists_pair_firstExit_of_good_ricci :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧
      ∀ {H : EventData.ObservedHistory.{u}} {a t : Icc (0 : ℝ) H.horizon} (hat : a ≤ t)
        {p q : (H.stageAt t).Carrier}
        (A : BackwardPointTrace H (H.activeStage a) (H.activeStage t)
          (H.activeStage_mono hat) p)
        (B : BackwardPointTrace H (H.activeStage a) (H.activeStage t)
          (H.activeStage_mono hat) q)
        {params : CutoffParameters}
        (records : ∀ e : Fin H.eventCount, GeometricCutoffRecord H e params)
        (_hOld : ∀ e : Fin H.eventCount,
          (H.event e).old = (H.event e).transition.trace.retainedCore)
        (_hcan : ∀ e b, ((records e).static b).hasCanonicalWindow)
        (_hacc : params.modelAccuracy ≤ ε₀) (_hm : 2 ≤ params.modelOrder)
        (_hD : DifferentialGeometry.Geometry.Neck.transitionEnd + 10 < params.modelRadius)
        {ε C1 C2 qcan M : ℝ} {Ctime : ℝ≥0} (_hM : 0 < M) (_hqM : qcan ≤ M)
        (_hscalarA : metricScalarAt (H.stageMetric (H.activeStage t) t) p ≤ M)
        (_hscalarB : metricScalarAt (H.stageMetric (H.activeStage t) t) q ≤ M)
        (_htime : Ctime * M * ((t : ℝ) - a) ≤ 1 / 2)
        (_hscale : ∀ (e : Fin H.eventCount), H.activeStage a ≤ e.castSucc →
          e.succ ≤ H.activeStage t → ∀ b, 4 * M < ((records e).static b).neck.scale)
        {ℓ : ℝ} (_hℓ : 0 < ℓ) {X : ℝ≥0∞}
        (_hmargin : A.pairEDist (hat := hat) B t hat le_rfl +
          ENNReal.ofReal ((8 / ℓ) * ((t : ℝ) - a)) < X)
        (_hgood : ∀ (v : Icc (0 : ℝ) H.horizon) (_hav : a ≤ v) (_hvt : v ≤ t),
          (∀ (w : Icc (0 : ℝ) H.horizon) (haw : a ≤ w) (hwt : w ≤ t),
            v < w → w < t → A.pairEDist (hat := hat) B w haw hwt < X) →
          ∀ (w : Icc (0 : ℝ) H.horizon) (haw : a ≤ w) (hwt : w ≤ t),
            v < w → w < t → ∀ z : (H.stageAt w).Carrier,
            (z = A.point (H.activeStage w) (H.activeStage_mono haw)
                (H.activeStage_mono hwt) ∨
              z = B.point (H.activeStage w) (H.activeStage_mono haw)
                (H.activeStage_mono hwt)) →
            qcan ≤ metricScalarAt (H.stageMetric (H.activeStage w) w) z →
            H.HasSpatialCanonicalTimeControl ε C1 C2 Ctime w z)
        (_hRic : ∀ (v : Icc (0 : ℝ) H.horizon) (_hav : a ≤ v) (_hvt : v ≤ t),
          (∀ (w : Icc (0 : ℝ) H.horizon) (haw : a ≤ w) (hwt : w ≤ t),
            v < w → w < t → A.pairEDist (hat := hat) B w haw hwt < X) →
          ∀ (j : Fin (H.eventCount + 1)) (hf : H.activeStage a ≤ j)
            (hl : j ≤ H.activeStage t) (s : ℝ),
            (v : ℝ) < s → H.time j < s → s < t →
            (∀ e : Fin H.eventCount, j = e.castSucc → s < H.time e.succ) →
            ∀ z : (H.stage j).Carrier, ∀ ξ : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel z,
            (riemannianEDistOf (H.stageMetric j s) (A.point j hf hl) z < ENNReal.ofReal ℓ ∨
              riemannianEDistOf (H.stageMetric j s) (B.point j hf hl) z < ENNReal.ofReal ℓ) →
            ricciTensor (H.stageMetric j s) z ξ ξ ≤
              (3 / ℓ ^ 2) * (H.stageMetric j s).inner z ξ ξ),
        ∀ (v : Icc (0 : ℝ) H.horizon) (hav : a ≤ v) (hvt : v ≤ t),
          A.pairEDist (hat := hat) B v hav hvt < X ∧
            A.pairEDist (hat := hat) B v hav hvt ≤
              A.pairEDist (hat := hat) B t hat le_rfl +
                ENNReal.ofReal ((8 / ℓ) * ((t : ℝ) - v)) := by
  obtain ⟨εcap, hεcap, hprotect⟩ := exists_trace_protection_of_good_suffix.{u}
  refine ⟨min εcap (1 / 2), lt_min hεcap (by norm_num), ?_⟩
  intro H a t hat p q A B params records hOld hcan hacc hm hD ε C1 C2 qcan M Ctime
    hM hqM hscalarA hscalarB htime hscale ℓ hℓ X hmargin hgood hRic
  have haccCap : params.modelAccuracy ≤ εcap := hacc.trans (min_le_left _ _)
  have haccHalf : params.modelAccuracy ≤ 1 / 2 := hacc.trans (min_le_right _ _)
  refine A.pair_firstExit_of_window_ricci hat B records hOld hcan haccHalf hD hℓ
    hmargin ?_ hRic
  intro v hav hvt hstay e hf hl hve b
  have htimeV : Ctime * M * ((t : ℝ) - v) ≤ 1 / 2 :=
    (mul_le_mul_of_nonneg_left (sub_le_sub_left (show (a : ℝ) ≤ v from hav) (t : ℝ))
      (mul_nonneg Ctime.coe_nonneg hM.le)).trans htime
  constructor
  · refine hprotect hat A records haccCap hm hcan hD (ε := ε) (C1 := C1) (C2 := C2)
      hM hqM ?_ hscalarA htimeV e hf hl hve b (hscale e hf hl b)
    intro w haw hwt hvw hwtlt hR
    exact hgood v hav hvt hstay w haw hwt hvw hwtlt _ (Or.inl rfl) hR
  · refine hprotect hat B records haccCap hm hcan hD (ε := ε) (C1 := C1) (C2 := C2)
      hM hqM ?_ hscalarB htimeV e hf hl hve b (hscale e hf hl b)
    intro w haw hwt hvw hwtlt hR
    exact hgood v hav hvt hstay w haw hwt hvw hwtlt _ (Or.inr rfl) hR

end DifferentialGeometry.RicciFlow.Surgery.Topology.BackwardPointTrace
end
end


set_option autoImplicit false

noncomputable section

open Set DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff ENNReal NNReal

namespace DifferentialGeometry.RicciFlow.Surgery.Topology.BackwardPointTrace

universe u

theorem exists_pair_firstExit_of_local_analytic :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧
      ∀ {H : EventData.ObservedHistory.{u}} {a t : Icc (0 : ℝ) H.horizon} (hat : a ≤ t)
        {p q : (H.stageAt t).Carrier}
        (A : BackwardPointTrace H (H.activeStage a) (H.activeStage t)
          (H.activeStage_mono hat) p)
        (B : BackwardPointTrace H (H.activeStage a) (H.activeStage t)
          (H.activeStage_mono hat) q)
        {params : CutoffParameters}
        (records : ∀ e : Fin H.eventCount, GeometricCutoffRecord H e params)
        (_hOld : ∀ e : Fin H.eventCount,
          (H.event e).old = (H.event e).transition.trace.retainedCore)
        (_hcan : ∀ e b, ((records e).static b).hasCanonicalWindow)
        (_hacc : params.modelAccuracy ≤ ε₀) (_hm : 2 ≤ params.modelOrder)
        (_hD : DifferentialGeometry.Geometry.Neck.transitionEnd + 10 < params.modelRadius)
        {ε C1 C2 qcan M Q a₀ K : ℝ} {Ctime Cgrad : ℝ≥0} (_hM : 0 < M) (_hqM : qcan ≤ M)
        (_hscalarA : metricScalarAt (H.stageMetric (H.activeStage t) t) p ≤ M)
        (_hscalarB : metricScalarAt (H.stageMetric (H.activeStage t) t) q ≤ M)
        (_htime : Ctime * M * ((t : ℝ) - a) ≤ 1 / 2)
        (_hscale : ∀ (e : Fin H.eventCount), H.activeStage a ≤ e.castSucc →
          e.succ ≤ H.activeStage t → ∀ b, 4 * M < ((records e).static b).neck.scale)
        {ℓ : ℝ} (_hℓ : 0 < ℓ) {X : ℝ≥0∞}
        (_ha₀ : 0 ≤ a₀) (_hQ : 0 < Q) (_hlate : 1 ≤ Q * (a : ℝ))
        (_hspace : (Cgrad : ℝ) * ℓ * Real.sqrt (2 * M) ≤ 1 / 4)
        (_hKℓ : K * ℓ ^ 2 ≤ 1)
        (_hK : 2 * Real.sqrt 3 * (4 * M / Q + max (8 * M / Q) (2 * Real.exp 4)) * Q ≤ K)
        (_hmargin : A.pairEDist (hat := hat) B t hat le_rfl +
          ENNReal.ofReal ((8 / ℓ) * ((t : ℝ) - a)) < X)
        (_hgood : ∀ (v : Icc (0 : ℝ) H.horizon) (_hav : a ≤ v) (_hvt : v ≤ t),
          (∀ (w : Icc (0 : ℝ) H.horizon) (haw : a ≤ w) (hwt : w ≤ t),
            v < w → w < t → A.pairEDist (hat := hat) B w haw hwt < X) →
          ∀ (w : Icc (0 : ℝ) H.horizon) (haw : a ≤ w) (hwt : w ≤ t),
            v < w → w < t → ∀ z : (H.stageAt w).Carrier,
            (z = A.point (H.activeStage w) (H.activeStage_mono haw)
                (H.activeStage_mono hwt) ∨
              z = B.point (H.activeStage w) (H.activeStage_mono haw)
                (H.activeStage_mono hwt)) →
            qcan ≤ metricScalarAt (H.stageMetric (H.activeStage w) w) z →
            H.HasSpatialCanonicalTimeControl ε C1 C2 Ctime w z)
        (_hgrad : ∀ (v : Icc (0 : ℝ) H.horizon) (_hav : a ≤ v) (_hvt : v ≤ t),
          (∀ (w : Icc (0 : ℝ) H.horizon) (haw : a ≤ w) (hwt : w ≤ t),
            v < w → w < t → A.pairEDist (hat := hat) B w haw hwt < X) →
          ∀ (w : Icc (0 : ℝ) H.horizon) (haw : a ≤ w) (hwt : w ≤ t),
            v < w → w < t → H.time (H.activeStage w) < (w : ℝ) →
            ∀ z : (H.stageAt w).Carrier,
            (z ∈ riemannianBallOf (H.stageMetric (H.activeStage w) w)
                (A.point (H.activeStage w) (H.activeStage_mono haw)
                  (H.activeStage_mono hwt)) (2 * ℓ) ∨
              z ∈ riemannianBallOf (H.stageMetric (H.activeStage w) w)
                (B.point (H.activeStage w) (H.activeStage_mono haw)
                  (H.activeStage_mono hwt)) (2 * ℓ)) →
            qcan < metricScalarAt (H.stageMetric (H.activeStage w) w) z →
            ∀ ξ : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel z,
              |(show ℝ from mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel 𝓘(ℝ, ℝ)
                (metricScalarAt (H.stageMetric (H.activeStage w) w)) z ξ)| ≤
                Cgrad * metricScalarAt (H.stageMetric (H.activeStage w) w) z *
                  Real.sqrt (metricScalarAt (H.stageMetric (H.activeStage w) w) z) *
                  Real.sqrt ((H.stageMetric (H.activeStage w) w).inner z ξ ξ))
        (_hpin : ∀ (v : Icc (0 : ℝ) H.horizon) (_hav : a ≤ v) (_hvt : v ≤ t),
          (∀ (w : Icc (0 : ℝ) H.horizon) (haw : a ≤ w) (hwt : w ≤ t),
            v < w → w < t → A.pairEDist (hat := hat) B w haw hwt < X) →
          ∀ (w : Icc (0 : ℝ) H.horizon) (haw : a ≤ w) (hwt : w ≤ t),
            v < w → w < t → H.time (H.activeStage w) < (w : ℝ) →
            ∀ z : (H.stageAt w).Carrier,
            (z ∈ riemannianBallOf (H.stageMetric (H.activeStage w) w)
                (A.point (H.activeStage w) (H.activeStage_mono haw)
                  (H.activeStage_mono hwt)) ℓ ∨
              z ∈ riemannianBallOf (H.stageMetric (H.activeStage w) w)
                (B.point (H.activeStage w) (H.activeStage_mono haw)
                  (H.activeStage_mono hwt)) ℓ) →
            InFixedHamiltonIveyRegion (H.stageMetric (H.activeStage w) w) (a₀ + w) z),
        ∀ (v : Icc (0 : ℝ) H.horizon) (hav : a ≤ v) (hvt : v ≤ t),
          A.pairEDist (hat := hat) B v hav hvt < X ∧
            A.pairEDist (hat := hat) B v hav hvt ≤
              A.pairEDist (hat := hat) B t hat le_rfl +
                ENNReal.ofReal ((8 / ℓ) * ((t : ℝ) - v)) := by
  obtain ⟨ε₀, hε₀, hfirst⟩ := exists_pair_firstExit_of_good_ricci.{u}
  refine ⟨ε₀, hε₀, ?_⟩
  intro H a t hat p q A B params records hOld hcan hacc hm hD ε C1 C2 qcan M Q a₀ K Ctime
    Cgrad hM hqM hscalarA hscalarB htime hscale ℓ hℓ X ha₀ hQ hlate hspace hKℓ hK
    hmargin hgood hgrad hpin
  refine hfirst hat A B records hOld hcan hacc hm hD hM hqM hscalarA hscalarB htime hscale
    hℓ hmargin hgood ?_
  intro v hav hvt hstay j hf hl s hvs hjs hst hnext z ξ hz
  let w : Icc (0 : ℝ) H.horizon := ⟨s, v.2.1.trans hvs.le, hst.le.trans t.2.2⟩
  have haw : a ≤ w := (show (a : ℝ) ≤ v from hav).trans hvs.le
  have hwt : w ≤ t := hst.le
  have hact : H.activeStage w = j :=
    H.activeStage_eq_of_regular_stage w j hjs.le hnext
  subst j
  have htimeV : Ctime * M * ((t : ℝ) - v) ≤ 1 / 2 :=
    (mul_le_mul_of_nonneg_left (sub_le_sub_left (show (a : ℝ) ≤ v from hav) (t : ℝ))
      (mul_nonneg Ctime.coe_nonneg hM.le)).trans htime
  have hlateW : 1 ≤ Q * (w : ℝ) :=
    hlate.trans (mul_le_mul_of_nonneg_left (show (a : ℝ) ≤ w from haw) hQ.le)
  rcases hz with hz | hz
  · exact A.ricci_on_ball_of_good_suffix hat hM hqM
      (fun u hau hut hvu hutlt hR =>
        hgood v hav hvt hstay u hau hut hvu hutlt _ (Or.inl rfl) hR)
      hscalarA htimeV w haw hvs hwt hjs
      (fun y hy hR η => hgrad v hav hvt hstay w haw hwt hvs hst hjs y (Or.inl hy) hR η)
      ha₀ hQ hlateW hℓ hspace hKℓ hK z
      (hpin v hav hvt hstay w haw hwt hvs hst hjs z (Or.inl hz)) hz ξ
  · exact B.ricci_on_ball_of_good_suffix hat hM hqM
      (fun u hau hut hvu hutlt hR =>
        hgood v hav hvt hstay u hau hut hvu hutlt _ (Or.inr rfl) hR)
      hscalarB htimeV w haw hvs hwt hjs
      (fun y hy hR η => hgrad v hav hvt hstay w haw hwt hvs hst hjs y (Or.inr hy) hR η)
      ha₀ hQ hlateW hℓ hspace hKℓ hK z
      (hpin v hav hvt hstay w haw hwt hvs hst hjs z (Or.inr hz)) hz ξ

end DifferentialGeometry.RicciFlow.Surgery.Topology.BackwardPointTrace
