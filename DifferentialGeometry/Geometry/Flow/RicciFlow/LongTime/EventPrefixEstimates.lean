module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.EventPrefixTransport
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.HistoryExtensionTransport
public import DifferentialGeometry.Analysis.Asymptotics.WindowBounds
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.HistoryNoncollapsePrefix.Basic
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.CenterHistoryDistance

public section

set_option autoImplicit false

noncomputable section

open Set Filter Function
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open scoped Manifold NNReal Topology ContDiff ENNReal

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

open DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood (SpatialCanonicalWitness)

namespace RetainedCoreHistory

theorem pt_index (H : EventData.ObservedHistory.{u})
    (P : ∀ m : Fin (H.eventCount + 1), (H.stage m).Carrier → Prop)
    {m m' : Fin (H.eventCount + 1)} (hm : m = m') {x : (H.stage m).Carrier}
    {x' : (H.stage m').Carrier} (hx : HEq x x') (h : P m' x') : P m x := by
  subst hm
  obtain rfl := eq_of_heq hx
  exact h

theorem riemannianEDistOf_congr (H : EventData.ObservedHistory.{u}) {m m' : Fin (H.eventCount + 1)}
    (hm : m = m') (w : ℝ) (g : (H.stage m).Metric) (hg : g = H.stageMetric m w)
    (a b : (H.stage m).Carrier) (a' b' : (H.stage m').Carrier) (ha : HEq a a') (hb : HEq b b') :
    riemannianEDistOf g a b = riemannianEDistOf (H.stageMetric m' w) a' b' := by
  subst hg
  subst hm
  exact DifferentialGeometry.RicciFlow.LongTime.edist_heq rfl HEq.rfl ha hb

theorem scalar_congr (H : EventData.ObservedHistory.{u}) {m m' : Fin (H.eventCount + 1)}
    (hm : m = m') (w : ℝ) (g : (H.stage m).Metric) (hg : g = H.stageMetric m w)
    (a : (H.stage m).Carrier) (a' : (H.stage m').Carrier) (ha : HEq a a') :
    metricScalarAt g a = metricScalarAt (H.stageMetric m' w) a' := by
  subst hg
  subst hm
  exact _root_.DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness.metricScalarAt_eq_of_heq rfl HEq.rfl ha

variable (K : RetainedCoreHistory.{u})

theorem timeControl_of_eventPrefix (j : Fin K.eventCount) {T : ℝ}
    (hjT : K.time j.castSucc < T) (hTj : T < K.time j.succ)
    (v : Icc (0 : ℝ) (K.eventPrefix j T hjT hTj).toHistory.horizon)
    (v' : Icc (0 : ℝ) K.toHistory.horizon) (hvv : (v : ℝ) = v')
    (z : ((K.eventPrefix j T hjT hTj).toHistory.stageAt v).Carrier)
    (z' : (K.toHistory.stageAt v').Carrier) (hz : HEq z z') {eps C1 C2 : ℝ} {Ct : ℝ≥0}
    (h : K.toHistory.HasSpatialCanonicalTimeControl eps C1 C2 Ct v' z') :
    (K.eventPrefix j T hjT hTj).toHistory.HasSpatialCanonicalTimeControl eps C1 C2 Ct v z := by
  have hTH : T ≤ K.horizon := hTj.le.trans (K.toHistory.time_le_horizon_at j.succ)
  have hidx : Fin.castLE (Nat.succ_le_succ (Nat.le_of_lt_succ j.castSucc.isLt))
      ((K.eventPrefix j T hjT hTj).toHistory.activeStage v) = K.toHistory.activeStage v' :=
    Fin.ext (K.eventPrefix_activeStage_val j hjT hTj v v' hvv)
  have hP := pt_index K.toHistory
    (fun m pt => (∃ W : SpatialCanonicalWitness (K.toHistory.stageMetric m v) eps C1 C2 pt,
        W.capTubeHasNeckChart eps) ∧
      (K.toHistory.time m < (v : ℝ) → (v : ℝ) < K.toHistory.horizon →
        |derivWithin (fun t => metricScalarAt (K.toHistory.stageMetric m t) pt)
          (Iic (v : ℝ)) v| ≤ Ct * metricScalarAt (K.toHistory.stageMetric m v) pt ^ 2))
    hidx hz (by rw [hvv]; exact h)
  have hfun : (K.eventPrefix j T hjT hTj).toHistory.stageMetric
      ((K.eventPrefix j T hjT hTj).toHistory.activeStage v) =
      K.toHistory.stageMetric (Fin.castLE (Nat.succ_le_succ (Nat.le_of_lt_succ j.castSucc.isLt))
        ((K.eventPrefix j T hjT hTj).toHistory.activeStage v)) :=
    funext fun w => K.eventPrefix_stageMetric j hjT hTj _ w
  unfold EventData.ObservedHistory.HasSpatialCanonicalTimeControl
  rw [hfun]
  exact ⟨hP.1, fun h1 h2 => hP.2 h1 (lt_of_lt_of_le h2 hTH)⟩

theorem hgood_of_eventPrefix (j : Fin K.eventCount) {T : ℝ}
    (hjT : K.time j.castSucc < T) (hTj : T < K.time j.succ)
    (E : EventData.ObservedHistory.{u}) (hE : E = (K.eventPrefix j T hjT hTj).toHistory)
    (τ : Icc (0 : ℝ) E.horizon) (τ' : Icc (0 : ℝ) K.toHistory.horizon) (hττ : (τ : ℝ) = τ')
    (yE : (E.stageAt τ).Carrier) (yK : (K.toHistory.stageAt τ').Carrier) (hy : HEq yE yK)
    (TnK aK : Icc (0 : ℝ) K.toHistory.horizon) (haTK : aK ≤ TnK) (hsTK : τ' ≤ TnK)
    (hasK : aK ≤ τ') (pTK : (K.toHistory.stageAt TnK).Carrier)
    (seedK : BackwardPointTrace K.toHistory (K.toHistory.activeStage aK)
      (K.toHistory.activeStage TnK) (K.toHistory.activeStage_mono haTK) pTK)
    (TnE aE : Icc (0 : ℝ) E.horizon) (haTE : aE ≤ TnE) (hsTE : τ ≤ TnE) (hasE : aE ≤ τ)
    (pTE : (E.stageAt TnE).Carrier)
    (seedE : BackwardPointTrace E (E.activeStage aE) (E.activeStage TnE)
      (E.activeStage_mono haTE) pTE)
    (haa : (aK : ℝ) ≤ aE)
    (hseed : ∀ (v : Icc (0 : ℝ) E.horizon) (v' : Icc (0 : ℝ) K.toHistory.horizon),
      (v : ℝ) = v' →
      ∀ (h1 : E.activeStage aE ≤ E.activeStage v) (h2 : E.activeStage v ≤ E.activeStage TnE)
        (h1' : K.toHistory.activeStage aK ≤ K.toHistory.activeStage v')
        (h2' : K.toHistory.activeStage v' ≤ K.toHistory.activeStage TnK),
        HEq (seedE.point (E.activeStage v) h1 h2)
          (seedK.point (K.toHistory.activeStage v') h1' h2'))
    {eps C1 C2 Cg L Rn : ℝ} {Ct : ℝ≥0}
    (hK : ∀ (v : Icc (0 : ℝ) K.toHistory.horizon) (hav : aK ≤ v) (hvs : v ≤ τ'),
      (τ' : ℝ) - L ^ 2 / Rn ≤ (v : ℝ) →
      ∀ z : (K.toHistory.stageAt v).Carrier,
        riemannianEDistOf (K.toHistory.stageMetric (K.toHistory.activeStage v) v)
            (seedK.point (K.toHistory.activeStage v) (K.toHistory.activeStage_mono hav)
              (K.toHistory.activeStage_mono (hvs.trans hsTK))) z ≤
          riemannianEDistOf (K.toHistory.stageMetric (K.toHistory.activeStage τ') τ')
              (seedK.point (K.toHistory.activeStage τ') (K.toHistory.activeStage_mono hasK)
                (K.toHistory.activeStage_mono hsTK)) yK +
            ENNReal.ofReal (L / Real.sqrt Rn) →
        Cg * Rn ≤ metricScalarAt (K.toHistory.stageMetric (K.toHistory.activeStage v) v) z →
        K.toHistory.HasSpatialCanonicalTimeControl eps C1 C2 Ct v z) :
    ∀ (v : Icc (0 : ℝ) E.horizon) (hav : aE ≤ v) (hvs : v ≤ τ),
      (τ : ℝ) - L ^ 2 / Rn ≤ (v : ℝ) →
      ∀ z : (E.stageAt v).Carrier,
        riemannianEDistOf (E.stageMetric (E.activeStage v) v)
            (seedE.point (E.activeStage v) (E.activeStage_mono hav)
              (E.activeStage_mono (hvs.trans hsTE))) z ≤
          riemannianEDistOf (E.stageMetric (E.activeStage τ) τ)
              (seedE.point (E.activeStage τ) (E.activeStage_mono hasE)
                (E.activeStage_mono hsTE)) yE +
            ENNReal.ofReal (L / Real.sqrt Rn) →
        Cg * Rn ≤ metricScalarAt (E.stageMetric (E.activeStage v) v) z →
        E.HasSpatialCanonicalTimeControl eps C1 C2 Ct v z := by
  subst hE
  intro v hav hvs hL z hd hs
  have hTH : T ≤ K.horizon := hTj.le.trans (K.toHistory.time_le_horizon_at j.succ)
  let v' : Icc (0 : ℝ) K.toHistory.horizon := ⟨v, v.2.1, v.2.2.trans hTH⟩
  have hidx : Fin.castLE (Nat.succ_le_succ (Nat.le_of_lt_succ j.castSucc.isLt))
      ((K.eventPrefix j T hjT hTj).toHistory.activeStage v) = K.toHistory.activeStage v' :=
    Fin.ext (K.eventPrefix_activeStage_val j hjT hTj v v' rfl)
  have hidxτ : Fin.castLE (Nat.succ_le_succ (Nat.le_of_lt_succ j.castSucc.isLt))
      ((K.eventPrefix j T hjT hTj).toHistory.activeStage τ) = K.toHistory.activeStage τ' :=
    Fin.ext (K.eventPrefix_activeStage_val j hjT hTj τ τ' hττ)
  let z' : (K.toHistory.stageAt v').Carrier :=
    cast (congrArg (fun m => (K.stage m).Carrier) hidx) z
  have hzz : HEq z z' := (cast_heq _ _).symm
  have hav' : aK ≤ v' := show (aK : ℝ) ≤ v from haa.trans hav
  have hvs' : v' ≤ τ' := show (v : ℝ) ≤ τ' from hττ ▸ hvs
  have hL' : (τ' : ℝ) - L ^ 2 / Rn ≤ (v' : ℝ) := hττ ▸ hL
  have hmetv := K.eventPrefix_stageMetric j hjT hTj
    ((K.eventPrefix j T hjT hTj).toHistory.activeStage v) v
  have hmetτ := K.eventPrefix_stageMetric j hjT hTj
    ((K.eventPrefix j T hjT hTj).toHistory.activeStage τ) τ
  rw [hττ] at hmetτ
  have e1 := riemannianEDistOf_congr K.toHistory hidx v _ hmetv
    (seedE.point ((K.eventPrefix j T hjT hTj).toHistory.activeStage v)
      ((K.eventPrefix j T hjT hTj).toHistory.activeStage_mono hav)
      ((K.eventPrefix j T hjT hTj).toHistory.activeStage_mono (hvs.trans hsTE))) z _ z'
    (hseed v v' rfl _ _ (K.toHistory.activeStage_mono hav')
      (K.toHistory.activeStage_mono (hvs'.trans hsTK))) hzz
  have e2 := riemannianEDistOf_congr K.toHistory hidxτ τ' _ hmetτ
    (seedE.point ((K.eventPrefix j T hjT hTj).toHistory.activeStage τ)
      ((K.eventPrefix j T hjT hTj).toHistory.activeStage_mono hasE)
      ((K.eventPrefix j T hjT hTj).toHistory.activeStage_mono hsTE)) yE _ yK
    (hseed τ τ' hττ _ _ (K.toHistory.activeStage_mono hasK)
      (K.toHistory.activeStage_mono hsTK)) hy
  have e3 := _root_.DifferentialGeometry.RicciFlow.Surgery.Topology.RetainedCoreHistory.scalar_congr K.toHistory hidx v _ hmetv z z' hzz
  rw [hττ] at hd
  have hd' := (e1.symm.trans_le hd).trans_eq
    (congrArg (fun a => a + ENNReal.ofReal (L / Real.sqrt Rn)) e2)
  exact K.timeControl_of_eventPrefix j hjT hTj v v' rfl z z' hzz
    (hK v' hav' hvs' hL' z' hd' (hs.trans_eq e3))

theorem seed_trace_distance_of_eventPrefix (j : Fin K.eventCount) {T : ℝ}
    (hjT : K.time j.castSucc < T) (hTj : T < K.time j.succ)
    (E : EventData.ObservedHistory.{u}) (hE : E = (K.eventPrefix j T hjT hTj).toHistory)
    (τ : Icc (0 : ℝ) E.horizon) (τ' : Icc (0 : ℝ) K.toHistory.horizon) (hττ : (τ : ℝ) = τ')
    (yE : (E.stageAt τ).Carrier) (yK : (K.toHistory.stageAt τ').Carrier) (hy : HEq yE yK)
    (TnK aK : Icc (0 : ℝ) K.toHistory.horizon) (haTK : aK ≤ TnK) (hsTK : τ' ≤ TnK)
    (hasK : aK ≤ τ') (pTK : (K.toHistory.stageAt TnK).Carrier)
    (seedK : BackwardPointTrace K.toHistory (K.toHistory.activeStage aK)
      (K.toHistory.activeStage TnK) (K.toHistory.activeStage_mono haTK) pTK)
    (TnE aE : Icc (0 : ℝ) E.horizon) (haTE : aE ≤ TnE) (hsTE : τ ≤ TnE) (hasE : aE ≤ τ)
    (pTE : (E.stageAt TnE).Carrier)
    (seedE : BackwardPointTrace E (E.activeStage aE) (E.activeStage TnE)
      (E.activeStage_mono haTE) pTE)
    (haa : (aK : ℝ) ≤ aE)
    (hseed : ∀ (v : Icc (0 : ℝ) E.horizon) (v' : Icc (0 : ℝ) K.toHistory.horizon),
      (v : ℝ) = v' →
      ∀ (h1 : E.activeStage aE ≤ E.activeStage v) (h2 : E.activeStage v ≤ E.activeStage TnE)
        (h1' : K.toHistory.activeStage aK ≤ K.toHistory.activeStage v')
        (h2' : K.toHistory.activeStage v' ≤ K.toHistory.activeStage TnK),
        HEq (seedE.point (E.activeStage v) h1 h2)
          (seedK.point (K.toHistory.activeStage v') h1' h2'))
    {ρ θ : ℝ} {δ : ℝ≥0∞}
    (hK : ∀ x ∈ riemannianBallOf (K.toHistory.stageMetric (K.toHistory.activeStage τ') τ') yK ρ,
      ∀ (v : Icc (0 : ℝ) K.toHistory.horizon) (hav : aK ≤ v) (hvs : v ≤ τ'),
        (τ' : ℝ) - θ ≤ v →
      ∀ tr : BackwardPointTrace K.toHistory (K.toHistory.activeStage v)
          (K.toHistory.activeStage τ') (K.toHistory.activeStage_mono hvs) x,
        riemannianEDistOf (K.toHistory.stageMetric (K.toHistory.activeStage v) v)
            (seedK.point (K.toHistory.activeStage v) (K.toHistory.activeStage_mono hav)
              (K.toHistory.activeStage_mono (hvs.trans hsTK)))
            (tr.point (K.toHistory.activeStage v) le_rfl (K.toHistory.activeStage_mono hvs)) ≤
          riemannianEDistOf (K.toHistory.stageMetric (K.toHistory.activeStage τ') τ')
              (seedK.point (K.toHistory.activeStage τ') (K.toHistory.activeStage_mono hasK)
                (K.toHistory.activeStage_mono hsTK)) yK + δ) :
    ∀ x ∈ riemannianBallOf (E.stageMetric (E.activeStage τ) τ) yE ρ,
      ∀ (v : Icc (0 : ℝ) E.horizon) (hav : aE ≤ v) (hvs : v ≤ τ), (τ : ℝ) - θ ≤ v →
      ∀ tr : BackwardPointTrace E (E.activeStage v) (E.activeStage τ)
          (E.activeStage_mono hvs) x,
        riemannianEDistOf (E.stageMetric (E.activeStage v) v)
            (seedE.point (E.activeStage v) (E.activeStage_mono hav)
              (E.activeStage_mono (hvs.trans hsTE)))
            (tr.point (E.activeStage v) le_rfl (E.activeStage_mono hvs)) ≤
          riemannianEDistOf (E.stageMetric (E.activeStage τ) τ)
              (seedE.point (E.activeStage τ) (E.activeStage_mono hasE)
                (E.activeStage_mono hsTE)) yE + δ := by
  subst hE
  intro x hx v hav hvs hθ tr
  have hTH : T ≤ K.horizon := hTj.le.trans (K.toHistory.time_le_horizon_at j.succ)
  let v' : Icc (0 : ℝ) K.toHistory.horizon := ⟨v, v.2.1, v.2.2.trans hTH⟩
  have hidxτ : Fin.castLE (Nat.succ_le_succ (Nat.le_of_lt_succ j.castSucc.isLt))
      ((K.eventPrefix j T hjT hTj).toHistory.activeStage τ) = K.toHistory.activeStage τ' :=
    Fin.ext (K.eventPrefix_activeStage_val j hjT hTj τ τ' hττ)
  let x' : (K.toHistory.stageAt τ').Carrier :=
    cast (congrArg (fun m => (K.stage m).Carrier) hidxτ) x
  have hxx : HEq x x' := (cast_heq _ _).symm
  have hx' := K.mem_ball_of_eventPrefix j hjT hTj τ τ' hττ yE x yK x' hy hxx ρ hx
  have hav' : aK ≤ v' := show (aK : ℝ) ≤ v from haa.trans hav
  have hvs' : v' ≤ τ' := show (v : ℝ) ≤ τ' from hττ ▸ hvs
  have hθ' : (τ' : ℝ) - θ ≤ (v' : ℝ) := hττ ▸ hθ
  have h := K.forall_trace_eventPrefix j hjT hTj τ v hvs τ' v' hττ rfl x x' hxx
    (fun m pt => ∀ sp : (K.stage m).Carrier,
      HEq sp (seedK.point (K.toHistory.activeStage v') (K.toHistory.activeStage_mono hav')
        (K.toHistory.activeStage_mono (hvs'.trans hsTK))) →
      riemannianEDistOf (K.toHistory.stageMetric m v) sp pt ≤
        riemannianEDistOf (K.toHistory.stageMetric (K.toHistory.activeStage τ') τ')
            (seedK.point (K.toHistory.activeStage τ') (K.toHistory.activeStage_mono hasK)
              (K.toHistory.activeStage_mono hsTK)) yK + δ)
    (fun hvτ' tr' sp hsp => by
      obtain rfl := eq_of_heq hsp
      exact hK x' hx' v' hav' hvτ' hθ' tr') tr
  have hmetv := K.eventPrefix_stageMetric j hjT hTj
    ((K.eventPrefix j T hjT hTj).toHistory.activeStage v) v
  have hmetτ := K.eventPrefix_stageMetric j hjT hTj
    ((K.eventPrefix j T hjT hTj).toHistory.activeStage τ) τ
  rw [hττ] at hmetτ
  have e2 := riemannianEDistOf_congr K.toHistory hidxτ τ' _ hmetτ
    (seedE.point ((K.eventPrefix j T hjT hTj).toHistory.activeStage τ)
      ((K.eventPrefix j T hjT hTj).toHistory.activeStage_mono hasE)
      ((K.eventPrefix j T hjT hTj).toHistory.activeStage_mono hsTE)) yE _ yK
    (hseed τ τ' hττ _ _ (K.toHistory.activeStage_mono hasK)
      (K.toHistory.activeStage_mono hsTK)) hy
  have e1 := riemannianEDistOf_congr K.toHistory rfl v _ hmetv
    (seedE.point ((K.eventPrefix j T hjT hTj).toHistory.activeStage v)
      ((K.eventPrefix j T hjT hTj).toHistory.activeStage_mono hav)
      ((K.eventPrefix j T hjT hTj).toHistory.activeStage_mono (hvs.trans hsTE)))
    (tr.point ((K.eventPrefix j T hjT hTj).toHistory.activeStage v) le_rfl
      ((K.eventPrefix j T hjT hTj).toHistory.activeStage_mono hvs)) _ _ HEq.rfl HEq.rfl
  have hfn := h (seedE.point ((K.eventPrefix j T hjT hTj).toHistory.activeStage v)
      ((K.eventPrefix j T hjT hTj).toHistory.activeStage_mono hav)
      ((K.eventPrefix j T hjT hTj).toHistory.activeStage_mono (hvs.trans hsTE)))
    (hseed v v' rfl _ _ (K.toHistory.activeStage_mono hav')
      (K.toHistory.activeStage_mono (hvs'.trans hsTK)))
  rw [hττ]
  exact (e1.trans_le hfn).trans_eq
    (congrArg (fun a => a + δ) e2.symm)

theorem exists_seed_eventPrefix (j : Fin K.eventCount) {T : ℝ}
    (hjT : K.time j.castSucc < T) (hTj : T < K.time j.succ)
    (E : EventData.ObservedHistory.{u}) (hE : E = (K.eventPrefix j T hjT hTj).toHistory)
    (τ : Icc (0 : ℝ) E.horizon) (τ' : Icc (0 : ℝ) K.toHistory.horizon) (hττ : (τ : ℝ) = τ')
    (TnK aK : Icc (0 : ℝ) K.toHistory.horizon) (haTK : aK ≤ TnK) (hsTK : τ' ≤ TnK)
    (pTK : (K.toHistory.stageAt TnK).Carrier)
    (seedK : BackwardPointTrace K.toHistory (K.toHistory.activeStage aK)
      (K.toHistory.activeStage TnK) (K.toHistory.activeStage_mono haTK) pTK)
    (a : ℝ) (haK : (aK : ℝ) ≤ a) (haτ : a ≤ τ) :
    ∃ (aE : Icc (0 : ℝ) E.horizon) (haTE : aE ≤ τ) (pTE : (E.stageAt τ).Carrier)
      (seedE : BackwardPointTrace E (E.activeStage aE) (E.activeStage τ)
        (E.activeStage_mono haTE) pTE),
      (aE : ℝ) = a ∧
      ∀ (v : Icc (0 : ℝ) E.horizon) (v' : Icc (0 : ℝ) K.toHistory.horizon), (v : ℝ) = v' →
      ∀ (h1 : E.activeStage aE ≤ E.activeStage v) (h2 : E.activeStage v ≤ E.activeStage τ)
        (h1' : K.toHistory.activeStage aK ≤ K.toHistory.activeStage v')
        (h2' : K.toHistory.activeStage v' ≤ K.toHistory.activeStage TnK),
        HEq (seedE.point (E.activeStage v) h1 h2)
          (seedK.point (K.toHistory.activeStage v') h1' h2') := by
  subst hE
  have haH : a ≤ (K.eventPrefix j T hjT hTj).toHistory.horizon := haτ.trans τ.2.2
  let aE : Icc (0 : ℝ) (K.eventPrefix j T hjT hTj).toHistory.horizon := ⟨a, aK.2.1.trans haK, haH⟩
  have haTE : aE ≤ τ := haτ
  let a' : Icc (0 : ℝ) K.toHistory.horizon :=
    ⟨a, aK.2.1.trans haK, (haτ.trans (le_of_eq hττ)).trans τ'.2.2⟩
  have haKτ' : aK ≤ τ' := by
    change (aK : ℝ) ≤ (τ' : ℝ)
    rw [← hττ]
    exact haK.trans haτ
  obtain ⟨_, _, seedR, hseedR⟩ := seedK.exists_restrict haTK haKτ' hsTK
  have hva : (K.toHistory.activeStage aK).val ≤
      ((K.eventPrefix j T hjT hTj).toHistory.activeStage aE).val := by
    have h1 := Fin.le_iff_val_le_val.mp (K.toHistory.activeStage_mono (show aK ≤ a' from haK))
    have h2 := K.eventPrefix_activeStage_val j hjT hTj aE a' rfl
    omega
  have hvt : (K.toHistory.activeStage τ').val =
      ((K.eventPrefix j T hjT hTj).toHistory.activeStage τ).val :=
    (K.eventPrefix_activeStage_val j hjT hTj τ τ' hττ).symm
  refine ⟨aE, haTE, seedR.point
      (Fin.castLE (Nat.succ_le_succ (Nat.le_of_lt_succ j.castSucc.isLt))
        ((K.eventPrefix j T hjT hTj).toHistory.activeStage τ))
      (Fin.le_iff_val_le_val.mpr (show (K.toHistory.activeStage aK).val ≤
          ((K.eventPrefix j T hjT hTj).toHistory.activeStage τ).val from by
        have h1 := Fin.le_iff_val_le_val.mp
          ((K.eventPrefix j T hjT hTj).toHistory.activeStage_mono haTE)
        omega))
      (Fin.le_iff_val_le_val.mpr (show
        ((K.eventPrefix j T hjT hTj).toHistory.activeStage τ).val ≤
          (K.toHistory.activeStage τ').val from by rw [hvt])),
    ⟨fun m hf hl => seedR.point
      (Fin.castLE (Nat.succ_le_succ (Nat.le_of_lt_succ j.castSucc.isLt)) m)
      (Fin.le_iff_val_le_val.mpr (show (K.toHistory.activeStage aK).val ≤ m.val from by
        have h1 := Fin.le_iff_val_le_val.mp hf
        omega))
      (Fin.le_iff_val_le_val.mpr (show m.val ≤ (K.toHistory.activeStage τ').val from by
        have h1 := Fin.le_iff_val_le_val.mp hl
        rw [hvt]
        omega)), rfl,
    fun i hf hl => seedR.crossing (Fin.castLE (Nat.le_of_lt_succ j.castSucc.isLt) i)
      (Fin.le_iff_val_le_val.mpr (show (K.toHistory.activeStage aK).val ≤ i.val from by
        have h1 := Fin.le_iff_val_le_val.mp hf
        simp only [Fin.val_castSucc] at h1
        omega))
      (Fin.le_iff_val_le_val.mpr (show i.val + 1 ≤ (K.toHistory.activeStage τ').val from by
        have h1 := Fin.le_iff_val_le_val.mp hl
        simp only [Fin.val_succ] at h1
        rw [hvt]
        omega))⟩, rfl, ?_⟩
  intro v v' hvv h1 h2 h1' h2'
  have hvτ : K.toHistory.activeStage v' ≤ K.toHistory.activeStage τ' := by
    have hv := K.eventPrefix_activeStage_val j hjT hTj v v' hvv
    have hτ := K.eventPrefix_activeStage_val j hjT hTj τ τ' hττ
    exact Fin.le_iff_val_le_val.mpr (by
      rw [← hv, ← hτ]
      exact Fin.le_iff_val_le_val.mp h2)
  let hlow : K.toHistory.activeStage aK ≤
      Fin.castLE (Nat.succ_le_succ (Nat.le_of_lt_succ j.castSucc.isLt))
        ((K.eventPrefix j T hjT hTj).toHistory.activeStage v) :=
    Fin.le_iff_val_le_val.mpr (show (K.toHistory.activeStage aK).val ≤
        ((K.eventPrefix j T hjT hTj).toHistory.activeStage v).val from by
      have h := Fin.le_iff_val_le_val.mp h1
      omega)
  let hhigh : Fin.castLE (Nat.succ_le_succ (Nat.le_of_lt_succ j.castSucc.isLt))
      ((K.eventPrefix j T hjT hTj).toHistory.activeStage v) ≤
      K.toHistory.activeStage τ' :=
    Fin.le_iff_val_le_val.mpr (show
      ((K.eventPrefix j T hjT hTj).toHistory.activeStage v).val ≤
        (K.toHistory.activeStage τ').val from by
      rw [hvt]
      exact Fin.le_iff_val_le_val.mp h2)
  have hm := DifferentialGeometry.RicciFlow.Surgery.Topology.BackwardPointTrace.point_heq seedR
    (Fin.ext (K.eventPrefix_activeStage_val j hjT hTj v v' hvv)) hlow hhigh h1' hvτ
  exact (HEq.rfl).trans (hm.trans (hseedR v' h1' hvτ))

theorem timeControl (hfin : K.time (Fin.last K.eventCount) < K.horizon)
    {T : ℝ} (hT : K.time (Fin.last K.eventCount) < T) (hTs : T < K.horizon)
    (v : Icc (0 : ℝ) ((K.prefixAt (Fin.last K.eventCount)).extendAt (K.prefixAt_time_last _)
        ((K.finalSlab hfin).restrictIncoming le_rfl hfin le_rfl) (K.horizon_slab_initial_metric hfin) hT
        hTs).toHistory.horizon)
    (v' : Icc (0 : ℝ) K.toHistory.horizon) (hvv : (v : ℝ) = v')
    (z : (((K.prefixAt (Fin.last K.eventCount)).extendAt (K.prefixAt_time_last _)
        ((K.finalSlab hfin).restrictIncoming le_rfl hfin le_rfl) (K.horizon_slab_initial_metric hfin) hT
        hTs).toHistory.stageAt v).Carrier)
    (z' : (K.toHistory.stageAt v').Carrier) (hz : HEq z z') {eps C1 C2 : ℝ} {Ct : ℝ≥0}
    (h : K.toHistory.HasSpatialCanonicalTimeControl eps C1 C2 Ct v' z') :
    ((K.prefixAt (Fin.last K.eventCount)).extendAt (K.prefixAt_time_last _)
        ((K.finalSlab hfin).restrictIncoming le_rfl hfin le_rfl) (K.horizon_slab_initial_metric hfin) hT
        hTs).toHistory.HasSpatialCanonicalTimeControl eps C1 C2 Ct v z := by
  have hTH : T ≤ K.horizon := hTs.le
  have hidx := K.activeStage hfin hT hTs v v' hvv
  have hP := pt_index K.toHistory
    (fun m pt => (∃ W : SpatialCanonicalWitness (K.toHistory.stageMetric m v) eps C1 C2 pt,
        W.capTubeHasNeckChart eps) ∧
      (K.toHistory.time m < (v : ℝ) → (v : ℝ) < K.toHistory.horizon →
        |derivWithin (fun t => metricScalarAt (K.toHistory.stageMetric m t) pt)
          (Iic (v : ℝ)) v| ≤ Ct * metricScalarAt (K.toHistory.stageMetric m v) pt ^ 2))
    hidx hz (by rw [hvv]; exact h)
  have hfun : ((K.prefixAt (Fin.last K.eventCount)).extendAt (K.prefixAt_time_last _)
      ((K.finalSlab hfin).restrictIncoming le_rfl hfin le_rfl) (K.horizon_slab_initial_metric hfin) hT
      hTs).toHistory.stageMetric
      (((K.prefixAt (Fin.last K.eventCount)).extendAt (K.prefixAt_time_last _)
          ((K.finalSlab hfin).restrictIncoming le_rfl hfin le_rfl) (K.horizon_slab_initial_metric hfin) hT
          hTs).toHistory.activeStage v) =
      K.toHistory.stageMetric
        (((K.prefixAt (Fin.last K.eventCount)).extendAt (K.prefixAt_time_last _)
          ((K.finalSlab hfin).restrictIncoming le_rfl hfin le_rfl) (K.horizon_slab_initial_metric hfin) hT
          hTs).toHistory.activeStage v) :=
    funext fun w => K.stageMetric hfin hT hTs _ w
  unfold EventData.ObservedHistory.HasSpatialCanonicalTimeControl
  rw [hfun]
  exact ⟨hP.1, fun h1 h2 => hP.2 h1 (lt_of_lt_of_le h2 hTH)⟩

theorem hgood (hfin : K.time (Fin.last K.eventCount) < K.horizon)
    {T : ℝ} (hT : K.time (Fin.last K.eventCount) < T) (hTs : T < K.horizon)
    (E : EventData.ObservedHistory.{u}) (hE : E =
      ((K.prefixAt (Fin.last K.eventCount)).extendAt (K.prefixAt_time_last _)
        ((K.finalSlab hfin).restrictIncoming le_rfl hfin le_rfl) (K.horizon_slab_initial_metric hfin) hT
        hTs).toHistory)
    (τ : Icc (0 : ℝ) E.horizon) (τ' : Icc (0 : ℝ) K.toHistory.horizon) (hττ : (τ : ℝ) = τ')
    (yE : (E.stageAt τ).Carrier) (yK : (K.toHistory.stageAt τ').Carrier) (hy : HEq yE yK)
    (TnK aK : Icc (0 : ℝ) K.toHistory.horizon) (haTK : aK ≤ TnK) (hsTK : τ' ≤ TnK)
    (hasK : aK ≤ τ') (pTK : (K.toHistory.stageAt TnK).Carrier)
    (seedK : BackwardPointTrace K.toHistory (K.toHistory.activeStage aK)
      (K.toHistory.activeStage TnK) (K.toHistory.activeStage_mono haTK) pTK)
    (TnE aE : Icc (0 : ℝ) E.horizon) (haTE : aE ≤ TnE) (hsTE : τ ≤ TnE) (hasE : aE ≤ τ)
    (pTE : (E.stageAt TnE).Carrier)
    (seedE : BackwardPointTrace E (E.activeStage aE) (E.activeStage TnE)
      (E.activeStage_mono haTE) pTE)
    (haa : (aK : ℝ) ≤ aE)
    (hseed : ∀ (v : Icc (0 : ℝ) E.horizon) (v' : Icc (0 : ℝ) K.toHistory.horizon),
      (v : ℝ) = v' →
      ∀ (h1 : E.activeStage aE ≤ E.activeStage v) (h2 : E.activeStage v ≤ E.activeStage TnE)
        (h1' : K.toHistory.activeStage aK ≤ K.toHistory.activeStage v')
        (h2' : K.toHistory.activeStage v' ≤ K.toHistory.activeStage TnK),
        HEq (seedE.point (E.activeStage v) h1 h2)
          (seedK.point (K.toHistory.activeStage v') h1' h2'))
    {eps C1 C2 Cg L Rn : ℝ} {Ct : ℝ≥0}
    (hK : ∀ (v : Icc (0 : ℝ) K.toHistory.horizon) (hav : aK ≤ v) (hvs : v ≤ τ'),
      (τ' : ℝ) - L ^ 2 / Rn ≤ (v : ℝ) →
      ∀ z : (K.toHistory.stageAt v).Carrier,
        riemannianEDistOf (K.toHistory.stageMetric (K.toHistory.activeStage v) v)
            (seedK.point (K.toHistory.activeStage v) (K.toHistory.activeStage_mono hav)
              (K.toHistory.activeStage_mono (hvs.trans hsTK))) z ≤
          riemannianEDistOf (K.toHistory.stageMetric (K.toHistory.activeStage τ') τ')
              (seedK.point (K.toHistory.activeStage τ') (K.toHistory.activeStage_mono hasK)
                (K.toHistory.activeStage_mono hsTK)) yK +
            ENNReal.ofReal (L / Real.sqrt Rn) →
        Cg * Rn ≤ metricScalarAt (K.toHistory.stageMetric (K.toHistory.activeStage v) v) z →
        K.toHistory.HasSpatialCanonicalTimeControl eps C1 C2 Ct v z) :
    ∀ (v : Icc (0 : ℝ) E.horizon) (hav : aE ≤ v) (hvs : v ≤ τ),
      (τ : ℝ) - L ^ 2 / Rn ≤ (v : ℝ) →
      ∀ z : (E.stageAt v).Carrier,
        riemannianEDistOf (E.stageMetric (E.activeStage v) v)
            (seedE.point (E.activeStage v) (E.activeStage_mono hav)
              (E.activeStage_mono (hvs.trans hsTE))) z ≤
          riemannianEDistOf (E.stageMetric (E.activeStage τ) τ)
              (seedE.point (E.activeStage τ) (E.activeStage_mono hasE)
                (E.activeStage_mono hsTE)) yE +
            ENNReal.ofReal (L / Real.sqrt Rn) →
        Cg * Rn ≤ metricScalarAt (E.stageMetric (E.activeStage v) v) z →
        E.HasSpatialCanonicalTimeControl eps C1 C2 Ct v z := by
  subst hE
  intro v hav hvs hL z hd hs
  have hTH : T ≤ K.horizon := hTs.le
  let v' : Icc (0 : ℝ) K.toHistory.horizon := ⟨v, v.2.1, v.2.2.trans hTH⟩
  have hidx := K.activeStage hfin hT hTs v v' rfl
  have hidxτ := K.activeStage hfin hT hTs τ τ' hττ
  let z' : (K.toHistory.stageAt v').Carrier :=
    cast (congrArg (fun m => (K.stage m).Carrier) hidx) z
  have hzz : HEq z z' := (cast_heq _ _).symm
  have hav' : aK ≤ v' := show (aK : ℝ) ≤ v from haa.trans hav
  have hvs' : v' ≤ τ' := show (v : ℝ) ≤ τ' from hττ ▸ hvs
  have hL' : (τ' : ℝ) - L ^ 2 / Rn ≤ (v' : ℝ) := hττ ▸ hL
  have hmetv := K.stageMetric hfin hT hTs
    (((K.prefixAt (Fin.last K.eventCount)).extendAt (K.prefixAt_time_last _)
        ((K.finalSlab hfin).restrictIncoming le_rfl hfin le_rfl) (K.horizon_slab_initial_metric hfin) hT
        hTs).toHistory.activeStage v) v
  have hmetτ := K.stageMetric hfin hT hTs
    (((K.prefixAt (Fin.last K.eventCount)).extendAt (K.prefixAt_time_last _)
        ((K.finalSlab hfin).restrictIncoming le_rfl hfin le_rfl) (K.horizon_slab_initial_metric hfin) hT
        hTs).toHistory.activeStage τ) τ
  rw [hττ] at hmetτ
  have e1 := riemannianEDistOf_congr K.toHistory hidx v _ hmetv
    (seedE.point (((K.prefixAt (Fin.last K.eventCount)).extendAt (K.prefixAt_time_last _)
        ((K.finalSlab hfin).restrictIncoming le_rfl hfin le_rfl) (K.horizon_slab_initial_metric hfin) hT
        hTs).toHistory.activeStage v)
      (((K.prefixAt (Fin.last K.eventCount)).extendAt (K.prefixAt_time_last _)
          ((K.finalSlab hfin).restrictIncoming le_rfl hfin le_rfl) (K.horizon_slab_initial_metric hfin) hT
          hTs).toHistory.activeStage_mono hav)
      (((K.prefixAt (Fin.last K.eventCount)).extendAt (K.prefixAt_time_last _)
          ((K.finalSlab hfin).restrictIncoming le_rfl hfin le_rfl) (K.horizon_slab_initial_metric hfin) hT
          hTs).toHistory.activeStage_mono (hvs.trans hsTE))) z _ z'
    (hseed v v' rfl _ _ (K.toHistory.activeStage_mono hav')
      (K.toHistory.activeStage_mono (hvs'.trans hsTK))) hzz
  have e2 := riemannianEDistOf_congr K.toHistory hidxτ τ' _ hmetτ
    (seedE.point (((K.prefixAt (Fin.last K.eventCount)).extendAt (K.prefixAt_time_last _)
        ((K.finalSlab hfin).restrictIncoming le_rfl hfin le_rfl) (K.horizon_slab_initial_metric hfin) hT
        hTs).toHistory.activeStage τ)
      (((K.prefixAt (Fin.last K.eventCount)).extendAt (K.prefixAt_time_last _)
          ((K.finalSlab hfin).restrictIncoming le_rfl hfin le_rfl) (K.horizon_slab_initial_metric hfin) hT
          hTs).toHistory.activeStage_mono hasE)
      (((K.prefixAt (Fin.last K.eventCount)).extendAt (K.prefixAt_time_last _)
          ((K.finalSlab hfin).restrictIncoming le_rfl hfin le_rfl) (K.horizon_slab_initial_metric hfin) hT
          hTs).toHistory.activeStage_mono hsTE)) yE _ yK
    (hseed τ τ' hττ _ _ (K.toHistory.activeStage_mono hasK)
      (K.toHistory.activeStage_mono hsTK)) hy
  have e3 := _root_.DifferentialGeometry.RicciFlow.Surgery.Topology.RetainedCoreHistory.scalar_congr K.toHistory hidx v _ hmetv z z' hzz
  rw [hττ] at hd
  have hd' := (e1.symm.trans_le hd).trans_eq
    (congrArg (fun a => a + ENNReal.ofReal (L / Real.sqrt Rn)) e2)
  exact K.timeControl hfin hT hTs v v' rfl z z' hzz
    (hK v' hav' hvs' hL' z' hd' (hs.trans_eq e3))

theorem hdist (hfin : K.time (Fin.last K.eventCount) < K.horizon)
    {T : ℝ} (hT : K.time (Fin.last K.eventCount) < T) (hTs : T < K.horizon)
    (E : EventData.ObservedHistory.{u}) (hE : E =
      ((K.prefixAt (Fin.last K.eventCount)).extendAt (K.prefixAt_time_last _)
        ((K.finalSlab hfin).restrictIncoming le_rfl hfin le_rfl) (K.horizon_slab_initial_metric hfin) hT
        hTs).toHistory)
    (τ : Icc (0 : ℝ) E.horizon) (τ' : Icc (0 : ℝ) K.toHistory.horizon) (hττ : (τ : ℝ) = τ')
    (yE : (E.stageAt τ).Carrier) (yK : (K.toHistory.stageAt τ').Carrier) (hy : HEq yE yK)
    (TnK aK : Icc (0 : ℝ) K.toHistory.horizon) (haTK : aK ≤ TnK) (hsTK : τ' ≤ TnK)
    (hasK : aK ≤ τ') (pTK : (K.toHistory.stageAt TnK).Carrier)
    (seedK : BackwardPointTrace K.toHistory (K.toHistory.activeStage aK)
      (K.toHistory.activeStage TnK) (K.toHistory.activeStage_mono haTK) pTK)
    (TnE aE : Icc (0 : ℝ) E.horizon) (haTE : aE ≤ TnE) (hsTE : τ ≤ TnE) (hasE : aE ≤ τ)
    (pTE : (E.stageAt TnE).Carrier)
    (seedE : BackwardPointTrace E (E.activeStage aE) (E.activeStage TnE)
      (E.activeStage_mono haTE) pTE)
    (haa : (aK : ℝ) ≤ aE)
    (hseed : ∀ (v : Icc (0 : ℝ) E.horizon) (v' : Icc (0 : ℝ) K.toHistory.horizon),
      (v : ℝ) = v' →
      ∀ (h1 : E.activeStage aE ≤ E.activeStage v) (h2 : E.activeStage v ≤ E.activeStage TnE)
        (h1' : K.toHistory.activeStage aK ≤ K.toHistory.activeStage v')
        (h2' : K.toHistory.activeStage v' ≤ K.toHistory.activeStage TnK),
        HEq (seedE.point (E.activeStage v) h1 h2)
          (seedK.point (K.toHistory.activeStage v') h1' h2'))
    {ρ θ : ℝ} {δ : ℝ≥0∞}
    (hK : ∀ x ∈ riemannianBallOf (K.toHistory.stageMetric (K.toHistory.activeStage τ') τ') yK ρ,
      ∀ (v : Icc (0 : ℝ) K.toHistory.horizon) (hav : aK ≤ v) (hvs : v ≤ τ'),
        (τ' : ℝ) - θ ≤ v →
      ∀ tr : BackwardPointTrace K.toHistory (K.toHistory.activeStage v)
          (K.toHistory.activeStage τ') (K.toHistory.activeStage_mono hvs) x,
        riemannianEDistOf (K.toHistory.stageMetric (K.toHistory.activeStage v) v)
            (seedK.point (K.toHistory.activeStage v) (K.toHistory.activeStage_mono hav)
              (K.toHistory.activeStage_mono (hvs.trans hsTK)))
            (tr.point (K.toHistory.activeStage v) le_rfl (K.toHistory.activeStage_mono hvs)) ≤
          riemannianEDistOf (K.toHistory.stageMetric (K.toHistory.activeStage τ') τ')
              (seedK.point (K.toHistory.activeStage τ') (K.toHistory.activeStage_mono hasK)
                (K.toHistory.activeStage_mono hsTK)) yK + δ) :
    ∀ x ∈ riemannianBallOf (E.stageMetric (E.activeStage τ) τ) yE ρ,
      ∀ (v : Icc (0 : ℝ) E.horizon) (hav : aE ≤ v) (hvs : v ≤ τ), (τ : ℝ) - θ ≤ v →
      ∀ tr : BackwardPointTrace E (E.activeStage v) (E.activeStage τ)
          (E.activeStage_mono hvs) x,
        riemannianEDistOf (E.stageMetric (E.activeStage v) v)
            (seedE.point (E.activeStage v) (E.activeStage_mono hav)
              (E.activeStage_mono (hvs.trans hsTE)))
            (tr.point (E.activeStage v) le_rfl (E.activeStage_mono hvs)) ≤
          riemannianEDistOf (E.stageMetric (E.activeStage τ) τ)
              (seedE.point (E.activeStage τ) (E.activeStage_mono hasE)
                (E.activeStage_mono hsTE)) yE + δ := by
  subst hE
  intro x hx v hav hvs hθ tr
  have hTH : T ≤ K.horizon := hTs.le
  let v' : Icc (0 : ℝ) K.toHistory.horizon := ⟨v, v.2.1, v.2.2.trans hTH⟩
  have hidxτ := K.activeStage hfin hT hTs τ τ' hττ
  let x' : (K.toHistory.stageAt τ').Carrier :=
    cast (congrArg (fun m => (K.stage m).Carrier) hidxτ) x
  have hxx : HEq x x' := (cast_heq _ _).symm
  have hx' := K.mem_riemannianBall_of_heq hfin hT hTs τ τ' hττ yE x yK x' hy hxx ρ hx
  have hav' : aK ≤ v' := show (aK : ℝ) ≤ v from haa.trans hav
  have hvs' : v' ≤ τ' := show (v : ℝ) ≤ τ' from hττ ▸ hvs
  have hθ' : (τ' : ℝ) - θ ≤ (v' : ℝ) := hττ ▸ hθ
  have h := K.forall_trace hfin hT hTs τ v hvs τ' v' hττ rfl x x' hxx
    (fun m pt => ∀ sp : (K.stage m).Carrier,
      HEq sp (seedK.point (K.toHistory.activeStage v') (K.toHistory.activeStage_mono hav')
        (K.toHistory.activeStage_mono (hvs'.trans hsTK))) →
      riemannianEDistOf (K.toHistory.stageMetric m v) sp pt ≤
        riemannianEDistOf (K.toHistory.stageMetric (K.toHistory.activeStage τ') τ')
            (seedK.point (K.toHistory.activeStage τ') (K.toHistory.activeStage_mono hasK)
              (K.toHistory.activeStage_mono hsTK)) yK + δ)
    (fun hvτ' tr' sp hsp => by
      obtain rfl := eq_of_heq hsp
      exact hK x' hx' v' hav' hvτ' hθ' tr') tr
  have hmetv := K.stageMetric hfin hT hTs
    (((K.prefixAt (Fin.last K.eventCount)).extendAt (K.prefixAt_time_last _)
        ((K.finalSlab hfin).restrictIncoming le_rfl hfin le_rfl) (K.horizon_slab_initial_metric hfin) hT
        hTs).toHistory.activeStage v) v
  have hmetτ := K.stageMetric hfin hT hTs
    (((K.prefixAt (Fin.last K.eventCount)).extendAt (K.prefixAt_time_last _)
        ((K.finalSlab hfin).restrictIncoming le_rfl hfin le_rfl) (K.horizon_slab_initial_metric hfin) hT
        hTs).toHistory.activeStage τ) τ
  rw [hττ] at hmetτ
  have e2 := riemannianEDistOf_congr K.toHistory hidxτ τ' _ hmetτ
    (seedE.point (((K.prefixAt (Fin.last K.eventCount)).extendAt (K.prefixAt_time_last _)
        ((K.finalSlab hfin).restrictIncoming le_rfl hfin le_rfl) (K.horizon_slab_initial_metric hfin) hT
        hTs).toHistory.activeStage τ)
      (((K.prefixAt (Fin.last K.eventCount)).extendAt (K.prefixAt_time_last _)
          ((K.finalSlab hfin).restrictIncoming le_rfl hfin le_rfl) (K.horizon_slab_initial_metric hfin) hT
          hTs).toHistory.activeStage_mono hasE)
      (((K.prefixAt (Fin.last K.eventCount)).extendAt (K.prefixAt_time_last _)
          ((K.finalSlab hfin).restrictIncoming le_rfl hfin le_rfl) (K.horizon_slab_initial_metric hfin) hT
          hTs).toHistory.activeStage_mono hsTE)) yE _ yK
    (hseed τ τ' hττ _ _ (K.toHistory.activeStage_mono hasK)
      (K.toHistory.activeStage_mono hsTK)) hy
  have e1 := riemannianEDistOf_congr K.toHistory rfl v _ hmetv
    (seedE.point (((K.prefixAt (Fin.last K.eventCount)).extendAt (K.prefixAt_time_last _)
        ((K.finalSlab hfin).restrictIncoming le_rfl hfin le_rfl) (K.horizon_slab_initial_metric hfin) hT
        hTs).toHistory.activeStage v)
      (((K.prefixAt (Fin.last K.eventCount)).extendAt (K.prefixAt_time_last _)
          ((K.finalSlab hfin).restrictIncoming le_rfl hfin le_rfl) (K.horizon_slab_initial_metric hfin) hT
          hTs).toHistory.activeStage_mono hav)
      (((K.prefixAt (Fin.last K.eventCount)).extendAt (K.prefixAt_time_last _)
          ((K.finalSlab hfin).restrictIncoming le_rfl hfin le_rfl) (K.horizon_slab_initial_metric hfin) hT
          hTs).toHistory.activeStage_mono (hvs.trans hsTE)))
    (tr.point (((K.prefixAt (Fin.last K.eventCount)).extendAt (K.prefixAt_time_last _)
        ((K.finalSlab hfin).restrictIncoming le_rfl hfin le_rfl) (K.horizon_slab_initial_metric hfin) hT
        hTs).toHistory.activeStage v) le_rfl
      (((K.prefixAt (Fin.last K.eventCount)).extendAt (K.prefixAt_time_last _)
          ((K.finalSlab hfin).restrictIncoming le_rfl hfin le_rfl) (K.horizon_slab_initial_metric hfin) hT
          hTs).toHistory.activeStage_mono hvs)) _ _ HEq.rfl HEq.rfl
  have hfn := h (seedE.point
    (((K.prefixAt (Fin.last K.eventCount)).extendAt (K.prefixAt_time_last _)
      ((K.finalSlab hfin).restrictIncoming le_rfl hfin le_rfl) (K.horizon_slab_initial_metric hfin) hT
      hTs).toHistory.activeStage v)
      (((K.prefixAt (Fin.last K.eventCount)).extendAt (K.prefixAt_time_last _)
          ((K.finalSlab hfin).restrictIncoming le_rfl hfin le_rfl) (K.horizon_slab_initial_metric hfin) hT
          hTs).toHistory.activeStage_mono hav)
      (((K.prefixAt (Fin.last K.eventCount)).extendAt (K.prefixAt_time_last _)
          ((K.finalSlab hfin).restrictIncoming le_rfl hfin le_rfl) (K.horizon_slab_initial_metric hfin) hT
          hTs).toHistory.activeStage_mono (hvs.trans hsTE)))
    (hseed v v' rfl _ _ (K.toHistory.activeStage_mono hav')
      (K.toHistory.activeStage_mono (hvs'.trans hsTK)))
  rw [hττ]
  exact (e1.trans_le hfn).trans_eq
    (congrArg (fun a => a + δ) e2.symm)

theorem exists_seed (hfin : K.time (Fin.last K.eventCount) < K.horizon)
    {T : ℝ} (hT : K.time (Fin.last K.eventCount) < T) (hTs : T < K.horizon)
    (E : EventData.ObservedHistory.{u}) (hE : E =
      ((K.prefixAt (Fin.last K.eventCount)).extendAt (K.prefixAt_time_last _)
        ((K.finalSlab hfin).restrictIncoming le_rfl hfin le_rfl) (K.horizon_slab_initial_metric hfin) hT
        hTs).toHistory)
    (τ : Icc (0 : ℝ) E.horizon) (τ' : Icc (0 : ℝ) K.toHistory.horizon) (hττ : (τ : ℝ) = τ')
    (TnK aK : Icc (0 : ℝ) K.toHistory.horizon) (haTK : aK ≤ TnK) (hsTK : τ' ≤ TnK)
    (pTK : (K.toHistory.stageAt TnK).Carrier)
    (seedK : BackwardPointTrace K.toHistory (K.toHistory.activeStage aK)
      (K.toHistory.activeStage TnK) (K.toHistory.activeStage_mono haTK) pTK)
    (a : ℝ) (haK : (aK : ℝ) ≤ a) (haτ : a ≤ τ) :
    ∃ (aE : Icc (0 : ℝ) E.horizon) (haTE : aE ≤ τ) (pTE : (E.stageAt τ).Carrier)
      (seedE : BackwardPointTrace E (E.activeStage aE) (E.activeStage τ)
        (E.activeStage_mono haTE) pTE),
      (aE : ℝ) = a ∧
      ∀ (v : Icc (0 : ℝ) E.horizon) (v' : Icc (0 : ℝ) K.toHistory.horizon), (v : ℝ) = v' →
      ∀ (h1 : E.activeStage aE ≤ E.activeStage v) (h2 : E.activeStage v ≤ E.activeStage τ)
        (h1' : K.toHistory.activeStage aK ≤ K.toHistory.activeStage v')
        (h2' : K.toHistory.activeStage v' ≤ K.toHistory.activeStage TnK),
        HEq (seedE.point (E.activeStage v) h1 h2)
          (seedK.point (K.toHistory.activeStage v') h1' h2') := by
  subst hE
  have haH : a ≤ ((K.prefixAt (Fin.last K.eventCount)).extendAt (K.prefixAt_time_last _)
      ((K.finalSlab hfin).restrictIncoming le_rfl hfin le_rfl) (K.horizon_slab_initial_metric hfin) hT
      hTs).toHistory.horizon := haτ.trans τ.2.2
  let aE : Icc (0 : ℝ) ((K.prefixAt (Fin.last K.eventCount)).extendAt (K.prefixAt_time_last _)
      ((K.finalSlab hfin).restrictIncoming le_rfl hfin le_rfl) (K.horizon_slab_initial_metric hfin) hT
      hTs).toHistory.horizon := ⟨a, aK.2.1.trans haK, haH⟩
  have haTE : aE ≤ τ := haτ
  let a' : Icc (0 : ℝ) K.toHistory.horizon :=
    ⟨a, aK.2.1.trans haK, (haτ.trans (le_of_eq hττ)).trans τ'.2.2⟩
  have haKτ' : aK ≤ τ' := by
    change (aK : ℝ) ≤ (τ' : ℝ)
    rw [← hττ]
    exact haK.trans haτ
  obtain ⟨_, _, seedR, hseedR⟩ := seedK.exists_restrict haTK haKτ' hsTK
  have hva : (K.toHistory.activeStage aK).val ≤
      (((K.prefixAt (Fin.last K.eventCount)).extendAt (K.prefixAt_time_last _)
          ((K.finalSlab hfin).restrictIncoming le_rfl hfin le_rfl) (K.horizon_slab_initial_metric hfin) hT
          hTs).toHistory.activeStage aE).val := by
    have h1 := Fin.le_iff_val_le_val.mp (K.toHistory.activeStage_mono (show aK ≤ a' from haK))
    have h2 := K.activeStage_val hfin hT hTs aE a' rfl
    omega
  have hvt : (K.toHistory.activeStage τ').val =
      (((K.prefixAt (Fin.last K.eventCount)).extendAt (K.prefixAt_time_last _)
          ((K.finalSlab hfin).restrictIncoming le_rfl hfin le_rfl) (K.horizon_slab_initial_metric hfin) hT
          hTs).toHistory.activeStage τ).val :=
    (K.activeStage_val hfin hT hTs τ τ' hττ).symm
  refine ⟨aE, haTE, seedR.point
      (((K.prefixAt (Fin.last K.eventCount)).extendAt (K.prefixAt_time_last _)
          ((K.finalSlab hfin).restrictIncoming le_rfl hfin le_rfl) (K.horizon_slab_initial_metric hfin) hT
          hTs).toHistory.activeStage τ)
      (Fin.le_iff_val_le_val.mpr (show (K.toHistory.activeStage aK).val ≤
          (((K.prefixAt (Fin.last K.eventCount)).extendAt (K.prefixAt_time_last _)
              ((K.finalSlab hfin).restrictIncoming le_rfl hfin le_rfl) (K.horizon_slab_initial_metric hfin) hT
              hTs).toHistory.activeStage τ).val from by
        have h1 := Fin.le_iff_val_le_val.mp
          (((K.prefixAt (Fin.last K.eventCount)).extendAt (K.prefixAt_time_last _)
              ((K.finalSlab hfin).restrictIncoming le_rfl hfin le_rfl) (K.horizon_slab_initial_metric hfin) hT
              hTs).toHistory.activeStage_mono haTE)
        omega))
      (Fin.le_iff_val_le_val.mpr (show
        (((K.prefixAt (Fin.last K.eventCount)).extendAt (K.prefixAt_time_last _)
          ((K.finalSlab hfin).restrictIncoming le_rfl hfin le_rfl) (K.horizon_slab_initial_metric hfin) hT
          hTs).toHistory.activeStage τ).val ≤
          (K.toHistory.activeStage τ').val from by rw [hvt])),
    ⟨fun m hf hl => seedR.point
      m
      (Fin.le_iff_val_le_val.mpr (show (K.toHistory.activeStage aK).val ≤ m.val from by
        have h1 := Fin.le_iff_val_le_val.mp hf
        omega))
      (Fin.le_iff_val_le_val.mpr (show m.val ≤ (K.toHistory.activeStage τ').val from by
        have h1 := Fin.le_iff_val_le_val.mp hl
        rw [hvt]
        omega)), rfl,
    fun i hf hl => seedR.crossing i
      (Fin.le_iff_val_le_val.mpr (show (K.toHistory.activeStage aK).val ≤ i.val from by
        have h1 := Fin.le_iff_val_le_val.mp hf
        simp only [Fin.val_castSucc] at h1
        omega))
      (Fin.le_iff_val_le_val.mpr (show i.val + 1 ≤ (K.toHistory.activeStage τ').val from by
        have h1 := Fin.le_iff_val_le_val.mp hl
        simp only [Fin.val_succ] at h1
        rw [hvt]
        omega))⟩, rfl, ?_⟩
  intro v v' hvv h1 h2 h1' h2'
  have hvτ : K.toHistory.activeStage v' ≤ K.toHistory.activeStage τ' := by
    have hv := K.activeStage hfin hT hTs v v' hvv
    have hτ := K.activeStage hfin hT hTs τ τ' hττ
    exact Fin.le_iff_val_le_val.mpr (by
      rw [← hv, ← hτ]
      exact Fin.le_iff_val_le_val.mp h2)
  let hlow : K.toHistory.activeStage aK ≤
      (((K.prefixAt (Fin.last K.eventCount)).extendAt (K.prefixAt_time_last _)
        ((K.finalSlab hfin).restrictIncoming le_rfl hfin le_rfl) (K.horizon_slab_initial_metric hfin) hT
        hTs).toHistory.activeStage v) :=
    Fin.le_iff_val_le_val.mpr (show (K.toHistory.activeStage aK).val ≤
        (((K.prefixAt (Fin.last K.eventCount)).extendAt (K.prefixAt_time_last _)
          ((K.finalSlab hfin).restrictIncoming le_rfl hfin le_rfl) (K.horizon_slab_initial_metric hfin) hT
          hTs).toHistory.activeStage v).val from by
      have h := Fin.le_iff_val_le_val.mp h1
      omega)
  let hhigh : (((K.prefixAt (Fin.last K.eventCount)).extendAt (K.prefixAt_time_last _)
      ((K.finalSlab hfin).restrictIncoming le_rfl hfin le_rfl) (K.horizon_slab_initial_metric hfin) hT
      hTs).toHistory.activeStage v) ≤ K.toHistory.activeStage τ' :=
    Fin.le_iff_val_le_val.mpr (show
      (((K.prefixAt (Fin.last K.eventCount)).extendAt (K.prefixAt_time_last _)
        ((K.finalSlab hfin).restrictIncoming le_rfl hfin le_rfl) (K.horizon_slab_initial_metric hfin) hT
        hTs).toHistory.activeStage v).val ≤ (K.toHistory.activeStage τ').val from by
      rw [hvt]
      exact Fin.le_iff_val_le_val.mp h2)
  have hm := DifferentialGeometry.RicciFlow.Surgery.Topology.BackwardPointTrace.point_heq seedR (K.activeStage hfin hT hTs v v' hvv)
    hlow hhigh h1' hvτ
  exact (HEq.rfl).trans (hm.trans (hseedR v' h1' hvτ))

end RetainedCoreHistory

namespace ObservedHistory

theorem _root_.DifferentialGeometry.RicciFlow.EventData.ObservedHistory.hwin_seq {Hs : ℕ → EventData.ObservedHistory.{u}} {Kh : ℕ → EventData.ObservedHistory.{u}}
    {ts : ∀ n, Icc (0 : ℝ) (Hs n).horizon} {σ : ∀ n, Icc (0 : ℝ) (Kh n).horizon}
    {aE : ∀ n, Icc (0 : ℝ) (Hs n).horizon} {aK : ∀ n, Icc (0 : ℝ) (Kh n).horizon} {R : ℕ → ℝ}
    (hσ : ∀ n, (ts n : ℝ) = σ n) (haa : ∀ n, (aE n : ℝ) = aK n)
    (h : ∀ T : ℝ, 0 < T → ∀ᶠ n in atTop, (aK n : ℝ) ≤ σ n - T / R n) :
    ∀ T : ℝ, 0 < T → ∀ᶠ n in atTop, (aE n : ℝ) ≤ ts n - T / R n :=
  fun T hT => (h T hT).mono fun n hn => by rw [haa n, hσ n]; exact hn

theorem _root_.DifferentialGeometry.RicciFlow.EventData.ObservedHistory.hwinE_of_clock {Hs : ℕ → EventData.ObservedHistory.{u}} {ts : ∀ n, Icc (0 : ℝ) (Hs n).horizon}
    {TnE aE : ∀ n, Icc (0 : ℝ) (Hs n).horizon} {R : ℕ → ℝ} {rX : ℝ}
    (hsTE : ∀ n, ts n ≤ TnE n) (htop : ∀ n, (ts n : ℝ) = (Hs n).horizon) (hrX : 0 < rX)
    (hclock : ∀ n, (aE n : ℝ) = (TnE n : ℝ) - rX ^ 2) (hRlim : Tendsto R atTop atTop) :
    ∀ T : ℝ, 0 < T → ∀ᶠ n in atTop, (aE n : ℝ) ≤ ts n - T / R n := by
  have ha : ∀ n, (aE n : ℝ) = (ts n : ℝ) - rX ^ 2 := by
    intro n
    have hTn : (TnE n : ℝ) = ts n :=
      le_antisymm ((TnE n).2.2.trans_eq (htop n).symm) (hsTE n)
    rw [hclock n, hTn]
  exact fun T _ => DifferentialGeometry.Analysis.eventually_sub_const_div_le_of_tendsto_atTop hrX hRlim ha T

section Seq

variable {K : ℕ → RetainedCoreHistory.{u}} {j : ∀ n, Fin (K n).eventCount} {t : ℕ → ℝ}
  {hjt : ∀ n, (K n).time (j n).castSucc < t n} {htj : ∀ n, t n < (K n).time (j n).succ}
  {σ : ∀ n, Icc (0 : ℝ) (K n).toHistory.horizon} {y : ∀ n, ((K n).toHistory.stageAt (σ n)).Carrier}
  {Hs : ℕ → EventData.ObservedHistory.{u}} {ts : ∀ n, Icc (0 : ℝ) (Hs n).horizon}
  {ys : ∀ n, ((Hs n).stageAt (ts n)).Carrier} {R : ℕ → ℝ}
  {TnK aK : ∀ n, Icc (0 : ℝ) (K n).toHistory.horizon} {haTK : ∀ n, aK n ≤ TnK n}
  {hsTK : ∀ n, σ n ≤ TnK n} {hasK : ∀ n, aK n ≤ σ n}
  {pTK : ∀ n, ((K n).toHistory.stageAt (TnK n)).Carrier}
  {seedK : ∀ n, BackwardPointTrace (K n).toHistory ((K n).toHistory.activeStage (aK n))
    ((K n).toHistory.activeStage (TnK n)) ((K n).toHistory.activeStage_mono (haTK n)) (pTK n)}
  {TnE aE : ∀ n, Icc (0 : ℝ) (Hs n).horizon} {haTE : ∀ n, aE n ≤ TnE n}
  {hsTE : ∀ n, ts n ≤ TnE n} {hasE : ∀ n, aE n ≤ ts n}
  {pTE : ∀ n, ((Hs n).stageAt (TnE n)).Carrier}
  {seedE : ∀ n, BackwardPointTrace (Hs n) ((Hs n).activeStage (aE n))
    ((Hs n).activeStage (TnE n)) ((Hs n).activeStage_mono (haTE n)) (pTE n)}

theorem _root_.DifferentialGeometry.RicciFlow.EventData.ObservedHistory.hgood_seq_of_eventPrefix
    (hHs : ∀ n, Hs n = ((K n).eventPrefix (j n) (t n) (hjt n) (htj n)).toHistory)
    (hσ : ∀ n, (ts n : ℝ) = σ n) (hys : ∀ n, HEq (ys n) (y n))
    (haa : ∀ n, (aK n : ℝ) ≤ aE n)
    (hseed : ∀ n (v : Icc (0 : ℝ) (Hs n).horizon) (v' : Icc (0 : ℝ) (K n).toHistory.horizon),
      (v : ℝ) = v' →
      ∀ (h1 : (Hs n).activeStage (aE n) ≤ (Hs n).activeStage v)
        (h2 : (Hs n).activeStage v ≤ (Hs n).activeStage (TnE n))
        (h1' : (K n).toHistory.activeStage (aK n) ≤ (K n).toHistory.activeStage v')
        (h2' : (K n).toHistory.activeStage v' ≤ (K n).toHistory.activeStage (TnK n)),
        HEq ((seedE n).point ((Hs n).activeStage v) h1 h2)
          ((seedK n).point ((K n).toHistory.activeStage v') h1' h2'))
    {eps C1 C2 Cg : ℝ} {Ct : ℝ≥0} {L : ℕ → ℝ}
    (hK : ∀ n, ∀ (v : Icc (0 : ℝ) (K n).toHistory.horizon) (hav : aK n ≤ v) (hvs : v ≤ σ n),
      (σ n : ℝ) - L n ^ 2 / R n ≤ (v : ℝ) →
      ∀ z : ((K n).toHistory.stageAt v).Carrier,
        riemannianEDistOf ((K n).toHistory.stageMetric ((K n).toHistory.activeStage v) v)
            ((seedK n).point ((K n).toHistory.activeStage v) ((K n).toHistory.activeStage_mono hav)
              ((K n).toHistory.activeStage_mono (hvs.trans (hsTK n)))) z ≤
          riemannianEDistOf ((K n).toHistory.stageMetric ((K n).toHistory.activeStage (σ n)) (σ n))
              ((seedK n).point ((K n).toHistory.activeStage (σ n))
                ((K n).toHistory.activeStage_mono (hasK n))
                ((K n).toHistory.activeStage_mono (hsTK n))) (y n) +
            ENNReal.ofReal (L n / Real.sqrt (R n)) →
        Cg * R n ≤
          metricScalarAt ((K n).toHistory.stageMetric ((K n).toHistory.activeStage v) v) z →
        (K n).toHistory.HasSpatialCanonicalTimeControl eps C1 C2 Ct v z) :
    ∀ n, ∀ (v : Icc (0 : ℝ) (Hs n).horizon) (hav : aE n ≤ v) (hvs : v ≤ ts n),
      (ts n : ℝ) - L n ^ 2 / R n ≤ (v : ℝ) →
      ∀ z : ((Hs n).stageAt v).Carrier,
        riemannianEDistOf ((Hs n).stageMetric ((Hs n).activeStage v) v)
            ((seedE n).point ((Hs n).activeStage v) ((Hs n).activeStage_mono hav)
              ((Hs n).activeStage_mono (hvs.trans (hsTE n)))) z ≤
          riemannianEDistOf ((Hs n).stageMetric ((Hs n).activeStage (ts n)) (ts n))
              ((seedE n).point ((Hs n).activeStage (ts n)) ((Hs n).activeStage_mono (hasE n))
                ((Hs n).activeStage_mono (hsTE n))) (ys n) +
            ENNReal.ofReal (L n / Real.sqrt (R n)) →
        Cg * R n ≤ metricScalarAt ((Hs n).stageMetric ((Hs n).activeStage v) v) z →
        (Hs n).HasSpatialCanonicalTimeControl eps C1 C2 Ct v z := fun n =>
  (K n).hgood_of_eventPrefix (j n) (hjt n) (htj n) (Hs n) (hHs n) (ts n) (σ n) (hσ n)
    (ys n) (y n) (hys n) (TnK n) (aK n) (haTK n) (hsTK n) (hasK n) (pTK n) (seedK n) (TnE n)
    (aE n) (haTE n) (hsTE n) (hasE n) (pTE n) (seedE n) (haa n) (hseed n) (hK n)

theorem _root_.DifferentialGeometry.RicciFlow.EventData.ObservedHistory.hdistC_seq_of_eventPrefix
    (hHs : ∀ n, Hs n = ((K n).eventPrefix (j n) (t n) (hjt n) (htj n)).toHistory)
    (hσ : ∀ n, (ts n : ℝ) = σ n) (hys : ∀ n, HEq (ys n) (y n))
    (haa : ∀ n, (aK n : ℝ) ≤ aE n)
    (hseed : ∀ n (v : Icc (0 : ℝ) (Hs n).horizon) (v' : Icc (0 : ℝ) (K n).toHistory.horizon),
      (v : ℝ) = v' →
      ∀ (h1 : (Hs n).activeStage (aE n) ≤ (Hs n).activeStage v)
        (h2 : (Hs n).activeStage v ≤ (Hs n).activeStage (TnE n))
        (h1' : (K n).toHistory.activeStage (aK n) ≤ (K n).toHistory.activeStage v')
        (h2' : (K n).toHistory.activeStage v' ≤ (K n).toHistory.activeStage (TnK n)),
        HEq ((seedE n).point ((Hs n).activeStage v) h1 h2)
          ((seedK n).point ((K n).toHistory.activeStage v') h1' h2'))
    {δ : ℕ → ℝ≥0∞}
    (hK : ∀ φ : ℕ → ℕ, StrictMono φ → ∀ D T Kc : ℝ, 0 < D → 0 < T → 0 ≤ Kc →
      (∀ᶠ n in map φ atTop, (K n).toHistory.isTracedRegion (σ n) (y n)
        (2 * D / Real.sqrt (R n)) (T / R n) (Kc * R n)) → ∀ᶠ n in map φ atTop,
      ∀ x ∈ riemannianBallOf ((K n).toHistory.stageMetric ((K n).toHistory.activeStage (σ n))
          (σ n)) (y n) (D / Real.sqrt (R n)),
      ∀ (v : Icc (0 : ℝ) (K n).toHistory.horizon) (hav : aK n ≤ v) (hvs : v ≤ σ n),
        (σ n : ℝ) - T / R n ≤ v →
      ∀ tr : BackwardPointTrace (K n).toHistory ((K n).toHistory.activeStage v)
          ((K n).toHistory.activeStage (σ n)) ((K n).toHistory.activeStage_mono hvs) x,
        riemannianEDistOf ((K n).toHistory.stageMetric ((K n).toHistory.activeStage v) v)
            ((seedK n).point ((K n).toHistory.activeStage v) ((K n).toHistory.activeStage_mono hav)
              ((K n).toHistory.activeStage_mono (hvs.trans (hsTK n))))
            (tr.point ((K n).toHistory.activeStage v) le_rfl
              ((K n).toHistory.activeStage_mono hvs)) ≤
          riemannianEDistOf ((K n).toHistory.stageMetric ((K n).toHistory.activeStage (σ n))
              (σ n))
              ((seedK n).point ((K n).toHistory.activeStage (σ n))
                ((K n).toHistory.activeStage_mono (hasK n))
                ((K n).toHistory.activeStage_mono (hsTK n))) (y n) + δ n) :
    ∀ φ : ℕ → ℕ, StrictMono φ → ∀ D T Kc : ℝ, 0 < D → 0 < T → 0 ≤ Kc →
      (∀ᶠ n in map φ atTop, (Hs n).isTracedRegion (ts n) (ys n) (2 * D / Real.sqrt (R n))
        (T / R n) (Kc * R n)) → ∀ᶠ n in map φ atTop,
      ∀ x ∈ riemannianBallOf ((Hs n).stageMetric ((Hs n).activeStage (ts n)) (ts n)) (ys n)
          (D / Real.sqrt (R n)),
      ∀ (v : Icc (0 : ℝ) (Hs n).horizon) (hav : aE n ≤ v) (hvs : v ≤ ts n),
        (ts n : ℝ) - T / R n ≤ v →
      ∀ tr : BackwardPointTrace (Hs n) ((Hs n).activeStage v) ((Hs n).activeStage (ts n))
          ((Hs n).activeStage_mono hvs) x,
        riemannianEDistOf ((Hs n).stageMetric ((Hs n).activeStage v) v)
            ((seedE n).point ((Hs n).activeStage v) ((Hs n).activeStage_mono hav)
              ((Hs n).activeStage_mono (hvs.trans (hsTE n))))
            (tr.point ((Hs n).activeStage v) le_rfl ((Hs n).activeStage_mono hvs)) ≤
          riemannianEDistOf ((Hs n).stageMetric ((Hs n).activeStage (ts n)) (ts n))
              ((seedE n).point ((Hs n).activeStage (ts n)) ((Hs n).activeStage_mono (hasE n))
                ((Hs n).activeStage_mono (hsTE n))) (ys n) + δ n := by
  intro φ hφ D T Kc hD hT hKc htr
  filter_upwards [hK φ hφ D T Kc hD hT hKc (EventData.ObservedHistory.tracedC_of_eventPrefix hHs hσ hys htr)]
    with n hn
  exact (K n).seed_trace_distance_of_eventPrefix (j n) (hjt n) (htj n) (Hs n) (hHs n) (ts n) (σ n) (hσ n)
    (ys n) (y n) (hys n) (TnK n) (aK n) (haTK n) (hsTK n) (hasK n) (pTK n) (seedK n) (TnE n)
    (aE n) (haTE n) (hsTE n) (hasE n) (pTE n) (seedE n) (haa n) (hseed n) hn

end Seq

section SeqFinal

variable {K : ℕ → RetainedCoreHistory.{u}} {t : ℕ → ℝ}
  {htl : ∀ n, (K n).time (Fin.last (K n).eventCount) < t n} {htK : ∀ n, t n < (K n).horizon}
  {σ : ∀ n, Icc (0 : ℝ) (K n).toHistory.horizon} {y : ∀ n, ((K n).toHistory.stageAt (σ n)).Carrier}
  {Hs : ℕ → EventData.ObservedHistory.{u}} {ts : ∀ n, Icc (0 : ℝ) (Hs n).horizon}
  {ys : ∀ n, ((Hs n).stageAt (ts n)).Carrier} {R : ℕ → ℝ}
  {TnK aK : ∀ n, Icc (0 : ℝ) (K n).toHistory.horizon} {haTK : ∀ n, aK n ≤ TnK n}
  {hsTK : ∀ n, σ n ≤ TnK n} {hasK : ∀ n, aK n ≤ σ n}
  {pTK : ∀ n, ((K n).toHistory.stageAt (TnK n)).Carrier}
  {seedK : ∀ n, BackwardPointTrace (K n).toHistory ((K n).toHistory.activeStage (aK n))
    ((K n).toHistory.activeStage (TnK n)) ((K n).toHistory.activeStage_mono (haTK n)) (pTK n)}
  {TnE aE : ∀ n, Icc (0 : ℝ) (Hs n).horizon} {haTE : ∀ n, aE n ≤ TnE n}
  {hsTE : ∀ n, ts n ≤ TnE n} {hasE : ∀ n, aE n ≤ ts n}
  {pTE : ∀ n, ((Hs n).stageAt (TnE n)).Carrier}
  {seedE : ∀ n, BackwardPointTrace (Hs n) ((Hs n).activeStage (aE n))
    ((Hs n).activeStage (TnE n)) ((Hs n).activeStage_mono (haTE n)) (pTE n)}

theorem _root_.DifferentialGeometry.RicciFlow.EventData.ObservedHistory.hgood_seq
    (hHs : ∀ n, Hs n = (((K n).prefixAt (Fin.last (K n).eventCount)).extendAt
      ((K n).prefixAt_time_last _) (((K n).finalSlab ((htl n).trans (htK n))).restrictIncoming
        le_rfl ((htl n).trans (htK n)) le_rfl) ((K n).horizon_slab_initial_metric ((htl n).trans (htK n)))
      (htl n) (htK n)).toHistory)
    (hσ : ∀ n, (ts n : ℝ) = σ n) (hys : ∀ n, HEq (ys n) (y n))
    (haa : ∀ n, (aK n : ℝ) ≤ aE n)
    (hseed : ∀ n (v : Icc (0 : ℝ) (Hs n).horizon) (v' : Icc (0 : ℝ) (K n).toHistory.horizon),
      (v : ℝ) = v' →
      ∀ (h1 : (Hs n).activeStage (aE n) ≤ (Hs n).activeStage v)
        (h2 : (Hs n).activeStage v ≤ (Hs n).activeStage (TnE n))
        (h1' : (K n).toHistory.activeStage (aK n) ≤ (K n).toHistory.activeStage v')
        (h2' : (K n).toHistory.activeStage v' ≤ (K n).toHistory.activeStage (TnK n)),
        HEq ((seedE n).point ((Hs n).activeStage v) h1 h2)
          ((seedK n).point ((K n).toHistory.activeStage v') h1' h2'))
    {eps C1 C2 Cg : ℝ} {Ct : ℝ≥0} {L : ℕ → ℝ}
    (hK : ∀ n, ∀ (v : Icc (0 : ℝ) (K n).toHistory.horizon) (hav : aK n ≤ v) (hvs : v ≤ σ n),
      (σ n : ℝ) - L n ^ 2 / R n ≤ (v : ℝ) →
      ∀ z : ((K n).toHistory.stageAt v).Carrier,
        riemannianEDistOf ((K n).toHistory.stageMetric ((K n).toHistory.activeStage v) v)
            ((seedK n).point ((K n).toHistory.activeStage v) ((K n).toHistory.activeStage_mono hav)
              ((K n).toHistory.activeStage_mono (hvs.trans (hsTK n)))) z ≤
          riemannianEDistOf ((K n).toHistory.stageMetric ((K n).toHistory.activeStage (σ n)) (σ n))
              ((seedK n).point ((K n).toHistory.activeStage (σ n))
                ((K n).toHistory.activeStage_mono (hasK n))
                ((K n).toHistory.activeStage_mono (hsTK n))) (y n) +
            ENNReal.ofReal (L n / Real.sqrt (R n)) →
        Cg * R n ≤
          metricScalarAt ((K n).toHistory.stageMetric ((K n).toHistory.activeStage v) v) z →
        (K n).toHistory.HasSpatialCanonicalTimeControl eps C1 C2 Ct v z) :
    ∀ n, ∀ (v : Icc (0 : ℝ) (Hs n).horizon) (hav : aE n ≤ v) (hvs : v ≤ ts n),
      (ts n : ℝ) - L n ^ 2 / R n ≤ (v : ℝ) →
      ∀ z : ((Hs n).stageAt v).Carrier,
        riemannianEDistOf ((Hs n).stageMetric ((Hs n).activeStage v) v)
            ((seedE n).point ((Hs n).activeStage v) ((Hs n).activeStage_mono hav)
              ((Hs n).activeStage_mono (hvs.trans (hsTE n)))) z ≤
          riemannianEDistOf ((Hs n).stageMetric ((Hs n).activeStage (ts n)) (ts n))
              ((seedE n).point ((Hs n).activeStage (ts n)) ((Hs n).activeStage_mono (hasE n))
                ((Hs n).activeStage_mono (hsTE n))) (ys n) +
            ENNReal.ofReal (L n / Real.sqrt (R n)) →
        Cg * R n ≤ metricScalarAt ((Hs n).stageMetric ((Hs n).activeStage v) v) z →
        (Hs n).HasSpatialCanonicalTimeControl eps C1 C2 Ct v z := fun n =>
  (K n).hgood ((htl n).trans (htK n)) (htl n) (htK n) (Hs n) (hHs n) (ts n) (σ n) (hσ n)
    (ys n) (y n) (hys n) (TnK n) (aK n) (haTK n) (hsTK n) (hasK n) (pTK n) (seedK n) (TnE n)
    (aE n) (haTE n) (hsTE n) (hasE n) (pTE n) (seedE n) (haa n) (hseed n) (hK n)

theorem _root_.DifferentialGeometry.RicciFlow.EventData.ObservedHistory.hdistC_seq
    (hHs : ∀ n, Hs n = (((K n).prefixAt (Fin.last (K n).eventCount)).extendAt
      ((K n).prefixAt_time_last _) (((K n).finalSlab ((htl n).trans (htK n))).restrictIncoming
        le_rfl ((htl n).trans (htK n)) le_rfl) ((K n).horizon_slab_initial_metric ((htl n).trans (htK n)))
      (htl n) (htK n)).toHistory)
    (hσ : ∀ n, (ts n : ℝ) = σ n) (hys : ∀ n, HEq (ys n) (y n))
    (haa : ∀ n, (aK n : ℝ) ≤ aE n)
    (hseed : ∀ n (v : Icc (0 : ℝ) (Hs n).horizon) (v' : Icc (0 : ℝ) (K n).toHistory.horizon),
      (v : ℝ) = v' →
      ∀ (h1 : (Hs n).activeStage (aE n) ≤ (Hs n).activeStage v)
        (h2 : (Hs n).activeStage v ≤ (Hs n).activeStage (TnE n))
        (h1' : (K n).toHistory.activeStage (aK n) ≤ (K n).toHistory.activeStage v')
        (h2' : (K n).toHistory.activeStage v' ≤ (K n).toHistory.activeStage (TnK n)),
        HEq ((seedE n).point ((Hs n).activeStage v) h1 h2)
          ((seedK n).point ((K n).toHistory.activeStage v') h1' h2'))
    {δ : ℕ → ℝ≥0∞}
    (hK : ∀ φ : ℕ → ℕ, StrictMono φ → ∀ D T Kc : ℝ, 0 < D → 0 < T → 0 ≤ Kc →
      (∀ᶠ n in map φ atTop, (K n).toHistory.isTracedRegion (σ n) (y n)
        (2 * D / Real.sqrt (R n)) (T / R n) (Kc * R n)) → ∀ᶠ n in map φ atTop,
      ∀ x ∈ riemannianBallOf ((K n).toHistory.stageMetric ((K n).toHistory.activeStage (σ n))
          (σ n)) (y n) (D / Real.sqrt (R n)),
      ∀ (v : Icc (0 : ℝ) (K n).toHistory.horizon) (hav : aK n ≤ v) (hvs : v ≤ σ n),
        (σ n : ℝ) - T / R n ≤ v →
      ∀ tr : BackwardPointTrace (K n).toHistory ((K n).toHistory.activeStage v)
          ((K n).toHistory.activeStage (σ n)) ((K n).toHistory.activeStage_mono hvs) x,
        riemannianEDistOf ((K n).toHistory.stageMetric ((K n).toHistory.activeStage v) v)
            ((seedK n).point ((K n).toHistory.activeStage v) ((K n).toHistory.activeStage_mono hav)
              ((K n).toHistory.activeStage_mono (hvs.trans (hsTK n))))
            (tr.point ((K n).toHistory.activeStage v) le_rfl
              ((K n).toHistory.activeStage_mono hvs)) ≤
          riemannianEDistOf ((K n).toHistory.stageMetric ((K n).toHistory.activeStage (σ n))
              (σ n))
              ((seedK n).point ((K n).toHistory.activeStage (σ n))
                ((K n).toHistory.activeStage_mono (hasK n))
                ((K n).toHistory.activeStage_mono (hsTK n))) (y n) + δ n) :
    ∀ φ : ℕ → ℕ, StrictMono φ → ∀ D T Kc : ℝ, 0 < D → 0 < T → 0 ≤ Kc →
      (∀ᶠ n in map φ atTop, (Hs n).isTracedRegion (ts n) (ys n) (2 * D / Real.sqrt (R n))
        (T / R n) (Kc * R n)) → ∀ᶠ n in map φ atTop,
      ∀ x ∈ riemannianBallOf ((Hs n).stageMetric ((Hs n).activeStage (ts n)) (ts n)) (ys n)
          (D / Real.sqrt (R n)),
      ∀ (v : Icc (0 : ℝ) (Hs n).horizon) (hav : aE n ≤ v) (hvs : v ≤ ts n),
        (ts n : ℝ) - T / R n ≤ v →
      ∀ tr : BackwardPointTrace (Hs n) ((Hs n).activeStage v) ((Hs n).activeStage (ts n))
          ((Hs n).activeStage_mono hvs) x,
        riemannianEDistOf ((Hs n).stageMetric ((Hs n).activeStage v) v)
            ((seedE n).point ((Hs n).activeStage v) ((Hs n).activeStage_mono hav)
              ((Hs n).activeStage_mono (hvs.trans (hsTE n))))
            (tr.point ((Hs n).activeStage v) le_rfl ((Hs n).activeStage_mono hvs)) ≤
          riemannianEDistOf ((Hs n).stageMetric ((Hs n).activeStage (ts n)) (ts n))
              ((seedE n).point ((Hs n).activeStage (ts n)) ((Hs n).activeStage_mono (hasE n))
                ((Hs n).activeStage_mono (hsTE n))) (ys n) + δ n := by
  intro φ hφ D T Kc hD hT hKc htr
  filter_upwards [hK φ hφ D T Kc hD hT hKc (htr.mono fun n hn =>
      (K n).isTracedRegion' ((htl n).trans (htK n)) (htl n)
      (htK n) (Hs n) (hHs n) (ts n) (σ n) (hσ n) (ys n) (y n) (hys n) hn)]
    with n hn
  exact (K n).hdist ((htl n).trans (htK n)) (htl n) (htK n) (Hs n) (hHs n) (ts n)
    (σ n) (hσ n)
    (ys n) (y n) (hys n) (TnK n) (aK n) (haTK n) (hsTK n) (hasK n) (pTK n) (seedK n) (TnE n)
    (aE n) (haTE n) (hsTE n) (hasE n) (pTE n) (seedE n) (haa n) (hseed n) hn

end SeqFinal

end ObservedHistory

end DifferentialGeometry.RicciFlow.Surgery.Topology
