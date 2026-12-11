module

public import DifferentialGeometry.Geometry.Curvature.CurvatureRadius.VolumeScale
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.RetainedCoreHistoryPrefixTransport
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.TracedRegionMaximalDepth

public section

set_option autoImplicit false

noncomputable section

open Set Filter
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open scoped Manifold ContDiff NNReal ENNReal

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

open DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood (SpatialCanonicalWitness)

namespace RetainedCoreHistory

variable (K : RetainedCoreHistory.{u})

theorem rm_sq_bound_of_stage_eq {H : EventData.ObservedHistory.{u}}
    {first last : Fin (H.eventCount + 1)} {hle : first ≤ last} {x : (H.stage last).Carrier}
    (B : BackwardPointTrace H first last hle x) {m m' : Fin (H.eventCount + 1)} (hm : m' = m)
    (h1 : first ≤ m) (h2 : m ≤ last) (h1' : first ≤ m') (h2' : m' ≤ last) (v C : ℝ)
    (h : normSq0S (H.stageMetric m' v) (B.point m' h1' h2') 4
      (metricRm04At (H.stageMetric m' v) (B.point m' h1' h2')) ≤ C ^ 2) :
    normSq0S (H.stageMetric m v) (B.point m h1 h2) 4
      (metricRm04At (H.stageMetric m v) (B.point m h1 h2)) ≤ C ^ 2 := by
  subst hm
  exact h

private theorem isTracedRegion_of_stage_index_P6M (H : EventData.ObservedHistory.{u})
    (τ : Icc (0 : ℝ) H.horizon) (last : Fin (H.eventCount + 1)) (hlast : H.activeStage τ = last)
    (p : (H.stage last).Carrier) (p' : (H.stageAt τ).Carrier) (hp : HEq p p')
    {ρ δ C : ℝ} (hρ : 0 < ρ) (hδ : 0 < δ)
    (a : Icc (0 : ℝ) H.horizon) (hat : a ≤ τ) (ha : (a : ℝ) = (τ : ℝ) - δ)
    (first : Fin (H.eventCount + 1)) (hfirst : first ≤ H.activeStage a) (hf : first ≤ last)
    (htrace : ∀ x ∈ riemannianBallOf (H.stageMetric last τ) p ρ,
      ∃ B : BackwardPointTrace H first last hf x,
        (∀ (v : Icc (0 : ℝ) H.horizon) (hav : a ≤ v) (hvt : v ≤ τ),
          normSq0S (H.stageMetric (H.activeStage v) v)
            (B.point (H.activeStage v) (hfirst.trans (H.activeStage_mono hav))
              ((H.activeStage_mono hvt).trans hlast.le)) 4
            (metricRm04At (H.stageMetric (H.activeStage v) v)
              (B.point (H.activeStage v) (hfirst.trans (H.activeStage_mono hav))
                ((H.activeStage_mono hvt).trans hlast.le))) ≤ C ^ 2) ∧
        ∀ (i : Fin H.eventCount) (hi : H.activeStage a ≤ i.castSucc) (hil : i.succ ≤ last),
          let y : (H.event i).incoming.terminalRegularOpen :=
            ⟨B.point i.castSucc (hfirst.trans hi) (i.castSucc_lt_succ.le.trans hil),
              (B.crossing i (hfirst.trans hi) hil).mem_terminalRegularRegion (H.event i)⟩;
          normSq0S (H.event i).terminal.metric y 4
            (metricRm04At (H.event i).terminal.metric y) ≤ C ^ 2) :
    H.isTracedRegion τ p' ρ δ C := by
  subst hlast
  obtain rfl := eq_of_heq hp
  refine ⟨hρ, hδ, a, hat, ha, fun x hx => ?_⟩
  obtain ⟨B, hobs, hseam⟩ := htrace x hx
  exact ⟨B.restrictFirst hfirst (H.activeStage_mono hat), hobs, fun i hi hil => hseam i hi hil⟩

theorem isTracedRegion_of_eventPrefix (j : Fin K.eventCount) {T : ℝ}
    (hjT : K.time j.castSucc < T) (hTj : T < K.time j.succ)
    (τ : Icc (0 : ℝ) (K.eventPrefix j T hjT hTj).toHistory.horizon)
    (τ' : Icc (0 : ℝ) K.toHistory.horizon) (hττ : (τ : ℝ) = τ')
    (p : ((K.eventPrefix j T hjT hTj).toHistory.stageAt τ).Carrier)
    (p' : (K.toHistory.stageAt τ').Carrier) (hp : HEq p p') {ρ δ C : ℝ}
    (h : (K.eventPrefix j T hjT hTj).toHistory.isTracedRegion τ p ρ δ C) :
    K.toHistory.isTracedRegion τ' p' ρ δ C := by
  have hTH : T ≤ K.horizon := hTj.le.trans (K.toHistory.time_le_horizon_at j.succ)
  obtain ⟨hρ, hδ, a, hat, ha, htr⟩ := h
  let a' : Icc (0 : ℝ) K.toHistory.horizon := ⟨a, a.2.1, a.2.2.trans hTH⟩
  have hAτ := K.eventPrefix_activeStage_val j hjT hTj τ τ' hττ
  have hAa := K.eventPrefix_activeStage_val j hjT hTj a a' rfl
  have hka := (K.eventPrefix j T hjT hTj).toHistory.activeStage_mono hat
  have hat' : a' ≤ τ' := show (a : ℝ) ≤ τ' from hττ ▸ hat
  have ha' : (a' : ℝ) = (τ' : ℝ) - δ := by
    change (a : ℝ) = (τ' : ℝ) - δ
    rw [← hττ]
    exact ha
  refine isTracedRegion_of_stage_index_P6M K.toHistory τ'
    (Fin.castLE (Nat.succ_le_succ (Nat.le_of_lt_succ j.castSucc.isLt))
      ((K.eventPrefix j T hjT hTj).toHistory.activeStage τ)) (Fin.ext hAτ.symm) p p' hp hρ hδ a'
    hat' ha' (Fin.castLE (Nat.succ_le_succ (Nat.le_of_lt_succ j.castSucc.isLt))
      ((K.eventPrefix j T hjT hTj).toHistory.activeStage a))
    (Fin.le_def.mpr (le_of_eq hAa)) (Fin.le_def.mpr (Fin.le_def.mp hka)) ?_
  intro x hx
  have hx' : x ∈ riemannianBallOf ((K.eventPrefix j T hjT hTj).toHistory.stageMetric
      ((K.eventPrefix j T hjT hTj).toHistory.activeStage τ) τ) p ρ := by
    rw [K.eventPrefix_stageMetric j hjT hTj, hττ]
    exact hx
  obtain ⟨A, hA1, hA2⟩ := htr x hx'
  refine ⟨K.backwardPointTraceOfPrefix j.castSucc ⟨A.point, A.endpoint_eq, A.crossing⟩, ?_, ?_⟩
  · intro v hav hvt
    have hvT : (v : ℝ) ≤ T := (show (v : ℝ) ≤ τ' from hvt).trans (hττ ▸ τ.2.2)
    let vK : Icc (0 : ℝ) (K.eventPrefix j T hjT hTj).toHistory.horizon := ⟨v, v.2.1, hvT⟩
    have hAv := K.eventPrefix_activeStage_val j hjT hTj vK v rfl
    have hav' : a ≤ vK := show (a : ℝ) ≤ v from hav
    have hvt' : vK ≤ τ := show (v : ℝ) ≤ τ from hττ ▸ hvt
    have h := hA1 vK hav' hvt'
    rw [K.eventPrefix_stageMetric j hjT hTj] at h
    refine rm_sq_bound_of_stage_eq _ (m' := Fin.castLE
      (Nat.succ_le_succ (Nat.le_of_lt_succ j.castSucc.isLt))
        ((K.eventPrefix j T hjT hTj).toHistory.activeStage vK))
      (m := K.toHistory.activeStage v) (Fin.ext hAv) _ _
      (Fin.le_def.mpr (Fin.le_def.mp
        ((K.eventPrefix j T hjT hTj).toHistory.activeStage_mono hav')))
      (Fin.le_def.mpr (Fin.le_def.mp
        ((K.eventPrefix j T hjT hTj).toHistory.activeStage_mono hvt'))) v C ?_
    exact h
  · intro i hi hil
    have hil' : i.val + 1 ≤ ((K.eventPrefix j T hjT hTj).toHistory.activeStage τ).val :=
      Fin.le_def.mp hil
    have hkj : ((K.eventPrefix j T hjT hTj).toHistory.activeStage τ).val < j.val + 1 :=
      ((K.eventPrefix j T hjT hTj).toHistory.activeStage τ).isLt
    have hi' : ((K.eventPrefix j T hjT hTj).toHistory.activeStage a).val ≤ i.val := by
      rw [hAa]
      exact Fin.le_def.mp hi
    exact hA2 ⟨i.val, by
        change i.val < j.val
        omega⟩ (Fin.le_def.mpr hi') (Fin.le_def.mpr hil')

theorem isParabolicallyRmControlledBall_of_eventPrefix (j : Fin K.eventCount) {T : ℝ}
    (hjT : K.time j.castSucc < T) (hTj : T < K.time j.succ)
    (τ : Icc (0 : ℝ) (K.eventPrefix j T hjT hTj).toHistory.horizon)
    (τ' : Icc (0 : ℝ) K.toHistory.horizon) (hττ : (τ : ℝ) = τ')
    (p : ((K.eventPrefix j T hjT hTj).toHistory.stageAt τ).Carrier)
    (p' : (K.toHistory.stageAt τ').Carrier) (hp : HEq p p') {r : ℝ}
    (h : (K.eventPrefix j T hjT hTj).toHistory.isParabolicallyRmControlledBall τ p r) :
    K.toHistory.isParabolicallyRmControlledBall τ' p' r :=
  (K.toHistory.isParabolicallyRmControlledBall_iff_isTracedRegion τ' p' r).2
    (K.isTracedRegion_of_eventPrefix j hjT hTj τ τ' hττ p p' hp
      (((K.eventPrefix j T hjT hTj).toHistory.isParabolicallyRmControlledBall_iff_isTracedRegion
        τ p r).1 h))

private theorem volume_ball_congr_P6M (H : EventData.ObservedHistory.{u}) {m m' : Fin (H.eventCount + 1)}
    (hm : m = m') (v : ℝ) (g : (H.stage m).Metric) (hg : g = H.stageMetric m v)
    (p : (H.stage m).Carrier) (p' : (H.stage m').Carrier) (hp : HEq p p') (b : ℝ) :
    riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel (H.stage m).Carrier g (riemannianBallOf g p b) =
      riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel (H.stage m').Carrier (H.stageMetric m' v)
        (riemannianBallOf (H.stageMetric m' v) p' b) := by
  subst hg
  subst hm
  obtain rfl := eq_of_heq hp
  rfl

theorem tested_noncollapse_eventPrefix (j : Fin K.eventCount) {κ ρ a t : ℝ}
    (U : Set (K.stage j.castSucc).Carrier)
    (hK : ∀ (τ : Icc (0 : ℝ) K.toHistory.horizon), a ≤ (τ : ℝ) → (τ : ℝ) ≤ t →
      K.time j.castSucc < τ → (τ : ℝ) < K.time j.succ →
      ∀ z ∈ U, ∀ zz : (K.toHistory.stageAt τ).Carrier, HEq zz z →
      ∀ b : ℝ, 0 < b → b ≤ ρ → K.toHistory.isParabolicallyRmControlledBall τ zz b →
        ENNReal.ofReal κ * ENNReal.ofReal b ^ 3 ≤
          riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel (K.toHistory.stageAt τ).Carrier
            (K.toHistory.stageMetric (K.toHistory.activeStage τ) τ)
            (riemannianBallOf (K.toHistory.stageMetric (K.toHistory.activeStage τ) τ) zz b))
    (hend : (K.prefixAt j.castSucc).time (Fin.last (K.prefixAt j.castSucc).eventCount) =
      (K.prefixAt j.castSucc).horizon) :
    ∀ (T : ℝ) (hT : (K.prefixAt j.castSucc).time (Fin.last (K.prefixAt j.castSucc).eventCount) < T)
      (hTs : T < K.time j.succ), T ≤ t → a ≤ T →
        let B := (K.prefixAt j.castSucc).extendHorizon T (hend ▸ hT.le)
          ((K.toHistory.event j).incoming.closedPrefix T hT hTs) (K.event_initial j)
        let tm : Icc (0 : ℝ) B.horizon :=
          ⟨T, (K.prefixAt j.castSucc).horizon_nonneg.trans (hend ▸ hT.le), le_rfl⟩
        ∀ z ∈ U, ∀ (yy : (B.toHistory.stageAt tm).Carrier), HEq yy z →
        ∀ (b : ℝ), 0 < b → b ≤ ρ →
          B.toHistory.isParabolicallyRmControlledBall tm yy b →
            ENNReal.ofReal κ * ENNReal.ofReal b ^ 3 ≤
              riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel (B.toHistory.stageAt tm).Carrier
                (B.toHistory.stageMetric (B.toHistory.activeStage tm) tm)
                (riemannianBallOf (B.toHistory.stageMetric (B.toHistory.activeStage tm) tm)
                  yy b) := by
  intro T hT hTs hTt haT B tm z hz yy hyy b hb hbρ hball
  have hTH : T ≤ K.horizon := hTs.le.trans (K.toHistory.time_le_horizon_at j.succ)
  let τ' : Icc (0 : ℝ) K.toHistory.horizon := ⟨T, tm.2.1, hTH⟩
  have hAτ := K.eventPrefix_activeStage_val j hT hTs tm τ' rfl
  have hidx : Fin.castLE (Nat.succ_le_succ (Nat.le_of_lt_succ j.castSucc.isLt))
      (B.toHistory.activeStage tm) = K.toHistory.activeStage τ' := Fin.ext hAτ
  let zz : (K.toHistory.stageAt τ').Carrier :=
    cast (congrArg (fun m => (K.stage m).Carrier) hidx) yy
  have hzz : HEq zz yy := cast_heq _ _
  have hball' := K.isParabolicallyRmControlledBall_of_eventPrefix j hT hTs tm τ' rfl yy zz
    hzz.symm hball
  have h := hK τ' haT hTt hT hTs z hz zz (hzz.trans hyy) b hb hbρ hball'
  have hmet := K.eventPrefix_stageMetric j hT hTs (B.toHistory.activeStage tm) T
  refine h.trans (le_of_eq ?_)
  exact (volume_ball_congr_P6M K.toHistory hidx T
    ((K.eventPrefix j T hT hTs).toHistory.stageMetric (B.toHistory.activeStage tm) T) hmet yy zz
    hzz.symm b).symm

private theorem trace_index_P6M (H : EventData.ObservedHistory.{u})
    (P : ∀ m : Fin (H.eventCount + 1), (H.stage m).Carrier → Prop)
    {f l f' l' : Fin (H.eventCount + 1)} (hf : f = f') (hl : l = l') {hle : f ≤ l}
    {hle' : f' ≤ l'} {x : (H.stage l).Carrier} {x' : (H.stage l').Carrier} (hx : HEq x x')
    (A : BackwardPointTrace H f l hle x)
    (hK : ∀ A' : BackwardPointTrace H f' l' hle' x', P f' (A'.point f' le_rfl hle')) :
    P f (A.point f le_rfl hle) := by
  subst hf
  subst hl
  obtain rfl := eq_of_heq hx
  exact hK A

private theorem trace_index₂_P6M (H : EventData.ObservedHistory.{u})
    (P : ∀ m : Fin (H.eventCount + 1), (H.stage m).Carrier → (H.stage m).Carrier → Prop)
    {f l f' l' : Fin (H.eventCount + 1)} (hf : f = f') (hl : l = l') {hle : f ≤ l}
    {hle' : f' ≤ l'} {x₁ x₂ : (H.stage l).Carrier} {x₁' x₂' : (H.stage l').Carrier}
    (hx₁ : HEq x₁ x₁') (hx₂ : HEq x₂ x₂')
    (A₁ : BackwardPointTrace H f l hle x₁) (A₂ : BackwardPointTrace H f l hle x₂)
    (hK : ∀ (A₁' : BackwardPointTrace H f' l' hle' x₁') (A₂' : BackwardPointTrace H f' l' hle' x₂'),
      P f' (A₁'.point f' le_rfl hle') (A₂'.point f' le_rfl hle')) :
    P f (A₁.point f le_rfl hle) (A₂.point f le_rfl hle) := by
  subst hf
  subst hl
  obtain rfl := eq_of_heq hx₁
  obtain rfl := eq_of_heq hx₂
  exact hK A₁ A₂

theorem forall_trace_eventPrefix (j : Fin K.eventCount) {T : ℝ}
    (hjT : K.time j.castSucc < T) (hTj : T < K.time j.succ)
    (τ v : Icc (0 : ℝ) (K.eventPrefix j T hjT hTj).toHistory.horizon) (hvτ : v ≤ τ)
    (τ' v' : Icc (0 : ℝ) K.toHistory.horizon) (hττ : (τ : ℝ) = τ') (hvv : (v : ℝ) = v')
    (x : ((K.eventPrefix j T hjT hTj).toHistory.stageAt τ).Carrier)
    (x' : (K.toHistory.stageAt τ').Carrier) (hx : HEq x x')
    (P : ∀ m : Fin (K.eventCount + 1), (K.stage m).Carrier → Prop)
    (hK : ∀ (hvτ' : v' ≤ τ') (tr' : BackwardPointTrace K.toHistory (K.toHistory.activeStage v')
        (K.toHistory.activeStage τ') (K.toHistory.activeStage_mono hvτ') x'),
      P (K.toHistory.activeStage v')
        (tr'.point (K.toHistory.activeStage v') le_rfl (K.toHistory.activeStage_mono hvτ')))
    (tr : BackwardPointTrace (K.eventPrefix j T hjT hTj).toHistory
      ((K.eventPrefix j T hjT hTj).toHistory.activeStage v)
      ((K.eventPrefix j T hjT hTj).toHistory.activeStage τ)
      ((K.eventPrefix j T hjT hTj).toHistory.activeStage_mono hvτ) x) :
    P (Fin.castLE (Nat.succ_le_succ (Nat.le_of_lt_succ j.castSucc.isLt))
        ((K.eventPrefix j T hjT hTj).toHistory.activeStage v))
      (tr.point ((K.eventPrefix j T hjT hTj).toHistory.activeStage v) le_rfl
        ((K.eventPrefix j T hjT hTj).toHistory.activeStage_mono hvτ)) := by
  have hvτ' : v' ≤ τ' := show (v' : ℝ) ≤ τ' from hvv ▸ hττ ▸ hvτ
  have hAv := K.eventPrefix_activeStage_val j hjT hTj v v' hvv
  have hAτ := K.eventPrefix_activeStage_val j hjT hTj τ τ' hττ
  exact trace_index_P6M K.toHistory P (Fin.ext hAv) (Fin.ext hAτ) hx
    (K.backwardPointTraceOfPrefix j.castSucc ⟨tr.point, tr.endpoint_eq, tr.crossing⟩) (hK hvτ')

theorem forall_trace₂_eventPrefix (j : Fin K.eventCount) {T : ℝ}
    (hjT : K.time j.castSucc < T) (hTj : T < K.time j.succ)
    (τ v : Icc (0 : ℝ) (K.eventPrefix j T hjT hTj).toHistory.horizon) (hvτ : v ≤ τ)
    (τ' v' : Icc (0 : ℝ) K.toHistory.horizon) (hττ : (τ : ℝ) = τ') (hvv : (v : ℝ) = v')
    (x₁ x₂ : ((K.eventPrefix j T hjT hTj).toHistory.stageAt τ).Carrier)
    (x₁' x₂' : (K.toHistory.stageAt τ').Carrier) (hx₁ : HEq x₁ x₁') (hx₂ : HEq x₂ x₂')
    (P : ∀ m : Fin (K.eventCount + 1), (K.stage m).Carrier → (K.stage m).Carrier → Prop)
    (hK : ∀ (hvτ' : v' ≤ τ')
      (tr₁' : BackwardPointTrace K.toHistory (K.toHistory.activeStage v')
        (K.toHistory.activeStage τ') (K.toHistory.activeStage_mono hvτ') x₁')
      (tr₂' : BackwardPointTrace K.toHistory (K.toHistory.activeStage v')
        (K.toHistory.activeStage τ') (K.toHistory.activeStage_mono hvτ') x₂'),
      P (K.toHistory.activeStage v')
        (tr₁'.point (K.toHistory.activeStage v') le_rfl (K.toHistory.activeStage_mono hvτ'))
        (tr₂'.point (K.toHistory.activeStage v') le_rfl (K.toHistory.activeStage_mono hvτ')))
    (tr₁ : BackwardPointTrace (K.eventPrefix j T hjT hTj).toHistory
      ((K.eventPrefix j T hjT hTj).toHistory.activeStage v)
      ((K.eventPrefix j T hjT hTj).toHistory.activeStage τ)
      ((K.eventPrefix j T hjT hTj).toHistory.activeStage_mono hvτ) x₁)
    (tr₂ : BackwardPointTrace (K.eventPrefix j T hjT hTj).toHistory
      ((K.eventPrefix j T hjT hTj).toHistory.activeStage v)
      ((K.eventPrefix j T hjT hTj).toHistory.activeStage τ)
      ((K.eventPrefix j T hjT hTj).toHistory.activeStage_mono hvτ) x₂) :
    P (Fin.castLE (Nat.succ_le_succ (Nat.le_of_lt_succ j.castSucc.isLt))
        ((K.eventPrefix j T hjT hTj).toHistory.activeStage v))
      (tr₁.point ((K.eventPrefix j T hjT hTj).toHistory.activeStage v) le_rfl
        ((K.eventPrefix j T hjT hTj).toHistory.activeStage_mono hvτ))
      (tr₂.point ((K.eventPrefix j T hjT hTj).toHistory.activeStage v) le_rfl
        ((K.eventPrefix j T hjT hTj).toHistory.activeStage_mono hvτ)) := by
  have hvτ' : v' ≤ τ' := show (v' : ℝ) ≤ τ' from hvv ▸ hττ ▸ hvτ
  have hAv := K.eventPrefix_activeStage_val j hjT hTj v v' hvv
  have hAτ := K.eventPrefix_activeStage_val j hjT hTj τ τ' hττ
  exact trace_index₂_P6M K.toHistory P (Fin.ext hAv) (Fin.ext hAτ) hx₁ hx₂
    (K.backwardPointTraceOfPrefix j.castSucc ⟨tr₁.point, tr₁.endpoint_eq, tr₁.crossing⟩)
    (K.backwardPointTraceOfPrefix j.castSucc ⟨tr₂.point, tr₂.endpoint_eq, tr₂.crossing⟩)
    (hK hvτ')

private theorem mem_ball_congr_P6M (H : EventData.ObservedHistory.{u}) {m m' : Fin (H.eventCount + 1)}
    (hm : m = m') (v : ℝ) (g : (H.stage m).Metric) (hg : g = H.stageMetric m v)
    (p x : (H.stage m).Carrier) (p' x' : (H.stage m').Carrier) (hp : HEq p p') (hx : HEq x x')
    (b : ℝ) (h : x ∈ riemannianBallOf g p b) : x' ∈ riemannianBallOf (H.stageMetric m' v) p' b := by
  subst hg
  subst hm
  obtain rfl := eq_of_heq hp
  obtain rfl := eq_of_heq hx
  exact h

theorem mem_ball_of_eventPrefix (j : Fin K.eventCount) {T : ℝ}
    (hjT : K.time j.castSucc < T) (hTj : T < K.time j.succ)
    (τ : Icc (0 : ℝ) (K.eventPrefix j T hjT hTj).toHistory.horizon)
    (τ' : Icc (0 : ℝ) K.toHistory.horizon) (hττ : (τ : ℝ) = τ')
    (p x : ((K.eventPrefix j T hjT hTj).toHistory.stageAt τ).Carrier)
    (p' x' : (K.toHistory.stageAt τ').Carrier) (hp : HEq p p') (hx : HEq x x') (b : ℝ)
    (h : x ∈ riemannianBallOf ((K.eventPrefix j T hjT hTj).toHistory.stageMetric
      ((K.eventPrefix j T hjT hTj).toHistory.activeStage τ) τ) p b) :
    x' ∈ riemannianBallOf (K.toHistory.stageMetric (K.toHistory.activeStage τ') τ') p' b := by
  have hAτ := K.eventPrefix_activeStage_val j hjT hTj τ τ' hττ
  have hmet := K.eventPrefix_stageMetric j hjT hTj
    ((K.eventPrefix j T hjT hTj).toHistory.activeStage τ) τ
  rw [hττ] at hmet
  rw [hττ] at h
  exact mem_ball_congr_P6M K.toHistory (Fin.ext hAτ) τ' _ hmet p x p' x' hp hx b h

theorem hwit_of_eventPrefix (j : Fin K.eventCount) {T : ℝ}
    (hjT : K.time j.castSucc < T) (hTj : T < K.time j.succ)
    (E : EventData.ObservedHistory.{u}) (hE : E = (K.eventPrefix j T hjT hTj).toHistory)
    (τ : Icc (0 : ℝ) E.horizon) (τ' : Icc (0 : ℝ) K.toHistory.horizon) (hττ : (τ : ℝ) = τ')
    (p : (E.stageAt τ).Carrier) (p' : (K.toHistory.stageAt τ').Carrier) (hp : HEq p p')
    {ε C1s C2s qs ρ θ : ℝ}
    (hK : ∀ x ∈ riemannianBallOf (K.toHistory.stageMetric (K.toHistory.activeStage τ') τ') p' ρ,
      ∀ (v : Icc (0 : ℝ) K.toHistory.horizon) (hvt : v ≤ τ'), (τ' : ℝ) - θ ≤ v →
      (v : ℝ) < τ' → K.toHistory.time (K.toHistory.activeStage v) < v →
      ∀ tr : BackwardPointTrace K.toHistory (K.toHistory.activeStage v)
        (K.toHistory.activeStage τ') (K.toHistory.activeStage_mono hvt) x,
        qs < metricScalarAt (K.toHistory.stageMetric (K.toHistory.activeStage v) v)
          (tr.point (K.toHistory.activeStage v) le_rfl (K.toHistory.activeStage_mono hvt)) →
        ∃ Wt : SpatialCanonicalWitness (K.toHistory.stageMetric (K.toHistory.activeStage v) v)
            ε C1s C2s
            (tr.point (K.toHistory.activeStage v) le_rfl (K.toHistory.activeStage_mono hvt)),
          Wt.capTubeHasNeckChart ε) :
    ∀ x ∈ riemannianBallOf (E.stageMetric (E.activeStage τ) τ) p ρ,
      ∀ (v : Icc (0 : ℝ) E.horizon) (hvt : v ≤ τ), (τ : ℝ) - θ ≤ v →
      (v : ℝ) < τ → E.time (E.activeStage v) < v →
      ∀ tr : BackwardPointTrace E (E.activeStage v) (E.activeStage τ)
        (E.activeStage_mono hvt) x,
        qs < metricScalarAt (E.stageMetric (E.activeStage v) v)
          (tr.point (E.activeStage v) le_rfl (E.activeStage_mono hvt)) →
        ∃ Wt : SpatialCanonicalWitness (E.stageMetric (E.activeStage v) v) ε C1s C2s
            (tr.point (E.activeStage v) le_rfl (E.activeStage_mono hvt)),
          Wt.capTubeHasNeckChart ε := by
  subst hE
  intro x hx v hvt hθ hvτ hage tr hq
  have hTH : T ≤ K.horizon := hTj.le.trans (K.toHistory.time_le_horizon_at j.succ)
  let v' : Icc (0 : ℝ) K.toHistory.horizon := ⟨v, v.2.1, v.2.2.trans hTH⟩
  have hidx : Fin.castLE (Nat.succ_le_succ (Nat.le_of_lt_succ j.castSucc.isLt))
      ((K.eventPrefix j T hjT hTj).toHistory.activeStage τ) = K.toHistory.activeStage τ' :=
    Fin.ext (K.eventPrefix_activeStage_val j hjT hTj τ τ' hττ)
  let x' : (K.toHistory.stageAt τ').Carrier :=
    cast (congrArg (fun m => (K.stage m).Carrier) hidx) x
  have hxx : HEq x x' := (cast_heq _ _).symm
  have hx' := K.mem_ball_of_eventPrefix j hjT hTj τ τ' hττ p x p' x' hp hxx ρ hx
  have h := K.forall_trace_eventPrefix j hjT hTj τ v hvt τ' v' hττ rfl x x' hxx
    (fun m pt => K.time m < v → qs < metricScalarAt (K.toHistory.stageMetric m v) pt →
      ∃ Wt : SpatialCanonicalWitness (K.toHistory.stageMetric m v) ε C1s C2s pt,
        Wt.capTubeHasNeckChart ε)
    (fun hvτ' tr' hage' hq' => hK x' hx' v' hvτ' (by rw [← hττ]; exact hθ)
      (by rw [← hττ]; exact hvτ) hage' tr' hq') tr
  have hmet := K.eventPrefix_stageMetric j hjT hTj
    ((K.eventPrefix j T hjT hTj).toHistory.activeStage v) v
  rw [hmet] at hq ⊢
  exact h hage hq

theorem hkappa_of_eventPrefix (j : Fin K.eventCount) {T : ℝ}
    (hjT : K.time j.castSucc < T) (hTj : T < K.time j.succ)
    (E : EventData.ObservedHistory.{u}) (hE : E = (K.eventPrefix j T hjT hTj).toHistory)
    (τ : Icc (0 : ℝ) E.horizon) (τ' : Icc (0 : ℝ) K.toHistory.horizon) (hττ : (τ : ℝ) = τ')
    (p : (E.stageAt τ).Carrier) (p' : (K.toHistory.stageAt τ').Carrier) (hp : HEq p p')
    {κ ρnc ρ θ : ℝ}
    (hK : ∀ x ∈ riemannianBallOf (K.toHistory.stageMetric (K.toHistory.activeStage τ') τ') p' ρ,
      ∀ (v : Icc (0 : ℝ) K.toHistory.horizon) (hvt : v ≤ τ'), (τ' : ℝ) - θ ≤ v →
      ∀ tr : BackwardPointTrace K.toHistory (K.toHistory.activeStage v)
        (K.toHistory.activeStage τ') (K.toHistory.activeStage_mono hvt) x,
      ∀ r'' : ℝ, 0 < r'' → r'' ≤ ρnc →
        K.toHistory.isParabolicallyRmControlledBall v
          (tr.point (K.toHistory.activeStage v) le_rfl (K.toHistory.activeStage_mono hvt)) r'' →
        ENNReal.ofReal (κ * r'' ^ 3) ≤
          DifferentialGeometry.Geometry.Measure.ballVolume (K.toHistory.stageMetric (K.toHistory.activeStage v) v)
            (tr.point (K.toHistory.activeStage v) le_rfl (K.toHistory.activeStage_mono hvt)) r'') :
    ∀ x ∈ riemannianBallOf (E.stageMetric (E.activeStage τ) τ) p ρ,
      ∀ (v : Icc (0 : ℝ) E.horizon) (hvt : v ≤ τ), (τ : ℝ) - θ ≤ v →
      ∀ tr : BackwardPointTrace E (E.activeStage v) (E.activeStage τ)
        (E.activeStage_mono hvt) x,
      ∀ r'' : ℝ, 0 < r'' → r'' ≤ ρnc →
        E.isParabolicallyRmControlledBall v
          (tr.point (E.activeStage v) le_rfl (E.activeStage_mono hvt)) r'' →
        ENNReal.ofReal (κ * r'' ^ 3) ≤
          DifferentialGeometry.Geometry.Measure.ballVolume (E.stageMetric (E.activeStage v) v)
            (tr.point (E.activeStage v) le_rfl (E.activeStage_mono hvt)) r'' := by
  subst hE
  intro x hx v hvt hθ tr r'' hr hrρ hball
  have hTH : T ≤ K.horizon := hTj.le.trans (K.toHistory.time_le_horizon_at j.succ)
  let v' : Icc (0 : ℝ) K.toHistory.horizon := ⟨v, v.2.1, v.2.2.trans hTH⟩
  have hidx : Fin.castLE (Nat.succ_le_succ (Nat.le_of_lt_succ j.castSucc.isLt))
      ((K.eventPrefix j T hjT hTj).toHistory.activeStage τ) = K.toHistory.activeStage τ' :=
    Fin.ext (K.eventPrefix_activeStage_val j hjT hTj τ τ' hττ)
  let x' : (K.toHistory.stageAt τ').Carrier :=
    cast (congrArg (fun m => (K.stage m).Carrier) hidx) x
  have hxx : HEq x x' := (cast_heq _ _).symm
  have hx' := K.mem_ball_of_eventPrefix j hjT hTj τ τ' hττ p x p' x' hp hxx ρ hx
  have h := K.forall_trace_eventPrefix j hjT hTj τ v hvt τ' v' hττ rfl x x' hxx
    (fun m pt => (∀ pt' : (K.toHistory.stageAt v').Carrier, HEq pt' pt →
        K.toHistory.isParabolicallyRmControlledBall v' pt' r'') →
      ENNReal.ofReal (κ * r'' ^ 3) ≤
        DifferentialGeometry.Geometry.Measure.ballVolume (K.toHistory.stageMetric m v) pt r'')
    (fun hvτ' tr' hc => hK x' hx' v' hvτ' (by rw [← hττ]; exact hθ) tr' r'' hr hrρ
      (hc _ HEq.rfl)) tr
  have hc : ∀ pt' : (K.toHistory.stageAt v').Carrier,
      HEq pt' (tr.point ((K.eventPrefix j T hjT hTj).toHistory.activeStage v) le_rfl
        ((K.eventPrefix j T hjT hTj).toHistory.activeStage_mono hvt)) →
      K.toHistory.isParabolicallyRmControlledBall v' pt' r'' := fun pt' hpt =>
    K.isParabolicallyRmControlledBall_of_eventPrefix j hjT hTj v v' rfl _ pt' hpt.symm hball
  have hmet := K.eventPrefix_stageMetric j hjT hTj
    ((K.eventPrefix j T hjT hTj).toHistory.activeStage v) v
  rw [hmet]
  exact h hc

theorem hbcad_of_eventPrefix (j : Fin K.eventCount) {T : ℝ}
    (hjT : K.time j.castSucc < T) (hTj : T < K.time j.succ)
    (E : EventData.ObservedHistory.{u}) (hE : E = (K.eventPrefix j T hjT hTj).toHistory)
    (τ : Icc (0 : ℝ) E.horizon) (τ' : Icc (0 : ℝ) K.toHistory.horizon) (hττ : (τ : ℝ) = τ')
    (p : (E.stageAt τ).Carrier) (p' : (K.toHistory.stageAt τ').Carrier) (hp : HEq p p')
    {ρ δ A' Dd' C' : ℝ}
    (hK : ∀ x₁ ∈ riemannianBallOf (K.toHistory.stageMetric (K.toHistory.activeStage τ') τ') p' ρ,
      ∀ x₂ ∈ riemannianBallOf (K.toHistory.stageMetric (K.toHistory.activeStage τ') τ') p' ρ,
      ∀ (v : Icc (0 : ℝ) K.toHistory.horizon) (hvt : v ≤ τ'), (v : ℝ) = τ' + δ →
      ∀ (tr₁ : BackwardPointTrace K.toHistory (K.toHistory.activeStage v)
          (K.toHistory.activeStage τ') (K.toHistory.activeStage_mono hvt) x₁)
        (tr₂ : BackwardPointTrace K.toHistory (K.toHistory.activeStage v)
          (K.toHistory.activeStage τ') (K.toHistory.activeStage_mono hvt) x₂),
        metricScalarAt (K.toHistory.stageMetric (K.toHistory.activeStage v) v)
            (tr₁.point (K.toHistory.activeStage v) le_rfl (K.toHistory.activeStage_mono hvt)) ≤
          A' →
        riemannianEDistOf (K.toHistory.stageMetric (K.toHistory.activeStage v) v)
            (tr₁.point (K.toHistory.activeStage v) le_rfl (K.toHistory.activeStage_mono hvt))
            (tr₂.point (K.toHistory.activeStage v) le_rfl (K.toHistory.activeStage_mono hvt)) <
          ENNReal.ofReal Dd' →
        metricScalarAt (K.toHistory.stageMetric (K.toHistory.activeStage v) v)
            (tr₂.point (K.toHistory.activeStage v) le_rfl (K.toHistory.activeStage_mono hvt)) ≤
          C') :
    ∀ x₁ ∈ riemannianBallOf (E.stageMetric (E.activeStage τ) τ) p ρ,
      ∀ x₂ ∈ riemannianBallOf (E.stageMetric (E.activeStage τ) τ) p ρ,
      ∀ (v : Icc (0 : ℝ) E.horizon) (hvt : v ≤ τ), (v : ℝ) = τ + δ →
      ∀ (tr₁ : BackwardPointTrace E (E.activeStage v) (E.activeStage τ)
          (E.activeStage_mono hvt) x₁)
        (tr₂ : BackwardPointTrace E (E.activeStage v) (E.activeStage τ)
          (E.activeStage_mono hvt) x₂),
        metricScalarAt (E.stageMetric (E.activeStage v) v)
            (tr₁.point (E.activeStage v) le_rfl (E.activeStage_mono hvt)) ≤ A' →
        riemannianEDistOf (E.stageMetric (E.activeStage v) v)
            (tr₁.point (E.activeStage v) le_rfl (E.activeStage_mono hvt))
            (tr₂.point (E.activeStage v) le_rfl (E.activeStage_mono hvt)) <
          ENNReal.ofReal Dd' →
        metricScalarAt (E.stageMetric (E.activeStage v) v)
            (tr₂.point (E.activeStage v) le_rfl (E.activeStage_mono hvt)) ≤ C' := by
  subst hE
  intro x₁ hx₁ x₂ hx₂ v hvt hv tr₁ tr₂ hA hD
  have hTH : T ≤ K.horizon := hTj.le.trans (K.toHistory.time_le_horizon_at j.succ)
  let v' : Icc (0 : ℝ) K.toHistory.horizon := ⟨v, v.2.1, v.2.2.trans hTH⟩
  have hidx : Fin.castLE (Nat.succ_le_succ (Nat.le_of_lt_succ j.castSucc.isLt))
      ((K.eventPrefix j T hjT hTj).toHistory.activeStage τ) = K.toHistory.activeStage τ' :=
    Fin.ext (K.eventPrefix_activeStage_val j hjT hTj τ τ' hττ)
  let x₁' : (K.toHistory.stageAt τ').Carrier :=
    cast (congrArg (fun m => (K.stage m).Carrier) hidx) x₁
  let x₂' : (K.toHistory.stageAt τ').Carrier :=
    cast (congrArg (fun m => (K.stage m).Carrier) hidx) x₂
  have hxx₁ : HEq x₁ x₁' := (cast_heq _ _).symm
  have hxx₂ : HEq x₂ x₂' := (cast_heq _ _).symm
  have hx₁' := K.mem_ball_of_eventPrefix j hjT hTj τ τ' hττ p x₁ p' x₁' hp hxx₁ ρ hx₁
  have hx₂' := K.mem_ball_of_eventPrefix j hjT hTj τ τ' hττ p x₂ p' x₂' hp hxx₂ ρ hx₂
  have h := K.forall_trace₂_eventPrefix j hjT hTj τ v hvt τ' v' hττ rfl x₁ x₂ x₁' x₂'
    hxx₁ hxx₂
    (fun m p₁ p₂ => metricScalarAt (K.toHistory.stageMetric m v) p₁ ≤ A' →
      riemannianEDistOf (K.toHistory.stageMetric m v) p₁ p₂ < ENNReal.ofReal Dd' →
      metricScalarAt (K.toHistory.stageMetric m v) p₂ ≤ C')
    (fun hvτ' tr₁' tr₂' => hK x₁' hx₁' x₂' hx₂' v' hvτ' (by rw [← hττ]; exact hv) tr₁' tr₂')
    tr₁ tr₂
  have hmet := K.eventPrefix_stageMetric j hjT hTj
    ((K.eventPrefix j T hjT hTj).toHistory.activeStage v) v
  rw [hmet] at hA hD ⊢
  exact h hA hD

theorem volume_ball_of_eventPrefix (j : Fin K.eventCount) {T : ℝ}
    (hjT : K.time j.castSucc < T) (hTj : T < K.time j.succ)
    (E : EventData.ObservedHistory.{u}) (hE : E = (K.eventPrefix j T hjT hTj).toHistory)
    (τ : Icc (0 : ℝ) E.horizon) (τ' : Icc (0 : ℝ) K.toHistory.horizon) (hττ : (τ : ℝ) = τ')
    (p : (E.stageAt τ).Carrier) (p' : (K.toHistory.stageAt τ').Carrier) (hp : HEq p p')
    (b : ℝ) :
    riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel (E.stageAt τ).Carrier
        (E.stageMetric (E.activeStage τ) τ)
        (riemannianBallOf (E.stageMetric (E.activeStage τ) τ) p b) =
      riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel (K.toHistory.stageAt τ').Carrier
        (K.toHistory.stageMetric (K.toHistory.activeStage τ') τ')
        (riemannianBallOf (K.toHistory.stageMetric (K.toHistory.activeStage τ') τ') p' b) := by
  subst hE
  have hidx : Fin.castLE (Nat.succ_le_succ (Nat.le_of_lt_succ j.castSucc.isLt))
      ((K.eventPrefix j T hjT hTj).toHistory.activeStage τ) = K.toHistory.activeStage τ' :=
    Fin.ext (K.eventPrefix_activeStage_val j hjT hTj τ τ' hττ)
  have hmet := K.eventPrefix_stageMetric j hjT hTj
    ((K.eventPrefix j T hjT hTj).toHistory.activeStage τ) τ
  rw [hττ] at hmet
  rw [hττ]
  exact volume_ball_congr_P6M K.toHistory hidx τ' _ hmet p p' hp b

theorem isTracedRegion_of_eventPrefix' (j : Fin K.eventCount) {T : ℝ}
    (hjT : K.time j.castSucc < T) (hTj : T < K.time j.succ)
    (E : EventData.ObservedHistory.{u}) (hE : E = (K.eventPrefix j T hjT hTj).toHistory)
    (τ : Icc (0 : ℝ) E.horizon) (τ' : Icc (0 : ℝ) K.toHistory.horizon) (hττ : (τ : ℝ) = τ')
    (p : (E.stageAt τ).Carrier) (p' : (K.toHistory.stageAt τ').Carrier) (hp : HEq p p')
    {ρ δ C : ℝ} (h : E.isTracedRegion τ p ρ δ C) : K.toHistory.isTracedRegion τ' p' ρ δ C := by
  subst hE
  exact K.isTracedRegion_of_eventPrefix j hjT hTj τ τ' hττ p p' hp h

end RetainedCoreHistory

namespace ObservedHistory

variable {K : ℕ → RetainedCoreHistory.{u}} {j : ∀ n, Fin (K n).eventCount} {t : ℕ → ℝ}
  {hjt : ∀ n, (K n).time (j n).castSucc < t n} {htj : ∀ n, t n < (K n).time (j n).succ}
  {σ : ∀ n, Icc (0 : ℝ) (K n).toHistory.horizon} {y : ∀ n, ((K n).toHistory.stageAt (σ n)).Carrier}
  {Hs : ℕ → EventData.ObservedHistory.{u}} {ts : ∀ n, Icc (0 : ℝ) (Hs n).horizon}
  {ys : ∀ n, ((Hs n).stageAt (ts n)).Carrier} {R : ℕ → ℝ}

theorem _root_.DifferentialGeometry.RicciFlow.EventData.ObservedHistory.hwit_seq_of_eventPrefix
    (hHs : ∀ n, Hs n = ((K n).eventPrefix (j n) (t n) (hjt n) (htj n)).toHistory)
    (hσ : ∀ n, (ts n : ℝ) = σ n) (hys : ∀ n, HEq (ys n) (y n)) {ε C1s C2s : ℝ} {qs : ℕ → ℝ}
    (hK : ∀ D T : ℝ, 0 < D → 0 < T → ∀ᶠ n in atTop,
        ∀ x ∈ riemannianBallOf ((K n).toHistory.stageMetric ((K n).toHistory.activeStage (σ n))
            (σ n)) (y n) (D / Real.sqrt (R n)),
        ∀ (v : Icc (0 : ℝ) (K n).toHistory.horizon) (hvt : v ≤ σ n), (σ n : ℝ) - T / R n ≤ v →
        (v : ℝ) < σ n → (K n).toHistory.time ((K n).toHistory.activeStage v) < v →
        ∀ tr : BackwardPointTrace (K n).toHistory ((K n).toHistory.activeStage v)
          ((K n).toHistory.activeStage (σ n)) ((K n).toHistory.activeStage_mono hvt) x,
          qs n < metricScalarAt ((K n).toHistory.stageMetric ((K n).toHistory.activeStage v) v)
            (tr.point ((K n).toHistory.activeStage v) le_rfl
              ((K n).toHistory.activeStage_mono hvt)) →
          ∃ Wt : SpatialCanonicalWitness
              ((K n).toHistory.stageMetric ((K n).toHistory.activeStage v) v) ε C1s C2s
              (tr.point ((K n).toHistory.activeStage v) le_rfl
                ((K n).toHistory.activeStage_mono hvt)),
            Wt.capTubeHasNeckChart ε) :
    ∀ D T : ℝ, 0 < D → 0 < T → ∀ᶠ n in atTop,
        ∀ x ∈ riemannianBallOf ((Hs n).stageMetric ((Hs n).activeStage (ts n)) (ts n)) (ys n)
            (D / Real.sqrt (R n)),
        ∀ (v : Icc (0 : ℝ) (Hs n).horizon) (hvt : v ≤ ts n), (ts n : ℝ) - T / R n ≤ v →
        (v : ℝ) < ts n → (Hs n).time ((Hs n).activeStage v) < v →
        ∀ tr : BackwardPointTrace (Hs n) ((Hs n).activeStage v) ((Hs n).activeStage (ts n))
          ((Hs n).activeStage_mono hvt) x,
          qs n < metricScalarAt ((Hs n).stageMetric ((Hs n).activeStage v) v)
            (tr.point ((Hs n).activeStage v) le_rfl ((Hs n).activeStage_mono hvt)) →
          ∃ Wt : SpatialCanonicalWitness ((Hs n).stageMetric ((Hs n).activeStage v) v) ε C1s C2s
              (tr.point ((Hs n).activeStage v) le_rfl ((Hs n).activeStage_mono hvt)),
            Wt.capTubeHasNeckChart ε := by
  intro D T hD hT
  filter_upwards [hK D T hD hT] with n hn
  exact (K n).hwit_of_eventPrefix (j n) (hjt n) (htj n) (Hs n) (hHs n) (ts n) (σ n) (hσ n)
    (ys n) (y n) (hys n) hn

theorem _root_.DifferentialGeometry.RicciFlow.EventData.ObservedHistory.hkappa_seq_of_eventPrefix
    (hHs : ∀ n, Hs n = ((K n).eventPrefix (j n) (t n) (hjt n) (htj n)).toHistory)
    (hσ : ∀ n, (ts n : ℝ) = σ n) (hys : ∀ n, HEq (ys n) (y n)) {κ : ℝ} {ρnc : ℕ → ℝ}
    (hK : ∀ D T : ℝ, 0 < D → 0 < T → ∀ᶠ n in atTop,
        ∀ x ∈ riemannianBallOf ((K n).toHistory.stageMetric ((K n).toHistory.activeStage (σ n))
            (σ n)) (y n) (D / Real.sqrt (R n)),
        ∀ (v : Icc (0 : ℝ) (K n).toHistory.horizon) (hvt : v ≤ σ n), (σ n : ℝ) - T / R n ≤ v →
        ∀ tr : BackwardPointTrace (K n).toHistory ((K n).toHistory.activeStage v)
          ((K n).toHistory.activeStage (σ n)) ((K n).toHistory.activeStage_mono hvt) x,
        ∀ r'' : ℝ, 0 < r'' → r'' ≤ ρnc n →
          (K n).toHistory.isParabolicallyRmControlledBall v
            (tr.point ((K n).toHistory.activeStage v) le_rfl
              ((K n).toHistory.activeStage_mono hvt)) r'' →
          ENNReal.ofReal (κ * r'' ^ 3) ≤
            DifferentialGeometry.Geometry.Measure.ballVolume
              ((K n).toHistory.stageMetric ((K n).toHistory.activeStage v) v)
              (tr.point ((K n).toHistory.activeStage v) le_rfl
                ((K n).toHistory.activeStage_mono hvt)) r'') :
    ∀ D T : ℝ, 0 < D → 0 < T → ∀ᶠ n in atTop,
        ∀ x ∈ riemannianBallOf ((Hs n).stageMetric ((Hs n).activeStage (ts n)) (ts n)) (ys n)
            (D / Real.sqrt (R n)),
        ∀ (v : Icc (0 : ℝ) (Hs n).horizon) (hvt : v ≤ ts n), (ts n : ℝ) - T / R n ≤ v →
        ∀ tr : BackwardPointTrace (Hs n) ((Hs n).activeStage v) ((Hs n).activeStage (ts n))
          ((Hs n).activeStage_mono hvt) x,
        ∀ r'' : ℝ, 0 < r'' → r'' ≤ ρnc n →
          (Hs n).isParabolicallyRmControlledBall v
            (tr.point ((Hs n).activeStage v) le_rfl ((Hs n).activeStage_mono hvt)) r'' →
          ENNReal.ofReal (κ * r'' ^ 3) ≤
            DifferentialGeometry.Geometry.Measure.ballVolume ((Hs n).stageMetric ((Hs n).activeStage v) v)
              (tr.point ((Hs n).activeStage v) le_rfl ((Hs n).activeStage_mono hvt)) r'' := by
  intro D T hD hT
  filter_upwards [hK D T hD hT] with n hn
  exact (K n).hkappa_of_eventPrefix (j n) (hjt n) (htj n) (Hs n) (hHs n) (ts n) (σ n) (hσ n)
    (ys n) (y n) (hys n) hn

theorem _root_.DifferentialGeometry.RicciFlow.EventData.ObservedHistory.hbcad_seq_of_eventPrefix
    (hHs : ∀ n, Hs n = ((K n).eventPrefix (j n) (t n) (hjt n) (htj n)).toHistory)
    (hσ : ∀ n, (ts n : ℝ) = σ n) (hys : ∀ n, HEq (ys n) (y n))
    (hK : ∀ A Dd : ℝ, 0 < A → 0 < Dd → ∃ C : ℝ, ∀ σ' : ℝ, σ' < 0 → ∀ Dw : ℝ, 0 < Dw →
        ∀ᶠ n in atTop,
        ∀ x₁ ∈ riemannianBallOf ((K n).toHistory.stageMetric ((K n).toHistory.activeStage (σ n))
            (σ n)) (y n) (Dw / Real.sqrt (R n)),
        ∀ x₂ ∈ riemannianBallOf ((K n).toHistory.stageMetric ((K n).toHistory.activeStage (σ n))
            (σ n)) (y n) (Dw / Real.sqrt (R n)),
        ∀ (v : Icc (0 : ℝ) (K n).toHistory.horizon) (hvt : v ≤ σ n),
          (v : ℝ) = σ n + σ' / R n →
        ∀ (tr₁ : BackwardPointTrace (K n).toHistory ((K n).toHistory.activeStage v)
            ((K n).toHistory.activeStage (σ n)) ((K n).toHistory.activeStage_mono hvt) x₁)
          (tr₂ : BackwardPointTrace (K n).toHistory ((K n).toHistory.activeStage v)
            ((K n).toHistory.activeStage (σ n)) ((K n).toHistory.activeStage_mono hvt) x₂),
          metricScalarAt ((K n).toHistory.stageMetric ((K n).toHistory.activeStage v) v)
              (tr₁.point ((K n).toHistory.activeStage v) le_rfl
                ((K n).toHistory.activeStage_mono hvt)) ≤ A * R n →
          riemannianEDistOf ((K n).toHistory.stageMetric ((K n).toHistory.activeStage v) v)
              (tr₁.point ((K n).toHistory.activeStage v) le_rfl
                ((K n).toHistory.activeStage_mono hvt))
              (tr₂.point ((K n).toHistory.activeStage v) le_rfl
                ((K n).toHistory.activeStage_mono hvt)) <
            ENNReal.ofReal (Dd / Real.sqrt (R n)) →
          metricScalarAt ((K n).toHistory.stageMetric ((K n).toHistory.activeStage v) v)
              (tr₂.point ((K n).toHistory.activeStage v) le_rfl
                ((K n).toHistory.activeStage_mono hvt)) ≤ C * R n) :
    ∀ A Dd : ℝ, 0 < A → 0 < Dd → ∃ C : ℝ, ∀ σ' : ℝ, σ' < 0 → ∀ Dw : ℝ, 0 < Dw →
        ∀ᶠ n in atTop,
        ∀ x₁ ∈ riemannianBallOf ((Hs n).stageMetric ((Hs n).activeStage (ts n)) (ts n)) (ys n)
            (Dw / Real.sqrt (R n)),
        ∀ x₂ ∈ riemannianBallOf ((Hs n).stageMetric ((Hs n).activeStage (ts n)) (ts n)) (ys n)
            (Dw / Real.sqrt (R n)),
        ∀ (v : Icc (0 : ℝ) (Hs n).horizon) (hvt : v ≤ ts n), (v : ℝ) = ts n + σ' / R n →
        ∀ (tr₁ : BackwardPointTrace (Hs n) ((Hs n).activeStage v) ((Hs n).activeStage (ts n))
            ((Hs n).activeStage_mono hvt) x₁)
          (tr₂ : BackwardPointTrace (Hs n) ((Hs n).activeStage v) ((Hs n).activeStage (ts n))
            ((Hs n).activeStage_mono hvt) x₂),
          metricScalarAt ((Hs n).stageMetric ((Hs n).activeStage v) v)
              (tr₁.point ((Hs n).activeStage v) le_rfl ((Hs n).activeStage_mono hvt)) ≤ A * R n →
          riemannianEDistOf ((Hs n).stageMetric ((Hs n).activeStage v) v)
              (tr₁.point ((Hs n).activeStage v) le_rfl ((Hs n).activeStage_mono hvt))
              (tr₂.point ((Hs n).activeStage v) le_rfl ((Hs n).activeStage_mono hvt)) <
            ENNReal.ofReal (Dd / Real.sqrt (R n)) →
          metricScalarAt ((Hs n).stageMetric ((Hs n).activeStage v) v)
              (tr₂.point ((Hs n).activeStage v) le_rfl ((Hs n).activeStage_mono hvt)) ≤
            C * R n := by
  intro A Dd hA hDd
  obtain ⟨C, hC⟩ := hK A Dd hA hDd
  refine ⟨C, fun σ' hσ' Dw hDw => ?_⟩
  filter_upwards [hC σ' hσ' Dw hDw] with n hn
  exact (K n).hbcad_of_eventPrefix (j n) (hjt n) (htj n) (Hs n) (hHs n) (ts n) (σ n) (hσ n)
    (ys n) (y n) (hys n) hn

theorem _root_.DifferentialGeometry.RicciFlow.EventData.ObservedHistory.hseed_seq_of_eventPrefix
    (hHs : ∀ n, Hs n = ((K n).eventPrefix (j n) (t n) (hjt n) (htj n)).toHistory)
    (hσ : ∀ n, (ts n : ℝ) = σ n) (hys : ∀ n, HEq (ys n) (y n)) {r₀ w : ℝ}
    (hK : ∀ᶠ n in atTop,
      ENNReal.ofReal (w * (r₀ / Real.sqrt (R n)) ^ 3) ≤
        riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel ((K n).toHistory.stageAt (σ n)).Carrier
          ((K n).toHistory.stageMetric ((K n).toHistory.activeStage (σ n)) (σ n))
          (riemannianBallOf ((K n).toHistory.stageMetric ((K n).toHistory.activeStage (σ n))
            (σ n)) (y n) (r₀ / Real.sqrt (R n)))) :
    ∀ᶠ n in atTop,
      ENNReal.ofReal (w * (r₀ / Real.sqrt (R n)) ^ 3) ≤
        riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel ((Hs n).stageAt (ts n)).Carrier
          ((Hs n).stageMetric ((Hs n).activeStage (ts n)) (ts n))
          (riemannianBallOf ((Hs n).stageMetric ((Hs n).activeStage (ts n)) (ts n)) (ys n)
            (r₀ / Real.sqrt (R n))) := by
  filter_upwards [hK] with n hn
  rw [(K n).volume_ball_of_eventPrefix (j n) (hjt n) (htj n) (Hs n) (hHs n) (ts n) (σ n)
    (hσ n) (ys n) (y n) (hys n)]
  exact hn

theorem _root_.DifferentialGeometry.RicciFlow.EventData.ObservedHistory.depthExtendable_of_eventPrefix
    (hHs : ∀ n, Hs n = ((K n).eventPrefix (j n) (t n) (hjt n) (htj n)).toHistory)
    (hσ : ∀ n, (ts n : ℝ) = σ n) (hys : ∀ n, HEq (ys n) (y n)) {ψ : ℕ → ℕ} {T : ℝ}
    (h : EventData.ObservedHistory.DepthExtendable Hs ts ys R ψ T) :
    EventData.ObservedHistory.DepthExtendable (fun n => (K n).toHistory) σ y R ψ T := by
  intro A hA
  obtain ⟨C, hC, hev⟩ := h A hA
  refine ⟨C, hC, ?_⟩
  filter_upwards [hev] with i hi
  exact (K (ψ i)).isTracedRegion_of_eventPrefix' (j (ψ i)) (hjt (ψ i)) (htj (ψ i)) (Hs (ψ i))
    (hHs (ψ i)) (ts (ψ i)) (σ (ψ i)) (hσ (ψ i)) (ys (ψ i)) (y (ψ i)) (hys (ψ i)) hi

end ObservedHistory

end DifferentialGeometry.RicciFlow.Surgery.Topology
