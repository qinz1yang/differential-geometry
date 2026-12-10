module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Local.CanonicalTimeControlSlabScaled
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Local.HclosFirstExit
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.TraceScalarCeiling
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Local.LocalPropagation
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Dist.SurgeryNoShortcut
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Local.FirstExitUpperSemicontinuity
public import DifferentialGeometry.Analysis.Order.FirstExit
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Local.CanonicalTimeControlSlab
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Kappa.KappaFineNodes

public section

set_option autoImplicit false

noncomputable section

open Set Filter
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
open scoped Manifold ContDiff Topology ENNReal NNReal

namespace DifferentialGeometry.RicciFlow.EventData.ObservedHistory
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

section FirstExitRicciUpperBound

theorem hRicC_of_hgood_ceiling {eps C1' C2' : ℝ} {Ctime' : ℝ≥0}
    {Cg Cball Qb T K ℓ : ℝ} (hC2 : 0 ≤ C2') (H : ObservedHistory.{u})
    {Tn aSeed a σ : Icc (0 : ℝ) H.horizon} (haT : aSeed ≤ Tn) {pT : (H.stageAt Tn).Carrier}
    {r : ℝ} (hsmall : DifferentialGeometry.RicciFlow.LongTime.hasSmallParabolicCurvature H Tn pT r)
    (hclock : (aSeed : ℝ) = (Tn : ℝ) - r ^ 2)
    (seedTrace : Surgery.Topology.BackwardPointTrace H (H.activeStage aSeed) (H.activeStage Tn)
      (H.activeStage_mono haT) pT)
    {a₀ : ℝ} (ha₀ : 0 ≤ a₀)
    (hpin : ∀ (t : Icc (0 : ℝ) H.horizon) (x : (H.stageAt t).Carrier),
      Surgery.Topology.InFixedHamiltonIveyRegion (H.stageMetric (H.activeStage t) t) (a₀ + t) x)
    (hσT : σ ≤ Tn) (has : aSeed ≤ σ) (y : (H.stageAt σ).Carrier) {R : ℝ} (L : ℝ) (hR : 0 < R)
    (hgood : ∀ (v : Icc (0 : ℝ) H.horizon) (hav : aSeed ≤ v) (hvs : v ≤ σ),
      (σ : ℝ) - L ^ 2 / R ≤ (v : ℝ) →
      ∀ z : (H.stageAt v).Carrier,
        riemannianEDistOf (H.stageMetric (H.activeStage v) v)
            (seedTrace.point (H.activeStage v) (H.activeStage_mono hav)
              (H.activeStage_mono (hvs.trans hσT))) z ≤
          riemannianEDistOf (H.stageMetric (H.activeStage σ) σ)
              (seedTrace.point (H.activeStage σ) (H.activeStage_mono has)
                (H.activeStage_mono hσT)) y +
            ENNReal.ofReal (L / Real.sqrt R) →
        Cg * R ≤ metricScalarAt (H.stageMetric (H.activeStage v) v) z →
        H.HasSpatialCanonicalTimeControl eps C1' C2' Ctime' v z)
    (hQb : max (max Cball Cg) 1 ≤ Qb) (hstep : 2 * Ctime' * Qb * T ≤ 1)
    (haS : aSeed ≤ a) (haσ : a ≤ σ) (hσlast : H.activeStage σ < Fin.last H.eventCount)
    (haL : (σ : ℝ) - L ^ 2 / R ≤ a) (hdepth : (σ : ℝ) - a ≤ T / R) (hRa : 1 ≤ R * a)
    {z : (H.stageAt σ).Carrier}
    (hz : metricScalarAt (H.stageMetric (H.activeStage σ) σ) z ≤ Cball * R)
    (A : Surgery.Topology.BackwardPointTrace H (H.activeStage a) (H.activeStage σ) (H.activeStage_mono haσ) z)
    (hℓ : 0 < ℓ) (hKℓ : K * ℓ ^ 2 ≤ 1) (hℓr : ℓ ≤ r / 50) (hKr : 1 / r ^ 2 ≤ K)
    (hKC : 2 * Real.sqrt 3 * (6 * Qb / 2 + max (6 * Qb) (2 * Real.exp 4)) * R ≤ K)
    (hℓρ : ℓ ≤ localPropagationRadius C2' / Real.sqrt (2 * (Qb * R)))
    (hρL : 2 * (localPropagationRadius C2' / Real.sqrt (2 * (Qb * R))) ≤ L / 2 / Real.sqrt R) :
    ∀ (k : Fin (H.eventCount + 1)) (hka : H.activeStage a ≤ k)
        (hkσ : k ≤ H.activeStage σ) (t : ℝ), H.time k < t →
        (∀ e : Fin H.eventCount, k = e.castSucc → t < H.time e.succ) → (a : ℝ) < t → t < σ →
        (∀ (v : Icc (0 : ℝ) H.horizon) (hav : a ≤ v) (hvσ : v ≤ σ), t ≤ (v : ℝ) →
          riemannianEDistOf (H.stageMetric (H.activeStage v) v)
              (seedTrace.point (H.activeStage v) (H.activeStage_mono (haS.trans hav))
                (H.activeStage_mono (hvσ.trans hσT)))
              (A.point (H.activeStage v) (H.activeStage_mono hav) (H.activeStage_mono hvσ)) <
            riemannianEDistOf (H.stageMetric (H.activeStage σ) σ)
                (seedTrace.point (H.activeStage σ) (H.activeStage_mono has)
                  (H.activeStage_mono hσT)) y +
              ENNReal.ofReal (L / 2 / Real.sqrt R)) →
        ∀ w : (H.stage k).Carrier, ∀ ξ : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel w,
          (riemannianEDistOf (H.stageMetric k t)
              (seedTrace.point k ((H.activeStage_mono haS).trans hka)
                (hkσ.trans (H.activeStage_mono hσT))) w < ENNReal.ofReal ℓ ∨
            riemannianEDistOf (H.stageMetric k t) (A.point k hka hkσ) w <
              ENNReal.ofReal ℓ) →
          ricciTensor (H.stageMetric k t) w ξ ξ ≤
            (3 / ℓ ^ 2) * (H.stageMetric k t).inner w ξ ξ := by
  intro k hka hkσ t hkt hnext hat htσ hgoodF w ξ hw
  obtain ⟨e, rfl⟩ := Fin.exists_castSucc_eq.mpr (ne_of_lt (hkσ.trans_lt hσlast))
  have hte := hnext e rfl
  have hQ1 : 1 ≤ Qb := (le_max_right _ _).trans hQb
  have hCgQ : Cg ≤ Qb := ((le_max_right _ _).trans (le_max_left _ _)).trans hQb
  have hsR : 0 < Real.sqrt R := Real.sqrt_pos.2 hR
  have hQb0 : 0 < Qb := by linarith
  have hQR : 0 < Qb * R := mul_pos hQb0 hR
  have hQ0 : 0 < 2 * (Qb * R) := by linarith
  have hCgR : Cg * R ≤ Qb * R := mul_le_mul_of_nonneg_right hCgQ hR.le
  have hρ0 : 0 < localPropagationRadius C2' / Real.sqrt (2 * (Qb * R)) :=
    div_pos (localPropagationRadius_pos hC2) (Real.sqrt_pos.2 hQ0)
  have hL0 : 0 ≤ L := by
    have h := hρ0.trans_le (le_of_lt (lt_of_lt_of_le (by linarith) hρL))
    have : 0 < L / 2 / Real.sqrt R := by linarith
    have h2 : 0 < L / 2 := by
      by_contra hn
      have : L / 2 / Real.sqrt R ≤ 0 := div_nonpos_of_nonpos_of_nonneg (not_lt.mp hn) hsR.le
      linarith
    linarith
  have ht0 : 0 ≤ t := a.2.1.trans hat.le
  let tI : Icc (0 : ℝ) H.horizon := ⟨t, ht0, htσ.le.trans σ.2.2⟩
  have hatI : a ≤ tI := hat.le
  have htIσ : tI ≤ σ := htσ.le
  have hact : H.activeStage tI = e.castSucc := ObservedHistory.activeStage_eq_castSucc H e tI hkt.le hte
  have h1 : H.activeStage aSeed ≤ e.castSucc := (H.activeStage_mono haS).trans hka
  have h2 : e.castSucc ≤ H.activeStage Tn := hkσ.trans (H.activeStage_mono hσT)
  set dσ := riemannianEDistOf (H.stageMetric (H.activeStage σ) σ)
    (seedTrace.point (H.activeStage σ) (H.activeStage_mono has) (H.activeStage_mono hσT)) y
    with hdσ
  have hXle : dσ + ENNReal.ofReal (L / 2 / Real.sqrt R) ≤
      dσ + ENNReal.ofReal (L / Real.sqrt R) :=
    add_le_add le_rfl (ENNReal.ofReal_le_ofReal
      (div_le_div_of_nonneg_right (by linarith) hsR.le))
  let A' := A.restrictFirst (H.activeStage_mono hatI) (H.activeStage_mono htIσ)
  have hceil := scalar_le_two_mul_stopped_ceiling H haT hσT has seedTrace y L hR hgood hQb
    hstep htIσ le_rfl (haS.trans hatI) (haL.trans hat.le) (by
      change (σ : ℝ) - t ≤ T / R
      linarith) hz A' (fun v hav hvt => (hgoodF v (hatI.trans hav) hvt hav).le.trans hXle)
  have hceilk : ∀ (m : Fin (H.eventCount + 1)) (hm : H.activeStage tI = m)
      (h3 : H.activeStage a ≤ m) (h4 : m ≤ H.activeStage σ),
      metricScalarAt (H.stageMetric m t) (A.point m h3 h4) ≤ 2 * (Qb * R) := by
    intro m hm h3 h4
    subst hm
    exact hceil tI le_rfl htIσ
  have hxR : (H.event e).incoming.flow.scalar t (A.point e.castSucc hka hkσ) ≤ 2 * (Qb * R) := by
    have h := hceilk e.castSucc hact hka hkσ
    rw [stageMetric_castSucc_apply] at h
    exact h
  have hdk : ∀ (m : Fin (H.eventCount + 1)) (hm : H.activeStage tI = m)
      (h1 : H.activeStage aSeed ≤ m) (h2 : m ≤ H.activeStage Tn)
      (h3 : H.activeStage a ≤ m) (h4 : m ≤ H.activeStage σ),
      riemannianEDistOf (H.stageMetric m t) (seedTrace.point m h1 h2) (A.point m h3 h4) <
        dσ + ENNReal.ofReal (L / 2 / Real.sqrt R) := by
    intro m hm h1 h2 h3 h4
    subst hm
    exact hgoodF tI hatI htIσ le_rfl
  have hdx : riemannianEDistOf ((H.event e).incoming.flow.metric t)
      (seedTrace.point e.castSucc h1 h2) (A.point e.castSucc hka hkσ) <
      dσ + ENNReal.ofReal (L / 2 / Real.sqrt R) := by
    have h := hdk e.castSucc hact h1 h2 hka hkσ
    rw [stageMetric_castSucc_apply] at h
    exact h
  let U : Set (H.stage e.castSucc).Carrier := {w | riemannianEDistOf
    ((H.event e).incoming.flow.metric t) (seedTrace.point e.castSucc h1 h2) w ≤
      dσ + ENNReal.ofReal (L / Real.sqrt R)}
  have hU : riemannianBallOf ((H.event e).incoming.flow.metric t)
      (A.point e.castSucc hka hkσ)
      (2 * (localPropagationRadius C2' / Real.sqrt (2 * (Qb * R)))) ⊆ U := by
    intro w hwb
    change riemannianEDistOf _ _ w ≤ _
    calc _ ≤ riemannianEDistOf ((H.event e).incoming.flow.metric t)
          (seedTrace.point e.castSucc h1 h2) (A.point e.castSucc hka hkσ) +
          riemannianEDistOf ((H.event e).incoming.flow.metric t)
            (A.point e.castSucc hka hkσ) w := riemannianEDistOf_triangle _ _ _ _
      _ ≤ (dσ + ENNReal.ofReal (L / 2 / Real.sqrt R)) +
          ENNReal.ofReal (L / 2 / Real.sqrt R) :=
          add_le_add hdx.le (hwb.le.trans (ENNReal.ofReal_le_ofReal hρL))
      _ = dσ + ENNReal.ofReal (L / Real.sqrt R) := by
          rw [add_assoc, ← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 2
          ring
  have hσL : (σ : ℝ) - L ^ 2 / R ≤ t := haL.trans hat.le
  have hball : ∀ w : (H.stage e.castSucc).Carrier, w ∈ riemannianClosedBallOf
      ((H.event e).incoming.flow.metric t) (A.point e.castSucc hka hkσ)
        (localPropagationRadius C2' / Real.sqrt (2 * (Qb * R))) →
      (H.event e).incoming.flow.scalar t w ≤ 3 * (2 * (Qb * R)) := fun w0 hw0 =>
    LongTime.Local.scalar_le_on_ball_of_gradient_bound_on_region (H.event e).incoming.flow hC2 hQ0 U hU
    (fun w hwU hw v => by
      have hRw : Cg * R ≤ (H.event e).incoming.flow.scalar t w := by linarith
      have hg := gradient_of_hgood_slab_Cg (Ctime' := Ctime') hC2 H haT hσT has seedTrace y R
        L hgood e t hkt hte (show (aSeed : ℝ) ≤ t from (haS.trans hatI)) htσ.le hσL h1 h2 w hwU
        hRw v
      rw [Real.coe_toNNReal _ hC2] at hg
      have hpos : 0 ≤ (H.event e).incoming.flow.scalar t w := by linarith
      have hterm : 0 ≤ C2' * (H.event e).incoming.flow.scalar t w *
          Real.sqrt ((H.event e).incoming.flow.scalar t w) *
          Real.sqrt (((H.event e).incoming.flow.metric t).inner w v v) := by positivity
      have hring : 2 * C2' * ((H.event e).incoming.flow.scalar t w *
          Real.sqrt ((H.event e).incoming.flow.scalar t w)) *
          Real.sqrt (((H.event e).incoming.flow.metric t).inner w v v) =
          2 * (C2' * (H.event e).incoming.flow.scalar t w *
          Real.sqrt ((H.event e).incoming.flow.scalar t w) *
          Real.sqrt (((H.event e).incoming.flow.metric t).inner w v v)) := by ring
      rw [hring]
      linarith) hxR hw0
  have hscal : ∀ w : (H.stage e.castSucc).Carrier,
      riemannianEDistOf ((H.event e).incoming.flow.metric t) (A.point e.castSucc hka hkσ) w <
        ENNReal.ofReal ℓ → (H.event e).incoming.flow.scalar t w ≤ 6 * Qb * R := by
    intro w hw'
    have h := hball w (hw'.le.trans (ENNReal.ofReal_le_ofReal hℓρ))
    linarith
  have hRt : 1 ≤ R * t := hRa.trans (mul_le_mul_of_nonneg_left hat.le hR.le)
  have hric := H.ricci_seed_or_scal haT hsmall hclock seedTrace ha₀ hpin e h1 h2
    (A.point e.castSucc hka hkσ) (Q := R) (C := 6 * Qb) hR hℓ hKℓ hℓr hKr (by linarith) hKC hkt hte
    (show (aSeed : ℝ) ≤ t from haS.trans hatI) (htσ.le.trans hσT) hRt hscal
  rw [stageMetric_castSucc_apply] at hw ⊢
  exact hric w ξ hw

end FirstExitRicciUpperBound

section FirstExitTraceDistance

theorem edist_trace_le_of_firstExit (H : ObservedHistory.{u})
    {Tn aSeed a σ : Icc (0 : ℝ) H.horizon} (haT : aSeed ≤ Tn) {pT : (H.stageAt Tn).Carrier}
    (seedTrace : Surgery.Topology.BackwardPointTrace H (H.activeStage aSeed) (H.activeStage Tn)
      (H.activeStage_mono haT) pT)
    (haS : aSeed ≤ a) (haσ : a ≤ σ) (hσT : σ ≤ Tn)
    (hσlast : H.activeStage σ < Fin.last H.eventCount) {z : (H.stageAt σ).Carrier}
    (A : Surgery.Topology.BackwardPointTrace H (H.activeStage a) (H.activeStage σ) (H.activeStage_mono haσ) z)
    {ℓ : ℝ} (hℓ : 0 < ℓ) {X : ℝ≥0∞}
    {q : Surgery.Topology.CutoffParameters} {T₀ : ℝ} (hT₀ : T₀ ≤ (a : ℝ))
    (records : ∀ e : Fin H.eventCount, T₀ ≤ H.time e.succ → Surgery.Topology.GeometricCutoffRecord H e q)
    (hOld : ∀ e : Fin H.eventCount, T₀ ≤ H.time e.succ →
      (H.event e).old = (H.event e).transition.trace.retainedCore)
    (hcan : ∀ (e : Fin H.eventCount) (he : T₀ ≤ H.time e.succ) b,
      ((records e he).static b).hasCanonicalWindow)
    (hacc : q.modelAccuracy ≤ 1 / 2) (hDm : DifferentialGeometry.Geometry.Neck.transitionEnd + 10 < q.modelRadius)
    (hprotC : ∀ (e : Fin H.eventCount) (h1 : H.activeStage aSeed ≤ e.castSucc)
        (h2 : e.succ ≤ H.activeStage Tn) (h3 : H.activeStage a ≤ e.castSucc)
        (h4 : e.succ ≤ H.activeStage σ) (he : T₀ ≤ H.time e.succ),
        (∀ (v : Icc (0 : ℝ) H.horizon) (hav : a ≤ v) (hvσ : v ≤ σ), H.time e.succ ≤ (v : ℝ) →
          riemannianEDistOf (H.stageMetric (H.activeStage v) v)
              (seedTrace.point (H.activeStage v) (H.activeStage_mono (haS.trans hav))
                (H.activeStage_mono (hvσ.trans hσT)))
              (A.point (H.activeStage v) (H.activeStage_mono hav) (H.activeStage_mono hvσ)) <
            X) → ∀ b,
        seedTrace.point e.succ (h1.trans e.castSucc_lt_succ.le) h2 ∉
            ((records e he).static b).window ''
              {w : DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow q.modelRadius | ‖w.val‖ ≤ DifferentialGeometry.Geometry.Neck.transitionEnd + 10} ∧
          A.point e.succ (h3.trans e.castSucc_lt_succ.le) h4 ∉
            ((records e he).static b).window ''
              {w : DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow q.modelRadius | ‖w.val‖ ≤ DifferentialGeometry.Geometry.Neck.transitionEnd + 10})
    (hRicC : ∀ (k : Fin (H.eventCount + 1)) (hka : H.activeStage a ≤ k)
        (hkσ : k ≤ H.activeStage σ) (t : ℝ), H.time k < t →
        (∀ e : Fin H.eventCount, k = e.castSucc → t < H.time e.succ) → (a : ℝ) < t → t < σ →
        (∀ (v : Icc (0 : ℝ) H.horizon) (hav : a ≤ v) (hvσ : v ≤ σ), t ≤ (v : ℝ) →
          riemannianEDistOf (H.stageMetric (H.activeStage v) v)
              (seedTrace.point (H.activeStage v) (H.activeStage_mono (haS.trans hav))
                (H.activeStage_mono (hvσ.trans hσT)))
              (A.point (H.activeStage v) (H.activeStage_mono hav) (H.activeStage_mono hvσ)) <
            X) →
        ∀ w : (H.stage k).Carrier, ∀ ξ : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel w,
          (riemannianEDistOf (H.stageMetric k t)
              (seedTrace.point k ((H.activeStage_mono haS).trans hka)
                (hkσ.trans (H.activeStage_mono hσT))) w < ENNReal.ofReal ℓ ∨
            riemannianEDistOf (H.stageMetric k t) (A.point k hka hkσ) w <
              ENNReal.ofReal ℓ) →
          ricciTensor (H.stageMetric k t) w ξ ξ ≤ (3 / ℓ ^ 2) * (H.stageMetric k t).inner w ξ ξ)
    (hmargin : riemannianEDistOf (H.stageMetric (H.activeStage σ) σ)
        (seedTrace.point (H.activeStage σ) (H.activeStage_mono (haS.trans haσ))
          (H.activeStage_mono hσT)) z +
      ENNReal.ofReal ((8 / ℓ) * ((σ : ℝ) - a)) < X) :
    ∀ (v : Icc (0 : ℝ) H.horizon) (hav : a ≤ v) (hvσ : v ≤ σ),
      riemannianEDistOf (H.stageMetric (H.activeStage v) v)
          (seedTrace.point (H.activeStage v) (H.activeStage_mono (haS.trans hav))
            (H.activeStage_mono (hvσ.trans hσT)))
          (A.point (H.activeStage v) (H.activeStage_mono hav) (H.activeStage_mono hvσ)) ≤
        riemannianEDistOf (H.stageMetric (H.activeStage σ) σ)
            (seedTrace.point (H.activeStage σ) (H.activeStage_mono (haS.trans haσ))
              (H.activeStage_mono hσT)) z +
          ENNReal.ofReal ((8 / ℓ) * ((σ : ℝ) - v)) := by
  let F : ∀ v : Icc (0 : ℝ) H.horizon, a ≤ v → v ≤ σ → ℝ≥0∞ := fun v hav hvσ =>
    riemannianEDistOf (H.stageMetric (H.activeStage v) v)
      (seedTrace.point (H.activeStage v) (H.activeStage_mono (haS.trans hav))
        (H.activeStage_mono (hvσ.trans hσT)))
      (A.point (H.activeStage v) (H.activeStage_mono hav) (H.activeStage_mono hvσ))
  have hFk : ∀ (v : Icc (0 : ℝ) H.horizon) (hav : a ≤ v) (hvσ : v ≤ σ)
      (k : Fin (H.eventCount + 1)) (hk : H.activeStage v = k) (h1 : H.activeStage aSeed ≤ k)
      (h2 : k ≤ H.activeStage Tn) (h3 : H.activeStage a ≤ k) (h4 : k ≤ H.activeStage σ),
      F v hav hvσ = riemannianEDistOf (H.stageMetric k v) (seedTrace.point k h1 h2)
        (A.point k h3 h4) := by
    intro v hav hvσ k hk h1 h2 h3 h4
    subst hk
    rfl
  have hFσ : F σ haσ le_rfl = riemannianEDistOf (H.stageMetric (H.activeStage σ) σ)
      (seedTrace.point (H.activeStage σ) (H.activeStage_mono (haS.trans haσ))
        (H.activeStage_mono hσT)) z := by
    change riemannianEDistOf _ _ (A.point (H.activeStage σ) _ _) = _
    rw [A.endpoint_eq]
  let f : ℝ → ℝ≥0∞ := fun r =>
    if h : (a : ℝ) ≤ r ∧ r ≤ σ then F ⟨r, a.2.1.trans h.1, h.2.trans σ.2.2⟩ h.1 h.2 else 0
  have hfv : ∀ (v : Icc (0 : ℝ) H.horizon) (hav : a ≤ v) (hvσ : v ≤ σ),
      f v = F v hav hvσ := by
    intro v hav hvσ
    simp only [f, dite_eq_left_of_eq_true (eq_true
      (And.intro (show (a : ℝ) ≤ v from hav) (show (v : ℝ) ≤ σ from hvσ)))]
  let mk : ∀ r : ℝ, (a : ℝ) ≤ r → r ≤ σ → Icc (0 : ℝ) H.horizon :=
    fun r h1 h2 => ⟨r, a.2.1.trans h1, h2.trans σ.2.2⟩
  have hgood_of : ∀ s : ℝ, (∀ s' ∈ Ioc s σ, f s' < X) → ∀ t : ℝ, s < t →
      ∀ (v : Icc (0 : ℝ) H.horizon) (hav : a ≤ v) (hvσ : v ≤ σ), t ≤ (v : ℝ) →
        F v hav hvσ < X := by
    intro s hs t hst v hav hvσ htv
    rw [← hfv v hav hvσ]
    exact hs v ⟨hst.trans_le htv, hvσ⟩
  have hσe : ∀ k : Fin (H.eventCount + 1), k ≤ H.activeStage σ →
      ∃ e : Fin H.eventCount, e.castSucc = k := by
    intro k hk
    exact Fin.exists_castSucc_eq.mpr (ne_of_lt (hk.trans_lt hσlast))
  have hσnext : ∀ e : Fin H.eventCount, H.activeStage σ = e.castSucc →
      (σ : ℝ) < H.time e.succ := fun e he =>
    LongTime.lt_time_succ_of_activeStage_le H σ e he.le
  have hmain := DifferentialGeometry.Analysis.Order.first_exit_le_of_conditional_chain
    (f := f) (b := fun s => f σ + ENNReal.ofReal ((8 / ℓ) * (σ - s))) (X := X)
    (show (a : ℝ) ≤ σ from haσ)
    (by
      intro s hs
      rw [hfv σ haσ le_rfl, hFσ]
      refine lt_of_le_of_lt (add_le_add le_rfl (ENNReal.ofReal_le_ofReal ?_)) hmargin
      exact mul_le_mul_of_nonneg_left (by linarith [hs.1]) (div_pos (by norm_num) hℓ).le)
    ?chain ?usc
  · intro v hav hvσ
    have h := hmain v ⟨hav, hvσ⟩
    rwa [hfv v hav hvσ, hfv σ haσ le_rfl, hFσ] at h
  case chain =>
    intro s hs hgood
    let v := mk s hs.1 hs.2
    have hav : a ≤ v := hs.1
    have hvσ : v ≤ σ := hs.2
    rw [hfv v hav hvσ, hfv σ haσ le_rfl, hFσ]
    have hgv := hgood_of s hgood
    let tr := A.restrictFirst (H.activeStage_mono hav) (H.activeStage_mono hvσ)
    refine H.edist_trace_le_of_stage_bounds haT hσT (haS.trans hav) hvσ seedTrace tr
      (div_pos (by norm_num) hℓ).le ?smooth ?event
    case smooth =>
      intro t hvt hkt htσ
      refine H.smooth_distance_distortion (H.activeStage σ) hℓ htσ hkt hσnext σ.2.2 _ _ ?_
      intro t' ht' w ξ hw
      have hR := hRicC (H.activeStage σ) (H.activeStage_mono haσ) le_rfl t'
        (hkt.trans_lt ht'.1) (fun e he => ht'.2.trans (hσnext e he))
        ((show (a : ℝ) ≤ v from hav).trans_lt (hvt.trans_lt ht'.1)) ht'.2
        (hgv t' (hvt.trans_lt ht'.1)) w ξ
      rw [A.endpoint_eq] at hR
      exact hR hw
    case event =>
      intro e h1 h2 h3 h4 t hvt ht1 ht2
      have hat : (a : ℝ) ≤ t := (show (a : ℝ) ≤ v from hav).trans hvt
      have he : T₀ ≤ H.time e.succ := hT₀.trans (hat.trans ht2.le)
      have hpr := hprotC e h1 h2 ((H.activeStage_mono hav).trans h3) h4 he
        (hgv (H.time e.succ) ((show s ≤ t from hvt).trans_lt ht2))
      exact H.event_crossing_bound e (records e he).static (hOld e he) (hcan e he) hacc hDm
        (seedTrace.crossing e _ _) (tr.crossing e h3 h4) (fun b => (hpr b).1)
        (fun b => (hpr b).2) hℓ ht1 ht2 (fun t' ht' w ξ hw =>
          hRicC e.castSucc ((H.activeStage_mono hav).trans h3)
            (e.castSucc_lt_succ.le.trans h4) t' (ht1.trans_lt ht'.1)
            (fun e' he' => by
              obtain rfl : e = e' := Fin.castSucc_injective _ he'
              exact ht'.2)
            (hat.trans_lt ht'.1)
            (ht'.2.trans_le ((H.time_strictMono.monotone h4).trans (H.activeStage_time_le σ)))
            (hgv t' (hvt.trans_lt ht'.1)) w ξ hw)
  case usc =>
    intro s hs hgoodI
    have hfs := hgoodI s ⟨le_rfl, hs.2⟩
    let v := mk s hs.1.le hs.2
    have hav : a ≤ v := hs.1.le
    have hvσ : v ≤ σ := hs.2
    rw [hfv v hav hvσ] at hfs
    obtain ⟨e, he⟩ := hσe (H.activeStage v) (H.activeStage_mono hvσ)
    have hev : H.time e.castSucc ≤ s := he ▸ H.activeStage_time_le v
    have hvs : s < H.time e.succ := LongTime.lt_time_succ_of_activeStage_le H v e he.symm.le
    have h1 : H.activeStage aSeed ≤ e.castSucc := he ▸ H.activeStage_mono (haS.trans hav)
    have h2 : e.castSucc ≤ H.activeStage Tn := he ▸ H.activeStage_mono (hvσ.trans hσT)
    have h3 : H.activeStage a ≤ e.castSucc := he ▸ H.activeStage_mono hav
    have h4 : e.castSucc ≤ H.activeStage σ := he ▸ H.activeStage_mono hvσ
    have hfin : ∀ r : ℝ, (a : ℝ) ≤ r → H.time e.castSucc ≤ r → r ≤ s →
        f r = riemannianEDistOf ((H.event e).incoming.flow.metric r)
          (seedTrace.point e.castSucc h1 h2) (A.point e.castSucc h3 h4) := by
      intro r har her hrs
      have hrσ : r ≤ σ := hrs.trans hs.2
      rw [hfv (mk r har hrσ) har hrσ, hFk (mk r har hrσ) har hrσ e.castSucc
        (ObservedHistory.activeStage_eq_castSucc H e _ her (hrs.trans_lt hvs)) h1 h2 h3 h4,
        stageMetric_castSucc_apply]
    rcases hev.lt_or_eq with hlt | heq
    · let lo := max (a : ℝ) ((H.time e.castSucc + s) / 2)
      have hlo : lo < s := max_lt hs.1 (by linarith)
      have hlo1 : H.time e.castSucc < lo := lt_of_lt_of_le (by linarith) (le_max_right _ _)
      have hX : riemannianEDistOf ((H.event e).incoming.flow.metric s)
          (seedTrace.point e.castSucc h1 h2) (A.point e.castSucc h3 h4) < X := by
        rw [← hfin s hs.1.le hev le_rfl, hfv v hav hvσ]
        exact hfs
      obtain ⟨s₁, hlo₁, hs₁, hnear⟩ := LongTime.Local.edist_lt_near_left (H.event e).incoming.flow
        (H.event e).incoming.equation hlo
        (fun r hr => ⟨hlo1.trans_le hr.1, hr.2.trans_lt hvs⟩) _ _ hX
      refine ⟨s₁, ⟨(le_max_left _ _).trans hlo₁, hs₁⟩, fun s' hs' => ?_⟩
      rw [hfin s' ((le_max_left _ _).trans (hlo₁.trans hs'.1))
        (hlo1.le.trans (hlo₁.trans hs'.1)) hs'.2]
      exact hnear s' hs'
    · have hne0 : e.castSucc ≠ H.activeStage a := by
        intro h
        have hta : H.time (H.activeStage a) ≤ a := H.activeStage_time_le a
        rw [← h, heq] at hta
        linarith [hs.1]
      have hpos : (e : ℕ) ≠ 0 := by
        intro h0
        apply hne0
        have : e.castSucc = 0 := Fin.ext (by simp [h0])
        rw [this]
        exact le_antisymm (h3.trans (le_of_eq this)) (Fin.zero_le _) |>.symm
      obtain ⟨e', he'⟩ : ∃ e' : Fin H.eventCount, e'.succ = e.castSucc := by
        refine ⟨⟨(e : ℕ) - 1, by omega⟩, Fin.ext ?_⟩
        simp only [Fin.val_succ, Fin.val_castSucc]
        omega
      have h3' : H.activeStage a ≤ e'.castSucc := by
        rcases (he' ▸ h3 : H.activeStage a ≤ e'.succ).lt_or_eq with hl | hl
        · exact Fin.le_castSucc_iff.mpr hl
        · exact absurd (he' ▸ hl.symm) hne0
      have h1' : H.activeStage aSeed ≤ e'.castSucc := (H.activeStage_mono haS).trans h3'
      have h4' : e'.succ ≤ H.activeStage σ := he' ▸ h4
      have h2' : e'.succ ≤ H.activeStage Tn := he' ▸ h2
      have hτ : H.time e'.succ = s := by rw [he', ← heq]
      have heT : T₀ ≤ H.time e'.succ := hT₀.trans (hτ ▸ hs.1.le)
      have hpr := hprotC e' h1' h2' h3' h4' heT (fun w haw hwσ hw => by
        have h := hgoodI w ⟨hτ ▸ hw, hwσ⟩
        rw [hfv w haw hwσ] at h
        exact h)
      have hfs' : riemannianEDistOf (H.stageMetric e'.succ (H.time e'.succ))
          (seedTrace.point e'.succ (h1'.trans e'.castSucc_lt_succ.le) h2')
          (A.point e'.succ (h3'.trans e'.castSucc_lt_succ.le) h4') < X := by
        have hk : H.activeStage v = e'.succ := he.symm.trans he'.symm
        rw [hτ, ← hFk v hav hvσ e'.succ hk _ _ _ _]
        exact hfs
      obtain ⟨δ, hδ, hδX⟩ := ENNReal.lt_iff_exists_add_pos_lt.mp hfs'
      have hev' := H.surgery_no_shortcut e' (records e' heT).static (hOld e' heT)
        (hcan e' heT) hacc hDm (seedTrace.crossing e' h1' h2') (A.crossing e' h3' h4')
        (fun b => (hpr b).1) (fun b => (hpr b).2) (δ := δ) (by exact_mod_cast hδ)
      obtain ⟨l, hl0, hlI⟩ := (mem_nhdsLT_iff_exists_Ioo_subset.mp hev')
      have hl : l < H.time e'.succ := hl0
      let lo := max (a : ℝ) (max ((l + H.time e'.succ) / 2)
        ((H.time e'.castSucc + H.time e'.succ) / 2))
      have hcs : H.time e'.castSucc < H.time e'.succ := H.time_strictMono e'.castSucc_lt_succ
      have hlo : lo < s := by
        rw [← hτ]
        refine max_lt (hτ ▸ hs.1) (max_lt (by linarith) (by linarith))
      refine ⟨lo, ⟨le_max_left _ _, hlo⟩, fun s' hs' => ?_⟩
      rcases hs'.2.lt_or_eq with hs'lt | hs'eq
      · have hs'a : (a : ℝ) ≤ s' := (le_max_left _ _).trans hs'.1
        have hs'σ : s' ≤ σ := hs'lt.le.trans hs.2
        have hs'1 : H.time e'.castSucc ≤ s' :=
          (by linarith : H.time e'.castSucc ≤ (H.time e'.castSucc + H.time e'.succ) / 2).trans
            ((le_max_right _ _).trans ((le_max_right _ _).trans hs'.1))
        have hs'2 : s' < H.time e'.succ := hτ ▸ hs'lt
        have hk : H.activeStage (mk s' hs'a hs'σ) = e'.castSucc :=
          ObservedHistory.activeStage_eq_castSucc H e' _ hs'1 hs'2
        rw [hfv (mk s' hs'a hs'σ) hs'a hs'σ, hFk _ hs'a hs'σ e'.castSucc hk h1'
          (e'.castSucc_lt_succ.le.trans h2') h3' (e'.castSucc_lt_succ.le.trans h4')]
        have hmem : s' ∈ Ioo l (H.time e'.succ) :=
          ⟨lt_of_lt_of_le (by linarith) ((le_max_left _ _).trans
            ((le_max_right _ _).trans hs'.1)), hs'2⟩
        have hb := hlI hmem
        rw [ENNReal.ofReal_coe_nnreal] at hb
        exact lt_of_le_of_lt hb hδX
      · rw [hs'eq, hfv v hav hvσ]
        exact hfs

end FirstExitTraceDistance

theorem hstop_of_firstExit {eps C1' C2' : ℝ} {Ctime' : ℝ≥0}
    {Cg Cball Qb T K ℓ D : ℝ} (hC2 : 0 ≤ C2') (H : ObservedHistory.{u})
    {Tn aSeed a σ : Icc (0 : ℝ) H.horizon} (haT : aSeed ≤ Tn) {pT : (H.stageAt Tn).Carrier}
    {r : ℝ} (hsmall : DifferentialGeometry.RicciFlow.LongTime.hasSmallParabolicCurvature H Tn pT r)
    (hclock : (aSeed : ℝ) = (Tn : ℝ) - r ^ 2)
    (seedTrace : Surgery.Topology.BackwardPointTrace H (H.activeStage aSeed) (H.activeStage Tn)
      (H.activeStage_mono haT) pT)
    {a₀ : ℝ} (ha₀ : 0 ≤ a₀)
    (hpin : ∀ (t : Icc (0 : ℝ) H.horizon) (x : (H.stageAt t).Carrier),
      Surgery.Topology.InFixedHamiltonIveyRegion (H.stageMetric (H.activeStage t) t) (a₀ + t) x)
    (hσT : σ ≤ Tn) (has : aSeed ≤ σ) (y : (H.stageAt σ).Carrier) {R : ℝ} (L : ℝ) (hR : 0 < R)
    (hgood : ∀ (v : Icc (0 : ℝ) H.horizon) (hav : aSeed ≤ v) (hvs : v ≤ σ),
      (σ : ℝ) - L ^ 2 / R ≤ (v : ℝ) →
      ∀ z : (H.stageAt v).Carrier,
        riemannianEDistOf (H.stageMetric (H.activeStage v) v)
            (seedTrace.point (H.activeStage v) (H.activeStage_mono hav)
              (H.activeStage_mono (hvs.trans hσT))) z ≤
          riemannianEDistOf (H.stageMetric (H.activeStage σ) σ)
              (seedTrace.point (H.activeStage σ) (H.activeStage_mono has)
                (H.activeStage_mono hσT)) y +
            ENNReal.ofReal (L / Real.sqrt R) →
        Cg * R ≤ metricScalarAt (H.stageMetric (H.activeStage v) v) z →
        H.HasSpatialCanonicalTimeControl eps C1' C2' Ctime' v z)
    (hQb : max (max Cball Cg) 1 ≤ Qb) (hstep : 2 * Ctime' * Qb * T ≤ 1)
    (haS : aSeed ≤ a) (haσ : a ≤ σ) (hσlast : H.activeStage σ < Fin.last H.eventCount)
    (haL : (σ : ℝ) - L ^ 2 / R ≤ a) (hdepth : (σ : ℝ) - a ≤ T / R) (hRa : 1 ≤ R * a)
    {z : (H.stageAt σ).Carrier}
    (hz : metricScalarAt (H.stageMetric (H.activeStage σ) σ) z ≤ Cball * R)
    (A : Surgery.Topology.BackwardPointTrace H (H.activeStage a) (H.activeStage σ) (H.activeStage_mono haσ) z)
    (hℓ : 0 < ℓ) (hKℓ : K * ℓ ^ 2 ≤ 1) (hℓr : ℓ ≤ r / 50) (hKr : 1 / r ^ 2 ≤ K)
    (hKC : 2 * Real.sqrt 3 * (6 * Qb / 2 + max (6 * Qb) (2 * Real.exp 4)) * R ≤ K)
    (hℓρ : ℓ ≤ localPropagationRadius C2' / Real.sqrt (2 * (Qb * R)))
    (hρL : 2 * (localPropagationRadius C2' / Real.sqrt (2 * (Qb * R))) ≤ L / 2 / Real.sqrt R)
    {q : Surgery.Topology.CutoffParameters} {T₀ : ℝ} (hT₀ : T₀ ≤ (a : ℝ))
    (records : ∀ e : Fin H.eventCount, T₀ ≤ H.time e.succ → Surgery.Topology.GeometricCutoffRecord H e q)
    (hOld : ∀ e : Fin H.eventCount, T₀ ≤ H.time e.succ →
      (H.event e).old = (H.event e).transition.trace.retainedCore)
    (hcan : ∀ (e : Fin H.eventCount) (he : T₀ ≤ H.time e.succ) b,
      ((records e he).static b).hasCanonicalWindow)
    (hacc : q.modelAccuracy ≤ 1 / 2) (hDm : DifferentialGeometry.Geometry.Neck.transitionEnd + 10 < q.modelRadius)
    (hprotC : ∀ (e : Fin H.eventCount) (h1 : H.activeStage aSeed ≤ e.castSucc)
        (h2 : e.succ ≤ H.activeStage Tn) (h3 : H.activeStage a ≤ e.castSucc)
        (h4 : e.succ ≤ H.activeStage σ) (he : T₀ ≤ H.time e.succ),
        (∀ (v : Icc (0 : ℝ) H.horizon) (hav : a ≤ v) (hvσ : v ≤ σ), H.time e.succ ≤ (v : ℝ) →
          riemannianEDistOf (H.stageMetric (H.activeStage v) v)
              (seedTrace.point (H.activeStage v) (H.activeStage_mono (haS.trans hav))
                (H.activeStage_mono (hvσ.trans hσT)))
              (A.point (H.activeStage v) (H.activeStage_mono hav) (H.activeStage_mono hvσ)) <
            riemannianEDistOf (H.stageMetric (H.activeStage σ) σ)
                (seedTrace.point (H.activeStage σ) (H.activeStage_mono has)
                  (H.activeStage_mono hσT)) y +
              ENNReal.ofReal (L / 2 / Real.sqrt R)) → ∀ b,
        seedTrace.point e.succ (h1.trans e.castSucc_lt_succ.le) h2 ∉
            ((records e he).static b).window ''
              {w : DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow q.modelRadius | ‖w.val‖ ≤ DifferentialGeometry.Geometry.Neck.transitionEnd + 10} ∧
          A.point e.succ (h3.trans e.castSucc_lt_succ.le) h4 ∉
            ((records e he).static b).window ''
              {w : DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow q.modelRadius | ‖w.val‖ ≤ DifferentialGeometry.Geometry.Neck.transitionEnd + 10})
    (hzy : z ∈ riemannianBallOf (H.stageMetric (H.activeStage σ) σ) y (D / Real.sqrt R))
    (hdσ : riemannianEDistOf (H.stageMetric (H.activeStage σ) σ)
        (seedTrace.point (H.activeStage σ) (H.activeStage_mono has)
          (H.activeStage_mono hσT)) y ≠ ⊤)
    (hnum : D / Real.sqrt R + 8 / ℓ * (T / R) < L / 2 / Real.sqrt R) :
    ∀ (v : Icc (0 : ℝ) H.horizon) (hav : a ≤ v) (hvt : v ≤ σ),
      riemannianEDistOf (H.stageMetric (H.activeStage v) v)
          (seedTrace.point (H.activeStage v) (H.activeStage_mono (haS.trans hav))
            (H.activeStage_mono ((hvt.trans le_rfl).trans hσT)))
          (A.point (H.activeStage v) (H.activeStage_mono hav) (H.activeStage_mono hvt)) ≤
        riemannianEDistOf (H.stageMetric (H.activeStage σ) σ)
            (seedTrace.point (H.activeStage σ) (H.activeStage_mono has)
              (H.activeStage_mono hσT)) y +
          ENNReal.ofReal (L / Real.sqrt R) := by
  set dσ := riemannianEDistOf (H.stageMetric (H.activeStage σ) σ)
    (seedTrace.point (H.activeStage σ) (H.activeStage_mono has) (H.activeStage_mono hσT)) y
    with hdσdef
  have hsR : 0 < Real.sqrt R := Real.sqrt_pos.2 hR
  have hD0 : 0 < D / Real.sqrt R :=
    ENNReal.ofReal_pos.mp (lt_of_le_of_lt zero_le hzy)
  have h8 : 0 ≤ 8 / ℓ := (div_pos (by norm_num) hℓ).le
  have hTR : 0 ≤ T / R := ((sub_nonneg.mpr (show (a : ℝ) ≤ σ from haσ))).trans hdepth
  have hdrift : 8 / ℓ * ((σ : ℝ) - a) ≤ 8 / ℓ * (T / R) := mul_le_mul_of_nonneg_left hdepth h8
  have hmargin : riemannianEDistOf (H.stageMetric (H.activeStage σ) σ)
        (seedTrace.point (H.activeStage σ) (H.activeStage_mono (haS.trans haσ))
          (H.activeStage_mono hσT)) z +
      ENNReal.ofReal ((8 / ℓ) * ((σ : ℝ) - a)) < dσ + ENNReal.ofReal (L / 2 / Real.sqrt R) :=
    calc _ ≤ (dσ + riemannianEDistOf (H.stageMetric (H.activeStage σ) σ) y z) +
          ENNReal.ofReal (8 / ℓ * (T / R)) :=
          add_le_add (riemannianEDistOf_triangle _ _ _ _) (ENNReal.ofReal_le_ofReal hdrift)
      _ < (dσ + ENNReal.ofReal (D / Real.sqrt R)) + ENNReal.ofReal (8 / ℓ * (T / R)) :=
          ENNReal.add_lt_add_right ENNReal.ofReal_ne_top (ENNReal.add_lt_add_left hdσ hzy)
      _ = dσ + ENNReal.ofReal (D / Real.sqrt R + 8 / ℓ * (T / R)) := by
          rw [add_assoc, ← ENNReal.ofReal_add hD0.le (mul_nonneg h8 hTR)]
      _ ≤ dσ + ENNReal.ofReal (L / 2 / Real.sqrt R) :=
          add_le_add le_rfl (ENNReal.ofReal_le_ofReal hnum.le)
  have hL : L / 2 / Real.sqrt R ≤ L / Real.sqrt R := by
    have : 0 < L / 2 / Real.sqrt R := lt_trans (by positivity) hnum
    have hL0 : 0 < L := by
      by_contra hn
      have : L / 2 / Real.sqrt R ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hsR.le
      linarith
    exact div_le_div_of_nonneg_right (by linarith) hsR.le
  have hfe := H.edist_trace_le_of_firstExit haT seedTrace haS haσ hσT hσlast A hℓ hT₀ records
    hOld hcan hacc hDm hprotC (hRicC_of_hgood_ceiling hC2 H haT hsmall hclock seedTrace ha₀
      hpin hσT has y L hR hgood hQb hstep haS haσ hσlast haL hdepth hRa hz A hℓ hKℓ hℓr hKr hKC hℓρ
      hρL) hmargin
  intro v hav hvt
  have hv := hfe v hav hvt
  have hdv : 8 / ℓ * ((σ : ℝ) - v) ≤ 8 / ℓ * ((σ : ℝ) - a) :=
    mul_le_mul_of_nonneg_left (by linarith [show (a : ℝ) ≤ v from hav]) h8
  exact hv.trans ((add_le_add le_rfl (ENNReal.ofReal_le_ofReal hdv)).trans
    (hmargin.le.trans (add_le_add le_rfl (ENNReal.ofReal_le_ofReal hL))))

theorem scalar_le_two_mul_crossSlab_ceiling {eps C1' C2' : ℝ} {Ctime' : ℝ≥0}
    {Cg Cball Qb T K ℓ D : ℝ} (hC2 : 0 ≤ C2') (H : ObservedHistory.{u})
    {Tn aSeed a σ : Icc (0 : ℝ) H.horizon} (haT : aSeed ≤ Tn) {pT : (H.stageAt Tn).Carrier}
    {r : ℝ} (hsmall : DifferentialGeometry.RicciFlow.LongTime.hasSmallParabolicCurvature H Tn pT r)
    (hclock : (aSeed : ℝ) = (Tn : ℝ) - r ^ 2)
    (seedTrace : Surgery.Topology.BackwardPointTrace H (H.activeStage aSeed) (H.activeStage Tn)
      (H.activeStage_mono haT) pT)
    {a₀ : ℝ} (ha₀ : 0 ≤ a₀)
    (hpin : ∀ (t : Icc (0 : ℝ) H.horizon) (x : (H.stageAt t).Carrier),
      Surgery.Topology.InFixedHamiltonIveyRegion (H.stageMetric (H.activeStage t) t) (a₀ + t) x)
    (hσT : σ ≤ Tn) (has : aSeed ≤ σ) (y : (H.stageAt σ).Carrier) {R : ℝ} (L : ℝ) (hR : 0 < R)
    (hgood : ∀ (v : Icc (0 : ℝ) H.horizon) (hav : aSeed ≤ v) (hvs : v ≤ σ),
      (σ : ℝ) - L ^ 2 / R ≤ (v : ℝ) →
      ∀ z : (H.stageAt v).Carrier,
        riemannianEDistOf (H.stageMetric (H.activeStage v) v)
            (seedTrace.point (H.activeStage v) (H.activeStage_mono hav)
              (H.activeStage_mono (hvs.trans hσT))) z ≤
          riemannianEDistOf (H.stageMetric (H.activeStage σ) σ)
              (seedTrace.point (H.activeStage σ) (H.activeStage_mono has)
                (H.activeStage_mono hσT)) y +
            ENNReal.ofReal (L / Real.sqrt R) →
        Cg * R ≤ metricScalarAt (H.stageMetric (H.activeStage v) v) z →
        H.HasSpatialCanonicalTimeControl eps C1' C2' Ctime' v z)
    (hQb : max (max Cball Cg) 1 ≤ Qb) (hstep : 2 * Ctime' * Qb * T ≤ 1)
    (haS : aSeed ≤ a) (haσ : a ≤ σ) (hσlast : H.activeStage σ < Fin.last H.eventCount)
    (haL : (σ : ℝ) - L ^ 2 / R ≤ a) (hdepth : (σ : ℝ) - a ≤ T / R) (hRa : 1 ≤ R * a)
    {z : (H.stageAt σ).Carrier}
    (hz : metricScalarAt (H.stageMetric (H.activeStage σ) σ) z ≤ Cball * R)
    (A : Surgery.Topology.BackwardPointTrace H (H.activeStage a) (H.activeStage σ) (H.activeStage_mono haσ) z)
    (hℓ : 0 < ℓ) (hKℓ : K * ℓ ^ 2 ≤ 1) (hℓr : ℓ ≤ r / 50) (hKr : 1 / r ^ 2 ≤ K)
    (hKC : 2 * Real.sqrt 3 * (6 * Qb / 2 + max (6 * Qb) (2 * Real.exp 4)) * R ≤ K)
    (hℓρ : ℓ ≤ localPropagationRadius C2' / Real.sqrt (2 * (Qb * R)))
    (hρL : 2 * (localPropagationRadius C2' / Real.sqrt (2 * (Qb * R))) ≤ L / 2 / Real.sqrt R)
    {q : Surgery.Topology.CutoffParameters} {T₀ : ℝ} (hT₀ : T₀ ≤ (a : ℝ))
    (records : ∀ e : Fin H.eventCount, T₀ ≤ H.time e.succ → Surgery.Topology.GeometricCutoffRecord H e q)
    (hOld : ∀ e : Fin H.eventCount, T₀ ≤ H.time e.succ →
      (H.event e).old = (H.event e).transition.trace.retainedCore)
    (hcan : ∀ (e : Fin H.eventCount) (he : T₀ ≤ H.time e.succ) b,
      ((records e he).static b).hasCanonicalWindow)
    (hacc : q.modelAccuracy ≤ 1 / 2) (hDm : DifferentialGeometry.Geometry.Neck.transitionEnd + 10 < q.modelRadius)
    (hprotC : ∀ (e : Fin H.eventCount) (h1 : H.activeStage aSeed ≤ e.castSucc)
        (h2 : e.succ ≤ H.activeStage Tn) (h3 : H.activeStage a ≤ e.castSucc)
        (h4 : e.succ ≤ H.activeStage σ) (he : T₀ ≤ H.time e.succ),
        (∀ (v : Icc (0 : ℝ) H.horizon) (hav : a ≤ v) (hvσ : v ≤ σ), H.time e.succ ≤ (v : ℝ) →
          riemannianEDistOf (H.stageMetric (H.activeStage v) v)
              (seedTrace.point (H.activeStage v) (H.activeStage_mono (haS.trans hav))
                (H.activeStage_mono (hvσ.trans hσT)))
              (A.point (H.activeStage v) (H.activeStage_mono hav) (H.activeStage_mono hvσ)) <
            riemannianEDistOf (H.stageMetric (H.activeStage σ) σ)
                (seedTrace.point (H.activeStage σ) (H.activeStage_mono has)
                  (H.activeStage_mono hσT)) y +
              ENNReal.ofReal (L / 2 / Real.sqrt R)) → ∀ b,
        seedTrace.point e.succ (h1.trans e.castSucc_lt_succ.le) h2 ∉
            ((records e he).static b).window ''
              {w : DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow q.modelRadius | ‖w.val‖ ≤ DifferentialGeometry.Geometry.Neck.transitionEnd + 10} ∧
          A.point e.succ (h3.trans e.castSucc_lt_succ.le) h4 ∉
            ((records e he).static b).window ''
              {w : DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow q.modelRadius | ‖w.val‖ ≤ DifferentialGeometry.Geometry.Neck.transitionEnd + 10})
    (hzy : z ∈ riemannianBallOf (H.stageMetric (H.activeStage σ) σ) y (D / Real.sqrt R))
    (hdσ : riemannianEDistOf (H.stageMetric (H.activeStage σ) σ)
        (seedTrace.point (H.activeStage σ) (H.activeStage_mono has)
          (H.activeStage_mono hσT)) y ≠ ⊤)
    (hnum : D / Real.sqrt R + 8 / ℓ * (T / R) < L / 2 / Real.sqrt R) :
    ∀ (v : Icc (0 : ℝ) H.horizon) (hav : a ≤ v) (hvt : v ≤ σ),
      metricScalarAt (H.stageMetric (H.activeStage v) v)
        (A.point (H.activeStage v) (H.activeStage_mono hav) (H.activeStage_mono hvt)) ≤
        2 * (Qb * R) :=
  scalar_le_two_mul_stopped_ceiling H haT hσT has seedTrace y L hR hgood hQb hstep haσ le_rfl
    haS haL hdepth hz A (hstop_of_firstExit hC2 H haT hsmall hclock seedTrace ha₀ hpin hσT
      has y L hR hgood hQb hstep haS haσ hσlast haL hdepth hRa hz A hℓ hKℓ hℓr hKr hKC hℓρ hρL hT₀
      records hOld hcan hacc hDm
      hprotC hzy hdσ hnum)

end DifferentialGeometry.RicciFlow.EventData.ObservedHistory
