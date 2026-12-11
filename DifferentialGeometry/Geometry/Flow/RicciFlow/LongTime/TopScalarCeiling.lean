module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Dist.Protection
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.FirstExitTrace
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.HistoryRestriction
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Local.CanonicalTimeControlSlabScaled
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.LastStageFirstExitDistance
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.TerminalSlabCanonicalScalarControlWithVariableThreshold
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.TraceScalarCeiling
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Local.LocalPropagation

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

section RicciLowerBound

open Set Filter
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
open scoped _root_.Manifold ContDiff _root_.Topology ENNReal NNReal

theorem hRicC_top_of_hgood_ceiling {eps C1' C2' : ℝ} {Ctime' : ℝ≥0}
    {Cg Cball Qb T K ℓ : ℝ} (hC2 : 0 ≤ C2') (KH : Surgery.Topology.RetainedCoreHistory.{u})
    {Tn aSeed a σ : Icc (0 : ℝ) KH.toHistory.horizon} (haT : aSeed ≤ Tn) {pT : (KH.toHistory.stageAt
      Tn).Carrier}
    {r : ℝ} (hsmall : DifferentialGeometry.RicciFlow.LongTime.hasSmallParabolicCurvature KH.toHistory Tn pT r)
    (hclock : (aSeed : ℝ) = (Tn : ℝ) - r ^ 2)
    (seedTrace : Surgery.Topology.BackwardPointTrace KH.toHistory (KH.toHistory.activeStage aSeed)
      (KH.toHistory.activeStage Tn)
      (KH.toHistory.activeStage_mono haT) pT)
    {a₀ : ℝ} (ha₀ : 0 ≤ a₀)
    (hpin : ∀ (t : Icc (0 : ℝ) KH.toHistory.horizon) (x : (KH.toHistory.stageAt t).Carrier),
      Surgery.Topology.InFixedHamiltonIveyRegion (KH.toHistory.stageMetric (KH.toHistory.activeStage t) t)
        (a₀ + t) x)
    (hσT : σ ≤ Tn) (has : aSeed ≤ σ) (y : (KH.toHistory.stageAt σ).Carrier) {R : ℝ} (L : ℝ) (hR : 0
      < R)
    (hgood : ∀ (v : Icc (0 : ℝ) KH.toHistory.horizon) (hav : aSeed ≤ v) (hvs : v ≤ σ),
      (σ : ℝ) - L ^ 2 / R ≤ (v : ℝ) →
      ∀ z : (KH.toHistory.stageAt v).Carrier,
        riemannianEDistOf (KH.toHistory.stageMetric (KH.toHistory.activeStage v) v)
            (seedTrace.point (KH.toHistory.activeStage v) (KH.toHistory.activeStage_mono hav)
              (KH.toHistory.activeStage_mono (hvs.trans hσT))) z ≤
          riemannianEDistOf (KH.toHistory.stageMetric (KH.toHistory.activeStage σ) σ)
              (seedTrace.point (KH.toHistory.activeStage σ) (KH.toHistory.activeStage_mono has)
                (KH.toHistory.activeStage_mono hσT)) y +
            ENNReal.ofReal (L / Real.sqrt R) →
        Cg * R ≤ metricScalarAt (KH.toHistory.stageMetric (KH.toHistory.activeStage v) v) z →
        KH.toHistory.HasSpatialCanonicalTimeControl eps C1' C2' Ctime' v z)
    (hQb : max (max Cball Cg) 1 ≤ Qb) (hstep : 2 * Ctime' * Qb * T ≤ 1)
    (haS : aSeed ≤ a) (haσ : a ≤ σ) (haL : (σ : ℝ) - L ^ 2 / R ≤ a)
    (hdepth : (σ : ℝ) - a ≤ T / R) (hRa : 1 ≤ R * a)
    {z : (KH.toHistory.stageAt σ).Carrier}
    (hz : metricScalarAt (KH.toHistory.stageMetric (KH.toHistory.activeStage σ) σ) z ≤ Cball * R)
    (A : Surgery.Topology.BackwardPointTrace KH.toHistory (KH.toHistory.activeStage a) (KH.toHistory.activeStage σ)
      (KH.toHistory.activeStage_mono haσ) z)
    (hℓ : 0 < ℓ) (hKℓ : K * ℓ ^ 2 ≤ 1) (hℓr : ℓ ≤ r / 50) (hKr : 1 / r ^ 2 ≤ K)
    (hKC : 2 * Real.sqrt 3 * (6 * Qb / 2 + max (6 * Qb) (2 * Real.exp 4)) * R ≤ K)
    (hℓρ : ℓ ≤ localPropagationRadius C2' / Real.sqrt (2 * (Qb * R)))
    (hρL : 2 * (localPropagationRadius C2' / Real.sqrt (2 * (Qb * R))) ≤ L / 2 / Real.sqrt R) :
    ∀ (k : Fin (KH.toHistory.eventCount + 1)) (hka : KH.toHistory.activeStage a ≤ k)
        (hkσ : k ≤ KH.toHistory.activeStage σ) (t : ℝ), KH.toHistory.time k < t →
        (∀ e : Fin KH.toHistory.eventCount, k = e.castSucc → t < KH.toHistory.time e.succ) → (a : ℝ)
          < t → t < σ →
        (∀ (v : Icc (0 : ℝ) KH.toHistory.horizon) (hav : a ≤ v) (hvσ : v ≤ σ), t ≤ (v : ℝ) →
          riemannianEDistOf (KH.toHistory.stageMetric (KH.toHistory.activeStage v) v)
              (seedTrace.point (KH.toHistory.activeStage v) (KH.toHistory.activeStage_mono
                (haS.trans hav))
                (KH.toHistory.activeStage_mono (hvσ.trans hσT)))
              (A.point (KH.toHistory.activeStage v) (KH.toHistory.activeStage_mono hav)
                (KH.toHistory.activeStage_mono hvσ)) <
            riemannianEDistOf (KH.toHistory.stageMetric (KH.toHistory.activeStage σ) σ)
                (seedTrace.point (KH.toHistory.activeStage σ) (KH.toHistory.activeStage_mono has)
                  (KH.toHistory.activeStage_mono hσT)) y +
              ENNReal.ofReal (L / 2 / Real.sqrt R)) →
        ∀ w : (KH.toHistory.stage k).Carrier, ∀ ξ : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel w,
          (riemannianEDistOf (KH.toHistory.stageMetric k t)
              (seedTrace.point k ((KH.toHistory.activeStage_mono haS).trans hka)
                (hkσ.trans (KH.toHistory.activeStage_mono hσT))) w < ENNReal.ofReal ℓ ∨
            riemannianEDistOf (KH.toHistory.stageMetric k t) (A.point k hka hkσ) w <
              ENNReal.ofReal ℓ) →
          ricciTensor (KH.toHistory.stageMetric k t) w ξ ξ ≤
            (3 / ℓ ^ 2) * (KH.toHistory.stageMetric k t).inner w ξ ξ := by
  intro k hka hkσ t hkt hnext hat htσ hgoodF w ξ hw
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
  let tI : Icc (0 : ℝ) KH.toHistory.horizon := ⟨t, ht0, htσ.le.trans σ.2.2⟩
  have hatI : a ≤ tI := hat.le
  have htIσ : tI ≤ σ := htσ.le
  have h1 : KH.toHistory.activeStage aSeed ≤ k := (KH.toHistory.activeStage_mono haS).trans hka
  have h2 : k ≤ KH.toHistory.activeStage Tn := hkσ.trans (KH.toHistory.activeStage_mono hσT)
  set dσ := riemannianEDistOf (KH.toHistory.stageMetric (KH.toHistory.activeStage σ) σ)
    (seedTrace.point (KH.toHistory.activeStage σ) (KH.toHistory.activeStage_mono has)
      (KH.toHistory.activeStage_mono hσT)) y
    with hdσ
  have hXle : dσ + ENNReal.ofReal (L / 2 / Real.sqrt R) ≤
      dσ + ENNReal.ofReal (L / Real.sqrt R) :=
    add_le_add le_rfl (ENNReal.ofReal_le_ofReal
      (div_le_div_of_nonneg_right (by linarith) hsR.le))
  have hhalf : ENNReal.ofReal (L / 2 / Real.sqrt R) + ENNReal.ofReal (L / 2 / Real.sqrt R) =
      ENNReal.ofReal (L / Real.sqrt R) := by
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    ring
  let A' := A.restrictFirst (KH.toHistory.activeStage_mono hatI)
    (KH.toHistory.activeStage_mono htIσ)
  have hceil := scalar_le_two_mul_stopped_ceiling KH.toHistory haT hσT has seedTrace y L hR
    hgood hQb
    hstep htIσ le_rfl (haS.trans hatI) (haL.trans hat.le) (by
      change (σ : ℝ) - t ≤ T / R
      linarith) hz A' (fun v hav hvt => (hgoodF v (hatI.trans hav) hvt hav).le.trans hXle)
  have hceilk : ∀ (m : Fin (KH.toHistory.eventCount + 1)) (hm : KH.toHistory.activeStage tI = m)
      (h3 : KH.toHistory.activeStage a ≤ m) (h4 : m ≤ KH.toHistory.activeStage σ),
      metricScalarAt (KH.toHistory.stageMetric m t) (A.point m h3 h4) ≤ 2 * (Qb * R) := by
    intro m hm h3 h4
    subst hm
    exact hceil tI le_rfl htIσ
  have hdk : ∀ (m : Fin (KH.toHistory.eventCount + 1)) (hm : KH.toHistory.activeStage tI = m)
      (h1 : KH.toHistory.activeStage aSeed ≤ m) (h2 : m ≤ KH.toHistory.activeStage Tn)
      (h3 : KH.toHistory.activeStage a ≤ m) (h4 : m ≤ KH.toHistory.activeStage σ),
      riemannianEDistOf (KH.toHistory.stageMetric m t) (seedTrace.point m h1 h2) (A.point m h3 h4) <
        dσ + ENNReal.ofReal (L / 2 / Real.sqrt R) := by
    intro m hm h1 h2 h3 h4
    subst hm
    exact hgoodF tI hatI htIσ le_rfl
  have hσL : (σ : ℝ) - L ^ 2 / R ≤ t := haL.trans hat.le
  have hRt : 1 ≤ R * t := hRa.trans (mul_le_mul_of_nonneg_left hat.le hR.le)
  have htri : ∀ {M : Type u} [TopologicalSpace M] [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace M]
      [IsManifold DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ M] (g : SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel M) (p x w : M),
      riemannianEDistOf g p x < dσ + ENNReal.ofReal (L / 2 / Real.sqrt R) →
      w ∈ riemannianBallOf g x (2 * (localPropagationRadius C2' / Real.sqrt (2 * (Qb * R)))) →
      riemannianEDistOf g p w ≤ dσ + ENNReal.ofReal (L / Real.sqrt R) := by
    intro M _ _ _ g p x w hpx hw
    calc _ ≤ riemannianEDistOf g p x + riemannianEDistOf g x w := riemannianEDistOf_triangle _ _ _ _
      _ ≤ (dσ + ENNReal.ofReal (L / 2 / Real.sqrt R)) + ENNReal.ofReal (L / 2 / Real.sqrt R) :=
          add_le_add hpx.le (hw.le.trans (ENNReal.ofReal_le_ofReal hρL))
      _ = dσ + ENNReal.ofReal (L / Real.sqrt R) := by rw [add_assoc, hhalf]
  have hgradle : ∀ (C s g : ℝ), 0 ≤ s → 0 ≤ g → C = C2' →
      ∀ d : ℝ, |d| ≤ C * s * Real.sqrt s * Real.sqrt g →
        |d| ≤ 2 * C2' * (s * Real.sqrt s) * Real.sqrt g := by
    intro C s g hs hg hC d hd
    subst hC
    have hterm : 0 ≤ C * s * Real.sqrt s * Real.sqrt g := by positivity
    nlinarith
  rcases Fin.eq_castSucc_or_eq_last k with ⟨e, rfl⟩ | rfl
  · have hte := hnext e rfl
    have hact : KH.toHistory.activeStage tI = e.castSucc :=
      ObservedHistory.activeStage_eq_castSucc KH.toHistory e tI hkt.le hte
    have hxR : (KH.toHistory.event e).incoming.flow.scalar t (A.point e.castSucc hka hkσ) ≤
        2 * (Qb * R) := by
      have h := hceilk e.castSucc hact hka hkσ
      rw [stageMetric_castSucc_apply] at h
      exact h
    have hdx : riemannianEDistOf ((KH.toHistory.event e).incoming.flow.metric t)
        (seedTrace.point e.castSucc h1 h2) (A.point e.castSucc hka hkσ) <
        dσ + ENNReal.ofReal (L / 2 / Real.sqrt R) := by
      have h := hdk e.castSucc hact h1 h2 hka hkσ
      rw [stageMetric_castSucc_apply] at h
      exact h
    let U : Set (KH.toHistory.stage e.castSucc).Carrier := {w | riemannianEDistOf
      ((KH.toHistory.event e).incoming.flow.metric t) (seedTrace.point e.castSucc h1 h2) w ≤
        dσ + ENNReal.ofReal (L / Real.sqrt R)}
    have hU : riemannianBallOf ((KH.toHistory.event e).incoming.flow.metric t)
        (A.point e.castSucc hka hkσ)
        (2 * (localPropagationRadius C2' / Real.sqrt (2 * (Qb * R)))) ⊆ U :=
      fun w hwb => htri _ _ _ w hdx hwb
    have hball : ∀ w : (KH.toHistory.stage e.castSucc).Carrier, w ∈ riemannianClosedBallOf
        ((KH.toHistory.event e).incoming.flow.metric t) (A.point e.castSucc hka hkσ)
          (localPropagationRadius C2' / Real.sqrt (2 * (Qb * R))) →
        (KH.toHistory.event e).incoming.flow.scalar t w ≤ 3 * (2 * (Qb * R)) := fun w0 hw0 =>
      LongTime.Local.scalar_le_on_ball_of_gradient_bound_on_region (KH.toHistory.event e).incoming.flow hC2 hQ0 U hU
      (fun w hwU hw v => by
        have hRw : Cg * R ≤ (KH.toHistory.event e).incoming.flow.scalar t w := by linarith
        have hg := gradient_of_hgood_slab_Cg (Ctime' := Ctime') hC2 KH.toHistory haT hσT has
          seedTrace y R L hgood e t hkt hte (show (aSeed : ℝ) ≤ t from (haS.trans hatI)) htσ.le
          hσL h1 h2 w hwU hRw v
        exact hgradle _ _ _ (by linarith) (metric_inner_self_nonneg _ w v)
          (Real.coe_toNNReal _ hC2) _ hg) hxR hw0
    have hscal : ∀ w : (KH.toHistory.stage e.castSucc).Carrier,
        riemannianEDistOf ((KH.toHistory.event e).incoming.flow.metric t)
          (A.point e.castSucc hka hkσ) w < ENNReal.ofReal ℓ →
        (KH.toHistory.event e).incoming.flow.scalar t w ≤ 6 * Qb * R := by
      intro w hw'
      have h := hball w (hw'.le.trans (ENNReal.ofReal_le_ofReal hℓρ))
      linarith
    have hric := KH.toHistory.ricci_seed_or_scal haT hsmall hclock seedTrace ha₀ hpin e h1 h2
      (A.point e.castSucc hka hkσ) (Q := R) (C := 6 * Qb) hR hℓ hKℓ hℓr hKr (by linarith) hKC
      hkt hte (show (aSeed : ℝ) ≤ t from haS.trans hatI) (htσ.le.trans hσT) hRt hscal
    rw [stageMetric_castSucc_apply] at hw ⊢
    exact hric w ξ hw
  · have hfin : KH.time (Fin.last KH.eventCount) < KH.horizon :=
      hkt.trans (htσ.trans_le σ.2.2)
    have hact : KH.toHistory.activeStage tI = Fin.last KH.toHistory.eventCount :=
      KH.toHistory.activeStage_eq_last_of_time_last_le tI hkt.le
    have hmet : ∀ τ : ℝ, KH.toHistory.stageMetric (Fin.last KH.toHistory.eventCount) τ =
        ((KH.finalSlab hfin).restrictIncoming le_rfl hfin le_rfl).flow.metric τ :=
      fun τ => stageMetric_last_of_lt (h := hfin) τ
    have hxR : ((KH.finalSlab hfin).restrictIncoming le_rfl hfin le_rfl).flow.scalar t
        (A.point (Fin.last KH.toHistory.eventCount) hka hkσ) ≤ 2 * (Qb * R) := by
      have h := hceilk (Fin.last KH.toHistory.eventCount) hact hka hkσ
      rw [hmet] at h
      exact h
    have hdx : riemannianEDistOf
        (((KH.finalSlab hfin).restrictIncoming le_rfl hfin le_rfl).flow.metric t)
        (seedTrace.point (Fin.last KH.toHistory.eventCount) h1 h2)
        (A.point (Fin.last KH.toHistory.eventCount) hka hkσ) <
        dσ + ENNReal.ofReal (L / 2 / Real.sqrt R) := by
      have h := hdk (Fin.last KH.toHistory.eventCount) hact h1 h2 hka hkσ
      rw [hmet] at h
      exact h
    let U : Set (KH.toHistory.stage (Fin.last KH.toHistory.eventCount)).Carrier :=
      {w | riemannianEDistOf
      (((KH.finalSlab hfin).restrictIncoming le_rfl hfin le_rfl).flow.metric t)
        (seedTrace.point (Fin.last KH.toHistory.eventCount) h1 h2) w ≤
        dσ + ENNReal.ofReal (L / Real.sqrt R)}
    have hU : riemannianBallOf
        (((KH.finalSlab hfin).restrictIncoming le_rfl hfin le_rfl).flow.metric t)
        (A.point (Fin.last KH.toHistory.eventCount) hka hkσ)
        (2 * (localPropagationRadius C2' / Real.sqrt (2 * (Qb * R)))) ⊆ U :=
      fun w hwb => htri _ _ _ w hdx hwb
    have hball : ∀ w : (KH.toHistory.stage (Fin.last KH.toHistory.eventCount)).Carrier,
        w ∈ riemannianClosedBallOf
        (((KH.finalSlab hfin).restrictIncoming le_rfl hfin le_rfl).flow.metric t)
        (A.point (Fin.last KH.toHistory.eventCount) hka hkσ)
          (localPropagationRadius C2' / Real.sqrt (2 * (Qb * R))) →
        ((KH.finalSlab hfin).restrictIncoming le_rfl hfin le_rfl).flow.scalar t w ≤
          3 * (2 * (Qb * R)) := fun w0 hw0 =>
      LongTime.Local.scalar_le_on_ball_of_gradient_bound_on_region
      ((KH.finalSlab hfin).restrictIncoming le_rfl hfin le_rfl).flow hC2 hQ0 U hU
      (fun w hwU hw v => by
        have hRw : Cg * R ≤
            ((KH.finalSlab hfin).restrictIncoming le_rfl hfin le_rfl).flow.scalar t w := by
          linarith
        have hg := Surgery.Topology.RetainedCoreHistory.gradient_of_hgood (Ctime' := Ctime') hC2 KH hfin
          haT hσT has
          seedTrace y R L hgood t hkt (show (aSeed : ℝ) ≤ t from (haS.trans hatI)) htσ.le
          hσL h1 h2 w hwU hRw v
        exact hgradle _ _ _ (by linarith) (metric_inner_self_nonneg _ w v)
          (Real.coe_toNNReal _ hC2) _ hg) hxR hw0
    have hscal : ∀ w : (KH.toHistory.stage (Fin.last KH.toHistory.eventCount)).Carrier,
        riemannianEDistOf (KH.toHistory.stageMetric (Fin.last KH.toHistory.eventCount) t)
          (A.point (Fin.last KH.toHistory.eventCount) hka hkσ) w < ENNReal.ofReal ℓ →
        metricScalarAt (KH.toHistory.stageMetric (Fin.last KH.toHistory.eventCount) t) w ≤
          6 * Qb * R := by
      intro w hw'
      rw [hmet] at hw' ⊢
      have h := hball w (hw'.le.trans (ENNReal.ofReal_le_ofReal hℓρ))
      change ((KH.finalSlab hfin).restrictIncoming le_rfl hfin le_rfl).flow.scalar t w ≤ _
      linarith
    exact KH.toHistory.ricciTensor_le_of_seed_trace_or_scalar_bound haT hsmall hclock seedTrace ha₀ hpin h1 h2
      (A.point (Fin.last KH.toHistory.eventCount) hka hkσ) (Q := R) (C := 6 * Qb) hR hℓ hKℓ hℓr hKr
      (by linarith) hKC hkt (show (aSeed : ℝ) ≤ t from haS.trans hatI) (htσ.le.trans hσT) hRt
      hscal w ξ hw

end RicciLowerBound

theorem hprotC_top_of_ceiling
    {eps C1' C2' : ℝ} {Ctime' : ℝ≥0} {Cg Cball Qb T : ℝ} (KH : Surgery.Topology.RetainedCoreHistory.{u})
    {Tn aSeed a σ : Icc (0 : ℝ) KH.toHistory.horizon} (haT : aSeed ≤ Tn) {pT :
      (KH.toHistory.stageAt Tn).Carrier} {r : ℝ}
    (hsmall : DifferentialGeometry.RicciFlow.LongTime.hasSmallParabolicCurvature KH.toHistory Tn pT r)
    (hclock : (aSeed : ℝ) = (Tn : ℝ) - r ^ 2)
    (seedTrace : Surgery.Topology.BackwardPointTrace KH.toHistory (KH.toHistory.activeStage aSeed)
      (KH.toHistory.activeStage Tn)
      (KH.toHistory.activeStage_mono haT) pT)
    (hσT : σ ≤ Tn) (has : aSeed ≤ σ) (y : (KH.toHistory.stageAt σ).Carrier) {R : ℝ} (L : ℝ) (hR :
      0 < R)
    (hL : 0 ≤ L)
    (hgood : ∀ (v : Icc (0 : ℝ) KH.toHistory.horizon) (hav : aSeed ≤ v) (hvs : v ≤ σ),
      (σ : ℝ) - L ^ 2 / R ≤ (v : ℝ) →
      ∀ z : (KH.toHistory.stageAt v).Carrier,
        riemannianEDistOf (KH.toHistory.stageMetric (KH.toHistory.activeStage v) v)
            (seedTrace.point (KH.toHistory.activeStage v) (KH.toHistory.activeStage_mono hav)
              (KH.toHistory.activeStage_mono (hvs.trans hσT))) z ≤
          riemannianEDistOf (KH.toHistory.stageMetric (KH.toHistory.activeStage σ) σ)
              (seedTrace.point (KH.toHistory.activeStage σ) (KH.toHistory.activeStage_mono has)
                (KH.toHistory.activeStage_mono hσT)) y +
            ENNReal.ofReal (L / Real.sqrt R) →
        Cg * R ≤ metricScalarAt (KH.toHistory.stageMetric (KH.toHistory.activeStage v) v) z →
        KH.toHistory.HasSpatialCanonicalTimeControl eps C1' C2' Ctime' v z)
    (hQb : max (max Cball Cg) 1 ≤ Qb) (hstep : 2 * Ctime' * Qb * T ≤ 1) (haS : aSeed ≤ a)
    (haσ : a ≤ σ)
    (haL : (σ : ℝ) - L ^ 2 / R ≤ a) (hdepth : (σ : ℝ) - a ≤ T / R) {z : (KH.toHistory.stageAt
      σ).Carrier}
    (hz : metricScalarAt (KH.toHistory.stageMetric (KH.toHistory.activeStage σ) σ) z ≤ Cball * R)
    (A : Surgery.Topology.BackwardPointTrace KH.toHistory (KH.toHistory.activeStage a) (KH.toHistory.activeStage σ)
      (KH.toHistory.activeStage_mono haσ) z)
    {q : Surgery.Topology.CutoffParameters} {T₀ : ℝ}
    (records : ∀ e : Fin KH.toHistory.eventCount, T₀ ≤ KH.toHistory.time e.succ →
      Surgery.Topology.GeometricCutoffRecord KH.toHistory e q)
    (hDm : DifferentialGeometry.Geometry.Neck.transitionEnd + 10 < q.modelRadius)
    (hnc : ∀ (e : Fin KH.toHistory.eventCount) (he : T₀ ≤ KH.toHistory.time e.succ) (w :
      (KH.toHistory.stage e.succ).Carrier),
      (∀ b, metricScalarAt (KH.toHistory.event e).outputMetric w < ((records e he).static
        b).neck.scale / 2) →
      ¬ ∃ (b : (KH.toHistory.event e).RetainedBoundaryIndex) (x : DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow q.modelRadius),
        w = ((records e he).static b).window x ∧ ‖x.val‖ < q.modelRadius)
    (hscale : ∀ (e : Fin KH.toHistory.eventCount) (he : T₀ ≤ KH.toHistory.time e.succ) b, (a : ℝ)
      < KH.toHistory.time e.succ →
      2 * max (3 / r ^ 2) (2 * (Qb * R)) < ((records e he).static b).neck.scale) :
    ∀ (e : Fin KH.toHistory.eventCount) (h1 : KH.toHistory.activeStage aSeed ≤ e.castSucc)
        (h2 : e.succ ≤ KH.toHistory.activeStage Tn) (h3 : KH.toHistory.activeStage a ≤ e.castSucc)
        (h4 : e.succ ≤ KH.toHistory.activeStage σ) (he : T₀ ≤ KH.toHistory.time e.succ),
        (∀ (v : Icc (0 : ℝ) KH.toHistory.horizon) (hav : a ≤ v) (hvσ : v ≤ σ), KH.toHistory.time
          e.succ ≤ (v : ℝ) →
          riemannianEDistOf (KH.toHistory.stageMetric (KH.toHistory.activeStage v) v)
              (seedTrace.point (KH.toHistory.activeStage v) (KH.toHistory.activeStage_mono
                (haS.trans hav))
                (KH.toHistory.activeStage_mono (hvσ.trans hσT)))
              (A.point (KH.toHistory.activeStage v) (KH.toHistory.activeStage_mono hav)
                (KH.toHistory.activeStage_mono hvσ)) <
            riemannianEDistOf (KH.toHistory.stageMetric (KH.toHistory.activeStage σ) σ)
                (seedTrace.point (KH.toHistory.activeStage σ) (KH.toHistory.activeStage_mono has)
                  (KH.toHistory.activeStage_mono hσT)) y +
              ENNReal.ofReal (L / 2 / Real.sqrt R)) → ∀ b,
        seedTrace.point e.succ (h1.trans e.castSucc_lt_succ.le) h2 ∉
            ((records e he).static b).window ''
              {w : DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow q.modelRadius | ‖w.val‖ ≤ DifferentialGeometry.Geometry.Neck.transitionEnd + 10} ∧
          A.point e.succ (h3.trans e.castSucc_lt_succ.le) h4 ∉
            ((records e he).static b).window ''
              {w : DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow q.modelRadius | ‖w.val‖ ≤ DifferentialGeometry.Geometry.Neck.transitionEnd + 10} := by
  intro e h1 h2 h3 h4 he hgoodE b
  have hτσ : KH.toHistory.time e.succ ≤ σ :=
    (KH.toHistory.time_strictMono.monotone h4).trans (KH.toHistory.activeStage_time_le σ)
  have haτ : (a : ℝ) < KH.toHistory.time e.succ := LongTime.lt_time_succ_of_activeStage_le KH.toHistory
    a e h3
  let τI : Icc (0 : ℝ) KH.toHistory.horizon := ⟨KH.toHistory.time e.succ, KH.toHistory.time_nonneg
    _, hτσ.trans σ.2.2⟩
  have haτI : a ≤ τI := haτ.le
  have hτIσ : τI ≤ σ := hτσ
  have hact : KH.toHistory.activeStage τI = e.succ := by
    rcases Fin.eq_castSucc_or_eq_last e.succ with ⟨e2, he2⟩ | hl
    · have hlt : KH.toHistory.time e.succ < KH.toHistory.time e2.succ := by
        rw [he2]
        exact KH.toHistory.time_strictMono e2.castSucc_lt_succ
      exact (ObservedHistory.activeStage_eq_castSucc KH.toHistory e2 τI (by rw [← he2]) hlt).trans he2.symm
    · rw [hl]
      exact KH.toHistory.activeStage_eq_last_of_time_last_le τI (by rw [← hl])
  have hsR : 0 < Real.sqrt R := Real.sqrt_pos.2 hR
  have hXle : ∀ X : ℝ≥0∞, X + ENNReal.ofReal (L / 2 / Real.sqrt R) ≤
      X + ENNReal.ofReal (L / Real.sqrt R) := fun X =>
    add_le_add le_rfl (ENNReal.ofReal_le_ofReal
      (div_le_div_of_nonneg_right (by linarith) hsR.le))
  let A' := A.restrictFirst (KH.toHistory.activeStage_mono haτI) (KH.toHistory.activeStage_mono
    hτIσ)
  have hceil := scalar_le_two_mul_stopped_ceiling KH.toHistory haT hσT has seedTrace y L hR
    hgood hQb
    hstep hτIσ le_rfl (haS.trans haτI) (haL.trans haτ.le) (by
      change (σ : ℝ) - KH.toHistory.time e.succ ≤ T / R
      linarith) hz A' (fun v hav hvt => (hgoodE v (haτI.trans hav) hvt hav).le.trans (hXle _))
  have key : ∀ (m : Fin (KH.toHistory.eventCount + 1)) (hm : KH.toHistory.activeStage τI = m)
      (h3' : KH.toHistory.activeStage a ≤ m) (h4' : m ≤ KH.toHistory.activeStage σ),
      metricScalarAt (KH.toHistory.stageMetric m (KH.toHistory.time e.succ)) (A.point m h3' h4') ≤
        2 * (Qb * R) := by
    intro m hm h3' h4'
    subst hm
    exact hceil τI le_rfl hτIσ
  have hA := key e.succ hact (h3.trans e.castSucc_lt_succ.le) h4
  rw [stageMetric_succ_time] at hA
  have hS := KH.toHistory.seed_scalar_le_of_smallParabolic haT hsmall hclock seedTrace τI
    (haS.trans haτI) (hτIσ.trans hσT) e.succ hact (h1.trans e.castSucc_lt_succ.le) h2
  change metricScalarAt (KH.toHistory.stageMetric e.succ (KH.toHistory.time e.succ)) _ ≤ _ at hS
  rw [stageMetric_succ_time] at hS
  have hsc := fun b' => hscale e he b' haτ
  have hm1 : 3 / r ^ 2 ≤ max (3 / r ^ 2) (2 * (Qb * R)) := le_max_left _ _
  have hm2 : 2 * (Qb * R) ≤ max (3 / r ^ 2) (2 * (Qb * R)) := le_max_right _ _
  have hn1 := hnc e he (seedTrace.point e.succ (h1.trans e.castSucc_lt_succ.le) h2)
    fun b' => by linarith [hsc b']
  have hn2 := hnc e he (A.point e.succ (h3.trans e.castSucc_lt_succ.le) h4)
    fun b' => by linarith [hsc b']
  refine ⟨fun ⟨x, hx, hzx⟩ => hn1 ⟨b, x, hzx.symm, ?_⟩,
    fun ⟨x, hx, hzx⟩ => hn2 ⟨b, x, hzx.symm, ?_⟩⟩
  · have hx' : ‖x.val‖ ≤ DifferentialGeometry.Geometry.Neck.transitionEnd + 10 := hx
    linarith
  · have hx' : ‖x.val‖ ≤ DifferentialGeometry.Geometry.Neck.transitionEnd + 10 := hx
    linarith

theorem hstop_top {eps C1' C2' : ℝ} {Ctime' : ℝ≥0}
    {Cg Cball Qb T K ℓ D : ℝ} (hC2 : 0 ≤ C2') (KH : Surgery.Topology.RetainedCoreHistory.{u})
    {Tn aSeed a σ : Icc (0 : ℝ) KH.toHistory.horizon} (haT : aSeed ≤ Tn) {pT :
      (KH.toHistory.stageAt Tn).Carrier}
    {r : ℝ} (hsmall : DifferentialGeometry.RicciFlow.LongTime.hasSmallParabolicCurvature KH.toHistory Tn pT r)
    (hclock : (aSeed : ℝ) = (Tn : ℝ) - r ^ 2)
    (seedTrace : Surgery.Topology.BackwardPointTrace KH.toHistory (KH.toHistory.activeStage aSeed)
      (KH.toHistory.activeStage Tn)
      (KH.toHistory.activeStage_mono haT) pT)
    {a₀ : ℝ} (ha₀ : 0 ≤ a₀)
    (hpin : ∀ (t : Icc (0 : ℝ) KH.toHistory.horizon) (x : (KH.toHistory.stageAt t).Carrier),
      Surgery.Topology.InFixedHamiltonIveyRegion (KH.toHistory.stageMetric (KH.toHistory.activeStage t) t) (a₀ + t)
        x)
    (hσT : σ ≤ Tn) (has : aSeed ≤ σ) (y : (KH.toHistory.stageAt σ).Carrier) {R : ℝ} (L : ℝ) (hR :
      0 < R)
    (hgood : ∀ (v : Icc (0 : ℝ) KH.toHistory.horizon) (hav : aSeed ≤ v) (hvs : v ≤ σ),
      (σ : ℝ) - L ^ 2 / R ≤ (v : ℝ) →
      ∀ z : (KH.toHistory.stageAt v).Carrier,
        riemannianEDistOf (KH.toHistory.stageMetric (KH.toHistory.activeStage v) v)
            (seedTrace.point (KH.toHistory.activeStage v) (KH.toHistory.activeStage_mono hav)
              (KH.toHistory.activeStage_mono (hvs.trans hσT))) z ≤
          riemannianEDistOf (KH.toHistory.stageMetric (KH.toHistory.activeStage σ) σ)
              (seedTrace.point (KH.toHistory.activeStage σ) (KH.toHistory.activeStage_mono has)
                (KH.toHistory.activeStage_mono hσT)) y +
            ENNReal.ofReal (L / Real.sqrt R) →
        Cg * R ≤ metricScalarAt (KH.toHistory.stageMetric (KH.toHistory.activeStage v) v) z →
        KH.toHistory.HasSpatialCanonicalTimeControl eps C1' C2' Ctime' v z)
    (hQb : max (max Cball Cg) 1 ≤ Qb) (hstep : 2 * Ctime' * Qb * T ≤ 1)
    (haS : aSeed ≤ a) (haσ : a ≤ σ)
    (hUSCtop : (σ : ℝ) = KH.toHistory.horizon →
      ∀ (hfT : KH.toHistory.time (Fin.last KH.toHistory.eventCount) < KH.toHistory.horizon)
      (p q : (KH.toHistory.stage (Fin.last KH.toHistory.eventCount)).Carrier) (X' : ℝ≥0∞),
      riemannianEDistOf ((KH.toHistory.finalSlab hfT).flow.metric σ) p q < X' →
      ∃ s₁ : ℝ, s₁ < σ ∧ ∀ s' ∈ Icc s₁ (σ : ℝ),
        riemannianEDistOf ((KH.toHistory.finalSlab hfT).flow.metric s') p q < X')
    (haL : (σ : ℝ) - L ^ 2 / R ≤ a) (hdepth : (σ : ℝ) - a ≤ T / R) (hRa : 1 ≤ R * a)
    {z : (KH.toHistory.stageAt σ).Carrier}
    (hz : metricScalarAt (KH.toHistory.stageMetric (KH.toHistory.activeStage σ) σ) z ≤ Cball * R)
    (A : Surgery.Topology.BackwardPointTrace KH.toHistory (KH.toHistory.activeStage a) (KH.toHistory.activeStage σ)
      (KH.toHistory.activeStage_mono haσ) z)
    (hℓ : 0 < ℓ) (hKℓ : K * ℓ ^ 2 ≤ 1) (hℓr : ℓ ≤ r / 50) (hKr : 1 / r ^ 2 ≤ K)
    (hKC : 2 * Real.sqrt 3 * (6 * Qb / 2 + max (6 * Qb) (2 * Real.exp 4)) * R ≤ K)
    (hℓρ : ℓ ≤ localPropagationRadius C2' / Real.sqrt (2 * (Qb * R)))
    (hρL : 2 * (localPropagationRadius C2' / Real.sqrt (2 * (Qb * R))) ≤ L / 2 / Real.sqrt R)
    {q : Surgery.Topology.CutoffParameters} {T₀ : ℝ} (hT₀ : T₀ ≤ (a : ℝ))
    (records : ∀ e : Fin KH.toHistory.eventCount, T₀ ≤ KH.toHistory.time e.succ →
      Surgery.Topology.GeometricCutoffRecord KH.toHistory e q)
    (hOld : ∀ e : Fin KH.toHistory.eventCount, T₀ ≤ KH.toHistory.time e.succ →
      (KH.toHistory.event e).old = (KH.toHistory.event e).transition.trace.retainedCore)
    (hcan : ∀ (e : Fin KH.toHistory.eventCount) (he : T₀ ≤ KH.toHistory.time e.succ) b,
      ((records e he).static b).hasCanonicalWindow)
    (hacc : q.modelAccuracy ≤ 1 / 2) (hDm : DifferentialGeometry.Geometry.Neck.transitionEnd + 10 < q.modelRadius)
    (hprotC : ∀ (e : Fin KH.toHistory.eventCount) (h1 : KH.toHistory.activeStage aSeed ≤ e.castSucc)
        (h2 : e.succ ≤ KH.toHistory.activeStage Tn) (h3 : KH.toHistory.activeStage a ≤ e.castSucc)
        (h4 : e.succ ≤ KH.toHistory.activeStage σ) (he : T₀ ≤ KH.toHistory.time e.succ),
        (∀ (v : Icc (0 : ℝ) KH.toHistory.horizon) (hav : a ≤ v) (hvσ : v ≤ σ), KH.toHistory.time
          e.succ ≤ (v : ℝ) →
          riemannianEDistOf (KH.toHistory.stageMetric (KH.toHistory.activeStage v) v)
              (seedTrace.point (KH.toHistory.activeStage v) (KH.toHistory.activeStage_mono
                (haS.trans hav))
                (KH.toHistory.activeStage_mono (hvσ.trans hσT)))
              (A.point (KH.toHistory.activeStage v) (KH.toHistory.activeStage_mono hav)
                (KH.toHistory.activeStage_mono hvσ)) <
            riemannianEDistOf (KH.toHistory.stageMetric (KH.toHistory.activeStage σ) σ)
                (seedTrace.point (KH.toHistory.activeStage σ) (KH.toHistory.activeStage_mono has)
                  (KH.toHistory.activeStage_mono hσT)) y +
              ENNReal.ofReal (L / 2 / Real.sqrt R)) → ∀ b,
        seedTrace.point e.succ (h1.trans e.castSucc_lt_succ.le) h2 ∉
            ((records e he).static b).window ''
              {w : DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow q.modelRadius | ‖w.val‖ ≤ DifferentialGeometry.Geometry.Neck.transitionEnd + 10} ∧
          A.point e.succ (h3.trans e.castSucc_lt_succ.le) h4 ∉
            ((records e he).static b).window ''
              {w : DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow q.modelRadius | ‖w.val‖ ≤ DifferentialGeometry.Geometry.Neck.transitionEnd + 10})
    (hzy : z ∈ riemannianBallOf (KH.toHistory.stageMetric (KH.toHistory.activeStage σ) σ) y (D /
      Real.sqrt R))
    (hdσ : riemannianEDistOf (KH.toHistory.stageMetric (KH.toHistory.activeStage σ) σ)
        (seedTrace.point (KH.toHistory.activeStage σ) (KH.toHistory.activeStage_mono has)
          (KH.toHistory.activeStage_mono hσT)) y ≠ ⊤)
    (hnum : D / Real.sqrt R + 8 / ℓ * (T / R) < L / 2 / Real.sqrt R) :
    ∀ (v : Icc (0 : ℝ) KH.toHistory.horizon) (hav : a ≤ v) (hvt : v ≤ σ),
      riemannianEDistOf (KH.toHistory.stageMetric (KH.toHistory.activeStage v) v)
          (seedTrace.point (KH.toHistory.activeStage v) (KH.toHistory.activeStage_mono (haS.trans
            hav))
            (KH.toHistory.activeStage_mono ((hvt.trans le_rfl).trans hσT)))
          (A.point (KH.toHistory.activeStage v) (KH.toHistory.activeStage_mono hav)
            (KH.toHistory.activeStage_mono hvt)) ≤
        riemannianEDistOf (KH.toHistory.stageMetric (KH.toHistory.activeStage σ) σ)
            (seedTrace.point (KH.toHistory.activeStage σ) (KH.toHistory.activeStage_mono has)
              (KH.toHistory.activeStage_mono hσT)) y +
          ENNReal.ofReal (L / Real.sqrt R) := by
  set dσ := riemannianEDistOf (KH.toHistory.stageMetric (KH.toHistory.activeStage σ) σ)
    (seedTrace.point (KH.toHistory.activeStage σ) (KH.toHistory.activeStage_mono has)
      (KH.toHistory.activeStage_mono hσT)) y
    with hdσdef
  have hsR : 0 < Real.sqrt R := Real.sqrt_pos.2 hR
  have hD0 : 0 < D / Real.sqrt R :=
    ENNReal.ofReal_pos.mp (lt_of_le_of_lt zero_le hzy)
  have h8 : 0 ≤ 8 / ℓ := (div_pos (by norm_num) hℓ).le
  have hTR : 0 ≤ T / R := ((sub_nonneg.mpr (show (a : ℝ) ≤ σ from haσ))).trans hdepth
  have hdrift : 8 / ℓ * ((σ : ℝ) - a) ≤ 8 / ℓ * (T / R) := mul_le_mul_of_nonneg_left hdepth h8
  have hmargin : riemannianEDistOf (KH.toHistory.stageMetric (KH.toHistory.activeStage σ) σ)
        (seedTrace.point (KH.toHistory.activeStage σ) (KH.toHistory.activeStage_mono (haS.trans
          haσ))
          (KH.toHistory.activeStage_mono hσT)) z +
      ENNReal.ofReal ((8 / ℓ) * ((σ : ℝ) - a)) < dσ + ENNReal.ofReal (L / 2 / Real.sqrt R) :=
    calc _ ≤ (dσ + riemannianEDistOf (KH.toHistory.stageMetric (KH.toHistory.activeStage σ) σ) y
      z) +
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
  have hfe := KH.toHistory.edist_trace_le_of_firstExit_top haT seedTrace haS haσ hσT A
    hUSCtop hℓ
    hT₀ records
    hOld hcan hacc hDm hprotC (hRicC_top_of_hgood_ceiling hC2 KH haT hsmall hclock seedTrace
      ha₀
      hpin hσT has y L hR hgood hQb hstep haS haσ haL hdepth hRa hz A hℓ hKℓ hℓr hKr hKC hℓρ
      hρL) hmargin
  intro v hav hvt
  have hv := hfe v hav hvt
  have hdv : 8 / ℓ * ((σ : ℝ) - v) ≤ 8 / ℓ * ((σ : ℝ) - a) :=
    mul_le_mul_of_nonneg_left (by linarith [show (a : ℝ) ≤ v from hav]) h8
  exact hv.trans ((add_le_add le_rfl (ENNReal.ofReal_le_ofReal hdv)).trans
    (hmargin.le.trans (add_le_add le_rfl (ENNReal.ofReal_le_ofReal hL))))

theorem scalar_le_two_mul_top_ceiling {eps C1' C2' : ℝ} {Ctime' : ℝ≥0}
    {Cg Cball Qb T K ℓ D : ℝ} (hC2 : 0 ≤ C2') (KH : Surgery.Topology.RetainedCoreHistory.{u})
    {Tn aSeed a σ : Icc (0 : ℝ) KH.toHistory.horizon} (haT : aSeed ≤ Tn) {pT :
      (KH.toHistory.stageAt Tn).Carrier}
    {r : ℝ} (hsmall : DifferentialGeometry.RicciFlow.LongTime.hasSmallParabolicCurvature KH.toHistory Tn pT r)
    (hclock : (aSeed : ℝ) = (Tn : ℝ) - r ^ 2)
    (seedTrace : Surgery.Topology.BackwardPointTrace KH.toHistory (KH.toHistory.activeStage aSeed)
      (KH.toHistory.activeStage Tn)
      (KH.toHistory.activeStage_mono haT) pT)
    {a₀ : ℝ} (ha₀ : 0 ≤ a₀)
    (hpin : ∀ (t : Icc (0 : ℝ) KH.toHistory.horizon) (x : (KH.toHistory.stageAt t).Carrier),
      Surgery.Topology.InFixedHamiltonIveyRegion (KH.toHistory.stageMetric (KH.toHistory.activeStage t) t) (a₀ + t)
        x)
    (hσT : σ ≤ Tn) (has : aSeed ≤ σ) (y : (KH.toHistory.stageAt σ).Carrier) {R : ℝ} (L : ℝ) (hR :
      0 < R)
    (hgood : ∀ (v : Icc (0 : ℝ) KH.toHistory.horizon) (hav : aSeed ≤ v) (hvs : v ≤ σ),
      (σ : ℝ) - L ^ 2 / R ≤ (v : ℝ) →
      ∀ z : (KH.toHistory.stageAt v).Carrier,
        riemannianEDistOf (KH.toHistory.stageMetric (KH.toHistory.activeStage v) v)
            (seedTrace.point (KH.toHistory.activeStage v) (KH.toHistory.activeStage_mono hav)
              (KH.toHistory.activeStage_mono (hvs.trans hσT))) z ≤
          riemannianEDistOf (KH.toHistory.stageMetric (KH.toHistory.activeStage σ) σ)
              (seedTrace.point (KH.toHistory.activeStage σ) (KH.toHistory.activeStage_mono has)
                (KH.toHistory.activeStage_mono hσT)) y +
            ENNReal.ofReal (L / Real.sqrt R) →
        Cg * R ≤ metricScalarAt (KH.toHistory.stageMetric (KH.toHistory.activeStage v) v) z →
        KH.toHistory.HasSpatialCanonicalTimeControl eps C1' C2' Ctime' v z)
    (hQb : max (max Cball Cg) 1 ≤ Qb) (hstep : 2 * Ctime' * Qb * T ≤ 1)
    (haS : aSeed ≤ a) (haσ : a ≤ σ)
    (hUSCtop : (σ : ℝ) = KH.toHistory.horizon →
      ∀ (hfT : KH.toHistory.time (Fin.last KH.toHistory.eventCount) < KH.toHistory.horizon)
      (p q : (KH.toHistory.stage (Fin.last KH.toHistory.eventCount)).Carrier) (X' : ℝ≥0∞),
      riemannianEDistOf ((KH.toHistory.finalSlab hfT).flow.metric σ) p q < X' →
      ∃ s₁ : ℝ, s₁ < σ ∧ ∀ s' ∈ Icc s₁ (σ : ℝ),
        riemannianEDistOf ((KH.toHistory.finalSlab hfT).flow.metric s') p q < X')
    (haL : (σ : ℝ) - L ^ 2 / R ≤ a) (hdepth : (σ : ℝ) - a ≤ T / R) (hRa : 1 ≤ R * a)
    {z : (KH.toHistory.stageAt σ).Carrier}
    (hz : metricScalarAt (KH.toHistory.stageMetric (KH.toHistory.activeStage σ) σ) z ≤ Cball * R)
    (A : Surgery.Topology.BackwardPointTrace KH.toHistory (KH.toHistory.activeStage a) (KH.toHistory.activeStage σ)
      (KH.toHistory.activeStage_mono haσ) z)
    (hℓ : 0 < ℓ) (hKℓ : K * ℓ ^ 2 ≤ 1) (hℓr : ℓ ≤ r / 50) (hKr : 1 / r ^ 2 ≤ K)
    (hKC : 2 * Real.sqrt 3 * (6 * Qb / 2 + max (6 * Qb) (2 * Real.exp 4)) * R ≤ K)
    (hℓρ : ℓ ≤ localPropagationRadius C2' / Real.sqrt (2 * (Qb * R)))
    (hρL : 2 * (localPropagationRadius C2' / Real.sqrt (2 * (Qb * R))) ≤ L / 2 / Real.sqrt R)
    {q : Surgery.Topology.CutoffParameters} {T₀ : ℝ} (hT₀ : T₀ ≤ (a : ℝ))
    (records : ∀ e : Fin KH.toHistory.eventCount, T₀ ≤ KH.toHistory.time e.succ →
      Surgery.Topology.GeometricCutoffRecord KH.toHistory e q)
    (hOld : ∀ e : Fin KH.toHistory.eventCount, T₀ ≤ KH.toHistory.time e.succ →
      (KH.toHistory.event e).old = (KH.toHistory.event e).transition.trace.retainedCore)
    (hcan : ∀ (e : Fin KH.toHistory.eventCount) (he : T₀ ≤ KH.toHistory.time e.succ) b,
      ((records e he).static b).hasCanonicalWindow)
    (hacc : q.modelAccuracy ≤ 1 / 2) (hDm : DifferentialGeometry.Geometry.Neck.transitionEnd + 10 < q.modelRadius)
    (hprotC : ∀ (e : Fin KH.toHistory.eventCount) (h1 : KH.toHistory.activeStage aSeed ≤ e.castSucc)
        (h2 : e.succ ≤ KH.toHistory.activeStage Tn) (h3 : KH.toHistory.activeStage a ≤ e.castSucc)
        (h4 : e.succ ≤ KH.toHistory.activeStage σ) (he : T₀ ≤ KH.toHistory.time e.succ),
        (∀ (v : Icc (0 : ℝ) KH.toHistory.horizon) (hav : a ≤ v) (hvσ : v ≤ σ), KH.toHistory.time
          e.succ ≤ (v : ℝ) →
          riemannianEDistOf (KH.toHistory.stageMetric (KH.toHistory.activeStage v) v)
              (seedTrace.point (KH.toHistory.activeStage v) (KH.toHistory.activeStage_mono
                (haS.trans hav))
                (KH.toHistory.activeStage_mono (hvσ.trans hσT)))
              (A.point (KH.toHistory.activeStage v) (KH.toHistory.activeStage_mono hav)
                (KH.toHistory.activeStage_mono hvσ)) <
            riemannianEDistOf (KH.toHistory.stageMetric (KH.toHistory.activeStage σ) σ)
                (seedTrace.point (KH.toHistory.activeStage σ) (KH.toHistory.activeStage_mono has)
                  (KH.toHistory.activeStage_mono hσT)) y +
              ENNReal.ofReal (L / 2 / Real.sqrt R)) → ∀ b,
        seedTrace.point e.succ (h1.trans e.castSucc_lt_succ.le) h2 ∉
            ((records e he).static b).window ''
              {w : DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow q.modelRadius | ‖w.val‖ ≤ DifferentialGeometry.Geometry.Neck.transitionEnd + 10} ∧
          A.point e.succ (h3.trans e.castSucc_lt_succ.le) h4 ∉
            ((records e he).static b).window ''
              {w : DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow q.modelRadius | ‖w.val‖ ≤ DifferentialGeometry.Geometry.Neck.transitionEnd + 10})
    (hzy : z ∈ riemannianBallOf (KH.toHistory.stageMetric (KH.toHistory.activeStage σ) σ) y (D /
      Real.sqrt R))
    (hdσ : riemannianEDistOf (KH.toHistory.stageMetric (KH.toHistory.activeStage σ) σ)
        (seedTrace.point (KH.toHistory.activeStage σ) (KH.toHistory.activeStage_mono has)
          (KH.toHistory.activeStage_mono hσT)) y ≠ ⊤)
    (hnum : D / Real.sqrt R + 8 / ℓ * (T / R) < L / 2 / Real.sqrt R) :
    ∀ (v : Icc (0 : ℝ) KH.toHistory.horizon) (hav : a ≤ v) (hvt : v ≤ σ),
      metricScalarAt (KH.toHistory.stageMetric (KH.toHistory.activeStage v) v)
        (A.point (KH.toHistory.activeStage v) (KH.toHistory.activeStage_mono hav)
          (KH.toHistory.activeStage_mono hvt)) ≤
        2 * (Qb * R) :=
  scalar_le_two_mul_stopped_ceiling KH.toHistory haT hσT has seedTrace y L hR hgood hQb
    hstep haσ le_rfl
    haS haL hdepth hz A (hstop_top hC2 KH haT hsmall hclock seedTrace ha₀ hpin hσT
      has y L hR hgood hQb hstep haS haσ hUSCtop haL hdepth hRa hz A hℓ hKℓ hℓr hKr hKC hℓρ hρL hT₀
      records hOld hcan hacc hDm
      hprotC hzy hdσ hnum)

theorem exists_top_ceiling :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧
    ∀ {eps C1' C2' : ℝ} {Ctime' : ℝ≥0} {Cg Cball Qb T K ℓ D : ℝ} (_ : 0 ≤ C2')
    (KH : Surgery.Topology.RetainedCoreHistory.{u}) {Tn aSeed a σ : Icc (0 : ℝ) KH.toHistory.horizon} (haT : aSeed
      ≤ Tn)
    {pT : (KH.toHistory.stageAt Tn).Carrier} {r : ℝ}
    (_ : DifferentialGeometry.RicciFlow.LongTime.hasSmallParabolicCurvature KH.toHistory Tn pT r)
    (_ : (aSeed : ℝ) = (Tn : ℝ) - r ^ 2)
    (seedTrace : Surgery.Topology.BackwardPointTrace KH.toHistory (KH.toHistory.activeStage aSeed)
      (KH.toHistory.activeStage Tn)
      (KH.toHistory.activeStage_mono haT) pT)
    {a₀ : ℝ} (_ : 0 ≤ a₀)
    (_ : ∀ (t : Icc (0 : ℝ) KH.toHistory.horizon) (x : (KH.toHistory.stageAt t).Carrier),
      Surgery.Topology.InFixedHamiltonIveyRegion (KH.toHistory.stageMetric (KH.toHistory.activeStage t) t) (a₀ + t)
        x)
    (hσT : σ ≤ Tn) (has : aSeed ≤ σ) (y : (KH.toHistory.stageAt σ).Carrier) {R : ℝ} (L : ℝ) (_ : 0
      < R)
    (_ : ∀ (v : Icc (0 : ℝ) KH.toHistory.horizon) (hav : aSeed ≤ v) (hvs : v ≤ σ),
      (σ : ℝ) - L ^ 2 / R ≤ (v : ℝ) →
      ∀ z : (KH.toHistory.stageAt v).Carrier,
        riemannianEDistOf (KH.toHistory.stageMetric (KH.toHistory.activeStage v) v)
            (seedTrace.point (KH.toHistory.activeStage v) (KH.toHistory.activeStage_mono hav)
              (KH.toHistory.activeStage_mono (hvs.trans hσT))) z ≤
          riemannianEDistOf (KH.toHistory.stageMetric (KH.toHistory.activeStage σ) σ)
              (seedTrace.point (KH.toHistory.activeStage σ) (KH.toHistory.activeStage_mono has)
                (KH.toHistory.activeStage_mono hσT)) y +
            ENNReal.ofReal (L / Real.sqrt R) →
        Cg * R ≤ metricScalarAt (KH.toHistory.stageMetric (KH.toHistory.activeStage v) v) z →
        KH.toHistory.HasSpatialCanonicalTimeControl eps C1' C2' Ctime' v z)
    (_ : max (max Cball Cg) 1 ≤ Qb) (_ : 2 * Ctime' * Qb * T ≤ 1) (_ : aSeed ≤ a)
    (haσ : a ≤ σ)
    (_ : (σ : ℝ) = KH.toHistory.horizon →
      ∀ (hfT : KH.toHistory.time (Fin.last KH.toHistory.eventCount) < KH.toHistory.horizon)
      (p q : (KH.toHistory.stage (Fin.last KH.toHistory.eventCount)).Carrier) (X' : ℝ≥0∞),
      riemannianEDistOf ((KH.toHistory.finalSlab hfT).flow.metric σ) p q < X' →
      ∃ s₁ : ℝ, s₁ < σ ∧ ∀ s' ∈ Icc s₁ (σ : ℝ),
        riemannianEDistOf ((KH.toHistory.finalSlab hfT).flow.metric s') p q < X')
    (_ : (σ : ℝ) - L ^ 2 / R ≤ a) (_ : (σ : ℝ) - a ≤ T / R) (_ : 1 ≤ R * a)
    {z : (KH.toHistory.stageAt σ).Carrier}
    (_ : metricScalarAt (KH.toHistory.stageMetric (KH.toHistory.activeStage σ) σ) z ≤ Cball * R)
    (A : Surgery.Topology.BackwardPointTrace KH.toHistory (KH.toHistory.activeStage a) (KH.toHistory.activeStage σ)
      (KH.toHistory.activeStage_mono haσ) z)
    (_ : 0 < ℓ) (_ : K * ℓ ^ 2 ≤ 1) (_ : ℓ ≤ r / 50) (_ : 1 / r ^ 2 ≤ K)
    (_ : 2 * Real.sqrt 3 * (6 * Qb / 2 + max (6 * Qb) (2 * Real.exp 4)) * R ≤ K)
    (_ : ℓ ≤ localPropagationRadius C2' / Real.sqrt (2 * (Qb * R)))
    (_ : 2 * (localPropagationRadius C2' / Real.sqrt (2 * (Qb * R))) ≤ L / 2 / Real.sqrt R)
    {q : Surgery.Topology.CutoffParameters} {T₀ : ℝ} (_ : T₀ ≤ (a : ℝ))
    (records : ∀ e : Fin KH.toHistory.eventCount, T₀ ≤ KH.toHistory.time e.succ →
      Surgery.Topology.GeometricCutoffRecord KH.toHistory e q)
    (_ : ∀ e : Fin KH.toHistory.eventCount, T₀ ≤ KH.toHistory.time e.succ →
      (KH.toHistory.event e).old = (KH.toHistory.event e).transition.trace.retainedCore)
    (_ : ∀ (e : Fin KH.toHistory.eventCount) (he : T₀ ≤ KH.toHistory.time e.succ) b,
      ((records e he).static b).hasCanonicalWindow)
    (_ : DifferentialGeometry.Geometry.Neck.transitionEnd + 10 < q.modelRadius)
    (_ : q.modelAccuracy ≤ ε₀) (_ : 2 ≤ q.modelOrder)
    (_ : ∀ (e : Fin KH.toHistory.eventCount) (he : T₀ ≤ KH.toHistory.time e.succ) b, (a : ℝ) <
      KH.toHistory.time e.succ →
      2 * max (3 / r ^ 2) (2 * (Qb * R)) < ((records e he).static b).neck.scale)
    (_ : z ∈ riemannianBallOf (KH.toHistory.stageMetric (KH.toHistory.activeStage σ) σ) y (D /
      Real.sqrt R))
    (_ : riemannianEDistOf (KH.toHistory.stageMetric (KH.toHistory.activeStage σ) σ)
        (seedTrace.point (KH.toHistory.activeStage σ) (KH.toHistory.activeStage_mono has)
          (KH.toHistory.activeStage_mono hσT)) y ≠ ⊤)
    (_ : D / Real.sqrt R + 8 / ℓ * (T / R) < L / 2 / Real.sqrt R),
      ∀ (v : Icc (0 : ℝ) KH.toHistory.horizon) (hav : a ≤ v) (hvt : v ≤ σ),
        metricScalarAt (KH.toHistory.stageMetric (KH.toHistory.activeStage v) v)
          (A.point (KH.toHistory.activeStage v) (KH.toHistory.activeStage_mono hav)
            (KH.toHistory.activeStage_mono hvt)) ≤
          2 * (Qb * R) := by
  obtain ⟨ε₀, hε₀, hnc0⟩ := LongTime.Dist.exists_not_ageZeroCapPoint_of_scalar_lt.{u}
  refine ⟨min ε₀ (1 / 2), lt_min hε₀ (by norm_num), ?_⟩
  intro eps C1' C2' Ctime' Cg Cball Qb T K ℓ D hC2 KH Tn aSeed a σ haT pT r hsmall
    hclock seedTrace
    a₀ ha₀ hpin hσT has y R L hR hgood hQb hstep haS haσ hUSCtop haL hdepth hRa z hz A hℓ hKℓ hℓr
    hKr
    hKC hℓρ hρL q T₀ hT₀ records hOld hcan hDm hacc hm hscale hzy hdσ hnum
  have hsR : 0 < Real.sqrt R := Real.sqrt_pos.2 hR
  have hL : 0 ≤ L := by
    have hD0 : 0 < D / Real.sqrt R := ENNReal.ofReal_pos.mp (lt_of_le_of_lt zero_le hzy)
    have hTR : 0 ≤ T / R := (sub_nonneg.mpr (show (a : ℝ) ≤ σ from haσ)).trans hdepth
    have h8 : 0 ≤ 8 / ℓ * (T / R) := mul_nonneg (div_pos (by norm_num) hℓ).le hTR
    have hpos : 0 < L / 2 / Real.sqrt R := by linarith
    by_contra hn
    have : L / 2 / Real.sqrt R ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by linarith [not_le.mp hn]) hsR.le
    linarith
  have hnc : ∀ (e : Fin KH.toHistory.eventCount) (he : T₀ ≤ KH.toHistory.time e.succ) (w :
    (KH.toHistory.stage e.succ).Carrier),
      (∀ b, metricScalarAt (KH.toHistory.event e).outputMetric w < ((records e he).static
        b).neck.scale / 2) →
      ¬ ∃ (b : (KH.toHistory.event e).RetainedBoundaryIndex) (x : DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow q.modelRadius),
        w = ((records e he).static b).window x ∧ ‖x.val‖ < q.modelRadius := by
    intro e he w hw
    have h := hnc0 (records e he) (hacc.trans (min_le_left _ _)) hm (hcan e he)
      (Dcap := q.modelRadius - 1) (by linarith) w hw
    simpa only [sub_add_cancel] using h
  exact scalar_le_two_mul_top_ceiling hC2 KH haT hsmall hclock seedTrace ha₀ hpin hσT has
    y L hR hgood hQb hstep haS haσ hUSCtop haL hdepth hRa hz A hℓ hKℓ hℓr hKr hKC hℓρ hρL hT₀
    records
    hOld hcan (hacc.trans (min_le_right _ _)) hDm
    (_root_.DifferentialGeometry.RicciFlow.EventData.ObservedHistory.hprotC_top_of_ceiling KH haT hsmall hclock seedTrace hσT has y L hR hL hgood hQb hstep
      haS haσ haL hdepth hz A records hDm hnc hscale)
    hzy hdσ hnum

end DifferentialGeometry.RicciFlow.EventData.ObservedHistory
