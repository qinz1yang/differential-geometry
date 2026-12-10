module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.FirstExitTraceDistanceLastSlab
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.TopScalarCeiling
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Local.CanonicalTimeControlSlabScaled
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.LastStageFirstExitDistance
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.TerminalSlabCanonicalScalarControlWithVariableThreshold
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.TraceScalarCeiling
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Local.LocalPropagation

public section
section x_descaf_design_110_08

set_option autoImplicit false

noncomputable section

open Set Filter
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
open scoped Manifold ContDiff Topology ENNReal NNReal

namespace DifferentialGeometry.RicciFlow.EventData.ObservedHistory
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

theorem hRicC_gen_of_hgood_ceiling {eps C1' C2' : ℝ} {Ctime' : ℝ≥0}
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
    (haS : aSeed ≤ a) (haσ : a ≤ σ) (hσH : (σ : ℝ) < KH.toHistory.horizon)
    (haL : (σ : ℝ) - L ^ 2 / R ≤ a) (hdepth : (σ : ℝ) - a ≤ T / R) (hRa : 1 ≤ R * a)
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
  have hQb0 : 0 < Qb := zero_lt_one.trans_le hQ1
  have hQR : 0 < Qb * R := mul_pos hQb0 hR
  have hQ0 : 0 < 2 * (Qb * R) := mul_pos (by norm_num) hQR
  have hCgR : Cg * R ≤ Qb * R := mul_le_mul_of_nonneg_right hCgQ hR.le
  have hρ0 : 0 < localPropagationRadius C2' / Real.sqrt (2 * (Qb * R)) :=
    div_pos (localPropagationRadius_pos hC2) (Real.sqrt_pos.2 hQ0)
  have hL0 : 0 ≤ L := by
    have h : 0 < L / 2 / Real.sqrt R :=
      (mul_pos (by norm_num : (0 : ℝ) < 2) hρ0).trans_le hρL
    have h2 : 0 < L / 2 := by
      by_contra hn
      have : L / 2 / Real.sqrt R ≤ 0 := div_nonpos_of_nonpos_of_nonneg (not_lt.mp hn) hsR.le
      linarith only [h, this]
    linarith only [h2]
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
      (div_le_div_of_nonneg_right (by linarith only [hL0]) hsR.le))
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
      linarith only [hdepth, hat]) hz A'
      (fun v hav hvt => (hgoodF v (hatI.trans hav) hvt hav).le.trans hXle)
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
    nlinarith only [hd, hterm]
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
        have hRw : Cg * R ≤ (KH.toHistory.event e).incoming.flow.scalar t w := by
          linarith only [hw, hCgR, hQR]
        have hg := gradient_of_hgood_slab_Cg (Ctime' := Ctime') hC2 KH.toHistory haT hσT has
          seedTrace y R L hgood e t hkt hte (show (aSeed : ℝ) ≤ t from (haS.trans hatI)) htσ.le
          hσL h1 h2 w hwU hRw v
        exact hgradle _ _ _ (by linarith only [hw, hQR]) (metric_inner_self_nonneg _ w v)
          (Real.coe_toNNReal _ hC2) _ hg) hxR hw0
    have hscal : ∀ w : (KH.toHistory.stage e.castSucc).Carrier,
        riemannianEDistOf ((KH.toHistory.event e).incoming.flow.metric t)
          (A.point e.castSucc hka hkσ) w < ENNReal.ofReal ℓ →
        (KH.toHistory.event e).incoming.flow.scalar t w ≤ 6 * Qb * R := by
      intro w hw'
      have h := hball w (hw'.le.trans (ENNReal.ofReal_le_ofReal hℓρ))
      linarith only [h]
    have hric := KH.toHistory.ricci_seed_or_scal haT hsmall hclock seedTrace ha₀ hpin e h1 h2
      (A.point e.castSucc hka hkσ) (Q := R) (C := 6 * Qb) hR hℓ hKℓ hℓr hKr
      (by linarith only [hQ1]) hKC
      hkt hte (show (aSeed : ℝ) ≤ t from haS.trans hatI) (htσ.le.trans hσT) hRt hscal
    rw [stageMetric_castSucc_apply] at hw ⊢
    exact hric w ξ hw
  · have hfin : KH.time (Fin.last KH.eventCount) < KH.horizon :=
      hkt.trans (htσ.trans hσH)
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
          linarith only [hw, hCgR, hQR]
        have hg := Surgery.Topology.RetainedCoreHistory.gradient_of_hgood (Ctime' := Ctime') hC2 KH hfin
          haT hσT has
          seedTrace y R L hgood t hkt (show (aSeed : ℝ) ≤ t from (haS.trans hatI)) htσ.le
          hσL h1 h2 w hwU hRw v
        exact hgradle _ _ _ (by linarith only [hw, hQR]) (metric_inner_self_nonneg _ w v)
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
      linarith only [h]
    exact KH.toHistory.ricciTensor_le_of_seed_trace_or_scalar_bound haT hsmall hclock seedTrace ha₀ hpin h1 h2
      (A.point (Fin.last KH.toHistory.eventCount) hka hkσ) (Q := R) (C := 6 * Qb) hR hℓ hKℓ hℓr hKr
      (by linarith only [hQ1]) hKC hkt (show (aSeed : ℝ) ≤ t from haS.trans hatI)
      (htσ.le.trans hσT) hRt
      hscal w ξ hw

end DifferentialGeometry.RicciFlow.EventData.ObservedHistory
end
end x_descaf_design_110_08

set_option autoImplicit false

noncomputable section

open Set Filter
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
open scoped Manifold ContDiff Topology ENNReal NNReal

namespace DifferentialGeometry.RicciFlow.EventData.ObservedHistory
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

theorem hstop {eps C1' C2' : ℝ} {Ctime' : ℝ≥0}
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
    (haS : aSeed ≤ a) (haσ : a ≤ σ) (hσH : (σ : ℝ) < KH.toHistory.horizon)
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
  have hfe := KH.toHistory.edist_trace_le_of_firstExit_gen haT seedTrace haS haσ hσT hσH A hℓ
    hT₀ records
    hOld hcan hacc hDm hprotC (hRicC_gen_of_hgood_ceiling hC2 KH haT hsmall hclock seedTrace
      ha₀
      hpin hσT has y L hR hgood hQb hstep haS haσ hσH haL hdepth hRa hz A hℓ hKℓ hℓr hKr hKC hℓρ
      hρL) hmargin
  intro v hav hvt
  have hv := hfe v hav hvt
  have hdv : 8 / ℓ * ((σ : ℝ) - v) ≤ 8 / ℓ * ((σ : ℝ) - a) :=
    mul_le_mul_of_nonneg_left (by linarith [show (a : ℝ) ≤ v from hav]) h8
  exact hv.trans ((add_le_add le_rfl (ENNReal.ofReal_le_ofReal hdv)).trans
    (hmargin.le.trans (add_le_add le_rfl (ENNReal.ofReal_le_ofReal hL))))

theorem scalar_le_two_mul_finalSlab_ceiling {eps C1' C2' : ℝ} {Ctime' : ℝ≥0}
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
    (haS : aSeed ≤ a) (haσ : a ≤ σ) (hσH : (σ : ℝ) < KH.toHistory.horizon)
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
    haS haL hdepth hz A (hstop hC2 KH haT hsmall hclock seedTrace ha₀ hpin hσT
      has y L hR hgood hQb hstep haS haσ hσH haL hdepth hRa hz A hℓ hKℓ hℓr hKr hKC hℓρ hρL hT₀
      records hOld hcan hacc hDm
      hprotC hzy hdσ hnum)

theorem exists_finalSlab_ceiling :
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
    (haσ : a ≤ σ) (_ : (σ : ℝ) < KH.toHistory.horizon)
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
    a₀ ha₀ hpin hσT has y R L hR hgood hQb hstep haS haσ hσH haL hdepth hRa z hz A hℓ hKℓ hℓr hKr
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
  exact scalar_le_two_mul_finalSlab_ceiling hC2 KH haT hsmall hclock seedTrace ha₀ hpin hσT has
    y L hR hgood hQb hstep haS haσ hσH haL hdepth hRa hz A hℓ hKℓ hℓr hKr hKC hℓρ hρL hT₀ records
    hOld hcan (hacc.trans (min_le_right _ _)) hDm
    (hprotC_top_of_ceiling KH haT hsmall hclock seedTrace hσT has y L hR hL hgood hQb hstep
      haS haσ haL hdepth hz A records hDm hnc hscale)
    hzy hdσ hnum

end DifferentialGeometry.RicciFlow.EventData.ObservedHistory
