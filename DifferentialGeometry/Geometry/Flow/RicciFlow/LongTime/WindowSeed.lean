module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.PickedBallSeedLocalFirstExit
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.PickedCenterSeed

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Filter Function
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
open scoped Manifold NNReal Topology ContDiff ENNReal

namespace DifferentialGeometry.RicciFlow.LongTime
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

section PointAnchor

theorem _root_.DifferentialGeometry.RicciFlow.EventData.ObservedHistory.windowSeed_pointAnchor {eps C1' C2' : ℝ} {Ctime' : ℝ≥0} {Cg : ℝ}
    (hC2 : 0 ≤ C2') (H : EventData.ObservedHistory.{u}) {Tn aSeed σ : Icc (0 : ℝ) H.horizon}
    (haT : aSeed ≤ Tn) (hsT : σ ≤ Tn) (has : aSeed ≤ σ) {pT : (H.stageAt Tn).Carrier} {r : ℝ}
    (hsmall : DifferentialGeometry.RicciFlow.LongTime.hasSmallParabolicCurvature H Tn pT r)
    (hclock : (aSeed : ℝ) = (Tn : ℝ) - r ^ 2)
    (seedTrace : Surgery.Topology.BackwardPointTrace H (H.activeStage aSeed) (H.activeStage Tn)
      (H.activeStage_mono haT) pT)
    {a₀ : ℝ} (ha₀ : 0 ≤ a₀)
    (hpin : ∀ (t : Icc (0 : ℝ) H.horizon) (x : (H.stageAt t).Carrier),
      Surgery.Topology.InFixedHamiltonIveyRegion (H.stageMetric (H.activeStage t) t) (a₀ + t) x)
    (y : (H.stageAt σ).Carrier) {R L Lc : ℝ} (hR : 0 < R)
    (hgood : ∀ (v : Icc (0 : ℝ) H.horizon) (hav : aSeed ≤ v) (hvs : v ≤ σ),
      (σ : ℝ) - L ^ 2 / R ≤ (v : ℝ) →
      ∀ z : (H.stageAt v).Carrier,
        riemannianEDistOf (H.stageMetric (H.activeStage v) v)
            (seedTrace.point (H.activeStage v) (H.activeStage_mono hav)
              (H.activeStage_mono (hvs.trans hsT))) z ≤
          riemannianEDistOf (H.stageMetric (H.activeStage σ) σ)
              (seedTrace.point (H.activeStage σ) (H.activeStage_mono has)
                (H.activeStage_mono hsT)) y +
            ENNReal.ofReal (L / Real.sqrt R) →
        Cg * R ≤ metricScalarAt (H.stageMetric (H.activeStage v) v) z →
        H.HasSpatialCanonicalTimeControl eps C1' C2' Ctime' v z)
    (j : Fin H.eventCount) (h1 : H.activeStage aSeed ≤ j.castSucc)
    (h2 : j.castSucc ≤ H.activeStage Tn)
    {v q Λ β C : ℝ} (hv2 : v < H.time j.succ) (hRq : R ≤ q) (hΛ : 0 < Λ)
    (hCgΛ : Cg * R ≤ Λ * q) (hbud : (Ctime' : ℝ) * Λ * β ≤ 1 / 2) (hC1 : 1 ≤ C)
    (hΛC : 6 * Λ ≤ C) (hρC : 2 * Λ ≤ localPropagationRadius C2' ^ 2 * C)
    (hRr : 2500 * max 1 (2 * Real.sqrt 3 * (C / 2 + max C (2 * Real.exp 4))) ≤ R * r ^ 2)
    (hL : 2 + 16 * Real.sqrt (max 1 (2 * Real.sqrt 3 * (C / 2 + max C (2 * Real.exp 4)))) *
      max β 0 ≤ Lc)
    (hρL : Lc + 2 * (localPropagationRadius C2' / Real.sqrt (2 * Λ)) ≤ L)
    (hav : (aSeed : ℝ) ≤ v - β / q) (hvσ : v ≤ σ) (hσL : (σ : ℝ) - L ^ 2 / R ≤ v - β / q)
    (hlate : 1 ≤ R * (v - β / q)) (x : (H.stage j.castSucc).Carrier)
    (hxG : riemannianEDistOf ((H.event j).incoming.flow.metric v)
      (seedTrace.point j.castSucc h1 h2) x ≤
        riemannianEDistOf (H.stageMetric (H.activeStage σ) σ)
            (seedTrace.point (H.activeStage σ) (H.activeStage_mono has)
              (H.activeStage_mono hsT)) y +
          ENNReal.ofReal (Lc / 2 / Real.sqrt R))
    (hxv : (H.event j).incoming.flow.scalar v x ≤ Λ * q)
    (v' : ℝ) (hwin : v - β / q ≤ v') (hv'v : v' ≤ v) (hv'1 : H.time j.castSucc < v') :
    riemannianEDistOf ((H.event j).incoming.flow.metric v')
        (seedTrace.point j.castSucc h1 h2) x ≤
      riemannianEDistOf (H.stageMetric (H.activeStage σ) σ)
          (seedTrace.point (H.activeStage σ) (H.activeStage_mono has)
            (H.activeStage_mono hsT)) y +
        ENNReal.ofReal (L / Real.sqrt R) := by
  have hq : 0 < q := hR.trans_le hRq
  have hsR : 0 < Real.sqrt R := Real.sqrt_pos.2 hR
  have hLc0 : 0 ≤ Lc := by
    have : 0 ≤ 16 * Real.sqrt (max 1 (2 * Real.sqrt 3 * (C / 2 + max C (2 * Real.exp 4)))) *
        max β 0 := mul_nonneg (by positivity) (le_max_right _ _)
    linarith
  have hLcL : Lc / Real.sqrt R ≤ L / Real.sqrt R := by
    have : 0 ≤ 2 * (localPropagationRadius C2' / Real.sqrt (2 * Λ)) := by
      have := localPropagationRadius_pos hC2
      positivity
    exact div_le_div_of_nonneg_right (by linarith) hsR.le
  have hL' : 2 * max 1 0 +
      16 * Real.sqrt (max 1 (2 * Real.sqrt 3 * (C / 2 + max C (2 * Real.exp 4)))) * max β 0 ≤
        Lc := by
    rw [max_eq_left zero_le_one]
    linarith
  have hxx : x ∈ riemannianBallOf ((H.event j).incoming.flow.metric v) x
      (1 / Real.sqrt q) := by
    change riemannianEDistOf _ x x < ENNReal.ofReal _
    rw [riemannianEDistOf_self]
    exact ENNReal.ofReal_pos.mpr (by positivity)
  set dσ := riemannianEDistOf (H.stageMetric (H.activeStage σ) σ)
    (seedTrace.point (H.activeStage σ) (H.activeStage_mono has) (H.activeStage_mono hsT)) y
    with hdσdef
  rcases eq_or_ne dσ ⊤ with hT | hT
  · rw [hT, top_add]
    exact le_top
  have hdσ : dσ = ENNReal.ofReal dσ.toReal := (ENNReal.ofReal_toReal hT).symm
  have hlate' : ∀ s : ℝ, v - β / q ≤ s → 1 ≤ q * s := by
    intro s hs
    have hpos : 0 < v - β / q := by
      by_contra hneg
      have := not_lt.mp hneg
      nlinarith
    have : R * (v - β / q) ≤ R * s := mul_le_mul_of_nonneg_left hs hR.le
    have : R * s ≤ q * s := mul_le_mul_of_nonneg_right hRq (hpos.le.trans hs)
    linarith
  have hcl := H.seed_closure_firstExit_stopped haT hsmall hclock seedTrace ha₀
    hpin j h1 h2 x x hdσ ENNReal.toReal_nonneg hR hRq hC1 hRr hL' hxG hxx hwin hv'v hv'1 hv2
    (hav.trans hwin) (hvσ.trans hsT) (hlate' v' hwin)
    (fun s hs1 hsv hs0 hG z hz => windowScal_of_pickedTop_local hC2 H haT hsT
      has seedTrace y hR hgood j h1 h2 hv2 hq hRq hΛ hCgΛ hbud hΛC hρC hρL hLc0 hvσ x
      hxv s hs1 hsv hs0 (hav.trans hs1) (hσL.trans hs1) (fun r hr => (hG r hr).le) z hz)
  exact hcl.trans (add_le_add le_rfl (ENNReal.ofReal_le_ofReal hLcL))

end PointAnchor

section TwoScale

theorem seedDist_slice (K : Surgery.Topology.RetainedCoreHistory.{u})
    {Tn aSeed σ : Icc (0 : ℝ) K.toHistory.horizon} (haT : aSeed ≤ Tn) (hsT : σ ≤ Tn)
    (has : aSeed ≤ σ) {pT : (K.toHistory.stageAt Tn).Carrier}
    (seedTrace : Surgery.Topology.BackwardPointTrace K.toHistory (K.toHistory.activeStage aSeed)
      (K.toHistory.activeStage Tn) (K.toHistory.activeStage_mono haT) pT)
    (y : (K.toHistory.stageAt σ).Carrier)
    {Rn L Dw Dc Tc : ℝ} (hRn : 0 < Rn) (hL0 : 0 ≤ L) (hDc : 0 ≤ Dc)
    (hdl : ∀ x ∈ riemannianBallOf (K.toHistory.stageMetric (K.toHistory.activeStage σ) σ) y
        (Dw / Real.sqrt Rn),
      ∀ (v : Icc (0 : ℝ) K.toHistory.horizon) (hav : aSeed ≤ v) (hvs : v ≤ σ),
        (σ : ℝ) - Tc / Rn ≤ v →
      ∀ tr : Surgery.Topology.BackwardPointTrace K.toHistory (K.toHistory.activeStage v)
          (K.toHistory.activeStage σ) (K.toHistory.activeStage_mono hvs) x,
        riemannianEDistOf (K.toHistory.stageMetric (K.toHistory.activeStage v) v)
            (seedTrace.point (K.toHistory.activeStage v) (K.toHistory.activeStage_mono hav)
              (K.toHistory.activeStage_mono (hvs.trans hsT)))
            (tr.point (K.toHistory.activeStage v) le_rfl (K.toHistory.activeStage_mono hvs)) ≤
          riemannianEDistOf (K.toHistory.stageMetric (K.toHistory.activeStage σ) σ)
              (seedTrace.point (K.toHistory.activeStage σ) (K.toHistory.activeStage_mono has)
                (K.toHistory.activeStage_mono hsT)) y +
            ENNReal.ofReal (L / 4 / Real.sqrt Rn))
    (haS : (aSeed : ℝ) ≤ (σ : ℝ) - Tc / Rn)
    (j' : Fin K.eventCount) (v : ℝ) (hv1 : K.time j'.castSucc < v)
    (hv2 : v < K.time j'.succ) (hvT : (σ : ℝ) - Tc / Rn ≤ v) (hvσ : v ≤ σ)
    (x₁ : (K.toHistory.stage (K.toHistory.activeStage σ)).Carrier)
    (hx₁ : x₁ ∈ riemannianBallOf (K.toHistory.stageMetric (K.toHistory.activeStage σ) σ) y
      (Dw / Real.sqrt Rn))
    (hjσ : j'.castSucc ≤ K.toHistory.activeStage σ)
    (tr : Surgery.Topology.BackwardPointTrace K.toHistory j'.castSucc (K.toHistory.activeStage σ) hjσ x₁)
    (x : (K.stage j'.castSucc).Carrier)
    (hx : x ∈ riemannianBallOf ((K.toHistory.event j').incoming.flow.metric v)
      (tr.point j'.castSucc le_rfl hjσ) (Dc / Real.sqrt Rn))
    (h1 : K.toHistory.activeStage aSeed ≤ j'.castSucc)
    (h2 : j'.castSucc ≤ K.toHistory.activeStage Tn) :
    riemannianEDistOf ((K.toHistory.event j').incoming.flow.metric v)
        (seedTrace.point j'.castSucc h1 h2) x ≤
      riemannianEDistOf (K.toHistory.stageMetric (K.toHistory.activeStage σ) σ)
          (seedTrace.point (K.toHistory.activeStage σ) (K.toHistory.activeStage_mono has)
            (K.toHistory.activeStage_mono hsT)) y +
        ENNReal.ofReal ((L / 4 + Dc) / Real.sqrt Rn) := by
  have hvh : v ≤ K.toHistory.horizon := hvσ.trans σ.2.2
  let vI : Icc (0 : ℝ) K.toHistory.horizon :=
    ⟨v, (K.toHistory.time_nonneg _).trans hv1.le, hvh⟩
  have hact : K.toHistory.activeStage vI = j'.castSucc :=
    K.activeStage_eq_castSucc j' vI hv1 hv2
  have hav : aSeed ≤ vI := by
    change (aSeed : ℝ) ≤ v
    linarith
  have hvs : vI ≤ σ := by
    change v ≤ (σ : ℝ)
    exact hvσ
  have key : ∀ (k : Fin (K.toHistory.eventCount + 1))
      (_hk : K.toHistory.activeStage vI = k) (hkσ : k ≤ K.toHistory.activeStage σ)
      (tr' : Surgery.Topology.BackwardPointTrace K.toHistory k (K.toHistory.activeStage σ) hkσ x₁)
      (h1' : K.toHistory.activeStage aSeed ≤ k) (h2' : k ≤ K.toHistory.activeStage Tn),
      riemannianEDistOf (K.toHistory.stageMetric k vI) (seedTrace.point k h1' h2')
          (tr'.point k le_rfl hkσ) ≤
        riemannianEDistOf (K.toHistory.stageMetric (K.toHistory.activeStage σ) σ)
          (seedTrace.point (K.toHistory.activeStage σ) (K.toHistory.activeStage_mono has)
            (K.toHistory.activeStage_mono hsT)) y + ENNReal.ofReal (L / 4 / Real.sqrt Rn) := by
    intro k hk
    subst hk
    intro hkσ tr' h1' h2'
    exact hdl x₁ hx₁ vI hav hvs hvT tr'
  have htr := key j'.castSucc hact hjσ tr h1 h2
  rw [EventData.ObservedHistory.stageMetric_castSucc_apply] at htr
  have hs : 0 < Real.sqrt Rn := Real.sqrt_pos.2 hRn
  have ha0 : 0 ≤ L / 4 / Real.sqrt Rn := div_nonneg (div_nonneg hL0 (by norm_num)) hs.le
  have hb0 : 0 ≤ Dc / Real.sqrt Rn := div_nonneg hDc hs.le
  calc riemannianEDistOf ((K.toHistory.event j').incoming.flow.metric v)
        (seedTrace.point j'.castSucc h1 h2) x
      ≤ riemannianEDistOf ((K.toHistory.event j').incoming.flow.metric v)
          (seedTrace.point j'.castSucc h1 h2) (tr.point j'.castSucc le_rfl hjσ) +
        riemannianEDistOf ((K.toHistory.event j').incoming.flow.metric v)
          (tr.point j'.castSucc le_rfl hjσ) x := riemannianEDistOf_triangle _ _ _ _
    _ ≤ (riemannianEDistOf (K.toHistory.stageMetric (K.toHistory.activeStage σ) σ)
          (seedTrace.point (K.toHistory.activeStage σ) (K.toHistory.activeStage_mono has)
            (K.toHistory.activeStage_mono hsT)) y + ENNReal.ofReal (L / 4 / Real.sqrt Rn)) +
        ENNReal.ofReal (Dc / Real.sqrt Rn) := add_le_add htr hx.le
    _ = riemannianEDistOf (K.toHistory.stageMetric (K.toHistory.activeStage σ) σ)
          (seedTrace.point (K.toHistory.activeStage σ) (K.toHistory.activeStage_mono has)
            (K.toHistory.activeStage_mono hsT)) y +
          ENNReal.ofReal ((L / 4 + Dc) / Real.sqrt Rn) := by
        rw [add_assoc, ← ENNReal.ofReal_add ha0 hb0, ← add_div]

theorem pickedCenterWindowSeed_twoScale {eps C1' C2' : ℝ} {Ctime' : ℝ≥0} {Cg : ℝ}
    (hC2 : 0 ≤ C2') (K : Surgery.Topology.RetainedCoreHistory.{u})
    {Tn aSeed σ : Icc (0 : ℝ) K.toHistory.horizon} (haT : aSeed ≤ Tn) (hsT : σ ≤ Tn)
    (has : aSeed ≤ σ) {pT : (K.toHistory.stageAt Tn).Carrier} {r : ℝ}
    (hsmall : DifferentialGeometry.RicciFlow.LongTime.hasSmallParabolicCurvature K.toHistory Tn pT r)
    (hclock : (aSeed : ℝ) = (Tn : ℝ) - r ^ 2)
    (seedTrace : Surgery.Topology.BackwardPointTrace K.toHistory (K.toHistory.activeStage aSeed)
      (K.toHistory.activeStage Tn) (K.toHistory.activeStage_mono haT) pT)
    {a₀ : ℝ} (ha₀ : 0 ≤ a₀)
    (hpin : ∀ (t : Icc (0 : ℝ) K.toHistory.horizon) (x : (K.toHistory.stageAt t).Carrier),
      Surgery.Topology.InFixedHamiltonIveyRegion (K.toHistory.stageMetric (K.toHistory.activeStage t) t)
        (a₀ + t) x)
    (y : (K.toHistory.stageAt σ).Carrier) {Rn L Lc : ℝ} (hR : 0 < Rn)
    (hgood : ∀ (v : Icc (0 : ℝ) K.toHistory.horizon) (hav : aSeed ≤ v) (hvs : v ≤ σ),
      (σ : ℝ) - L ^ 2 / Rn ≤ (v : ℝ) →
      ∀ z : (K.toHistory.stageAt v).Carrier,
        riemannianEDistOf (K.toHistory.stageMetric (K.toHistory.activeStage v) v)
            (seedTrace.point (K.toHistory.activeStage v) (K.toHistory.activeStage_mono hav)
              (K.toHistory.activeStage_mono (hvs.trans hsT))) z ≤
          riemannianEDistOf (K.toHistory.stageMetric (K.toHistory.activeStage σ) σ)
              (seedTrace.point (K.toHistory.activeStage σ) (K.toHistory.activeStage_mono has)
                (K.toHistory.activeStage_mono hsT)) y +
            ENNReal.ofReal (L / Real.sqrt Rn) →
        Cg * Rn ≤ metricScalarAt (K.toHistory.stageMetric (K.toHistory.activeStage v) v) z →
        K.toHistory.HasSpatialCanonicalTimeControl eps C1' C2' Ctime' v z)
    {Dw Dc Tc θ Λ C : ℝ} (hDc : 0 ≤ Dc) (hθ : 0 ≤ θ) (hDcL : L / 4 + Dc ≤ Lc / 2)
    (hTL : Tc + θ ≤ L ^ 2) (haS : (aSeed : ℝ) ≤ (σ : ℝ) - (Tc + θ) / Rn)
    (hlate : 1 ≤ Rn * ((σ : ℝ) - (Tc + θ) / Rn))
    (hΛ : 0 < Λ) (hCgΛ : Cg ≤ Λ) (hbud : (Ctime' : ℝ) * Λ * θ ≤ 1 / 2) (hC1 : 1 ≤ C)
    (hΛC : 6 * Λ ≤ C) (hρC : 2 * Λ ≤ localPropagationRadius C2' ^ 2 * C)
    (hRr : 2500 * max 1 (2 * Real.sqrt 3 * (C / 2 + max C (2 * Real.exp 4))) ≤ Rn * r ^ 2)
    (hL : 2 + 16 * Real.sqrt (max 1 (2 * Real.sqrt 3 * (C / 2 + max C (2 * Real.exp 4)))) * θ ≤ Lc)
    (hρL : Lc + 2 * (localPropagationRadius C2' / Real.sqrt (2 * Λ)) ≤ L)
    (hdl : ∀ x ∈ riemannianBallOf (K.toHistory.stageMetric (K.toHistory.activeStage σ) σ) y
        (Dw / Real.sqrt Rn),
      ∀ (v : Icc (0 : ℝ) K.toHistory.horizon) (hav : aSeed ≤ v) (hvs : v ≤ σ),
        (σ : ℝ) - Tc / Rn ≤ v →
      ∀ tr : Surgery.Topology.BackwardPointTrace K.toHistory (K.toHistory.activeStage v)
          (K.toHistory.activeStage σ) (K.toHistory.activeStage_mono hvs) x,
        riemannianEDistOf (K.toHistory.stageMetric (K.toHistory.activeStage v) v)
            (seedTrace.point (K.toHistory.activeStage v) (K.toHistory.activeStage_mono hav)
              (K.toHistory.activeStage_mono (hvs.trans hsT)))
            (tr.point (K.toHistory.activeStage v) le_rfl (K.toHistory.activeStage_mono hvs)) ≤
          riemannianEDistOf (K.toHistory.stageMetric (K.toHistory.activeStage σ) σ)
              (seedTrace.point (K.toHistory.activeStage σ) (K.toHistory.activeStage_mono has)
                (K.toHistory.activeStage_mono hsT)) y +
            ENNReal.ofReal (L / 4 / Real.sqrt Rn))
    (O : ∀ j' : Fin K.eventCount, (K.stage j'.castSucc).Carrier)
    (hO : ∀ (j' : Fin K.eventCount) (h1 : K.toHistory.activeStage aSeed ≤ j'.castSucc)
      (h2 : j'.castSucc ≤ K.toHistory.activeStage Tn), O j' = seedTrace.point j'.castSucc h1 h2) :
    ∀ (j' : Fin K.eventCount) (v : ℝ), K.time j'.castSucc < v → v < K.time j'.succ →
      (σ : ℝ) - Tc / Rn ≤ v → v ≤ σ →
    ∀ x₁ ∈ riemannianBallOf (K.toHistory.stageMetric (K.toHistory.activeStage σ) σ) y
        (Dw / Real.sqrt Rn),
    ∀ (hjσ : j'.castSucc ≤ K.toHistory.activeStage σ)
      (tr : Surgery.Topology.BackwardPointTrace K.toHistory j'.castSucc (K.toHistory.activeStage σ) hjσ x₁),
    ∀ x ∈ riemannianBallOf ((K.toHistory.event j').incoming.flow.metric v)
        (tr.point j'.castSucc le_rfl hjσ) (Dc / Real.sqrt Rn),
    ∀ v' ∈ Ioo (K.time j'.castSucc) v,
      v - θ / max Rn ((K.toHistory.event j').incoming.flow.scalar v x / Λ) ≤ v' →
      riemannianEDistOf ((K.toHistory.event j').incoming.flow.metric v') (O j') x ≤
        riemannianEDistOf (K.toHistory.stageMetric (K.toHistory.activeStage σ) σ)
            (seedTrace.point (K.toHistory.activeStage σ) (K.toHistory.activeStage_mono has)
              (K.toHistory.activeStage_mono hsT)) y +
          ENNReal.ofReal (L / Real.sqrt Rn) := by
  intro j' v hv1 hv2 hvT hvσ x₁ hx₁ hjσ tr x hx v' hv' hwin
  have hsR : 0 < Real.sqrt Rn := Real.sqrt_pos.2 hR
  have := localPropagationRadius_pos hC2
  have hL0 : 0 ≤ L := by
    have : 0 ≤ 16 * Real.sqrt (max 1 (2 * Real.sqrt 3 * (C / 2 + max C (2 * Real.exp 4)))) *
        θ := by positivity
    have h1 : 0 ≤ 2 * (localPropagationRadius C2' / Real.sqrt (2 * Λ)) := by positivity
    linarith
  have : (Tc + θ) / Rn = Tc / Rn + θ / Rn := add_div _ _ _
  have : (Tc + θ) / Rn ≤ L ^ 2 / Rn := div_le_div_of_nonneg_right hTL hR.le
  have haS' : (aSeed : ℝ) ≤ (σ : ℝ) - Tc / Rn := by
    have : 0 ≤ θ / Rn := div_nonneg hθ hR.le
    linarith
  have hvh : v ≤ K.toHistory.horizon := hvσ.trans σ.2.2
  let vI : Icc (0 : ℝ) K.toHistory.horizon :=
    ⟨v, (K.toHistory.time_nonneg _).trans hv1.le, hvh⟩
  have hact : K.toHistory.activeStage vI = j'.castSucc :=
    K.activeStage_eq_castSucc j' vI hv1 hv2
  have havI : aSeed ≤ vI := by
    change (aSeed : ℝ) ≤ v
    linarith
  have h1 : K.toHistory.activeStage aSeed ≤ j'.castSucc :=
    hact ▸ K.toHistory.activeStage_mono havI
  have h2 : j'.castSucc ≤ K.toHistory.activeStage Tn :=
    hjσ.trans (K.toHistory.activeStage_mono hsT)
  have hxG0 := seedDist_slice K haT hsT has seedTrace y hR hL0 hDc
    hdl haS' j' v hv1 hv2 hvT hvσ x₁ hx₁ hjσ tr x hx h1 h2
  have hxG : riemannianEDistOf ((K.toHistory.event j').incoming.flow.metric v)
      (seedTrace.point j'.castSucc h1 h2) x ≤
        riemannianEDistOf (K.toHistory.stageMetric (K.toHistory.activeStage σ) σ)
          (seedTrace.point (K.toHistory.activeStage σ) (K.toHistory.activeStage_mono has)
            (K.toHistory.activeStage_mono hsT)) y + ENNReal.ofReal (Lc / 2 / Real.sqrt Rn) :=
    hxG0.trans (add_le_add le_rfl (ENNReal.ofReal_le_ofReal
      (div_le_div_of_nonneg_right hDcL hsR.le)))
  set q := max Rn ((K.toHistory.event j').incoming.flow.scalar v x / Λ) with hqdef
  have hRq : Rn ≤ q := le_max_left _ _
  have : 0 < q := hR.trans_le hRq
  have hCgq : Cg * Rn ≤ Λ * q :=
    (mul_le_mul_of_nonneg_right hCgΛ hR.le).trans (mul_le_mul_of_nonneg_left hRq hΛ.le)
  have hxv : (K.toHistory.event j').incoming.flow.scalar v x ≤ Λ * q := by
    have hle : (K.toHistory.event j').incoming.flow.scalar v x / Λ ≤ q := le_max_right _ _
    rw [div_le_iff₀ hΛ] at hle
    linarith
  have : θ / q ≤ θ / Rn := div_le_div_of_nonneg_left hθ hR hRq
  have hav : (aSeed : ℝ) ≤ v - θ / q := by linarith
  have hσL : (σ : ℝ) - L ^ 2 / Rn ≤ v - θ / q := by linarith
  have hlate' : 1 ≤ Rn * (v - θ / q) := by
    have : (σ : ℝ) - (Tc + θ) / Rn ≤ v - θ / q := by linarith
    exact hlate.trans (mul_le_mul_of_nonneg_left this hR.le)
  have hLθ : 2 + 16 * Real.sqrt (max 1 (2 * Real.sqrt 3 * (C / 2 + max C (2 * Real.exp 4)))) *
      max θ 0 ≤ Lc := by
    rw [max_eq_left hθ]
    exact hL
  have h := K.toHistory.windowSeed_pointAnchor hC2 haT hsT has hsmall hclock seedTrace
    ha₀ hpin y hR hgood j' h1 h2 hv2 hRq hΛ hCgq hbud hC1 hΛC hρC hRr hLθ hρL hav hvσ hσL
    hlate' x hxG hxv v' hwin hv'.2.le hv'.1
  rw [hO j' h1 h2]
  exact h

end TwoScale

section CeilCyl

theorem pickedCenterWindowSeed_ceilCyl {eps C1' C2' : ℝ} {Ctime' : ℝ≥0} {Cg : ℝ}
    (hC2 : 0 ≤ C2') (K : Surgery.Topology.RetainedCoreHistory.{u})
    {Tn aSeed σ : Icc (0 : ℝ) K.toHistory.horizon} (haT : aSeed ≤ Tn) (hsT : σ ≤ Tn)
    (has : aSeed ≤ σ) {pT : (K.toHistory.stageAt Tn).Carrier} {r : ℝ}
    (hsmall : DifferentialGeometry.RicciFlow.LongTime.hasSmallParabolicCurvature K.toHistory Tn pT r)
    (hclock : (aSeed : ℝ) = (Tn : ℝ) - r ^ 2)
    (seedTrace : Surgery.Topology.BackwardPointTrace K.toHistory (K.toHistory.activeStage aSeed)
      (K.toHistory.activeStage Tn) (K.toHistory.activeStage_mono haT) pT)
    {a₀ : ℝ} (ha₀ : 0 ≤ a₀)
    (hpin : ∀ (t : Icc (0 : ℝ) K.toHistory.horizon) (x : (K.toHistory.stageAt t).Carrier),
      Surgery.Topology.InFixedHamiltonIveyRegion (K.toHistory.stageMetric (K.toHistory.activeStage t) t)
        (a₀ + t) x)
    (y : (K.toHistory.stageAt σ).Carrier) {Rn L Lc : ℝ} (hR : 0 < Rn)
    (hgood : ∀ (v : Icc (0 : ℝ) K.toHistory.horizon) (hav : aSeed ≤ v) (hvs : v ≤ σ),
      (σ : ℝ) - L ^ 2 / Rn ≤ (v : ℝ) →
      ∀ z : (K.toHistory.stageAt v).Carrier,
        riemannianEDistOf (K.toHistory.stageMetric (K.toHistory.activeStage v) v)
            (seedTrace.point (K.toHistory.activeStage v) (K.toHistory.activeStage_mono hav)
              (K.toHistory.activeStage_mono (hvs.trans hsT))) z ≤
          riemannianEDistOf (K.toHistory.stageMetric (K.toHistory.activeStage σ) σ)
              (seedTrace.point (K.toHistory.activeStage σ) (K.toHistory.activeStage_mono has)
                (K.toHistory.activeStage_mono hsT)) y +
            ENNReal.ofReal (L / Real.sqrt Rn) →
        Cg * Rn ≤ metricScalarAt (K.toHistory.stageMetric (K.toHistory.activeStage v) v) z →
        K.toHistory.HasSpatialCanonicalTimeControl eps C1' C2' Ctime' v z)
    {Dw Dc Tc θ Λ C : ℝ} (hDc : 0 ≤ Dc) (hθ : 0 ≤ θ) (hDcL : L / 4 + Dc ≤ Lc / 2)
    (hTL : Tc + θ ≤ L ^ 2) (haS : (aSeed : ℝ) ≤ (σ : ℝ) - (Tc + θ) / Rn)
    (hlate : 1 ≤ Rn * ((σ : ℝ) - (Tc + θ) / Rn))
    (hΛ : 0 < Λ) (hCgΛ : Cg ≤ Λ) (hbud : (Ctime' : ℝ) * Λ * θ ≤ 1 / 2) (hC1 : 1 ≤ C)
    (hΛC : 6 * Λ ≤ C) (hρC : 2 * Λ ≤ localPropagationRadius C2' ^ 2 * C)
    (hRr : 2500 * max 1 (2 * Real.sqrt 3 * (C / 2 + max C (2 * Real.exp 4))) ≤ Rn * r ^ 2)
    (hL : 2 + 16 * Real.sqrt (max 1 (2 * Real.sqrt 3 * (C / 2 + max C (2 * Real.exp 4)))) * θ ≤ Lc)
    (hρL : Lc + 2 * (localPropagationRadius C2' / Real.sqrt (2 * Λ)) ≤ L)
    (hdl : ∀ x ∈ riemannianBallOf (K.toHistory.stageMetric (K.toHistory.activeStage σ) σ) y
        (Dw / Real.sqrt Rn),
      ∀ (v : Icc (0 : ℝ) K.toHistory.horizon) (hav : aSeed ≤ v) (hvs : v ≤ σ),
        (σ : ℝ) - Tc / Rn ≤ v →
      ∀ tr : Surgery.Topology.BackwardPointTrace K.toHistory (K.toHistory.activeStage v)
          (K.toHistory.activeStage σ) (K.toHistory.activeStage_mono hvs) x,
        riemannianEDistOf (K.toHistory.stageMetric (K.toHistory.activeStage v) v)
            (seedTrace.point (K.toHistory.activeStage v) (K.toHistory.activeStage_mono hav)
              (K.toHistory.activeStage_mono (hvs.trans hsT)))
            (tr.point (K.toHistory.activeStage v) le_rfl (K.toHistory.activeStage_mono hvs)) ≤
          riemannianEDistOf (K.toHistory.stageMetric (K.toHistory.activeStage σ) σ)
              (seedTrace.point (K.toHistory.activeStage σ) (K.toHistory.activeStage_mono has)
                (K.toHistory.activeStage_mono hsT)) y +
            ENNReal.ofReal (L / 4 / Real.sqrt Rn))
    (O : ∀ j' : Fin K.eventCount, (K.stage j'.castSucc).Carrier)
    (hO : ∀ (j' : Fin K.eventCount) (h1 : K.toHistory.activeStage aSeed ≤ j'.castSucc)
      (h2 : j'.castSucc ≤ K.toHistory.activeStage Tn), O j' = seedTrace.point j'.castSucc h1 h2) :
    ∀ (j' : Fin K.eventCount) (v : ℝ), K.time j'.castSucc < v → v < K.time j'.succ →
      (σ : ℝ) - Tc / Rn ≤ v → v ≤ σ →
    ∀ x₁ ∈ riemannianBallOf (K.toHistory.stageMetric (K.toHistory.activeStage σ) σ) y
        (Dw / Real.sqrt Rn),
    ∀ (hjσ : j'.castSucc ≤ K.toHistory.activeStage σ)
      (tr : Surgery.Topology.BackwardPointTrace K.toHistory j'.castSucc (K.toHistory.activeStage σ) hjσ x₁),
    ∀ x ∈ riemannianBallOf ((K.toHistory.event j').incoming.flow.metric v)
        (tr.point j'.castSucc le_rfl hjσ) (Dc / Real.sqrt Rn),
    ∀ M : ℝ, Λ * Rn ≤ M → (K.toHistory.event j').incoming.flow.scalar v x ≤ M →
    ∀ v' ∈ Ioo (K.time j'.castSucc) v, v - θ * Λ / M ≤ v' →
      riemannianEDistOf ((K.toHistory.event j').incoming.flow.metric v') (O j') x ≤
        riemannianEDistOf (K.toHistory.stageMetric (K.toHistory.activeStage σ) σ)
            (seedTrace.point (K.toHistory.activeStage σ) (K.toHistory.activeStage_mono has)
              (K.toHistory.activeStage_mono hsT)) y +
          ENNReal.ofReal (L / Real.sqrt Rn) := by
  intro j' v hv1 hv2 hvT hvσ x₁ hx₁ hjσ tr x hx M hΛM hxM v' hv' hwin
  refine pickedCenterWindowSeed_twoScale hC2 K haT hsT has hsmall hclock seedTrace ha₀ hpin
    y hR hgood hDc hθ hDcL hTL haS hlate hΛ hCgΛ hbud hC1 hΛC hρC hRr hL hρL hdl O hO j' v hv1 hv2
    hvT hvσ x₁ hx₁ hjσ tr x hx v' hv' (le_trans ?_ hwin)
  have : 0 < M := (mul_pos hΛ hR).trans_le hΛM
  have hqM : max Rn ((K.toHistory.event j').incoming.flow.scalar v x / Λ) ≤ M / Λ := by
    refine max_le ?_ ?_
    · rw [le_div_iff₀ hΛ]
      linarith
    · exact div_le_div_of_nonneg_right hxM hΛ.le
  have hq0 : 0 < max Rn ((K.toHistory.event j').incoming.flow.scalar v x / Λ) :=
    hR.trans_le (le_max_left _ _)
  have h1 : θ / (M / Λ) ≤ θ / max Rn ((K.toHistory.event j').incoming.flow.scalar v x / Λ) :=
    div_le_div_of_nonneg_left hθ hq0 hqM
  have h2 : θ / (M / Λ) = θ * Λ / M := by
    field_simp
  linarith

end CeilCyl

section BaseContract

def WindowSeedBase (Dw Dc Tc θ Rn Λ qthr : ℝ) (K : Surgery.Topology.RetainedCoreHistory.{u})
    (σ : Icc (0 : ℝ) K.toHistory.horizon) (y : (K.toHistory.stageAt σ).Carrier)
    (O : ∀ j' : Fin K.eventCount, (K.stage j'.castSucc).Carrier) (D : ℝ≥0∞) : Prop :=
  ∀ (j' : Fin K.eventCount) (v : ℝ), K.time j'.castSucc < v → v < K.time j'.succ →
      (σ : ℝ) - Tc / Rn ≤ v → v ≤ σ →
    ∀ x₁ ∈ riemannianBallOf (K.toHistory.stageMetric (K.toHistory.activeStage σ) σ) y
        (Dw / Real.sqrt Rn),
    ∀ (hjσ : j'.castSucc ≤ K.toHistory.activeStage σ)
      (tr : Surgery.Topology.BackwardPointTrace K.toHistory j'.castSucc (K.toHistory.activeStage σ) hjσ x₁),
    ∀ x ∈ riemannianBallOf ((K.toHistory.event j').incoming.flow.metric v)
        (tr.point j'.castSucc le_rfl hjσ) (Dc / Real.sqrt Rn),
  ∀ v' ∈ Ioo (K.time j'.castSucc) v, v - θ / Rn ≤ v' →
    v' < v - θ / max Rn ((K.toHistory.event j').incoming.flow.scalar v x / Λ) →
    qthr < (K.toHistory.event j').incoming.flow.scalar v' x →
    riemannianEDistOf ((K.toHistory.event j').incoming.flow.metric v') (O j') x ≤ D

theorem windowSeedBase_zero (Dw Tc θ Rn Λ qthr : ℝ) (K : Surgery.Topology.RetainedCoreHistory.{u})
    (σ : Icc (0 : ℝ) K.toHistory.horizon) (y : (K.toHistory.stageAt σ).Carrier)
    (O : ∀ j' : Fin K.eventCount, (K.stage j'.castSucc).Carrier) (D : ℝ≥0∞) :
    WindowSeedBase Dw 0 Tc θ Rn Λ qthr K σ y O D := by
  intro j' v _ _ _ _ x₁ _ hjσ tr x hx
  exfalso
  have hx' : riemannianEDistOf ((K.toHistory.event j').incoming.flow.metric v)
      (tr.point j'.castSucc le_rfl hjσ) x < ENNReal.ofReal (0 / Real.sqrt Rn) := hx
  rw [zero_div, ENNReal.ofReal_zero] at hx'
  exact ENNReal.not_lt_zero hx'

theorem pickedCenterWindowSeed_of_base {eps C1' C2' : ℝ} {Ctime' : ℝ≥0} {Cg : ℝ}
    (hC2 : 0 ≤ C2') (K : Surgery.Topology.RetainedCoreHistory.{u})
    {Tn aSeed σ : Icc (0 : ℝ) K.toHistory.horizon} (haT : aSeed ≤ Tn) (hsT : σ ≤ Tn)
    (has : aSeed ≤ σ) {pT : (K.toHistory.stageAt Tn).Carrier} {r : ℝ}
    (hsmall : DifferentialGeometry.RicciFlow.LongTime.hasSmallParabolicCurvature K.toHistory Tn pT r)
    (hclock : (aSeed : ℝ) = (Tn : ℝ) - r ^ 2)
    (seedTrace : Surgery.Topology.BackwardPointTrace K.toHistory (K.toHistory.activeStage aSeed)
      (K.toHistory.activeStage Tn) (K.toHistory.activeStage_mono haT) pT)
    {a₀ : ℝ} (ha₀ : 0 ≤ a₀)
    (hpin : ∀ (t : Icc (0 : ℝ) K.toHistory.horizon) (x : (K.toHistory.stageAt t).Carrier),
      Surgery.Topology.InFixedHamiltonIveyRegion (K.toHistory.stageMetric (K.toHistory.activeStage t) t)
        (a₀ + t) x)
    (y : (K.toHistory.stageAt σ).Carrier) {Rn L Lc : ℝ} (hR : 0 < Rn)
    (hgood : ∀ (v : Icc (0 : ℝ) K.toHistory.horizon) (hav : aSeed ≤ v) (hvs : v ≤ σ),
      (σ : ℝ) - L ^ 2 / Rn ≤ (v : ℝ) →
      ∀ z : (K.toHistory.stageAt v).Carrier,
        riemannianEDistOf (K.toHistory.stageMetric (K.toHistory.activeStage v) v)
            (seedTrace.point (K.toHistory.activeStage v) (K.toHistory.activeStage_mono hav)
              (K.toHistory.activeStage_mono (hvs.trans hsT))) z ≤
          riemannianEDistOf (K.toHistory.stageMetric (K.toHistory.activeStage σ) σ)
              (seedTrace.point (K.toHistory.activeStage σ) (K.toHistory.activeStage_mono has)
                (K.toHistory.activeStage_mono hsT)) y +
            ENNReal.ofReal (L / Real.sqrt Rn) →
        Cg * Rn ≤ metricScalarAt (K.toHistory.stageMetric (K.toHistory.activeStage v) v) z →
        K.toHistory.HasSpatialCanonicalTimeControl eps C1' C2' Ctime' v z)
    {Dw Dc Tc θ Λ C qthr : ℝ} (hDc : 0 ≤ Dc) (hθ : 0 ≤ θ) (hDcL : L / 4 + Dc ≤ Lc / 2)
    (hTL : Tc + θ ≤ L ^ 2) (haS : (aSeed : ℝ) ≤ (σ : ℝ) - (Tc + θ) / Rn)
    (hlate : 1 ≤ Rn * ((σ : ℝ) - (Tc + θ) / Rn))
    (hΛ : 0 < Λ) (hCgΛ : Cg ≤ Λ) (hbud : (Ctime' : ℝ) * Λ * θ ≤ 1 / 2) (hC1 : 1 ≤ C)
    (hΛC : 6 * Λ ≤ C) (hρC : 2 * Λ ≤ localPropagationRadius C2' ^ 2 * C)
    (hRr : 2500 * max 1 (2 * Real.sqrt 3 * (C / 2 + max C (2 * Real.exp 4))) ≤ Rn * r ^ 2)
    (hL : 2 + 16 * Real.sqrt (max 1 (2 * Real.sqrt 3 * (C / 2 + max C (2 * Real.exp 4)))) * θ ≤ Lc)
    (hρL : Lc + 2 * (localPropagationRadius C2' / Real.sqrt (2 * Λ)) ≤ L)
    (hdl : ∀ x ∈ riemannianBallOf (K.toHistory.stageMetric (K.toHistory.activeStage σ) σ) y
        (Dw / Real.sqrt Rn),
      ∀ (v : Icc (0 : ℝ) K.toHistory.horizon) (hav : aSeed ≤ v) (hvs : v ≤ σ),
        (σ : ℝ) - Tc / Rn ≤ v →
      ∀ tr : Surgery.Topology.BackwardPointTrace K.toHistory (K.toHistory.activeStage v)
          (K.toHistory.activeStage σ) (K.toHistory.activeStage_mono hvs) x,
        riemannianEDistOf (K.toHistory.stageMetric (K.toHistory.activeStage v) v)
            (seedTrace.point (K.toHistory.activeStage v) (K.toHistory.activeStage_mono hav)
              (K.toHistory.activeStage_mono (hvs.trans hsT)))
            (tr.point (K.toHistory.activeStage v) le_rfl (K.toHistory.activeStage_mono hvs)) ≤
          riemannianEDistOf (K.toHistory.stageMetric (K.toHistory.activeStage σ) σ)
              (seedTrace.point (K.toHistory.activeStage σ) (K.toHistory.activeStage_mono has)
                (K.toHistory.activeStage_mono hsT)) y +
            ENNReal.ofReal (L / 4 / Real.sqrt Rn))
    (O : ∀ j' : Fin K.eventCount, (K.stage j'.castSucc).Carrier)
    (hO : ∀ (j' : Fin K.eventCount) (h1 : K.toHistory.activeStage aSeed ≤ j'.castSucc)
      (h2 : j'.castSucc ≤ K.toHistory.activeStage Tn), O j' = seedTrace.point j'.castSucc h1 h2)
    (hbase : WindowSeedBase Dw Dc Tc θ Rn Λ qthr K σ y O
      (riemannianEDistOf (K.toHistory.stageMetric (K.toHistory.activeStage σ) σ)
          (seedTrace.point (K.toHistory.activeStage σ) (K.toHistory.activeStage_mono has)
            (K.toHistory.activeStage_mono hsT)) y + ENNReal.ofReal (L / Real.sqrt Rn))) :
    PickedCenterWindowSeed Dw Dc Tc θ Rn qthr K σ y O
      (riemannianEDistOf (K.toHistory.stageMetric (K.toHistory.activeStage σ) σ)
          (seedTrace.point (K.toHistory.activeStage σ) (K.toHistory.activeStage_mono has)
            (K.toHistory.activeStage_mono hsT)) y + ENNReal.ofReal (L / Real.sqrt Rn)) := by
  intro j' v hv1 hv2 hvT hvσ x₁ hx₁ hjσ tr x hx v' hv' hwin hq
  rcases le_or_gt (v - θ / max Rn ((K.toHistory.event j').incoming.flow.scalar v x / Λ)) v' with
    h | h
  · exact pickedCenterWindowSeed_twoScale hC2 K haT hsT has hsmall hclock seedTrace ha₀
      hpin y hR hgood hDc hθ hDcL hTL haS hlate hΛ hCgΛ hbud hC1 hΛC hρC hRr hL hρL hdl O hO j' v
      hv1 hv2 hvT hvσ x₁ hx₁ hjσ tr x hx v' hv' h
  · exact hbase j' v hv1 hv2 hvT hvσ x₁ hx₁ hjσ tr x hx v' hv' hwin h hq

end BaseContract

section FirstFailure

theorem windowSeedBase_of_firstFailure {eps C1' C2' : ℝ} {Ctime' : ℝ≥0} {Cg : ℝ}
    (hC2 : 0 ≤ C2') (K : Surgery.Topology.RetainedCoreHistory.{u})
    {Tn aSeed σ : Icc (0 : ℝ) K.toHistory.horizon} (haT : aSeed ≤ Tn) (hsT : σ ≤ Tn)
    (has : aSeed ≤ σ) {pT : (K.toHistory.stageAt Tn).Carrier} {r : ℝ}
    (hsmall : DifferentialGeometry.RicciFlow.LongTime.hasSmallParabolicCurvature K.toHistory Tn pT r)
    (hclock : (aSeed : ℝ) = (Tn : ℝ) - r ^ 2)
    (seedTrace : Surgery.Topology.BackwardPointTrace K.toHistory (K.toHistory.activeStage aSeed)
      (K.toHistory.activeStage Tn) (K.toHistory.activeStage_mono haT) pT)
    {a₀ : ℝ} (ha₀ : 0 ≤ a₀)
    (hpin : ∀ (t : Icc (0 : ℝ) K.toHistory.horizon) (x : (K.toHistory.stageAt t).Carrier),
      Surgery.Topology.InFixedHamiltonIveyRegion (K.toHistory.stageMetric (K.toHistory.activeStage t) t)
        (a₀ + t) x)
    (y : (K.toHistory.stageAt σ).Carrier) {Rn L Lc : ℝ} (hR : 0 < Rn)
    (hgood : ∀ (v : Icc (0 : ℝ) K.toHistory.horizon) (hav : aSeed ≤ v) (hvs : v ≤ σ),
      (σ : ℝ) - L ^ 2 / Rn ≤ (v : ℝ) →
      ∀ z : (K.toHistory.stageAt v).Carrier,
        riemannianEDistOf (K.toHistory.stageMetric (K.toHistory.activeStage v) v)
            (seedTrace.point (K.toHistory.activeStage v) (K.toHistory.activeStage_mono hav)
              (K.toHistory.activeStage_mono (hvs.trans hsT))) z ≤
          riemannianEDistOf (K.toHistory.stageMetric (K.toHistory.activeStage σ) σ)
              (seedTrace.point (K.toHistory.activeStage σ) (K.toHistory.activeStage_mono has)
                (K.toHistory.activeStage_mono hsT)) y +
            ENNReal.ofReal (L / Real.sqrt Rn) →
        Cg * Rn ≤ metricScalarAt (K.toHistory.stageMetric (K.toHistory.activeStage v) v) z →
        K.toHistory.HasSpatialCanonicalTimeControl eps C1' C2' Ctime' v z)
    {Dw Dc Tc θ Λ ΛL C qthr : ℝ} (hDc : 0 ≤ Dc) (hθ : 0 ≤ θ) (hDcL : L / 4 + Dc ≤ Lc / 2)
    (hTL : Tc + θ ≤ L ^ 2) (haS : (aSeed : ℝ) ≤ (σ : ℝ) - (Tc + θ) / Rn)
    (hlate : 1 ≤ Rn * ((σ : ℝ) - (Tc + θ) / Rn)) (hΛ : 0 < Λ)
    (hΛL : 0 < ΛL) (hCgΛL : Cg ≤ ΛL) (hC1 : 1 ≤ C)
    (hΛC : 6 * ΛL ≤ C) (hρC : 2 * ΛL ≤ localPropagationRadius C2' ^ 2 * C)
    (hRr : 2500 * max 1 (2 * Real.sqrt 3 * (C / 2 + max C (2 * Real.exp 4))) ≤ Rn * r ^ 2)
    (hL : 2 + 16 * Real.sqrt (max 1 (2 * Real.sqrt 3 * (C / 2 + max C (2 * Real.exp 4)))) * θ ≤ Lc)
    (hρL : Lc + 2 * (localPropagationRadius C2' / Real.sqrt (2 * ΛL)) ≤ L)
    (hdl : ∀ x ∈ riemannianBallOf (K.toHistory.stageMetric (K.toHistory.activeStage σ) σ) y
        (Dw / Real.sqrt Rn),
      ∀ (v : Icc (0 : ℝ) K.toHistory.horizon) (hav : aSeed ≤ v) (hvs : v ≤ σ),
        (σ : ℝ) - Tc / Rn ≤ v →
      ∀ tr : Surgery.Topology.BackwardPointTrace K.toHistory (K.toHistory.activeStage v)
          (K.toHistory.activeStage σ) (K.toHistory.activeStage_mono hvs) x,
        riemannianEDistOf (K.toHistory.stageMetric (K.toHistory.activeStage v) v)
            (seedTrace.point (K.toHistory.activeStage v) (K.toHistory.activeStage_mono hav)
              (K.toHistory.activeStage_mono (hvs.trans hsT)))
            (tr.point (K.toHistory.activeStage v) le_rfl (K.toHistory.activeStage_mono hvs)) ≤
          riemannianEDistOf (K.toHistory.stageMetric (K.toHistory.activeStage σ) σ)
              (seedTrace.point (K.toHistory.activeStage σ) (K.toHistory.activeStage_mono has)
                (K.toHistory.activeStage_mono hsT)) y +
            ENNReal.ofReal (L / 4 / Real.sqrt Rn))
    (O : ∀ j' : Fin K.eventCount, (K.stage j'.castSucc).Carrier)
    (hO : ∀ (j' : Fin K.eventCount) (h1 : K.toHistory.activeStage aSeed ≤ j'.castSucc)
      (h2 : j'.castSucc ≤ K.toHistory.activeStage Tn), O j' = seedTrace.point j'.castSucc h1 h2)
    (hceil : ∀ (j' : Fin K.eventCount) (v : ℝ), K.time j'.castSucc < v → v < K.time j'.succ →
      (σ : ℝ) - Tc / Rn ≤ v → v ≤ σ →
    ∀ x₁ ∈ riemannianBallOf (K.toHistory.stageMetric (K.toHistory.activeStage σ) σ) y
        (Dw / Real.sqrt Rn),
    ∀ (hjσ : j'.castSucc ≤ K.toHistory.activeStage σ)
      (tr : Surgery.Topology.BackwardPointTrace K.toHistory j'.castSucc (K.toHistory.activeStage σ) hjσ x₁),
    ∀ x ∈ riemannianBallOf ((K.toHistory.event j').incoming.flow.metric v)
        (tr.point j'.castSucc le_rfl hjσ) (Dc / Real.sqrt Rn),
      Λ * Rn < (K.toHistory.event j').incoming.flow.scalar v x →
      ∀ s : ℝ, v - θ / Rn ≤ s → s ≤ v → K.time j'.castSucc < s →
      (∀ s' ∈ Icc s v,
        riemannianEDistOf ((K.toHistory.event j').incoming.flow.metric s') (O j') x ≤
          riemannianEDistOf (K.toHistory.stageMetric (K.toHistory.activeStage σ) σ)
          (seedTrace.point (K.toHistory.activeStage σ) (K.toHistory.activeStage_mono has)
            (K.toHistory.activeStage_mono hsT)) y + ENNReal.ofReal (Lc / Real.sqrt Rn)) →
      (K.toHistory.event j').incoming.flow.scalar s x ≤ ΛL * Rn) :
    WindowSeedBase Dw Dc Tc θ Rn Λ qthr K σ y O
      (riemannianEDistOf (K.toHistory.stageMetric (K.toHistory.activeStage σ) σ)
          (seedTrace.point (K.toHistory.activeStage σ) (K.toHistory.activeStage_mono has)
            (K.toHistory.activeStage_mono hsT)) y + ENNReal.ofReal (L / Real.sqrt Rn)) := by
  intro j' v hv1 hv2 hvT hvσ x₁ hx₁ hjσ tr x hx v' hv' hwin hlt _hq
  have hsR : 0 < Real.sqrt Rn := Real.sqrt_pos.2 hR
  have := localPropagationRadius_pos hC2
  have hLc0 : 0 ≤ Lc := by
    have : 0 ≤ 16 * Real.sqrt (max 1 (2 * Real.sqrt 3 * (C / 2 + max C (2 * Real.exp 4)))) *
        θ := by positivity
    linarith
  have hL0 : 0 ≤ L := by
    have h1 : 0 ≤ 2 * (localPropagationRadius C2' / Real.sqrt (2 * ΛL)) := by positivity
    linarith
  have hLcL : Lc / Real.sqrt Rn ≤ L / Real.sqrt Rn := by
    have : 0 ≤ 2 * (localPropagationRadius C2' / Real.sqrt (2 * ΛL)) := by positivity
    exact div_le_div_of_nonneg_right (by linarith) hsR.le
  have hhigh : Λ * Rn < (K.toHistory.event j').incoming.flow.scalar v x := by
    have hq : Rn < max Rn ((K.toHistory.event j').incoming.flow.scalar v x / Λ) := by
      by_contra hne
      have heq : max Rn ((K.toHistory.event j').incoming.flow.scalar v x / Λ) = Rn :=
        le_antisymm (not_lt.mp hne) (le_max_left _ _)
      rw [heq] at hlt
      linarith
    rcases lt_max_iff.mp hq with h | h
    · exact absurd h (lt_irrefl _)
    · rw [lt_div_iff₀ hΛ] at h
      linarith
  have : (Tc + θ) / Rn = Tc / Rn + θ / Rn := add_div _ _ _
  have : (Tc + θ) / Rn ≤ L ^ 2 / Rn := div_le_div_of_nonneg_right hTL hR.le
  have haS' : (aSeed : ℝ) ≤ (σ : ℝ) - Tc / Rn := by
    have : 0 ≤ θ / Rn := div_nonneg hθ hR.le
    linarith
  have hvh : v ≤ K.toHistory.horizon := hvσ.trans σ.2.2
  let vI : Icc (0 : ℝ) K.toHistory.horizon :=
    ⟨v, (K.toHistory.time_nonneg _).trans hv1.le, hvh⟩
  have hact : K.toHistory.activeStage vI = j'.castSucc :=
    K.activeStage_eq_castSucc j' vI hv1 hv2
  have havI : aSeed ≤ vI := by
    change (aSeed : ℝ) ≤ v
    linarith
  have h1 : K.toHistory.activeStage aSeed ≤ j'.castSucc :=
    hact ▸ K.toHistory.activeStage_mono havI
  have h2 : j'.castSucc ≤ K.toHistory.activeStage Tn :=
    hjσ.trans (K.toHistory.activeStage_mono hsT)
  have hxG0 := seedDist_slice K haT hsT has seedTrace y hR hL0 hDc
    hdl haS' j' v hv1 hv2 hvT hvσ x₁ hx₁ hjσ tr x hx h1 h2
  have hxG : riemannianEDistOf ((K.toHistory.event j').incoming.flow.metric v)
      (seedTrace.point j'.castSucc h1 h2) x ≤
        riemannianEDistOf (K.toHistory.stageMetric (K.toHistory.activeStage σ) σ)
          (seedTrace.point (K.toHistory.activeStage σ) (K.toHistory.activeStage_mono has)
            (K.toHistory.activeStage_mono hsT)) y + ENNReal.ofReal (Lc / 2 / Real.sqrt Rn) :=
    hxG0.trans (add_le_add le_rfl (ENNReal.ofReal_le_ofReal
      (div_le_div_of_nonneg_right hDcL hsR.le)))
  have hL' : 2 * max 1 0 +
      16 * Real.sqrt (max 1 (2 * Real.sqrt 3 * (C / 2 + max C (2 * Real.exp 4)))) *
        max θ 0 ≤ Lc := by
    rw [max_eq_left zero_le_one, max_eq_left hθ]
    linarith
  have hxx : x ∈ riemannianBallOf ((K.toHistory.event j').incoming.flow.metric v) x
      (1 / Real.sqrt Rn) := by
    change riemannianEDistOf _ x x < ENNReal.ofReal _
    rw [riemannianEDistOf_self]
    exact ENNReal.ofReal_pos.mpr (by positivity)
  have hQτ : 1 ≤ Rn * v' := by
    have : (σ : ℝ) - (Tc + θ) / Rn ≤ v' := by linarith
    exact hlate.trans (mul_le_mul_of_nonneg_left this hR.le)
  have hCgL : Cg * Rn ≤ ΛL * Rn := mul_le_mul_of_nonneg_right hCgΛL hR.le
  have hbud0 : (Ctime' : ℝ) * ΛL * 0 ≤ 1 / 2 := by
    rw [mul_zero]
    norm_num
  set dσ := riemannianEDistOf (K.toHistory.stageMetric (K.toHistory.activeStage σ) σ)
          (seedTrace.point (K.toHistory.activeStage σ) (K.toHistory.activeStage_mono has)
            (K.toHistory.activeStage_mono hsT)) y with hdσdef
  rcases eq_or_ne dσ ⊤ with hT | hT
  · rw [hT, top_add]
    exact le_top
  have hdσ : dσ = ENNReal.ofReal dσ.toReal := (ENNReal.ofReal_toReal hT).symm
  have hcl := K.toHistory.seed_closure_firstExit_stopped haT hsmall hclock seedTrace ha₀
    hpin j' h1 h2 x x hdσ ENNReal.toReal_nonneg hR le_rfl hC1 hRr hL' hxG hxx hwin hv'.2.le
    hv'.1 hv2 (by linarith) (hvσ.trans hsT) hQτ
    (fun s hs1 hsv hs0 hG z hz => by
      have hG' : ∀ s' ∈ Icc s v,
          riemannianEDistOf ((K.toHistory.event j').incoming.flow.metric s') (O j') x ≤
            dσ + ENNReal.ofReal (Lc / Real.sqrt Rn) := by
        intro s' hs'
        rw [hO j' h1 h2]
        exact (hG s' hs').le
      have hxs := hceil j' v hv1 hv2 hvT hvσ x₁ hx₁ hjσ tr x hx hhigh s hs1 hsv hs0 hG'
      exact windowScal_of_pickedTop_local (v := s) (β := 0) hC2 K.toHistory haT hsT has
        seedTrace y hR hgood j' h1 h2 (hsv.trans_lt hv2) hR le_rfl hΛL hCgL hbud0 hΛC hρC hρL
        hLc0 (hsv.trans hvσ) x hxs s (by rw [zero_div, sub_zero]) le_rfl hs0 (by linarith)
        (by linarith) (fun r hr => (hG r ⟨hr.1, hr.2.trans hsv⟩).le) z hz)
  rw [hO j' h1 h2]
  exact hcl.trans (add_le_add le_rfl (ENNReal.ofReal_le_ofReal hLcL))

theorem pickedCenterWindowSeed_of_firstFailure {eps C1' C2' : ℝ} {Ctime' : ℝ≥0} {Cg : ℝ}
    (hC2 : 0 ≤ C2') (K : Surgery.Topology.RetainedCoreHistory.{u})
    {Tn aSeed σ : Icc (0 : ℝ) K.toHistory.horizon} (haT : aSeed ≤ Tn) (hsT : σ ≤ Tn)
    (has : aSeed ≤ σ) {pT : (K.toHistory.stageAt Tn).Carrier} {r : ℝ}
    (hsmall : DifferentialGeometry.RicciFlow.LongTime.hasSmallParabolicCurvature K.toHistory Tn pT r)
    (hclock : (aSeed : ℝ) = (Tn : ℝ) - r ^ 2)
    (seedTrace : Surgery.Topology.BackwardPointTrace K.toHistory (K.toHistory.activeStage aSeed)
      (K.toHistory.activeStage Tn) (K.toHistory.activeStage_mono haT) pT)
    {a₀ : ℝ} (ha₀ : 0 ≤ a₀)
    (hpin : ∀ (t : Icc (0 : ℝ) K.toHistory.horizon) (x : (K.toHistory.stageAt t).Carrier),
      Surgery.Topology.InFixedHamiltonIveyRegion (K.toHistory.stageMetric (K.toHistory.activeStage t) t)
        (a₀ + t) x)
    (y : (K.toHistory.stageAt σ).Carrier) {Rn L Lc : ℝ} (hR : 0 < Rn)
    (hgood : ∀ (v : Icc (0 : ℝ) K.toHistory.horizon) (hav : aSeed ≤ v) (hvs : v ≤ σ),
      (σ : ℝ) - L ^ 2 / Rn ≤ (v : ℝ) →
      ∀ z : (K.toHistory.stageAt v).Carrier,
        riemannianEDistOf (K.toHistory.stageMetric (K.toHistory.activeStage v) v)
            (seedTrace.point (K.toHistory.activeStage v) (K.toHistory.activeStage_mono hav)
              (K.toHistory.activeStage_mono (hvs.trans hsT))) z ≤
          riemannianEDistOf (K.toHistory.stageMetric (K.toHistory.activeStage σ) σ)
              (seedTrace.point (K.toHistory.activeStage σ) (K.toHistory.activeStage_mono has)
                (K.toHistory.activeStage_mono hsT)) y +
            ENNReal.ofReal (L / Real.sqrt Rn) →
        Cg * Rn ≤ metricScalarAt (K.toHistory.stageMetric (K.toHistory.activeStage v) v) z →
        K.toHistory.HasSpatialCanonicalTimeControl eps C1' C2' Ctime' v z)
    {Dw Dc Tc θ Λ C ΛL CL qthr : ℝ} (hDc : 0 ≤ Dc) (hθ : 0 ≤ θ) (hDcL : L / 4 + Dc ≤ Lc / 2)
    (hTL : Tc + θ ≤ L ^ 2) (haS : (aSeed : ℝ) ≤ (σ : ℝ) - (Tc + θ) / Rn)
    (hlate : 1 ≤ Rn * ((σ : ℝ) - (Tc + θ) / Rn))
    (hΛ : 0 < Λ) (hCgΛ : Cg ≤ Λ) (hbud : (Ctime' : ℝ) * Λ * θ ≤ 1 / 2) (hC1 : 1 ≤ C)
    (hΛC : 6 * Λ ≤ C) (hρC : 2 * Λ ≤ localPropagationRadius C2' ^ 2 * C)
    (hRr : 2500 * max 1 (2 * Real.sqrt 3 * (C / 2 + max C (2 * Real.exp 4))) ≤ Rn * r ^ 2)
    (hL : 2 + 16 * Real.sqrt (max 1 (2 * Real.sqrt 3 * (C / 2 + max C (2 * Real.exp 4)))) * θ ≤ Lc)
    (hρL : Lc + 2 * (localPropagationRadius C2' / Real.sqrt (2 * Λ)) ≤ L)
    (hΛL : 0 < ΛL) (hCgΛL : Cg ≤ ΛL) (hC1L : 1 ≤ CL)
    (hΛCL : 6 * ΛL ≤ CL) (hρCL : 2 * ΛL ≤ localPropagationRadius C2' ^ 2 * CL)
    (hRrL : 2500 * max 1 (2 * Real.sqrt 3 * (CL / 2 + max CL (2 * Real.exp 4))) ≤ Rn * r ^ 2)
    (hLL : 2 + 16 * Real.sqrt (max 1 (2 * Real.sqrt 3 * (CL / 2 + max CL (2 * Real.exp 4)))) *
      θ ≤ Lc)
    (hρLL : Lc + 2 * (localPropagationRadius C2' / Real.sqrt (2 * ΛL)) ≤ L)
    (hdl : ∀ x ∈ riemannianBallOf (K.toHistory.stageMetric (K.toHistory.activeStage σ) σ) y
        (Dw / Real.sqrt Rn),
      ∀ (v : Icc (0 : ℝ) K.toHistory.horizon) (hav : aSeed ≤ v) (hvs : v ≤ σ),
        (σ : ℝ) - Tc / Rn ≤ v →
      ∀ tr : Surgery.Topology.BackwardPointTrace K.toHistory (K.toHistory.activeStage v)
          (K.toHistory.activeStage σ) (K.toHistory.activeStage_mono hvs) x,
        riemannianEDistOf (K.toHistory.stageMetric (K.toHistory.activeStage v) v)
            (seedTrace.point (K.toHistory.activeStage v) (K.toHistory.activeStage_mono hav)
              (K.toHistory.activeStage_mono (hvs.trans hsT)))
            (tr.point (K.toHistory.activeStage v) le_rfl (K.toHistory.activeStage_mono hvs)) ≤
          riemannianEDistOf (K.toHistory.stageMetric (K.toHistory.activeStage σ) σ)
              (seedTrace.point (K.toHistory.activeStage σ) (K.toHistory.activeStage_mono has)
                (K.toHistory.activeStage_mono hsT)) y +
            ENNReal.ofReal (L / 4 / Real.sqrt Rn))
    (O : ∀ j' : Fin K.eventCount, (K.stage j'.castSucc).Carrier)
    (hO : ∀ (j' : Fin K.eventCount) (h1 : K.toHistory.activeStage aSeed ≤ j'.castSucc)
      (h2 : j'.castSucc ≤ K.toHistory.activeStage Tn), O j' = seedTrace.point j'.castSucc h1 h2)
    (hceil : ∀ (j' : Fin K.eventCount) (v : ℝ), K.time j'.castSucc < v → v < K.time j'.succ →
      (σ : ℝ) - Tc / Rn ≤ v → v ≤ σ →
    ∀ x₁ ∈ riemannianBallOf (K.toHistory.stageMetric (K.toHistory.activeStage σ) σ) y
        (Dw / Real.sqrt Rn),
    ∀ (hjσ : j'.castSucc ≤ K.toHistory.activeStage σ)
      (tr : Surgery.Topology.BackwardPointTrace K.toHistory j'.castSucc (K.toHistory.activeStage σ) hjσ x₁),
    ∀ x ∈ riemannianBallOf ((K.toHistory.event j').incoming.flow.metric v)
        (tr.point j'.castSucc le_rfl hjσ) (Dc / Real.sqrt Rn),
      Λ * Rn < (K.toHistory.event j').incoming.flow.scalar v x →
      ∀ s : ℝ, v - θ / Rn ≤ s → s ≤ v → K.time j'.castSucc < s →
      (∀ s' ∈ Icc s v,
        riemannianEDistOf ((K.toHistory.event j').incoming.flow.metric s') (O j') x ≤
          riemannianEDistOf (K.toHistory.stageMetric (K.toHistory.activeStage σ) σ)
          (seedTrace.point (K.toHistory.activeStage σ) (K.toHistory.activeStage_mono has)
            (K.toHistory.activeStage_mono hsT)) y + ENNReal.ofReal (Lc / Real.sqrt Rn)) →
      (K.toHistory.event j').incoming.flow.scalar s x ≤ ΛL * Rn) :
    PickedCenterWindowSeed Dw Dc Tc θ Rn qthr K σ y O
      (riemannianEDistOf (K.toHistory.stageMetric (K.toHistory.activeStage σ) σ)
          (seedTrace.point (K.toHistory.activeStage σ) (K.toHistory.activeStage_mono has)
            (K.toHistory.activeStage_mono hsT)) y + ENNReal.ofReal (L / Real.sqrt Rn)) :=
  pickedCenterWindowSeed_of_base hC2 K haT hsT has hsmall hclock seedTrace ha₀ hpin y hR
    hgood hDc hθ hDcL hTL haS hlate hΛ hCgΛ hbud hC1 hΛC hρC hRr hL hρL hdl O hO
    (windowSeedBase_of_firstFailure hC2 K haT hsT has hsmall hclock seedTrace ha₀ hpin y hR
      hgood hDc hθ hDcL hTL haS hlate hΛ hΛL hCgΛL hC1L hΛCL hρCL hRrL hLL hρLL hdl O hO hceil)

end FirstFailure

section GuardForm

theorem pickedCenterWindowSeed_of_scalar_ceiling {eps C1' C2' : ℝ} {Ctime' : ℝ≥0} {Cg : ℝ}
    (hC2 : 0 ≤ C2') (K : Surgery.Topology.RetainedCoreHistory.{u})
    {Tn aSeed σ : Icc (0 : ℝ) K.toHistory.horizon} (haT : aSeed ≤ Tn) (hsT : σ ≤ Tn)
    (has : aSeed ≤ σ) {pT : (K.toHistory.stageAt Tn).Carrier} {r : ℝ}
    (hsmall : DifferentialGeometry.RicciFlow.LongTime.hasSmallParabolicCurvature K.toHistory Tn pT r)
    (hclock : (aSeed : ℝ) = (Tn : ℝ) - r ^ 2)
    (seedTrace : Surgery.Topology.BackwardPointTrace K.toHistory (K.toHistory.activeStage aSeed)
      (K.toHistory.activeStage Tn) (K.toHistory.activeStage_mono haT) pT)
    {a₀ : ℝ} (ha₀ : 0 ≤ a₀)
    (hpin : ∀ (t : Icc (0 : ℝ) K.toHistory.horizon) (x : (K.toHistory.stageAt t).Carrier),
      Surgery.Topology.InFixedHamiltonIveyRegion (K.toHistory.stageMetric (K.toHistory.activeStage t) t)
        (a₀ + t) x)
    (y : (K.toHistory.stageAt σ).Carrier) {Rn L Lc : ℝ} (hR : 0 < Rn)
    (hgood : ∀ (v : Icc (0 : ℝ) K.toHistory.horizon) (hav : aSeed ≤ v) (hvs : v ≤ σ),
      (σ : ℝ) - L ^ 2 / Rn ≤ (v : ℝ) →
      ∀ z : (K.toHistory.stageAt v).Carrier,
        riemannianEDistOf (K.toHistory.stageMetric (K.toHistory.activeStage v) v)
            (seedTrace.point (K.toHistory.activeStage v) (K.toHistory.activeStage_mono hav)
              (K.toHistory.activeStage_mono (hvs.trans hsT))) z ≤
          riemannianEDistOf (K.toHistory.stageMetric (K.toHistory.activeStage σ) σ)
              (seedTrace.point (K.toHistory.activeStage σ) (K.toHistory.activeStage_mono has)
                (K.toHistory.activeStage_mono hsT)) y +
            ENNReal.ofReal (L / Real.sqrt Rn) →
        Cg * Rn ≤ metricScalarAt (K.toHistory.stageMetric (K.toHistory.activeStage v) v) z →
        K.toHistory.HasSpatialCanonicalTimeControl eps C1' C2' Ctime' v z)
    {Dw Dc Tc θ Λ C : ℝ} (hDc : 0 ≤ Dc) (hθ : 0 ≤ θ) (hDcL : L / 4 + Dc ≤ Lc / 2)
    (hTL : Tc + θ ≤ L ^ 2) (haS : (aSeed : ℝ) ≤ (σ : ℝ) - (Tc + θ) / Rn)
    (hlate : 1 ≤ Rn * ((σ : ℝ) - (Tc + θ) / Rn))
    (hΛ : 0 < Λ) (hCgΛ : Cg ≤ Λ) (hbud : (Ctime' : ℝ) * Λ * θ ≤ 1 / 2)
    (hθ2 : 1 ≤ 2 * (Ctime' : ℝ) * Λ * θ) (hC1 : 1 ≤ C)
    (hΛC : 6 * Λ ≤ C) (hρC : 2 * Λ ≤ localPropagationRadius C2' ^ 2 * C)
    (hRr : 2500 * max 1 (2 * Real.sqrt 3 * (C / 2 + max C (2 * Real.exp 4))) ≤ Rn * r ^ 2)
    (hL : 2 + 16 * Real.sqrt (max 1 (2 * Real.sqrt 3 * (C / 2 + max C (2 * Real.exp 4)))) * θ ≤ Lc)
    (hρL : Lc + 2 * (localPropagationRadius C2' / Real.sqrt (2 * Λ)) ≤ L)
    (hdl : ∀ x ∈ riemannianBallOf (K.toHistory.stageMetric (K.toHistory.activeStage σ) σ) y
        (Dw / Real.sqrt Rn),
      ∀ (v : Icc (0 : ℝ) K.toHistory.horizon) (hav : aSeed ≤ v) (hvs : v ≤ σ),
        (σ : ℝ) - Tc / Rn ≤ v →
      ∀ tr : Surgery.Topology.BackwardPointTrace K.toHistory (K.toHistory.activeStage v)
          (K.toHistory.activeStage σ) (K.toHistory.activeStage_mono hvs) x,
        riemannianEDistOf (K.toHistory.stageMetric (K.toHistory.activeStage v) v)
            (seedTrace.point (K.toHistory.activeStage v) (K.toHistory.activeStage_mono hav)
              (K.toHistory.activeStage_mono (hvs.trans hsT)))
            (tr.point (K.toHistory.activeStage v) le_rfl (K.toHistory.activeStage_mono hvs)) ≤
          riemannianEDistOf (K.toHistory.stageMetric (K.toHistory.activeStage σ) σ)
              (seedTrace.point (K.toHistory.activeStage σ) (K.toHistory.activeStage_mono has)
                (K.toHistory.activeStage_mono hsT)) y +
            ENNReal.ofReal (L / 4 / Real.sqrt Rn))
    (O : ∀ j' : Fin K.eventCount, (K.stage j'.castSucc).Carrier)
    (hO : ∀ (j' : Fin K.eventCount) (h1 : K.toHistory.activeStage aSeed ≤ j'.castSucc)
      (h2 : j'.castSucc ≤ K.toHistory.activeStage Tn), O j' = seedTrace.point j'.castSucc h1 h2) :
    ∀ (j' : Fin K.eventCount) (v : ℝ), K.time j'.castSucc < v → v < K.time j'.succ →
      (σ : ℝ) - Tc / Rn ≤ v → v ≤ σ →
    ∀ x₁ ∈ riemannianBallOf (K.toHistory.stageMetric (K.toHistory.activeStage σ) σ) y
        (Dw / Real.sqrt Rn),
    ∀ (hjσ : j'.castSucc ≤ K.toHistory.activeStage σ)
      (tr : Surgery.Topology.BackwardPointTrace K.toHistory j'.castSucc (K.toHistory.activeStage σ) hjσ x₁),
    ∀ x ∈ riemannianBallOf ((K.toHistory.event j').incoming.flow.metric v)
        (tr.point j'.castSucc le_rfl hjσ) (Dc / Real.sqrt Rn),
    ∀ q : ℝ, Λ * Rn ≤ q →
    ∀ v' ∈ Ioo (K.time j'.castSucc) v,
      2 * (Ctime' : ℝ) * max ((K.toHistory.event j').incoming.flow.scalar v x) q * (v - v') ≤ 1 →
      riemannianEDistOf ((K.toHistory.event j').incoming.flow.metric v') (O j') x ≤
        riemannianEDistOf (K.toHistory.stageMetric (K.toHistory.activeStage σ) σ)
            (seedTrace.point (K.toHistory.activeStage σ) (K.toHistory.activeStage_mono has)
              (K.toHistory.activeStage_mono hsT)) y +
          ENNReal.ofReal (L / Real.sqrt Rn) := by
  intro j' v hv1 hv2 hvT hvσ x₁ hx₁ hjσ tr x hx q hq v' hv' hg
  set M := max ((K.toHistory.event j').incoming.flow.scalar v x) q with hMdef
  have hqM : q ≤ M := le_max_right _ _
  have hM : 0 < M := ((mul_pos hΛ hR).trans_le hq).trans_le hqM
  refine pickedCenterWindowSeed_ceilCyl hC2 K haT hsT has hsmall hclock seedTrace ha₀ hpin
    y hR hgood hDc hθ hDcL hTL haS hlate hΛ hCgΛ hbud hC1 hΛC hρC hRr hL hρL hdl O hO j' v hv1 hv2
    hvT hvσ x₁ hx₁ hjσ tr x hx M (hq.trans hqM) (le_max_left _ _) v' hv' ?_
  have : 0 < (Ctime' : ℝ) := by
    rcases (Ctime'.coe_nonneg).lt_or_eq with h | h
    · exact h
    · rw [← h] at hθ2
      norm_num at hθ2
  have : 0 ≤ v - v' := by linarith [hv'.2]
  have : M * (v - v') ≤ θ * Λ := by
    have h2 : 2 * (Ctime' : ℝ) * (M * (v - v')) ≤ 2 * (Ctime' : ℝ) * (θ * Λ) := by
      have := hg.trans hθ2
      linarith
    exact le_of_mul_le_mul_left h2 (by positivity)
  have : v - v' ≤ θ * Λ / M := by
    rw [le_div_iff₀ hM]
    linarith
  linarith

end GuardForm

section Footprint

theorem pickedCenterFootprint_twoScale {eps C1' C2' : ℝ} {Ctime' : ℝ≥0} {Cg : ℝ}
    (hC2 : 0 ≤ C2') (K : Surgery.Topology.RetainedCoreHistory.{u})
    {Tn aSeed σ : Icc (0 : ℝ) K.toHistory.horizon} (haT : aSeed ≤ Tn) (hsT : σ ≤ Tn)
    (has : aSeed ≤ σ) {pT : (K.toHistory.stageAt Tn).Carrier} {r : ℝ}
    (hsmall : DifferentialGeometry.RicciFlow.LongTime.hasSmallParabolicCurvature K.toHistory Tn pT r)
    (hclock : (aSeed : ℝ) = (Tn : ℝ) - r ^ 2)
    (seedTrace : Surgery.Topology.BackwardPointTrace K.toHistory (K.toHistory.activeStage aSeed)
      (K.toHistory.activeStage Tn) (K.toHistory.activeStage_mono haT) pT)
    {a₀ : ℝ} (ha₀ : 0 ≤ a₀)
    (hpin : ∀ (t : Icc (0 : ℝ) K.toHistory.horizon) (x : (K.toHistory.stageAt t).Carrier),
      Surgery.Topology.InFixedHamiltonIveyRegion (K.toHistory.stageMetric (K.toHistory.activeStage t) t)
        (a₀ + t) x)
    (y : (K.toHistory.stageAt σ).Carrier) {Rn L Lc : ℝ} (hR : 0 < Rn)
    (hgood : ∀ (v : Icc (0 : ℝ) K.toHistory.horizon) (hav : aSeed ≤ v) (hvs : v ≤ σ),
      (σ : ℝ) - L ^ 2 / Rn ≤ (v : ℝ) →
      ∀ z : (K.toHistory.stageAt v).Carrier,
        riemannianEDistOf (K.toHistory.stageMetric (K.toHistory.activeStage v) v)
            (seedTrace.point (K.toHistory.activeStage v) (K.toHistory.activeStage_mono hav)
              (K.toHistory.activeStage_mono (hvs.trans hsT))) z ≤
          riemannianEDistOf (K.toHistory.stageMetric (K.toHistory.activeStage σ) σ)
              (seedTrace.point (K.toHistory.activeStage σ) (K.toHistory.activeStage_mono has)
                (K.toHistory.activeStage_mono hsT)) y +
            ENNReal.ofReal (L / Real.sqrt Rn) →
        Cg * Rn ≤ metricScalarAt (K.toHistory.stageMetric (K.toHistory.activeStage v) v) z →
        K.toHistory.HasSpatialCanonicalTimeControl eps C1' C2' Ctime' v z)
    {Dw Dc Tc θ Λ C A : ℝ} (hDc : 0 ≤ Dc) (hθ : 0 ≤ θ) (hDcL : L / 4 + Dc ≤ Lc / 2)
    (hTL : Tc + θ ≤ L ^ 2) (haS : (aSeed : ℝ) ≤ (σ : ℝ) - (Tc + θ) / Rn)
    (hlate : 1 ≤ Rn * ((σ : ℝ) - (Tc + θ) / Rn))
    (hΛ : 0 < Λ) (hCgΛ : Cg ≤ Λ) (hbud : (Ctime' : ℝ) * Λ * θ ≤ 1 / 2) (hC1 : 1 ≤ C)
    (hΛC : 6 * Λ ≤ C) (hρC : 2 * Λ ≤ localPropagationRadius C2' ^ 2 * C)
    (hRr : 2500 * max 1 (2 * Real.sqrt 3 * (C / 2 + max C (2 * Real.exp 4))) ≤ Rn * r ^ 2)
    (hL : 2 + 16 * Real.sqrt (max 1 (2 * Real.sqrt 3 * (C / 2 + max C (2 * Real.exp 4)))) * θ ≤ Lc)
    (hρL : Lc + 2 * (localPropagationRadius C2' / Real.sqrt (2 * Λ)) ≤ L)
    (hdl : ∀ x ∈ riemannianBallOf (K.toHistory.stageMetric (K.toHistory.activeStage σ) σ) y
        (Dw / Real.sqrt Rn),
      ∀ (v : Icc (0 : ℝ) K.toHistory.horizon) (hav : aSeed ≤ v) (hvs : v ≤ σ),
        (σ : ℝ) - Tc / Rn ≤ v →
      ∀ tr : Surgery.Topology.BackwardPointTrace K.toHistory (K.toHistory.activeStage v)
          (K.toHistory.activeStage σ) (K.toHistory.activeStage_mono hvs) x,
        riemannianEDistOf (K.toHistory.stageMetric (K.toHistory.activeStage v) v)
            (seedTrace.point (K.toHistory.activeStage v) (K.toHistory.activeStage_mono hav)
              (K.toHistory.activeStage_mono (hvs.trans hsT)))
            (tr.point (K.toHistory.activeStage v) le_rfl (K.toHistory.activeStage_mono hvs)) ≤
          riemannianEDistOf (K.toHistory.stageMetric (K.toHistory.activeStage σ) σ)
              (seedTrace.point (K.toHistory.activeStage σ) (K.toHistory.activeStage_mono has)
                (K.toHistory.activeStage_mono hsT)) y +
            ENNReal.ofReal (L / 4 / Real.sqrt Rn))
    (O : ∀ j' : Fin K.eventCount, (K.stage j'.castSucc).Carrier)
    (hO : ∀ (j' : Fin K.eventCount) (h1 : K.toHistory.activeStage aSeed ≤ j'.castSucc)
      (h2 : j'.castSucc ≤ K.toHistory.activeStage Tn), O j' = seedTrace.point j'.castSucc h1 h2)
    (hdσ : riemannianEDistOf (K.toHistory.stageMetric (K.toHistory.activeStage σ) σ)
          (seedTrace.point (K.toHistory.activeStage σ) (K.toHistory.activeStage_mono has)
            (K.toHistory.activeStage_mono hsT)) y +
        ENNReal.ofReal ((L + 1) / Real.sqrt Rn) ≤ ENNReal.ofReal (A * r)) :
    ∀ (j' : Fin K.eventCount) (v : ℝ), K.time j'.castSucc < v → v < K.time j'.succ →
      (σ : ℝ) - Tc / Rn ≤ v → v ≤ σ →
    ∀ x₁ ∈ riemannianBallOf (K.toHistory.stageMetric (K.toHistory.activeStage σ) σ) y
        (Dw / Real.sqrt Rn),
    ∀ (hjσ : j'.castSucc ≤ K.toHistory.activeStage σ)
      (tr : Surgery.Topology.BackwardPointTrace K.toHistory j'.castSucc (K.toHistory.activeStage σ) hjσ x₁),
    ∀ x ∈ riemannianBallOf ((K.toHistory.event j').incoming.flow.metric v)
        (tr.point j'.castSucc le_rfl hjσ) (Dc / Real.sqrt Rn),
    ∀ v' ∈ Ioo (K.time j'.castSucc) v,
      v - θ / max Rn ((K.toHistory.event j').incoming.flow.scalar v x / Λ) ≤ v' →
      riemannianEDistOf ((K.toHistory.event j').incoming.flow.metric v') (O j') x <
        ENNReal.ofReal (A * r) := by
  intro j' v hv1 hv2 hvT hvσ x₁ hx₁ hjσ tr x hx v' hv' hwin
  have h := pickedCenterWindowSeed_twoScale hC2 K haT hsT has hsmall hclock seedTrace ha₀
    hpin y hR hgood hDc hθ hDcL hTL haS hlate hΛ hCgΛ hbud hC1 hΛC hρC hRr hL hρL hdl O hO j' v
    hv1 hv2 hvT hvσ x₁ hx₁ hjσ tr x hx v' hv' hwin
  have hfin : riemannianEDistOf (K.toHistory.stageMetric (K.toHistory.activeStage σ) σ)
          (seedTrace.point (K.toHistory.activeStage σ) (K.toHistory.activeStage_mono has)
            (K.toHistory.activeStage_mono hsT)) y ≠ ⊤ := by
    intro hT
    rw [hT, top_add] at hdσ
    exact ENNReal.ofReal_ne_top (top_le_iff.mp hdσ)
  have hs : 0 < Real.sqrt Rn := Real.sqrt_pos.2 hR
  refine lt_of_le_of_lt h (lt_of_lt_of_le ?_ hdσ)
  refine ENNReal.add_lt_add_left hfin ((ENNReal.ofReal_lt_ofReal_iff (div_pos ?_ hs)).2 ?_)
  · have := localPropagationRadius_pos hC2
    have : 0 ≤ 16 * Real.sqrt (max 1 (2 * Real.sqrt 3 * (C / 2 + max C (2 * Real.exp 4)))) *
        θ := by positivity
    have h1 : 0 ≤ 2 * (localPropagationRadius C2' / Real.sqrt (2 * Λ)) := by positivity
    linarith
  · exact div_lt_div_of_pos_right (by linarith) hs

end Footprint

end DifferentialGeometry.RicciFlow.LongTime
