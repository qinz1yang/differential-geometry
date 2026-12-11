module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.DistanceDistortion
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.PickedBallKappaSeed.Defs

public section

set_option autoImplicit false

noncomputable section

open Set Filter Function
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold NNReal Topology ContDiff ENNReal

namespace DifferentialGeometry.RicciFlow.LongTime
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

open DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood (SpatialCanonicalWitness)
open DifferentialGeometry.Topology.ThreeManifold.CapCore (ThreeSpaceModel)

section Footprint

theorem _root_.DifferentialGeometry.RicciFlow.EventData.ObservedHistory.footprint_lt_of_witness {eps C1' C2' : ℝ} {Ctime' : ℝ≥0} {Cg : ℝ}
    (H : EventData.ObservedHistory.{u}) {Tn aSeed σ : Icc (0 : ℝ) H.horizon} (haT : aSeed ≤ Tn)
    (hsT : σ ≤ Tn) (has : aSeed ≤ σ) {pT : (H.stageAt Tn).Carrier}
    {r : ℝ} (hsmall : DifferentialGeometry.RicciFlow.LongTime.hasSmallParabolicCurvature H Tn pT r)
    (hclock : (aSeed : ℝ) = (Tn : ℝ) - r ^ 2)
    (seedTrace : Surgery.Topology.BackwardPointTrace H (H.activeStage aSeed) (H.activeStage Tn)
      (H.activeStage_mono haT) pT)
    {a₀ : ℝ} (ha₀ : 0 ≤ a₀)
    (hpin : ∀ (t : Icc (0 : ℝ) H.horizon) (x : (H.stageAt t).Carrier),
      Surgery.Topology.InFixedHamiltonIveyRegion (H.stageMetric (H.activeStage t) t) (a₀ + t) x)
    (y : (H.stageAt σ).Carrier) {R L Lc A : ℝ} (hR : 0 < R)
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
    (h2 : j.castSucc ≤ H.activeStage Tn) (x : (H.stage j.castSucc).Carrier)
    {τ v M ℓ K Lv : ℝ} (hτ1 : H.time j.castSucc < τ) (hτv : τ ≤ v) (hv2 : v < H.time j.succ)
    (haτ : (aSeed : ℝ) ≤ τ) (hvσ : v ≤ σ) (hLτ : (σ : ℝ) - L ^ 2 / R ≤ τ)
    (hM : 0 < M) (hCgM : Cg * R ≤ M) (hC2 : 1 ≤ C2')
    (hxv : (H.event j).incoming.flow.scalar v x ≤ M)
    (hbud : (Ctime' : ℝ) * M * (v - τ) ≤ 1 / 2)
    (hℓ : 0 < ℓ) (hℓM : ℓ ^ 2 * (2 * C2' * (2 * M)) ≤ 1) (hℓr : ℓ ≤ r / 50)
    (hKℓ : K * ℓ ^ 2 ≤ 1) (hKr : 1 / r ^ 2 ≤ K)
    (hKC : 2 * Real.sqrt 3 * (2 * C2' / 2 + max (2 * C2') (2 * Real.exp 4)) * (2 * M) ≤ K)
    (hMτ : 1 ≤ 2 * M * τ)
    (hLc : Lc / Real.sqrt R + ℓ ≤ L / Real.sqrt R) (hLc0 : 0 ≤ Lc) (hLv0 : 0 ≤ Lv)
    (hdv : riemannianEDistOf ((H.event j).incoming.flow.metric v)
        (seedTrace.point j.castSucc h1 h2) x ≤
      riemannianEDistOf (H.stageMetric (H.activeStage σ) σ)
          (seedTrace.point (H.activeStage σ) (H.activeStage_mono has)
            (H.activeStage_mono hsT)) y + ENNReal.ofReal (Lv / Real.sqrt R))
    (hdrift : Lv / Real.sqrt R + (8 / ℓ) * (v - τ) < Lc / Real.sqrt R)
    (hdσ : riemannianEDistOf (H.stageMetric (H.activeStage σ) σ)
          (seedTrace.point (H.activeStage σ) (H.activeStage_mono has)
            (H.activeStage_mono hsT)) y + ENNReal.ofReal ((L + 1) / Real.sqrt R) ≤
      ENNReal.ofReal (A * r)) :
    ∀ s ∈ Icc τ v, riemannianEDistOf ((H.event j).incoming.flow.metric s)
        (seedTrace.point j.castSucc h1 h2) x < ENNReal.ofReal (A * r) := by
  have hsR : 0 < Real.sqrt R := Real.sqrt_pos.mpr hR
  have hfin : riemannianEDistOf (H.stageMetric (H.activeStage σ) σ)
          (seedTrace.point (H.activeStage σ) (H.activeStage_mono has)
            (H.activeStage_mono hsT)) y ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (le_self_add.trans hdσ)
  have hfp := H.footprint_of_witness haT hsT has hsmall hclock seedTrace ha₀ hpin y hR hgood
    j h1 h2 x hτ1 hτv hv2 haτ hvσ hLτ hM hCgM hC2 hxv hbud hℓ hℓM hℓr hKℓ hKr hKC hMτ hLc hLc0
    hLv0 hdv hdrift hfin
  have hlt : Lc / Real.sqrt R < (L + 1) / Real.sqrt R := by
    rw [div_lt_div_iff_of_pos_right hsR]
    have : Lc / Real.sqrt R ≤ L / Real.sqrt R := by linarith only [hLc, hℓ]
    rw [div_le_div_iff_of_pos_right hsR] at this
    linarith only [this]
  intro s hs
  calc _ ≤ riemannianEDistOf (H.stageMetric (H.activeStage σ) σ)
          (seedTrace.point (H.activeStage σ) (H.activeStage_mono has)
            (H.activeStage_mono hsT)) y + ENNReal.ofReal (Lc / Real.sqrt R) := hfp s hs
    _ < riemannianEDistOf (H.stageMetric (H.activeStage σ) σ)
          (seedTrace.point (H.activeStage σ) (H.activeStage_mono has)
            (H.activeStage_mono hsT)) y + ENNReal.ofReal ((L + 1) / Real.sqrt R) :=
        ENNReal.add_lt_add_left hfin
          ((ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt (div_nonneg hLc0 hsR.le) hlt)).2 hlt)
    _ ≤ ENNReal.ofReal (A * r) := hdσ

end Footprint

section PBKAPPA

theorem pickedBallFootprint_of_witness {eps C1' C2' : ℝ} {Ctime' : ℝ≥0} {Cg : ℝ}
    (K : Surgery.Topology.RetainedCoreHistory.{u}) {Tn aSeed σ : Icc (0 : ℝ) K.toHistory.horizon}
    (haT : aSeed ≤ Tn) (hsT : σ ≤ Tn) (has : aSeed ≤ σ) {pT : (K.toHistory.stageAt Tn).Carrier}
    {r : ℝ} (hsmall : DifferentialGeometry.RicciFlow.LongTime.hasSmallParabolicCurvature K.toHistory Tn pT r)
    (hclock : (aSeed : ℝ) = (Tn : ℝ) - r ^ 2)
    (seedTrace : Surgery.Topology.BackwardPointTrace K.toHistory (K.toHistory.activeStage aSeed)
      (K.toHistory.activeStage Tn) (K.toHistory.activeStage_mono haT) pT)
    {a₀ : ℝ} (ha₀ : 0 ≤ a₀)
    (hpin : ∀ (t : Icc (0 : ℝ) K.toHistory.horizon) (x : (K.toHistory.stageAt t).Carrier),
      Surgery.Topology.InFixedHamiltonIveyRegion (K.toHistory.stageMetric (K.toHistory.activeStage t) t) (a₀ + t) x)
    (y : (K.toHistory.stageAt σ).Carrier) {R L Lc A : ℝ} (hR : 0 < R)
    (hgood : ∀ (v : Icc (0 : ℝ) K.toHistory.horizon) (hav : aSeed ≤ v) (hvs : v ≤ σ),
      (σ : ℝ) - L ^ 2 / R ≤ (v : ℝ) →
      ∀ z : (K.toHistory.stageAt v).Carrier,
        riemannianEDistOf (K.toHistory.stageMetric (K.toHistory.activeStage v) v)
            (seedTrace.point (K.toHistory.activeStage v) (K.toHistory.activeStage_mono hav)
              (K.toHistory.activeStage_mono (hvs.trans hsT))) z ≤
          riemannianEDistOf (K.toHistory.stageMetric (K.toHistory.activeStage σ) σ)
              (seedTrace.point (K.toHistory.activeStage σ) (K.toHistory.activeStage_mono has)
                (K.toHistory.activeStage_mono hsT)) y +
            ENNReal.ofReal (L / Real.sqrt R) →
        Cg * R ≤ metricScalarAt (K.toHistory.stageMetric (K.toHistory.activeStage v) v) z →
        K.toHistory.HasSpatialCanonicalTimeControl eps C1' C2' Ctime' v z)
    (j : Fin K.eventCount) (h1 : K.toHistory.activeStage aSeed ≤ j.castSucc)
    (h2 : j.castSucc ≤ K.toHistory.activeStage Tn) (v : ℝ) (hv2 : v < K.time j.succ)
    (hvσ : v ≤ σ) (w : (K.stage j.castSucc).Carrier) {β Rad Λ ℓ Kc Lw : ℝ}
    (hRq : R ≤ (K.toHistory.event j).incoming.flow.scalar v w) (hΛ : 0 < Λ) (hC2 : 1 ≤ C2')
    (hpick : PickedBallTop Λ Rad K j v w) (hRad0 : 0 ≤ Rad) (hLw0 : 0 ≤ Lw)
    (hw : riemannianEDistOf ((K.toHistory.event j).incoming.flow.metric v)
        (seedTrace.point j.castSucc h1 h2) w ≤
      riemannianEDistOf (K.toHistory.stageMetric (K.toHistory.activeStage σ) σ)
          (seedTrace.point (K.toHistory.activeStage σ) (K.toHistory.activeStage_mono has)
            (K.toHistory.activeStage_mono hsT)) y + ENNReal.ofReal (Lw / Real.sqrt R))
    (hCgM : Cg * R ≤ Λ * (K.toHistory.event j).incoming.flow.scalar v w)
    (hbud : (Ctime' : ℝ) * (Λ * (K.toHistory.event j).incoming.flow.scalar v w) *
      (β / (K.toHistory.event j).incoming.flow.scalar v w) ≤ 1 / 2)
    (hℓ : 0 < ℓ)
    (hℓM : ℓ ^ 2 * (2 * C2' * (2 * (Λ * (K.toHistory.event j).incoming.flow.scalar v w))) ≤ 1)
    (hℓr : ℓ ≤ r / 50) (hKℓ : Kc * ℓ ^ 2 ≤ 1) (hKr : 1 / r ^ 2 ≤ Kc)
    (hKC : 2 * Real.sqrt 3 * (2 * C2' / 2 + max (2 * C2') (2 * Real.exp 4)) *
      (2 * (Λ * (K.toHistory.event j).incoming.flow.scalar v w)) ≤ Kc)
    (hMτ : 1 ≤ 2 * (Λ * (K.toHistory.event j).incoming.flow.scalar v w) *
      (v - β / (K.toHistory.event j).incoming.flow.scalar v w))
    (haβ : (aSeed : ℝ) ≤ v - β / (K.toHistory.event j).incoming.flow.scalar v w)
    (hLβ : (σ : ℝ) - L ^ 2 / R ≤ v - β / (K.toHistory.event j).incoming.flow.scalar v w)
    (hLc : Lc / Real.sqrt R + ℓ ≤ L / Real.sqrt R) (hLc0 : 0 ≤ Lc)
    (hdrift : (Lw + Rad) / Real.sqrt R +
      (8 / ℓ) * (β / (K.toHistory.event j).incoming.flow.scalar v w) < Lc / Real.sqrt R)
    (hdσ : riemannianEDistOf (K.toHistory.stageMetric (K.toHistory.activeStage σ) σ)
          (seedTrace.point (K.toHistory.activeStage σ) (K.toHistory.activeStage_mono has)
            (K.toHistory.activeStage_mono hsT)) y +
        ENNReal.ofReal ((L + 1) / Real.sqrt R) ≤ ENNReal.ofReal (A * r)) :
    PickedBallKappaSeed.PickedBallFootprint β Rad K j v w (seedTrace.point j.castSucc h1 h2)
      (ENNReal.ofReal (A * r)) := by
  set q := (K.toHistory.event j).incoming.flow.scalar v w with hqdef
  intro z hz τ hτ1 hτ2 hτ3
  have hq : 0 < q := hR.trans_le hRq
  have hsR : 0 < Real.sqrt R := Real.sqrt_pos.mpr hR
  have hsq : Real.sqrt R ≤ Real.sqrt q := Real.sqrt_le_sqrt hRq
  have hvτ : v - τ ≤ β / q := by linarith only [hτ1]
  have hRadq : Rad / Real.sqrt q ≤ Rad / Real.sqrt R :=
    div_le_div_of_nonneg_left hRad0 hsR hsq
  have hz' : riemannianEDistOf ((K.toHistory.event j).incoming.flow.metric v) w z <
      ENNReal.ofReal (Rad / Real.sqrt q) := hz
  have hdv : riemannianEDistOf ((K.toHistory.event j).incoming.flow.metric v)
        (seedTrace.point j.castSucc h1 h2) z ≤
      riemannianEDistOf (K.toHistory.stageMetric (K.toHistory.activeStage σ) σ)
          (seedTrace.point (K.toHistory.activeStage σ) (K.toHistory.activeStage_mono has)
            (K.toHistory.activeStage_mono hsT)) y +
        ENNReal.ofReal ((Lw + Rad) / Real.sqrt R) := by
    calc _ ≤ riemannianEDistOf ((K.toHistory.event j).incoming.flow.metric v)
            (seedTrace.point j.castSucc h1 h2) w +
          riemannianEDistOf ((K.toHistory.event j).incoming.flow.metric v) w z :=
          riemannianEDistOf_triangle _ _ _ _
      _ ≤ (riemannianEDistOf (K.toHistory.stageMetric (K.toHistory.activeStage σ) σ)
            (seedTrace.point (K.toHistory.activeStage σ) (K.toHistory.activeStage_mono has)
              (K.toHistory.activeStage_mono hsT)) y + ENNReal.ofReal (Lw / Real.sqrt R)) +
          ENNReal.ofReal (Rad / Real.sqrt R) :=
          add_le_add hw (hz'.le.trans (ENNReal.ofReal_le_ofReal hRadq))
      _ = _ := by
          rw [add_assoc, ← ENNReal.ofReal_add (div_nonneg hLw0 hsR.le)
            (div_nonneg hRad0 hsR.le), add_div]
  have hbud' : (Ctime' : ℝ) * (Λ * q) * (v - τ) ≤ 1 / 2 := by
    have hCM : (0 : ℝ) ≤ Ctime' * (Λ * q) := mul_nonneg Ctime'.coe_nonneg (by positivity)
    exact (mul_le_mul_of_nonneg_left hvτ hCM).trans hbud
  have hMτ' : 1 ≤ 2 * (Λ * q) * τ :=
    hMτ.trans (mul_le_mul_of_nonneg_left hτ1 (by positivity : (0 : ℝ) ≤ 2 * (Λ * q)))
  have hdrift' : (Lw + Rad) / Real.sqrt R + (8 / ℓ) * (v - τ) < Lc / Real.sqrt R := by
    have := mul_le_mul_of_nonneg_left hvτ (div_nonneg (by norm_num : (0 : ℝ) ≤ 8) hℓ.le)
    exact (add_le_add le_rfl this).trans_lt hdrift
  exact K.toHistory.footprint_lt_of_witness haT hsT has hsmall hclock seedTrace ha₀ hpin y
    hR hgood j h1 h2 z hτ3 hτ2 hv2 (haβ.trans hτ1) hvσ (hLβ.trans hτ1) (by positivity) hCgM hC2
    (hpick z hz) hbud' hℓ hℓM hℓr hKℓ hKr hKC hMτ' hLc hLc0 (add_nonneg hLw0 hRad0) hdv hdrift'
    hdσ τ ⟨le_rfl, hτ2⟩

end PBKAPPA

section PICKSEL

theorem four_mul_add_div_sqrt_mul_sqrt_le_three_mul {Dc θ ℓ₀ R L : ℝ} (hR : 0 < R)
    (h : 4 * (Dc + 8 * θ / ℓ₀) ≤ 3 * L) :
    4 * (Dc + 8 * θ / (ℓ₀ / Real.sqrt R * Real.sqrt R)) ≤ 3 * L := by
  have hsR : Real.sqrt R ≠ 0 := (Real.sqrt_pos.mpr hR).ne'
  rwa [div_mul_cancel₀ ℓ₀ hsR]

end PICKSEL

section FOOT4

theorem _root_.DifferentialGeometry.RicciFlow.EventData.ObservedHistory.hdistL_small {eps C1' C2' : ℝ} {Ctime' : ℝ≥0} {Cg : ℝ}
    (H : EventData.ObservedHistory.{u}) {Tn aSeed σ : Icc (0 : ℝ) H.horizon} (haT : aSeed ≤ Tn)
    (hsT : σ ≤ Tn) (has : aSeed ≤ σ) {pT : (H.stageAt Tn).Carrier}
    {r : ℝ} (hsmall : DifferentialGeometry.RicciFlow.LongTime.hasSmallParabolicCurvature H Tn pT r)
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
    (h2 : j.castSucc ≤ H.activeStage Tn) (p' : (H.stage j.castSucc).Carrier)
    {t T ρ Mb ℓ K : ℝ} (ht1 : H.time j.castSucc < t) (ht2 : t < H.time j.succ)
    (haT' : (aSeed : ℝ) ≤ t - T / R) (htσ : t ≤ σ) (hLT : (σ : ℝ) - L ^ 2 / R ≤ t - T / R)
    (hT : 0 ≤ T) (hMb : 0 < Mb) (hCgM : Cg * R ≤ Mb) (hC2 : 1 ≤ C2')
    (hp : (H.event j).incoming.flow.scalar t p' ≤ Mb)
    (hρ : 0 < ρ) (hρM : ρ ^ 2 * (2 * C2' * Mb) ≤ 1)
    (hbud : (Ctime' : ℝ) * (2 * C2' * Mb) * (T / R) ≤ 1 / 2)
    (hℓ : 0 < ℓ) (hℓM : ℓ ^ 2 * (2 * C2' * (2 * (2 * C2' * Mb))) ≤ 1) (hℓr : ℓ ≤ r / 50)
    (hKℓ : K * ℓ ^ 2 ≤ 1) (hKr : 1 / r ^ 2 ≤ K)
    (hKC : 2 * Real.sqrt 3 * (2 * C2' / 2 + max (2 * C2') (2 * Real.exp 4)) *
      (2 * (2 * C2' * Mb)) ≤ K)
    (hMτ : 1 ≤ 2 * (2 * C2' * Mb) * (t - T / R))
    (hLc : Lc / Real.sqrt R + ℓ ≤ L / Real.sqrt R) (hLc0 : 0 ≤ Lc)
    (hdrift : (8 / ℓ) * (T / R) ≤ 1)
    (hp' : riemannianEDistOf ((H.event j).incoming.flow.metric t)
        (seedTrace.point j.castSucc h1 h2) p' + ENNReal.ofReal ρ +
        ENNReal.ofReal ((8 / ℓ) * (T / R)) <
      riemannianEDistOf (H.stageMetric (H.activeStage σ) σ)
          (seedTrace.point (H.activeStage σ) (H.activeStage_mono has)
            (H.activeStage_mono hsT)) y + ENNReal.ofReal (Lc / Real.sqrt R)) :
    ∀ τ : ℝ, t - T / R ≤ τ → τ ≤ t → H.time j.castSucc < τ →
    ∀ z ∈ riemannianBallOf ((H.event j).incoming.flow.metric t) p' ρ,
      riemannianEDistOf ((H.event j).incoming.flow.metric τ)
          (seedTrace.point j.castSucc h1 h2) z ≤
        riemannianEDistOf ((H.event j).incoming.flow.metric t)
          (seedTrace.point j.castSucc h1 h2) z + ENNReal.ofReal 1 := by
  intro τ hτ1 hτ2 hτ3 z hz
  have hsR : 0 < Real.sqrt R := Real.sqrt_pos.mpr hR
  have hTR : 0 ≤ T / R := div_nonneg hT hR.le
  have hM2 : Mb ≤ 2 * C2' * Mb := by nlinarith only [hC2, hMb]
  have hLcL : ENNReal.ofReal (Lc / Real.sqrt R) ≤ ENNReal.ofReal (L / Real.sqrt R) :=
    ENNReal.ofReal_le_ofReal (by linarith only [hLc, hℓ])
  have hGp : riemannianEDistOf ((H.event j).incoming.flow.metric t)
      (seedTrace.point j.castSucc h1 h2) p' + ENNReal.ofReal ρ ≤
      riemannianEDistOf (H.stageMetric (H.activeStage σ) σ)
          (seedTrace.point (H.activeStage σ) (H.activeStage_mono has)
            (H.activeStage_mono hsT)) y + ENNReal.ofReal (L / Real.sqrt R) :=
    (le_self_add.trans hp'.le).trans (add_le_add le_rfl hLcL)
  have hzt : (H.event j).incoming.flow.scalar t z ≤ 2 * C2' * Mb :=
    H.scalar_ball_of_hgood haT hsT has seedTrace y hgood j ht1 ht2
      (haT'.trans (by linarith only [hTR])) htσ (hLT.trans (by linarith only [hTR])) h1 h2 p' hMb hCgM hC2 hp hρ hρM
      hGp z hz
  have hz' : riemannianEDistOf ((H.event j).incoming.flow.metric t) p' z <
      ENNReal.ofReal ρ := hz
  have hd8 : (8 / ℓ) * (t - τ) ≤ (8 / ℓ) * (T / R) :=
    mul_le_mul_of_nonneg_left (by linarith only [hτ1]) (div_nonneg (by norm_num) hℓ.le)
  have hmargin : riemannianEDistOf ((H.event j).incoming.flow.metric t)
        (seedTrace.point j.castSucc h1 h2) z + ENNReal.ofReal ((8 / ℓ) * (t - τ)) <
      riemannianEDistOf (H.stageMetric (H.activeStage σ) σ)
          (seedTrace.point (H.activeStage σ) (H.activeStage_mono has)
            (H.activeStage_mono hsT)) y + ENNReal.ofReal (Lc / Real.sqrt R) := by
    refine lt_of_le_of_lt ?_ hp'
    refine add_le_add ?_ (ENNReal.ofReal_le_ofReal hd8)
    exact (riemannianEDistOf_triangle _ _ p' z).trans (add_le_add le_rfl hz'.le)
  have hbud' : (Ctime' : ℝ) * (2 * C2' * Mb) * (t - τ) ≤ 1 / 2 := by
    have hCM : (0 : ℝ) ≤ Ctime' * (2 * C2' * Mb) :=
      mul_nonneg Ctime'.coe_nonneg (by positivity)
    exact (mul_le_mul_of_nonneg_left (by linarith only [hτ1]) hCM).trans hbud
  have hMτ' : 1 ≤ 2 * (2 * C2' * Mb) * τ :=
    hMτ.trans (mul_le_mul_of_nonneg_left hτ1
      (by positivity : (0 : ℝ) ≤ 2 * (2 * C2' * Mb)))
  have hdist := H.hdistL_of_witness haT hsT has hsmall hclock seedTrace ha₀ hpin y hR hgood
    j h1 h2 z hτ3 hτ2 ht2 (haT'.trans hτ1) htσ (hLT.trans hτ1) (by positivity) (hCgM.trans hM2)
    hC2 hzt hbud' hℓ hℓM hℓr hKℓ hKr hKC hMτ' hLc hLc0 hmargin τ ⟨le_rfl, hτ2⟩
  exact hdist.trans (add_le_add le_rfl (ENNReal.ofReal_le_ofReal (hd8.trans hdrift)))

end FOOT4

end DifferentialGeometry.RicciFlow.LongTime
