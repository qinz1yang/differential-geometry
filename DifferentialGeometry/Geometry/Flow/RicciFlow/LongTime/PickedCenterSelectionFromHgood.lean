module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.PickedCenterSelection
import all Mathlib.Geometry.Manifold.LocalDiffeomorph

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Filter Function
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Collapse
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
open scoped Manifold NNReal Topology ContDiff ENNReal

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn (SpatialCanonicalWitness)

section Consumer

variable {K : ℕ → RetainedCoreHistory.{u}}
  {Tn aSeed σ : ∀ n, Icc (0 : ℝ) (K n).toHistory.horizon}
  {haT : ∀ n, aSeed n ≤ Tn n} {hsT : ∀ n, σ n ≤ Tn n} {has : ∀ n, aSeed n ≤ σ n}
  {pT : ∀ n, ((K n).toHistory.stageAt (Tn n)).Carrier}
  {seedTrace : ∀ n, BackwardPointTrace (K n).toHistory ((K n).toHistory.activeStage (aSeed n))
    ((K n).toHistory.activeStage (Tn n)) ((K n).toHistory.activeStage_mono (haT n)) (pT n)}
  {y : ∀ n, ((K n).toHistory.stageAt (σ n)).Carrier} {R L : ℕ → ℝ} {eps C1 C2 : ℝ}
  {Ctime : ℝ≥0} {Cg : ℝ}

theorem eventually_pickedCenterNeighborhood_of_hgood_fresh
    (hgood : ObservedHistory.HgoodCg Cg (fun n => (K n).toHistory) Tn aSeed σ haT hsT has pT
      seedTrace y R L eps C1 C2 Ctime)
    {θ₀ κ : ℝ} (hθ₀ : 0 < θ₀) (hκ : 0 ≤ κ) {Cgrad : ℝ≥0} (hC2 : C2 ≤ (Cgrad : ℝ))
    (hRpos : ∀ n, 0 < R n) (hL : Tendsto L atTop atTop)
    (hwin : ∀ T : ℝ, 0 < T → ∀ᶠ n in atTop, (aSeed n : ℝ) ≤ σ n - T / R n)
    {nr : ℝ → ℝ} {Aκ Tκ : ℝ}
    (O : ∀ n (j' : Fin (K n).eventCount), ((K n).stage j'.castSucc).Carrier)
    (hO : ∀ n (j' : Fin (K n).eventCount)
      (h1 : (K n).toHistory.activeStage (aSeed n) ≤ j'.castSucc)
      (h2 : j'.castSucc ≤ (K n).toHistory.activeStage (Tn n)),
      O n j' = (seedTrace n).point j'.castSucc h1 h2)
    (hWK : ∀ n, KappaSeedWindowFwd nr Aκ κ Tκ (K n).toHistory)
    (ρV r ℓ : ℕ → ℝ) (hTκ : ∀ᶠ n in atTop, Tκ ≤ (Tn n : ℝ))
    (htimeS : ∀ n, 2 * r n ^ 2 < (Tn n : ℝ))
    (hsmallS : ∀ n, DifferentialGeometry.RicciFlow.LongTime.hasSmallParabolicCurvature (K n).toHistory (Tn n) (pT n) (r n))
    (hvolS : ∀ n, ENNReal.ofReal (Aκ⁻¹ * r n ^ 3) ≤ ballVolume ((K n).toHistory.stageMetric
      ((K n).toHistory.activeStage (Tn n)) (Tn n)) (pT n) (r n))
    (hnrS : ∀ n (w : ℝ), (Tn n : ℝ) - r n ^ 2 / 2 ≤ w → w ≤ (Tn n : ℝ) → nr w ≤ r n)
    (hclock : ∀ n, (aSeed n : ℝ) = (Tn n : ℝ) - r n ^ 2)
    (hwinF : ∀ T : ℝ, 0 < T → ∀ᶠ n in atTop, (Tn n : ℝ) - r n ^ 2 / 2 ≤ (σ n : ℝ) - T / R n)
    (hρr : ∀ᶠ n in atTop, ρV n < r n / 100)
    (hdσ : ∀ᶠ n in atTop,
      riemannianEDistOf ((K n).toHistory.stageMetric ((K n).toHistory.activeStage (σ n))
          (σ n))
        ((seedTrace n).point ((K n).toHistory.activeStage (σ n))
          ((K n).toHistory.activeStage_mono (has n))
          ((K n).toHistory.activeStage_mono (hsT n))) (y n) +
        ENNReal.ofReal ((L n + 1) / Real.sqrt (R n)) ≤ ENNReal.ofReal (Aκ * r n))
    (hℓ : ∀ n, 0 < ℓ n) (hℓL : ∀ᶠ n in atTop, 32 * θ₀ ≤ L n * (ℓ n * Real.sqrt (R n)))
    {l : Filter ℕ} (hl : l ≤ atTop) {Dw Dd Rad σ₁ : ℝ} (hσ₁ : σ₁ < 0)
    (hdl : ∀ᶠ n in l,
      ∀ x ∈ riemannianBallOf ((K n).toHistory.stageMetric ((K n).toHistory.activeStage (σ n))
          (σ n)) (y n) (Dw / Real.sqrt (R n)),
        ∀ (v : Icc (0 : ℝ) (K n).toHistory.horizon) (hav : aSeed n ≤ v) (hvs : v ≤ σ n),
          (σ n : ℝ) + σ₁ / R n ≤ v →
        ∀ tr : BackwardPointTrace (K n).toHistory ((K n).toHistory.activeStage v)
            ((K n).toHistory.activeStage (σ n)) ((K n).toHistory.activeStage_mono hvs) x,
          riemannianEDistOf ((K n).toHistory.stageMetric ((K n).toHistory.activeStage v) v)
              ((seedTrace n).point ((K n).toHistory.activeStage v)
                  ((K n).toHistory.activeStage_mono hav)
                ((K n).toHistory.activeStage_mono (hvs.trans (hsT n))))
              (tr.point ((K n).toHistory.activeStage v) le_rfl
                  ((K n).toHistory.activeStage_mono hvs)) ≤
            riemannianEDistOf ((K n).toHistory.stageMetric ((K n).toHistory.activeStage (σ n))
                (σ n))
              ((seedTrace n).point ((K n).toHistory.activeStage (σ n))
                ((K n).toHistory.activeStage_mono (has n))
                ((K n).toHistory.activeStage_mono (hsT n))) (y n) +
              ENNReal.ofReal (L n / 4 / Real.sqrt (R n)))
    (hWS : ∀ᶠ n in l,
      PickedCenterWindowSeed Dw (Dd + Rad) (-σ₁) θ₀ (R n) (Cg * R n) (K n) (σ n) (y n)
        (O n) (riemannianEDistOf ((K n).toHistory.stageMetric ((K n).toHistory.activeStage (σ n))
             (σ n))
           ((seedTrace n).point ((K n).toHistory.activeStage (σ n))
             ((K n).toHistory.activeStage_mono (has n))
             ((K n).toHistory.activeStage_mono (hsT n))) (y n) +
          ENNReal.ofReal (L n / Real.sqrt (R n))))
    (hRic : ∀ᶠ n in l,
      ∀ (j' : Fin (K n).eventCount) (v : ℝ), (K n).time j'.castSucc < v →
        v < (K n).time j'.succ → (σ n : ℝ) - -σ₁ / R n ≤ v → v ≤ σ n →
      ∀ x₁ ∈ riemannianBallOf ((K n).toHistory.stageMetric ((K n).toHistory.activeStage (σ n))
          (σ n)) (y n) (Dw / Real.sqrt (R n)),
      ∀ (hjσ : j'.castSucc ≤ (K n).toHistory.activeStage (σ n))
        (tr : BackwardPointTrace (K n).toHistory j'.castSucc
          ((K n).toHistory.activeStage (σ n)) hjσ x₁),
      ∀ x ∈ riemannianBallOf (((K n).toHistory.event j').incoming.flow.base.metric v)
          (tr.point j'.castSucc le_rfl hjσ) ((Dd + Rad) / Real.sqrt (R n)),
      ∀ (h1 : (K n).toHistory.activeStage (aSeed n) ≤ j'.castSucc)
        (h2 : j'.castSucc ≤ (K n).toHistory.activeStage (Tn n)),
      ∀ t : ℝ, v - θ₀ / R n < t → t < v → (K n).time j'.castSucc < t →
      ∀ (yy : ((K n).stage j'.castSucc).Carrier) (ξ : TangentSpace ThreeModel yy),
        (riemannianEDistOf (((K n).toHistory.event j').incoming.flow.base.metric t)
            ((seedTrace n).point j'.castSucc h1 h2) yy < ENNReal.ofReal (ℓ n) ∨
          riemannianEDistOf (((K n).toHistory.event j').incoming.flow.base.metric t) x yy <
            ENNReal.ofReal (ℓ n)) →
        ricciTensor (((K n).toHistory.event j').incoming.flow.base.metric t) yy ξ ξ ≤
          (3 / (ℓ n) ^ 2) * (((K n).toHistory.event j').incoming.flow.base.metric t).inner yy ξ ξ) :
    ∀ᶠ n in l, PickedCenterNeighborhood Dw (Dd + Rad) (-σ₁) θ₀ (R n) (Cg * R n) (ρV n) κ
      eps C1 C2 Cgrad (K n) (σ n) (y n) := by
  have hT : 0 < -σ₁ + θ₀ := by linarith
  have hLev : ∀ᶠ n in l, max 1 (max (-σ₁ + θ₀) (2 * (Dd + Rad))) ≤ L n :=
    hl (hL.eventually_ge_atTop _)
  filter_upwards [hdl, hWS, hRic, hLev, hl (hwin _ hT), hl hTκ, hl (hwinF _ hT), hl hρr, hl hdσ,
    hl hℓL] with n hdln hWSn hRicn hLn haSn hTκn hwinFn hρn hdσn hℓLn
  rcases le_or_gt (Dd + Rad) 0 with hDc | hDc
  · exact pickedCenterNeighborhood_of_nonpos (K n) (σ n) (y n) hDc
  have hRn := hRpos n
  have hs : 0 < Real.sqrt (R n) := Real.sqrt_pos.2 hRn
  have hℓs : 0 < ℓ n * Real.sqrt (R n) := mul_pos (hℓ n) hs
  have hL1 : 1 ≤ L n := (le_max_left _ _).trans hLn
  have hL2 : -σ₁ + θ₀ ≤ L n := ((le_max_left _ _).trans (le_max_right _ _)).trans hLn
  have hL3 : 2 * (Dd + Rad) ≤ L n := ((le_max_right _ _).trans (le_max_right _ _)).trans hLn
  have h8 : 8 * θ₀ / (ℓ n * Real.sqrt (R n)) ≤ L n / 4 := by
    rw [div_le_iff₀ hℓs]
    nlinarith [hℓLn]
  have hLR : 4 * ((Dd + Rad) + 8 * θ₀ / (ℓ n * Real.sqrt (R n))) ≤ 3 * L n := by linarith
  have hTL : -σ₁ + θ₀ ≤ L n ^ 2 := by nlinarith [hL1, hL2]
  refine pickedCenterNeighborhood_of_hgood_fresh (haT := haT) (hsT := hsT) (has := has)
    hgood n hRn hDc.le hθ₀.le (hℓ n) hLR hTL haSn le_rfl hC2 ?_ (O n) (hO n) hWSn (hWK n) hTκn
    (htimeS n) (hsmallS n) (hvolS n) (hnrS n) (hclock n) hwinFn hρn hκ hdσn hRicn
  intro x hx v hav hvs hv tr
  refine hdln x hx v hav hvs ?_ tr
  rwa [neg_div, sub_neg_eq_add] at hv

theorem forall_strictMono_eventually_pickedCenterNeighborhood_of_hgood_fresh
    (hgood : ObservedHistory.HgoodCg Cg (fun n => (K n).toHistory) Tn aSeed σ haT hsT has pT
      seedTrace y R L eps C1 C2 Ctime)
    {θ₀ κ : ℝ} (hθ₀ : 0 < θ₀) (hκ : 0 ≤ κ) {Cgrad : ℝ≥0} (hC2 : C2 ≤ (Cgrad : ℝ))
    (hRpos : ∀ n, 0 < R n) (hL : Tendsto L atTop atTop)
    (hwin : ∀ T : ℝ, 0 < T → ∀ᶠ n in atTop, (aSeed n : ℝ) ≤ σ n - T / R n)
    {nr : ℝ → ℝ} {Aκ Tκ : ℝ}
    (O : ∀ n (j' : Fin (K n).eventCount), ((K n).stage j'.castSucc).Carrier)
    (hO : ∀ n (j' : Fin (K n).eventCount)
      (h1 : (K n).toHistory.activeStage (aSeed n) ≤ j'.castSucc)
      (h2 : j'.castSucc ≤ (K n).toHistory.activeStage (Tn n)),
      O n j' = (seedTrace n).point j'.castSucc h1 h2)
    (hWK : ∀ n, KappaSeedWindowFwd nr Aκ κ Tκ (K n).toHistory)
    (ρV r ℓ : ℕ → ℝ) (hTκ : ∀ᶠ n in atTop, Tκ ≤ (Tn n : ℝ))
    (htimeS : ∀ n, 2 * r n ^ 2 < (Tn n : ℝ))
    (hsmallS : ∀ n, DifferentialGeometry.RicciFlow.LongTime.hasSmallParabolicCurvature (K n).toHistory (Tn n) (pT n) (r n))
    (hvolS : ∀ n, ENNReal.ofReal (Aκ⁻¹ * r n ^ 3) ≤ ballVolume ((K n).toHistory.stageMetric
      ((K n).toHistory.activeStage (Tn n)) (Tn n)) (pT n) (r n))
    (hnrS : ∀ n (w : ℝ), (Tn n : ℝ) - r n ^ 2 / 2 ≤ w → w ≤ (Tn n : ℝ) → nr w ≤ r n)
    (hclock : ∀ n, (aSeed n : ℝ) = (Tn n : ℝ) - r n ^ 2)
    (hwinF : ∀ T : ℝ, 0 < T → ∀ᶠ n in atTop, (Tn n : ℝ) - r n ^ 2 / 2 ≤ (σ n : ℝ) - T / R n)
    (hρr : ∀ᶠ n in atTop, ρV n < r n / 100)
    (hdσ : ∀ᶠ n in atTop,
      riemannianEDistOf ((K n).toHistory.stageMetric ((K n).toHistory.activeStage (σ n))
          (σ n))
        ((seedTrace n).point ((K n).toHistory.activeStage (σ n))
          ((K n).toHistory.activeStage_mono (has n))
          ((K n).toHistory.activeStage_mono (hsT n))) (y n) +
        ENNReal.ofReal ((L n + 1) / Real.sqrt (R n)) ≤ ENNReal.ofReal (Aκ * r n))
    (hℓ : ∀ n, 0 < ℓ n) (hℓL : ∀ᶠ n in atTop, 32 * θ₀ ≤ L n * (ℓ n * Real.sqrt (R n)))
    (hdistQC : ∀ φ : ℕ → ℕ, StrictMono φ → ∀ D T Kc : ℝ, 0 < D → 0 < T → 0 ≤ Kc →
      (∀ᶠ n in map φ atTop, (K n).toHistory.isTracedRegion (σ n) (y n) (2 * D / Real.sqrt (R n))
        (T / R n) (Kc * R n)) → ∀ᶠ n in map φ atTop,
      ∀ x ∈ riemannianBallOf ((K n).toHistory.stageMetric ((K n).toHistory.activeStage (σ n))
          (σ n)) (y n)
          (D / Real.sqrt (R n)),
      ∀ (v : Icc (0 : ℝ) (K n).toHistory.horizon) (hav : aSeed n ≤ v) (hvs : v ≤ σ n),
        (σ n : ℝ) - T / R n ≤ v →
      ∀ tr : BackwardPointTrace (K n).toHistory ((K n).toHistory.activeStage v)
          ((K n).toHistory.activeStage (σ n))
          ((K n).toHistory.activeStage_mono hvs) x,
        riemannianEDistOf ((K n).toHistory.stageMetric ((K n).toHistory.activeStage v) v)
            ((seedTrace n).point ((K n).toHistory.activeStage v)
                ((K n).toHistory.activeStage_mono hav)
              ((K n).toHistory.activeStage_mono (hvs.trans (hsT n))))
            (tr.point ((K n).toHistory.activeStage v) le_rfl
                ((K n).toHistory.activeStage_mono hvs)) ≤
          riemannianEDistOf ((K n).toHistory.stageMetric ((K n).toHistory.activeStage (σ n)) (σ n))
              ((seedTrace n).point ((K n).toHistory.activeStage (σ n))
                  ((K n).toHistory.activeStage_mono (has n))
                ((K n).toHistory.activeStage_mono (hsT n))) (y n) +
            ENNReal.ofReal (L n / 4 / Real.sqrt (R n)))
    (hWSF : ∀ Rad σ₁ σ₂ : ℝ, σ₁ ≤ σ₂ → σ₂ < 0 → ∀ φ : ℕ → ℕ, StrictMono φ →
      ∀ Dw Dd T Kc : ℝ, 0 < Dw → 0 < Dd → -σ₁ < T → 0 ≤ Kc →
      (∀ᶠ n in map φ atTop, (K n).toHistory.isTracedRegion (σ n) (y n)
        (2 * Dw / Real.sqrt (R n)) (T / R n) (Kc * R n)) → ∀ᶠ n in map φ atTop,
      PickedCenterWindowSeed Dw (Dd + Rad) (-σ₁) θ₀ (R n) (Cg * R n) (K n) (σ n) (y n)
        (O n) (riemannianEDistOf ((K n).toHistory.stageMetric ((K n).toHistory.activeStage (σ n))
             (σ n))
           ((seedTrace n).point ((K n).toHistory.activeStage (σ n))
             ((K n).toHistory.activeStage_mono (has n))
             ((K n).toHistory.activeStage_mono (hsT n))) (y n) +
          ENNReal.ofReal (L n / Real.sqrt (R n))))
    (hRicF : ∀ Rad σ₁ σ₂ : ℝ, σ₁ ≤ σ₂ → σ₂ < 0 → ∀ φ : ℕ → ℕ, StrictMono φ →
      ∀ Dw Dd T Kc : ℝ, 0 < Dw → 0 < Dd → -σ₁ < T → 0 ≤ Kc →
      (∀ᶠ n in map φ atTop, (K n).toHistory.isTracedRegion (σ n) (y n)
        (2 * Dw / Real.sqrt (R n)) (T / R n) (Kc * R n)) → ∀ᶠ n in map φ atTop,
      ∀ (j' : Fin (K n).eventCount) (v : ℝ), (K n).time j'.castSucc < v →
        v < (K n).time j'.succ → (σ n : ℝ) - -σ₁ / R n ≤ v → v ≤ σ n →
      ∀ x₁ ∈ riemannianBallOf ((K n).toHistory.stageMetric ((K n).toHistory.activeStage (σ n))
          (σ n)) (y n) (Dw / Real.sqrt (R n)),
      ∀ (hjσ : j'.castSucc ≤ (K n).toHistory.activeStage (σ n))
        (tr : BackwardPointTrace (K n).toHistory j'.castSucc
          ((K n).toHistory.activeStage (σ n)) hjσ x₁),
      ∀ x ∈ riemannianBallOf (((K n).toHistory.event j').incoming.flow.base.metric v)
          (tr.point j'.castSucc le_rfl hjσ) ((Dd + Rad) / Real.sqrt (R n)),
      ∀ (h1 : (K n).toHistory.activeStage (aSeed n) ≤ j'.castSucc)
        (h2 : j'.castSucc ≤ (K n).toHistory.activeStage (Tn n)),
      ∀ t : ℝ, v - θ₀ / R n < t → t < v → (K n).time j'.castSucc < t →
      ∀ (yy : ((K n).stage j'.castSucc).Carrier) (ξ : TangentSpace ThreeModel yy),
        (riemannianEDistOf (((K n).toHistory.event j').incoming.flow.base.metric t)
            ((seedTrace n).point j'.castSucc h1 h2) yy < ENNReal.ofReal (ℓ n) ∨
          riemannianEDistOf (((K n).toHistory.event j').incoming.flow.base.metric t) x yy <
            ENNReal.ofReal (ℓ n)) →
        ricciTensor (((K n).toHistory.event j').incoming.flow.base.metric t) yy ξ ξ ≤
          (3 / (ℓ n) ^ 2) * (((K n).toHistory.event j').incoming.flow.base.metric t).inner yy ξ ξ) :
    ∀ Rad σ₁ σ₂ : ℝ, σ₁ ≤ σ₂ → σ₂ < 0 → ∀ φ : ℕ → ℕ, StrictMono φ →
      ∀ Dw Dd T Kc : ℝ, 0 < Dw → 0 < Dd → -σ₁ < T → 0 ≤ Kc →
      (∀ᶠ n in map φ atTop, (K n).toHistory.isTracedRegion (σ n) (y n)
        (2 * Dw / Real.sqrt (R n)) (T / R n) (Kc * R n)) → ∀ᶠ n in map φ atTop,
      PickedCenterNeighborhood Dw (Dd + Rad) (-σ₁) θ₀ (R n) (Cg * R n) (ρV n) κ eps C1 C2
        Cgrad (K n) (σ n) (y n) := by
  intro Rad σ₁ σ₂ h12 hσ₂ φ hφ Dw Dd T Kc hDw hDd hT hKc htr
  refine eventually_pickedCenterNeighborhood_of_hgood_fresh hgood hθ₀ hκ hC2 hRpos hL hwin O hO hWK ρV r ℓ hTκ htimeS
    hsmallS hvolS hnrS hclock hwinF hρr hdσ hℓ hℓL hφ.tendsto_atTop (by linarith) ?_
    (hWSF Rad σ₁ σ₂ h12 hσ₂ φ hφ Dw Dd T Kc hDw hDd hT hKc htr)
    (hRicF Rad σ₁ σ₂ h12 hσ₂ φ hφ Dw Dd T Kc hDw hDd hT hKc htr)
  filter_upwards [hdistQC φ hφ Dw T Kc hDw (by linarith) hKc htr] with n hn
  intro x hx v hav hvs hv tr
  refine hn x hx v hav hvs ?_ tr
  have h1 : -T / R n ≤ σ₁ / R n := div_le_div_of_nonneg_right (by linarith) (hRpos n).le
  rw [sub_eq_add_neg, ← neg_div]
  linarith

end Consumer

section Core

theorem ObservedHistory.slice_scalar_bound_lateHamiltonIvey_core_pickedCenter_hgood
    {θ₀ : ℝ} (hθ₀ : 0 < θ₀)
    {ε : ℝ} (hεle : ε ≤ coneAccuracy) {κ C1 C2 : ℝ} (hκ : 0 < κ) {Ctime Cgrad : ℝ≥0}
    {phi : ℝ → ℝ} (hphi : DifferentialGeometry.Analysis.AdmissiblePinchingFunction phi)
    {Cg : ℝ} (hCg : 1 ≤ Cg) {η₃ Lc : ℝ}
    (hη₃ : 0 < η₃) (hLc : 0 < Lc)
    {K : ℕ → RetainedCoreHistory.{u}} {j : ∀ n, Fin (K n).eventCount} {t : ℕ → ℝ}
    (htj : ∀ n, t n < (K n).time (j n).succ)
    {Q T₀ : ℕ → ℝ} {p pF : ℕ → CutoffParameters}
    {recordsK : ∀ n (i : Fin (K n).eventCount), T₀ n ≤ (K n).time i.succ →
      GeometricCutoffRecord (K n).toHistory i (p n)}
    (recordsF : ∀ n i, GeometricCutoffRecord (K n).toHistory i (pF n))
    {a₀ : ℕ → ℝ}
    (hHI : ∀ n x, InFixedHamiltonIveyRegion ((K n).initialMetric 0) (a₀ n) x ∧
      -3 / a₀ n ≤ metricScalarAt ((K n).initialMetric 0) x)
    (hcanK : ∀ n i hi b, ((recordsK n i hi).static b).hasCanonicalWindow)
    (hδF : ∀ n (i : Fin (K n).eventCount), T₀ n ≤ (K n).time i.succ →
      (pF n).delta ((K n).time i.succ) ≤ 1 / ((n : ℝ) + 1))
    (hacc : ∀ n : ℕ, (p n).modelAccuracy ≤ 1 / ((n : ℝ) + 1))
    (hrad : ∀ n : ℕ, (n : ℝ) + 1 ≤ (p n).modelRadius)
    (hord : ∀ n : ℕ, n + 2 ≤ (p n).modelOrder)
    (hscaleK : ∀ (n : ℕ) i hi b, ((n : ℝ) + 1) * max ((n : ℝ) + 1) (Q n) ≤
      ((recordsK n i hi).static b).neck.scale)
    (hbirthA : ∀ᶠ n in atTop, ∀ i hi b,
      1 ≤ a₀ n * ((recordsK n i hi).static b).neck.scale)
    (hpinchK0 : ∀ n (i : Fin (K n).eventCount), Perelman.PhiAlmostNonnegative
      ((K n).toHistory.event i).incoming.flow
      (Ico ((K n).time i.castSucc) ((K n).time i.succ) ∩ Ici (T₀ n)) phi)
    (hslabK : ∀ n, (K n).EventSlabsDerivative Ctime (Q n) (Fin.last (K n).eventCount))
    (σ : ∀ n, Icc (0 : ℝ) (K n).toHistory.horizon) (y : ∀ n, ((K n).toHistory.stageAt
        (σ n)).Carrier)
    (R : ℕ → ℝ) (hσ : ∀ n, (σ n : ℝ) = t n) (hRpos : ∀ n, 0 < R n)
    (hqR : ∀ n : ℕ, max ((n : ℝ) + 1) (Q n) ≤ R n)
    (hT₀ : ∀ B : ℝ, ∀ᶠ n in atTop, T₀ n ≤ (σ n : ℝ) - B / R n)
    (Tn aSeed : ∀ n, Icc (0 : ℝ) (K n).toHistory.horizon) (haT : ∀ n, aSeed n ≤ Tn n)
    (hsT : ∀ n, σ n ≤ Tn n) (has : ∀ n, aSeed n ≤ σ n)
    (pT : ∀ n, ((K n).toHistory.stageAt (Tn n)).Carrier)
    (seedTrace : ∀ n, BackwardPointTrace (K n).toHistory ((K n).toHistory.activeStage (aSeed n))
      ((K n).toHistory.activeStage (Tn n)) ((K n).toHistory.activeStage_mono (haT n)) (pT n))
    (L : ℕ → ℝ) (hL : Tendsto L atTop atTop)
    (hwin : ∀ T : ℝ, 0 < T → ∀ᶠ n in atTop, (aSeed n : ℝ) ≤ σ n - T / R n)
    (ρV : ℕ → ℝ) (hρV : Tendsto (fun n => ρV n * Real.sqrt (R n)) atTop atTop)
    {Ctg : ℝ≥0}
    (hgood : Topology.ObservedHistory.HgoodCg Cg (fun n => (K n).toHistory) Tn aSeed σ haT hsT has pT
      seedTrace y R L ε C1 C2 Ctg)
    (hC2 : C2 ≤ (Cgrad : ℝ)) {nr : ℝ → ℝ} {Aκ Tκ : ℝ}
    (O : ∀ n (j' : Fin (K n).eventCount), ((K n).stage j'.castSucc).Carrier)
    (hO : ∀ n (j' : Fin (K n).eventCount)
      (h1 : (K n).toHistory.activeStage (aSeed n) ≤ j'.castSucc)
      (h2 : j'.castSucc ≤ (K n).toHistory.activeStage (Tn n)),
      O n j' = (seedTrace n).point j'.castSucc h1 h2)
    (hWK : ∀ n, KappaSeedWindowFwd nr Aκ κ Tκ (K n).toHistory)
    (r ℓ : ℕ → ℝ) (hTκ : ∀ᶠ n in atTop, Tκ ≤ (Tn n : ℝ))
    (htimeS : ∀ n, 2 * r n ^ 2 < (Tn n : ℝ))
    (hsmallS : ∀ n, DifferentialGeometry.RicciFlow.LongTime.hasSmallParabolicCurvature (K n).toHistory (Tn n) (pT n) (r n))
    (hvolS : ∀ n, ENNReal.ofReal (Aκ⁻¹ * r n ^ 3) ≤ ballVolume ((K n).toHistory.stageMetric
      ((K n).toHistory.activeStage (Tn n)) (Tn n)) (pT n) (r n))
    (hnrS : ∀ n (w : ℝ), (Tn n : ℝ) - r n ^ 2 / 2 ≤ w → w ≤ (Tn n : ℝ) → nr w ≤ r n)
    (hclock : ∀ n, (aSeed n : ℝ) = (Tn n : ℝ) - r n ^ 2)
    (hwinF : ∀ T : ℝ, 0 < T → ∀ᶠ n in atTop, (Tn n : ℝ) - r n ^ 2 / 2 ≤ (σ n : ℝ) - T / R n)
    (hρr : ∀ᶠ n in atTop, ρV n < r n / 100)
    (hdσ : ∀ᶠ n in atTop,
      riemannianEDistOf ((K n).toHistory.stageMetric ((K n).toHistory.activeStage (σ n))
          (σ n))
        ((seedTrace n).point ((K n).toHistory.activeStage (σ n))
          ((K n).toHistory.activeStage_mono (has n))
          ((K n).toHistory.activeStage_mono (hsT n))) (y n) +
        ENNReal.ofReal ((L n + 1) / Real.sqrt (R n)) ≤ ENNReal.ofReal (Aκ * r n))
    (hℓ : ∀ n, 0 < ℓ n) (hℓL : ∀ᶠ n in atTop, 32 * θ₀ ≤ L n * (ℓ n * Real.sqrt (R n))) :
    ∀ A Dd : ℝ, 1 ≤ A → 0 < Dd → ∃ QB Dcap D₂ Rad : ℝ, 0 ≤ QB ∧
      Dcap + 1 + (2 * Dd * Lc * Real.sqrt (2 * A) + 1) ≤ D₂ ∧
      ∀ l : Filter ℕ, l ≤ atTop → ∀ σ₁ σ₂ : ℝ, σ₁ ≤ σ₂ → σ₂ < 0 → ∀ Dw : ℝ, 0 < Dw →
      (∀ᶠ n in l,
      ∀ x ∈ riemannianBallOf ((K n).toHistory.stageMetric ((K n).toHistory.activeStage (σ n))
          (σ n)) (y n)
          (Dw / Real.sqrt (R n)),
      ∀ (v : Icc (0 : ℝ) (K n).toHistory.horizon) (hav : aSeed n ≤ v) (hvs : v ≤ σ n),
        (σ n : ℝ) + σ₁ / R n ≤ v →
      ∀ tr : BackwardPointTrace (K n).toHistory ((K n).toHistory.activeStage v)
          ((K n).toHistory.activeStage (σ n))
          ((K n).toHistory.activeStage_mono hvs) x,
        riemannianEDistOf ((K n).toHistory.stageMetric ((K n).toHistory.activeStage v) v)
            ((seedTrace n).point ((K n).toHistory.activeStage v)
                ((K n).toHistory.activeStage_mono hav)
              ((K n).toHistory.activeStage_mono (hvs.trans (hsT n))))
            (tr.point ((K n).toHistory.activeStage v) le_rfl
                ((K n).toHistory.activeStage_mono hvs)) ≤
          riemannianEDistOf ((K n).toHistory.stageMetric ((K n).toHistory.activeStage (σ n)) (σ n))
              ((seedTrace n).point ((K n).toHistory.activeStage (σ n))
                  ((K n).toHistory.activeStage_mono (has n))
                ((K n).toHistory.activeStage_mono (hsT n))) (y n) +
            ENNReal.ofReal (L n / 4 / Real.sqrt (R n))) →
      (∀ᶠ n in l,
      PickedCenterWindowSeed Dw (Dd + Rad) (-σ₁) θ₀ (R n) (Cg * R n) (K n) (σ n) (y n)
        (O n) (riemannianEDistOf ((K n).toHistory.stageMetric ((K n).toHistory.activeStage (σ n))
             (σ n))
           ((seedTrace n).point ((K n).toHistory.activeStage (σ n))
             ((K n).toHistory.activeStage_mono (has n))
             ((K n).toHistory.activeStage_mono (hsT n))) (y n) +
          ENNReal.ofReal (L n / Real.sqrt (R n)))) →
      (∀ᶠ n in l,
      ∀ (j' : Fin (K n).eventCount) (v : ℝ), (K n).time j'.castSucc < v →
        v < (K n).time j'.succ → (σ n : ℝ) - -σ₁ / R n ≤ v → v ≤ σ n →
      ∀ x₁ ∈ riemannianBallOf ((K n).toHistory.stageMetric ((K n).toHistory.activeStage (σ n))
          (σ n)) (y n) (Dw / Real.sqrt (R n)),
      ∀ (hjσ : j'.castSucc ≤ (K n).toHistory.activeStage (σ n))
        (tr : BackwardPointTrace (K n).toHistory j'.castSucc
          ((K n).toHistory.activeStage (σ n)) hjσ x₁),
      ∀ x ∈ riemannianBallOf (((K n).toHistory.event j').incoming.flow.base.metric v)
          (tr.point j'.castSucc le_rfl hjσ) ((Dd + Rad) / Real.sqrt (R n)),
      ∀ (h1 : (K n).toHistory.activeStage (aSeed n) ≤ j'.castSucc)
        (h2 : j'.castSucc ≤ (K n).toHistory.activeStage (Tn n)),
      ∀ t : ℝ, v - θ₀ / R n < t → t < v → (K n).time j'.castSucc < t →
      ∀ (yy : ((K n).stage j'.castSucc).Carrier) (ξ : TangentSpace ThreeModel yy),
        (riemannianEDistOf (((K n).toHistory.event j').incoming.flow.base.metric t)
            ((seedTrace n).point j'.castSucc h1 h2) yy < ENNReal.ofReal (ℓ n) ∨
          riemannianEDistOf (((K n).toHistory.event j').incoming.flow.base.metric t) x yy <
            ENNReal.ofReal (ℓ n)) →
        ricciTensor (((K n).toHistory.event j').incoming.flow.base.metric t) yy ξ ξ ≤
          (3 / (ℓ n) ^ 2) * (((K n).toHistory.event j').incoming.flow.base.metric t).inner yy ξ ξ) →
      ∀ᶠ n in l,
      ∀ x₁ ∈ riemannianBallOf ((K n).toHistory.stageMetric ((K n).toHistory.activeStage (σ n))
          (σ n)) (y n)
          (Dw / Real.sqrt (R n)),
      ∀ (v : Icc (0 : ℝ) (K n).toHistory.horizon) (hvt : v ≤ σ n), (σ n : ℝ) + σ₁ / R n ≤ v →
        (v : ℝ) ≤ σ n + σ₂ / R n → (K n).toHistory.time ((K n).toHistory.activeStage v) < v →
      ∀ tr₁ : BackwardPointTrace (K n).toHistory ((K n).toHistory.activeStage v)
          ((K n).toHistory.activeStage (σ n))
          ((K n).toHistory.activeStage_mono hvt) x₁,
        metricScalarAt ((K n).toHistory.stageMetric ((K n).toHistory.activeStage v) v)
          (tr₁.point ((K n).toHistory.activeStage v) le_rfl ((K n).toHistory.activeStage_mono hvt))
              ≤ A * R n →
        ∃ CWP : ((K n).toHistory.stage ((K n).toHistory.activeStage v)).Carrier → Prop,
          (∀ w, riemannianEDistOf ((K n).toHistory.stageMetric ((K n).toHistory.activeStage v) v)
              (tr₁.point ((K n).toHistory.activeStage v) le_rfl
                  ((K n).toHistory.activeStage_mono hvt)) w <
              ENNReal.ofReal (Dd / Real.sqrt (R n)) → ¬ CWP w →
            R n ≤ metricScalarAt ((K n).toHistory.stageMetric ((K n).toHistory.activeStage v) v)
                w → ∀ x,
            riemannianEDistOf ((K n).toHistory.stageMetric ((K n).toHistory.activeStage v) v) w x <
              ENNReal.ofReal ((2 * Dd * Real.sqrt A + 1) /
                Real.sqrt (metricScalarAt ((K n).toHistory.stageMetric
                    ((K n).toHistory.activeStage v) v) w)) →
            metricScalarAt ((K n).toHistory.stageMetric ((K n).toHistory.activeStage v) v) x ≤
              QB * metricScalarAt ((K n).toHistory.stageMetric ((K n).toHistory.activeStage v) v)
                  w) ∧
          (∀ w, riemannianEDistOf ((K n).toHistory.stageMetric ((K n).toHistory.activeStage v) v)
              (tr₁.point ((K n).toHistory.activeStage v) le_rfl
                  ((K n).toHistory.activeStage_mono hvt)) w <
              ENNReal.ofReal (Dd / Real.sqrt (R n)) → CWP w →
            ∃ (Ξ : standardCapWindow D₂ → ((K n).toHistory.stage
                ((K n).toHistory.activeStage v)).Carrier)
              (hΞ : IsLocalDiffeomorph ThreeModel ThreeModel ∞ Ξ) (z₀ : standardCapWindow D₂),
              Injective Ξ ∧ Ξ z₀ = w ∧ ‖z₀.val‖ < Dcap + 1 ∧
              ∃ (lam : ℝ) (hlam : 0 < lam) (Q : StandardSolution) (τw : ℝ),
                τw ∈ Icc (0 : ℝ) (1 / 2) ∧
                ∀ (u : standardCapWindow D₂) (m : ℕ), m ≤ 2 →
                  metricDerivNorm m (localPullMetric (scaleMetric lam hlam
                      ((K n).toHistory.stageMetric ((K n).toHistory.activeStage v) v)) Ξ hΞ)
                    ((Q.val.metric τw).restrictOpen (standardCapWindow D₂))
                    (Geometry.Neck.StandardCap.metric.restrictOpen (standardCapWindow D₂)) u < η₃) := by
  intro A Dd hA hDd
  obtain ⟨QB, Dcap, D₂, Rad, hQB, hD₂, hcore⟩ :=
    Topology.ObservedHistory.slice_scalar_bound_lateHamiltonIvey_core_pickedCenter (C1 := C1) (C2 := C2) (Cgrad := Cgrad)
      hθ₀ hεle hκ hphi hCg hη₃ hLc htj recordsF hHI hcanK hδF hacc hrad hord hscaleK hbirthA
      hpinchK0 hslabK σ y R hσ hRpos hqR hT₀ Tn aSeed haT hsT has pT seedTrace L hL hwin ρV hρV
      A Dd hA hDd
  refine ⟨QB, Dcap, D₂, Rad, hQB, hD₂, fun l hl σ₁ σ₂ h12 hσ₂ Dw hDw hdl hWS hRic => ?_⟩
  exact hcore l hl σ₁ σ₂ h12 hσ₂ Dw hDw hdl
    (eventually_pickedCenterNeighborhood_of_hgood_fresh hgood hθ₀ hκ.le hC2 hRpos hL hwin O hO hWK ρV r ℓ hTκ
      htimeS hsmallS hvolS hnrS hclock hwinF hρr hdσ hℓ hℓL hl (by linarith) hdl hWS hRic)

theorem ObservedHistory.shallowSliceCurvatureBound_of_hgood_fresh
    {θ₀ : ℝ} (hθ₀ : 0 < θ₀)
    {ε : ℝ} (hεle : ε ≤ coneAccuracy) {κ C1 C2 : ℝ} (hκ : 0 < κ) {Ctime Cgrad : ℝ≥0}
    {phi : ℝ → ℝ} (hphi : DifferentialGeometry.Analysis.AdmissiblePinchingFunction phi)
    {Cg : ℝ} (hCg : 1 ≤ Cg) {η₃ Lc : ℝ}
    (hη₃ : 0 < η₃) (hLc : 0 < Lc)
    {K : ℕ → RetainedCoreHistory.{u}} {j : ∀ n, Fin (K n).eventCount} {t : ℕ → ℝ}
    (htj : ∀ n, t n < (K n).time (j n).succ)
    {Q T₀ : ℕ → ℝ} {p pF : ℕ → CutoffParameters}
    {recordsK : ∀ n (i : Fin (K n).eventCount), T₀ n ≤ (K n).time i.succ →
      GeometricCutoffRecord (K n).toHistory i (p n)}
    (recordsF : ∀ n i, GeometricCutoffRecord (K n).toHistory i (pF n))
    {a₀ : ℕ → ℝ}
    (hHI : ∀ n x, InFixedHamiltonIveyRegion ((K n).initialMetric 0) (a₀ n) x ∧
      -3 / a₀ n ≤ metricScalarAt ((K n).initialMetric 0) x)
    (hcanK : ∀ n i hi b, ((recordsK n i hi).static b).hasCanonicalWindow)
    (hδF : ∀ n (i : Fin (K n).eventCount), T₀ n ≤ (K n).time i.succ →
      (pF n).delta ((K n).time i.succ) ≤ 1 / ((n : ℝ) + 1))
    (hacc : ∀ n : ℕ, (p n).modelAccuracy ≤ 1 / ((n : ℝ) + 1))
    (hrad : ∀ n : ℕ, (n : ℝ) + 1 ≤ (p n).modelRadius)
    (hord : ∀ n : ℕ, n + 2 ≤ (p n).modelOrder)
    (hscaleK : ∀ (n : ℕ) i hi b, ((n : ℝ) + 1) * max ((n : ℝ) + 1) (Q n) ≤
      ((recordsK n i hi).static b).neck.scale)
    (hbirthA : ∀ᶠ n in atTop, ∀ i hi b,
      1 ≤ a₀ n * ((recordsK n i hi).static b).neck.scale)
    (hpinchK0 : ∀ n (i : Fin (K n).eventCount), Perelman.PhiAlmostNonnegative
      ((K n).toHistory.event i).incoming.flow
      (Ico ((K n).time i.castSucc) ((K n).time i.succ) ∩ Ici (T₀ n)) phi)
    (hslabK : ∀ n, (K n).EventSlabsDerivative Ctime (Q n) (Fin.last (K n).eventCount))
    (σ : ∀ n, Icc (0 : ℝ) (K n).toHistory.horizon) (y : ∀ n, ((K n).toHistory.stageAt
        (σ n)).Carrier)
    (R : ℕ → ℝ) (hσ : ∀ n, (σ n : ℝ) = t n) (hRpos : ∀ n, 0 < R n)
    (hqR : ∀ n : ℕ, max ((n : ℝ) + 1) (Q n) ≤ R n)
    (hT₀ : ∀ B : ℝ, ∀ᶠ n in atTop, T₀ n ≤ (σ n : ℝ) - B / R n)
    (Tn aSeed : ∀ n, Icc (0 : ℝ) (K n).toHistory.horizon) (haT : ∀ n, aSeed n ≤ Tn n)
    (hsT : ∀ n, σ n ≤ Tn n) (has : ∀ n, aSeed n ≤ σ n)
    (pT : ∀ n, ((K n).toHistory.stageAt (Tn n)).Carrier)
    (seedTrace : ∀ n, BackwardPointTrace (K n).toHistory ((K n).toHistory.activeStage (aSeed n))
      ((K n).toHistory.activeStage (Tn n)) ((K n).toHistory.activeStage_mono (haT n)) (pT n))
    (L : ℕ → ℝ) (hL : Tendsto L atTop atTop)
    (hwin : ∀ T : ℝ, 0 < T → ∀ᶠ n in atTop, (aSeed n : ℝ) ≤ σ n - T / R n)
    (ρV : ℕ → ℝ) (hρV : Tendsto (fun n => ρV n * Real.sqrt (R n)) atTop atTop)
    (hdistQC : ∀ φ : ℕ → ℕ, StrictMono φ → ∀ D T Kc : ℝ, 0 < D → 0 < T → 0 ≤ Kc →
      (∀ᶠ n in map φ atTop, (K n).toHistory.isTracedRegion (σ n) (y n) (2 * D / Real.sqrt (R n))
        (T / R n) (Kc * R n)) → ∀ᶠ n in map φ atTop,
      ∀ x ∈ riemannianBallOf ((K n).toHistory.stageMetric ((K n).toHistory.activeStage (σ n))
          (σ n)) (y n)
          (D / Real.sqrt (R n)),
      ∀ (v : Icc (0 : ℝ) (K n).toHistory.horizon) (hav : aSeed n ≤ v) (hvs : v ≤ σ n),
        (σ n : ℝ) - T / R n ≤ v →
      ∀ tr : BackwardPointTrace (K n).toHistory ((K n).toHistory.activeStage v)
          ((K n).toHistory.activeStage (σ n))
          ((K n).toHistory.activeStage_mono hvs) x,
        riemannianEDistOf ((K n).toHistory.stageMetric ((K n).toHistory.activeStage v) v)
            ((seedTrace n).point ((K n).toHistory.activeStage v)
                ((K n).toHistory.activeStage_mono hav)
              ((K n).toHistory.activeStage_mono (hvs.trans (hsT n))))
            (tr.point ((K n).toHistory.activeStage v) le_rfl
                ((K n).toHistory.activeStage_mono hvs)) ≤
          riemannianEDistOf ((K n).toHistory.stageMetric ((K n).toHistory.activeStage (σ n)) (σ n))
              ((seedTrace n).point ((K n).toHistory.activeStage (σ n))
                  ((K n).toHistory.activeStage_mono (has n))
                ((K n).toHistory.activeStage_mono (hsT n))) (y n) +
            ENNReal.ofReal (L n / 4 / Real.sqrt (R n)))
    {Ctg : ℝ≥0}
    (hgood : Topology.ObservedHistory.HgoodCg Cg (fun n => (K n).toHistory) Tn aSeed σ haT hsT has pT
      seedTrace y R L ε C1 C2 Ctg)
    (hC2 : C2 ≤ (Cgrad : ℝ)) {nr : ℝ → ℝ} {Aκ Tκ : ℝ}
    (O : ∀ n (j' : Fin (K n).eventCount), ((K n).stage j'.castSucc).Carrier)
    (hO : ∀ n (j' : Fin (K n).eventCount)
      (h1 : (K n).toHistory.activeStage (aSeed n) ≤ j'.castSucc)
      (h2 : j'.castSucc ≤ (K n).toHistory.activeStage (Tn n)),
      O n j' = (seedTrace n).point j'.castSucc h1 h2)
    (hWK : ∀ n, KappaSeedWindowFwd nr Aκ κ Tκ (K n).toHistory)
    (r ℓ : ℕ → ℝ) (hTκ : ∀ᶠ n in atTop, Tκ ≤ (Tn n : ℝ))
    (htimeS : ∀ n, 2 * r n ^ 2 < (Tn n : ℝ))
    (hsmallS : ∀ n, DifferentialGeometry.RicciFlow.LongTime.hasSmallParabolicCurvature (K n).toHistory (Tn n) (pT n) (r n))
    (hvolS : ∀ n, ENNReal.ofReal (Aκ⁻¹ * r n ^ 3) ≤ ballVolume ((K n).toHistory.stageMetric
      ((K n).toHistory.activeStage (Tn n)) (Tn n)) (pT n) (r n))
    (hnrS : ∀ n (w : ℝ), (Tn n : ℝ) - r n ^ 2 / 2 ≤ w → w ≤ (Tn n : ℝ) → nr w ≤ r n)
    (hclock : ∀ n, (aSeed n : ℝ) = (Tn n : ℝ) - r n ^ 2)
    (hwinF : ∀ T : ℝ, 0 < T → ∀ᶠ n in atTop, (Tn n : ℝ) - r n ^ 2 / 2 ≤ (σ n : ℝ) - T / R n)
    (hρr : ∀ᶠ n in atTop, ρV n < r n / 100)
    (hdσ : ∀ᶠ n in atTop,
      riemannianEDistOf ((K n).toHistory.stageMetric ((K n).toHistory.activeStage (σ n))
          (σ n))
        ((seedTrace n).point ((K n).toHistory.activeStage (σ n))
          ((K n).toHistory.activeStage_mono (has n))
          ((K n).toHistory.activeStage_mono (hsT n))) (y n) +
        ENNReal.ofReal ((L n + 1) / Real.sqrt (R n)) ≤ ENNReal.ofReal (Aκ * r n))
    (hℓ : ∀ n, 0 < ℓ n) (hℓL : ∀ᶠ n in atTop, 32 * θ₀ ≤ L n * (ℓ n * Real.sqrt (R n)))
    (hWSF : ∀ Rad σ₁ σ₂ : ℝ, σ₁ ≤ σ₂ → σ₂ < 0 → ∀ φ : ℕ → ℕ, StrictMono φ →
      ∀ Dw Dd T Kc : ℝ, 0 < Dw → 0 < Dd → -σ₁ < T → 0 ≤ Kc →
      (∀ᶠ n in map φ atTop, (K n).toHistory.isTracedRegion (σ n) (y n)
        (2 * Dw / Real.sqrt (R n)) (T / R n) (Kc * R n)) → ∀ᶠ n in map φ atTop,
      PickedCenterWindowSeed Dw (Dd + Rad) (-σ₁) θ₀ (R n) (Cg * R n) (K n) (σ n) (y n)
        (O n) (riemannianEDistOf ((K n).toHistory.stageMetric ((K n).toHistory.activeStage (σ n))
             (σ n))
           ((seedTrace n).point ((K n).toHistory.activeStage (σ n))
             ((K n).toHistory.activeStage_mono (has n))
             ((K n).toHistory.activeStage_mono (hsT n))) (y n) +
          ENNReal.ofReal (L n / Real.sqrt (R n))))
    (hRicF : ∀ Rad σ₁ σ₂ : ℝ, σ₁ ≤ σ₂ → σ₂ < 0 → ∀ φ : ℕ → ℕ, StrictMono φ →
      ∀ Dw Dd T Kc : ℝ, 0 < Dw → 0 < Dd → -σ₁ < T → 0 ≤ Kc →
      (∀ᶠ n in map φ atTop, (K n).toHistory.isTracedRegion (σ n) (y n)
        (2 * Dw / Real.sqrt (R n)) (T / R n) (Kc * R n)) → ∀ᶠ n in map φ atTop,
      ∀ (j' : Fin (K n).eventCount) (v : ℝ), (K n).time j'.castSucc < v →
        v < (K n).time j'.succ → (σ n : ℝ) - -σ₁ / R n ≤ v → v ≤ σ n →
      ∀ x₁ ∈ riemannianBallOf ((K n).toHistory.stageMetric ((K n).toHistory.activeStage (σ n))
          (σ n)) (y n) (Dw / Real.sqrt (R n)),
      ∀ (hjσ : j'.castSucc ≤ (K n).toHistory.activeStage (σ n))
        (tr : BackwardPointTrace (K n).toHistory j'.castSucc
          ((K n).toHistory.activeStage (σ n)) hjσ x₁),
      ∀ x ∈ riemannianBallOf (((K n).toHistory.event j').incoming.flow.base.metric v)
          (tr.point j'.castSucc le_rfl hjσ) ((Dd + Rad) / Real.sqrt (R n)),
      ∀ (h1 : (K n).toHistory.activeStage (aSeed n) ≤ j'.castSucc)
        (h2 : j'.castSucc ≤ (K n).toHistory.activeStage (Tn n)),
      ∀ t : ℝ, v - θ₀ / R n < t → t < v → (K n).time j'.castSucc < t →
      ∀ (yy : ((K n).stage j'.castSucc).Carrier) (ξ : TangentSpace ThreeModel yy),
        (riemannianEDistOf (((K n).toHistory.event j').incoming.flow.base.metric t)
            ((seedTrace n).point j'.castSucc h1 h2) yy < ENNReal.ofReal (ℓ n) ∨
          riemannianEDistOf (((K n).toHistory.event j').incoming.flow.base.metric t) x yy <
            ENNReal.ofReal (ℓ n)) →
        ricciTensor (((K n).toHistory.event j').incoming.flow.base.metric t) yy ξ ξ ≤
          (3 / (ℓ n) ^ 2) * (((K n).toHistory.event j').incoming.flow.base.metric t).inner yy ξ ξ) :
    Topology.ObservedHistory.shallowSliceCurvatureDichotomy η₃ Lc (fun n => (K n).toHistory) σ y R := by
  exact Topology.ObservedHistory.shallowSliceCurvatureBound_of_pickedCenter (C1 := C1) (C2 := C2)
    (Cgrad := Cgrad) hθ₀ hεle hκ hphi hCg hη₃ hLc htj recordsF hHI hcanK hδF hacc hrad hord
    hscaleK hbirthA hpinchK0 hslabK σ y R hσ hRpos hqR hT₀ Tn aSeed haT hsT has pT seedTrace L hL
    hwin ρV hρV hdistQC
    (forall_strictMono_eventually_pickedCenterNeighborhood_of_hgood_fresh hgood hθ₀ hκ.le hC2 hRpos hL hwin O hO hWK ρV r ℓ hTκ htimeS hsmallS
      hvolS hnrS hclock hwinF hρr hdσ hℓ hℓL hdistQC hWSF hRicF)

end Core

end DifferentialGeometry.RicciFlow.Surgery.Topology
