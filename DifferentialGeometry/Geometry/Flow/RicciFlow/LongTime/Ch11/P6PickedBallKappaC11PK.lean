import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch11.Dist.SmoothDistortionC11D
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch11.Kappa.KappaFwdNodesC11FR
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch11.P6PickedBallSeedC11PB
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch11.SmallVol.HsmallFwdC11FR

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

section Defs

def KappaSeedWindowFwd_C11PK (nr : ℝ → ℝ) (A κ T : ℝ) (H : ObservedHistory.{u}) : Prop :=
  ∀ (t : Icc (0 : ℝ) H.horizon) (p : (H.stageAt t).Carrier) (r : ℝ),
    T ≤ (t : ℝ) → 2 * r ^ 2 < (t : ℝ) → DifferentialGeometry.RicciFlow.LongTime.hasSmallParabolicCurvature H t p r →
    ENNReal.ofReal (A⁻¹ * r ^ 3) ≤ ballVolume (H.stageMetric (H.activeStage t) t) p r →
    (∀ w : ℝ, (t : ℝ) - r ^ 2 / 2 ≤ w → w ≤ (t : ℝ) → nr w ≤ r) →
    ∀ (aSeed : Icc (0 : ℝ) H.horizon) (haT : aSeed ≤ t), (aSeed : ℝ) = (t : ℝ) - r ^ 2 →
    ∀ seedTrace : BackwardPointTrace H (H.activeStage aSeed) (H.activeStage t)
      (H.activeStage_mono haT) p,
    ∀ (v : Icc (0 : ℝ) H.horizon) (hav : aSeed ≤ v) (hvt : v ≤ t),
      (t : ℝ) - r ^ 2 / 2 ≤ (v : ℝ) →
    ∀ x ∈ riemannianBallOf (H.stageMetric (H.activeStage v) v)
      (seedTrace.point (H.activeStage v) (H.activeStage_mono hav) (H.activeStage_mono hvt))
      (A * r),
    ∀ ρ' : ℝ, 0 ≤ ρ' → ρ' < r / 100 → H.isParabolicallyRmControlledBall v x ρ' →
      ENNReal.ofReal (κ * ρ' ^ 3) ≤ ballVolume (H.stageMetric (H.activeStage v) v) x ρ'

def PickedBallFootprint_C11PK (β Rad : ℝ) (K : RetainedCoreHistory.{u}) (j : Fin K.eventCount)
    (v : ℝ) (w O : (K.stage j.castSucc).Carrier) (D : ℝ≥0∞) : Prop :=
  ∀ z ∈ riemannianBallOf ((K.toHistory.event j).incoming.flow.base.metric v) w
      (Rad / Real.sqrt ((K.toHistory.event j).incoming.flow.scalar v w)),
    ∀ τ : ℝ, v - β / (K.toHistory.event j).incoming.flow.scalar v w ≤ τ → τ ≤ v →
      K.time j.castSucc < τ →
      riemannianEDistOf ((K.toHistory.event j).incoming.flow.base.metric τ) O z < D

def PickedBallEndpointRicci_C11PK (ℓ β Rad : ℝ) (K : RetainedCoreHistory.{u})
    (j : Fin K.eventCount) (v : ℝ) (w O : (K.stage j.castSucc).Carrier) : Prop :=
  ∀ z ∈ riemannianBallOf ((K.toHistory.event j).incoming.flow.base.metric v) w
      (Rad / Real.sqrt ((K.toHistory.event j).incoming.flow.scalar v w)),
    ∀ t : ℝ, v - β / (K.toHistory.event j).incoming.flow.scalar v w < t → t < v →
      K.time j.castSucc < t →
    ∀ (y : (K.stage j.castSucc).Carrier) (ξ : TangentSpace ThreeModel y),
      (riemannianEDistOf ((K.toHistory.event j).incoming.flow.base.metric t) O y <
          ENNReal.ofReal ℓ ∨
        riemannianEDistOf ((K.toHistory.event j).incoming.flow.base.metric t) z y <
          ENNReal.ofReal ℓ) →
      ricciTensor ((K.toHistory.event j).incoming.flow.base.metric t) y ξ ξ ≤
        (3 / ℓ ^ 2) * ((K.toHistory.event j).incoming.flow.base.metric t).inner y ξ ξ

theorem pickedBallFootprint_zero_C11PK (β : ℝ) (K : RetainedCoreHistory.{u})
    (j : Fin K.eventCount) (v : ℝ) (w O : (K.stage j.castSucc).Carrier) (D : ℝ≥0∞) :
    PickedBallFootprint_C11PK β 0 K j v w O D := by
  intro x hx
  simp [riemannianBallOf] at hx

theorem pickedBallEndpointRicci_zero_C11PK (ℓ β : ℝ) (K : RetainedCoreHistory.{u})
    (j : Fin K.eventCount) (v : ℝ) (w O : (K.stage j.castSucc).Carrier) :
    PickedBallEndpointRicci_C11PK ℓ β 0 K j v w O := by
  intro x hx
  simp [riemannianBallOf] at hx

end Defs

section G1

theorem pickedBallKappa_of_fresh_C11PK {nr : ℝ → ℝ} {A κ T : ℝ} (K : RetainedCoreHistory.{u})
    (hW : KappaSeedWindowFwd_C11PK nr A κ T K.toHistory)
    {Tn aSeed : Icc (0 : ℝ) K.toHistory.horizon} (haT : aSeed ≤ Tn)
    {pT : (K.toHistory.stageAt Tn).Carrier} {r : ℝ} (hTn : T ≤ (Tn : ℝ))
    (htime : 2 * r ^ 2 < (Tn : ℝ))
    (hsmall : DifferentialGeometry.RicciFlow.LongTime.hasSmallParabolicCurvature K.toHistory Tn pT r)
    (hvol : ENNReal.ofReal (A⁻¹ * r ^ 3) ≤
      ballVolume (K.toHistory.stageMetric (K.toHistory.activeStage Tn) Tn) pT r)
    (hnr : ∀ w : ℝ, (Tn : ℝ) - r ^ 2 / 2 ≤ w → w ≤ (Tn : ℝ) → nr w ≤ r)
    (hclock : (aSeed : ℝ) = (Tn : ℝ) - r ^ 2)
    (seedTrace : BackwardPointTrace K.toHistory (K.toHistory.activeStage aSeed)
      (K.toHistory.activeStage Tn) (K.toHistory.activeStage_mono haT) pT)
    (j : Fin K.eventCount) (v : ℝ) (w : (K.stage j.castSucc).Carrier) {β Rad ρ : ℝ}
    (ha : (Tn : ℝ) - r ^ 2 / 2 ≤ v - β / (K.toHistory.event j).incoming.flow.scalar v w)
    (ht : v ≤ (Tn : ℝ))
    (h1 : K.toHistory.activeStage aSeed ≤ j.castSucc)
    (h2 : j.castSucc ≤ K.toHistory.activeStage Tn)
    (hfoot : PickedBallFootprint_C11PK β Rad K j v w (seedTrace.point j.castSucc h1 h2)
      (ENNReal.ofReal (A * r)))
    (hρ : ρ < r / 100) (hκ : 0 ≤ κ) :
    PickedBallKappa_C11PB β Rad ρ κ K j v w := by
  intro τ hτ1 hτ2 hτ3 hτ4 z hz zz hzz b hb hbρ hball
  have hr2 := sq_nonneg r
  have hav : aSeed ≤ τ := by
    change (aSeed : ℝ) ≤ (τ : ℝ)
    rw [hclock]
    linarith
  have hvt : τ ≤ Tn := by
    change (τ : ℝ) ≤ (Tn : ℝ)
    linarith
  have hact := K.activeStage_eq_castSucc_C11PB j τ hτ3 hτ4
  have key : ∀ (k : Fin (K.toHistory.eventCount + 1)) (_hk : K.toHistory.activeStage τ = k)
      (h1' : K.toHistory.activeStage aSeed ≤ k) (h2' : k ≤ K.toHistory.activeStage Tn)
      (z' : (K.toHistory.stage k).Carrier), HEq zz z' →
      riemannianEDistOf (K.toHistory.stageMetric k τ) (seedTrace.point k h1' h2') z' <
        ENNReal.ofReal (A * r) →
      zz ∈ riemannianBallOf (K.toHistory.stageMetric (K.toHistory.activeStage τ) τ)
        (seedTrace.point (K.toHistory.activeStage τ) (K.toHistory.activeStage_mono hav)
          (K.toHistory.activeStage_mono hvt)) (A * r) := by
    intro k hk
    subst hk
    intro h1' h2' z' hzz' hd'
    rw [eq_of_heq hzz']
    exact hd'
  have hd' : riemannianEDistOf (K.toHistory.stageMetric j.castSucc τ)
      (seedTrace.point j.castSucc h1 h2) z < ENNReal.ofReal (A * r) := by
    rw [ObservedHistory.stageMetric_castSucc_apply]
    exact hfoot z hz τ hτ1 hτ2 hτ3
  have hx := key j.castSucc hact h1 h2 z hzz hd'
  have h := hW Tn pT r hTn htime hsmall hvol hnr aSeed haT hclock seedTrace τ hav hvt
    (by linarith) zz hx b hb.le (by linarith) hball
  rw [ENNReal.ofReal_mul hκ, ENNReal.ofReal_pow hb.le] at h
  exact h

theorem pickedBallFootprint_of_distortion_C11PK (K : RetainedCoreHistory.{u})
    (j : Fin K.eventCount) {v : ℝ} (hvj : v < K.time j.succ)
    {w O : (K.stage j.castSucc).Carrier} {β Rad ℓ : ℝ} {D₀ D : ℝ≥0∞} (hℓ : 0 < ℓ)
    (hw : riemannianEDistOf ((K.toHistory.event j).incoming.flow.base.metric v) O w ≤ D₀)
    (hRic : PickedBallEndpointRicci_C11PK ℓ β Rad K j v w O)
    (hD : D₀ + ENNReal.ofReal (Rad / Real.sqrt ((K.toHistory.event j).incoming.flow.scalar v w)) +
      ENNReal.ofReal (8 * β / (ℓ * (K.toHistory.event j).incoming.flow.scalar v w)) < D) :
    PickedBallFootprint_C11PK β Rad K j v w O D := by
  intro z hz τ hτ1 hτ2 hτ3
  have hnext : ∀ e : Fin K.toHistory.eventCount, j.castSucc = e.castSucc →
      v < K.toHistory.time e.succ := by
    intro e he
    obtain rfl := Fin.castSucc_injective _ he
    exact hvj
  have hhor : v ≤ K.toHistory.horizon := hvj.le.trans (K.toHistory.time_le_horizon_at _)
  have hRic' : ∀ t ∈ Ioo τ v, ∀ y : (K.toHistory.stage j.castSucc).Carrier,
      ∀ ξ : TangentSpace ThreeModel y,
      (riemannianEDistOf (K.toHistory.stageMetric j.castSucc t) O y < ENNReal.ofReal ℓ ∨
        riemannianEDistOf (K.toHistory.stageMetric j.castSucc t) z y < ENNReal.ofReal ℓ) →
      ricciTensor (K.toHistory.stageMetric j.castSucc t) y ξ ξ ≤
        (3 / ℓ ^ 2) * (K.toHistory.stageMetric j.castSucc t).inner y ξ ξ := by
    intro t ht y ξ hy
    rw [ObservedHistory.stageMetric_castSucc_apply] at hy ⊢
    exact hRic z hz t (lt_of_le_of_lt hτ1 ht.1) ht.2 (lt_trans hτ3 ht.1) y ξ hy
  have hdist := ObservedHistory.smooth_distance_distortion_C11D K.toHistory j.castSucc hℓ hτ2
    hτ3.le hnext hhor O z hRic'
  rw [ObservedHistory.stageMetric_castSucc_apply,
    ObservedHistory.stageMetric_castSucc_apply] at hdist
  have htri : riemannianEDistOf ((K.toHistory.event j).incoming.flow.base.metric v) O z ≤
      D₀ + ENNReal.ofReal (Rad / Real.sqrt ((K.toHistory.event j).incoming.flow.scalar v w)) :=
    (riemannianEDistOf_triangle _ O w z).trans (add_le_add hw hz.le)
  have hlen : ENNReal.ofReal (8 / ℓ * (v - τ)) ≤
      ENNReal.ofReal (8 * β / (ℓ * (K.toHistory.event j).incoming.flow.scalar v w)) := by
    apply ENNReal.ofReal_le_ofReal
    have hvτ : v - τ ≤ β / (K.toHistory.event j).incoming.flow.scalar v w := by linarith
    calc 8 / ℓ * (v - τ) ≤ 8 / ℓ * (β / (K.toHistory.event j).incoming.flow.scalar v w) :=
          mul_le_mul_of_nonneg_left hvτ (by positivity)
      _ = 8 * β / (ℓ * (K.toHistory.event j).incoming.flow.scalar v w) := by ring
  exact lt_of_le_of_lt (hdist.trans (add_le_add htri hlen)) hD

theorem pickedBallKappa_of_fresh_distortion_C11PK {nr : ℝ → ℝ} {A κ T : ℝ}
    (K : RetainedCoreHistory.{u}) (hW : KappaSeedWindowFwd_C11PK nr A κ T K.toHistory)
    {Tn aSeed σ : Icc (0 : ℝ) K.toHistory.horizon} (haT : aSeed ≤ Tn) (hsT : σ ≤ Tn)
    (has : aSeed ≤ σ) {pT : (K.toHistory.stageAt Tn).Carrier} {r : ℝ} (hTn : T ≤ (Tn : ℝ))
    (htime : 2 * r ^ 2 < (Tn : ℝ))
    (hsmall : DifferentialGeometry.RicciFlow.LongTime.hasSmallParabolicCurvature K.toHistory Tn pT r)
    (hvol : ENNReal.ofReal (A⁻¹ * r ^ 3) ≤
      ballVolume (K.toHistory.stageMetric (K.toHistory.activeStage Tn) Tn) pT r)
    (hnr : ∀ w : ℝ, (Tn : ℝ) - r ^ 2 / 2 ≤ w → w ≤ (Tn : ℝ) → nr w ≤ r)
    (hclock : (aSeed : ℝ) = (Tn : ℝ) - r ^ 2)
    (seedTrace : BackwardPointTrace K.toHistory (K.toHistory.activeStage aSeed)
      (K.toHistory.activeStage Tn) (K.toHistory.activeStage_mono haT) pT)
    (y : (K.toHistory.stageAt σ).Carrier) {Rn L ℓ₀ : ℝ} (hRn : 0 < Rn) (hℓ₀ : 0 < ℓ₀)
    (hdσ : riemannianEDistOf (K.toHistory.stageMetric (K.toHistory.activeStage σ) σ)
          (seedTrace.point (K.toHistory.activeStage σ) (K.toHistory.activeStage_mono has)
            (K.toHistory.activeStage_mono hsT)) y +
        ENNReal.ofReal ((L + 1) / Real.sqrt Rn) ≤ ENNReal.ofReal (A * r))
    (j : Fin K.eventCount) (v : ℝ) (w : (K.stage j.castSucc).Carrier) {β Rad ρ : ℝ}
    (hβ : 0 ≤ β) (hLR : 2 * (max Rad 0 + 8 * β / ℓ₀) ≤ L)
    (hRw : Rn ≤ (K.toHistory.event j).incoming.flow.scalar v w) (hvj : v < K.time j.succ)
    (ha : (Tn : ℝ) - r ^ 2 / 2 ≤ v - β / (K.toHistory.event j).incoming.flow.scalar v w)
    (ht : v ≤ (Tn : ℝ))
    (h1 : K.toHistory.activeStage aSeed ≤ j.castSucc)
    (h2 : j.castSucc ≤ K.toHistory.activeStage Tn)
    (hw : riemannianEDistOf ((K.toHistory.event j).incoming.flow.base.metric v)
        (seedTrace.point j.castSucc h1 h2) w ≤
      riemannianEDistOf (K.toHistory.stageMetric (K.toHistory.activeStage σ) σ)
          (seedTrace.point (K.toHistory.activeStage σ) (K.toHistory.activeStage_mono has)
            (K.toHistory.activeStage_mono hsT)) y +
        ENNReal.ofReal (L / 2 / Real.sqrt Rn))
    (hRic : PickedBallEndpointRicci_C11PK
      (ℓ₀ / Real.sqrt ((K.toHistory.event j).incoming.flow.scalar v w)) β Rad K j v w
      (seedTrace.point j.castSucc h1 h2))
    (hρ : ρ < r / 100) (hκ : 0 ≤ κ) :
    PickedBallKappa_C11PB β Rad ρ κ K j v w := by
  set dσ := riemannianEDistOf (K.toHistory.stageMetric (K.toHistory.activeStage σ) σ)
    (seedTrace.point (K.toHistory.activeStage σ) (K.toHistory.activeStage_mono has)
      (K.toHistory.activeStage_mono hsT)) y with hdσdef
  set q := (K.toHistory.event j).incoming.flow.scalar v w with hqdef
  have hq : 0 < q := hRn.trans_le hRw
  have hs : 0 < Real.sqrt Rn := Real.sqrt_pos.2 hRn
  have hsq : 0 < Real.sqrt q := Real.sqrt_pos.2 hq
  have hsle : Real.sqrt Rn ≤ Real.sqrt q := Real.sqrt_le_sqrt hRw
  have hm0 : 0 ≤ max Rad 0 := le_max_right _ _
  have h8β : 0 ≤ 8 * β := mul_nonneg (by norm_num) hβ
  have hc0 : 0 ≤ 8 * β / ℓ₀ := div_nonneg h8β hℓ₀.le
  have hL0 : 0 ≤ L := by linarith
  have hb : Rad / Real.sqrt q ≤ max Rad 0 / Real.sqrt Rn :=
    (div_le_div_of_nonneg_right (le_max_left _ _) hsq.le).trans
      (div_le_div_of_nonneg_left hm0 hs hsle)
  have hlq : ℓ₀ / Real.sqrt q * q = ℓ₀ * Real.sqrt q := by
    have hsqq : Real.sqrt q * Real.sqrt q = q := Real.mul_self_sqrt hq.le
    calc ℓ₀ / Real.sqrt q * q = ℓ₀ / Real.sqrt q * (Real.sqrt q * Real.sqrt q) := by rw [hsqq]
      _ = ℓ₀ * Real.sqrt q := by rw [← mul_assoc, div_mul_cancel₀ ℓ₀ hsq.ne']
  have hc : 8 * β / (ℓ₀ / Real.sqrt q * q) ≤ 8 * β / (ℓ₀ * Real.sqrt Rn) := by
    rw [hlq]
    exact div_le_div_of_nonneg_left h8β (mul_pos hℓ₀ hs) (mul_le_mul_of_nonneg_left hsle hℓ₀.le)
  have ha0 : 0 ≤ L / 2 / Real.sqrt Rn := div_nonneg (div_nonneg hL0 (by norm_num)) hs.le
  have hb0 : 0 ≤ max Rad 0 / Real.sqrt Rn := div_nonneg hm0 hs.le
  have hc0' : 0 ≤ 8 * β / (ℓ₀ * Real.sqrt Rn) := div_nonneg h8β (mul_pos hℓ₀ hs).le
  have hsum : L / 2 / Real.sqrt Rn + (max Rad 0 / Real.sqrt Rn + 8 * β / (ℓ₀ * Real.sqrt Rn)) =
      (L / 2 + max Rad 0 + 8 * β / ℓ₀) / Real.sqrt Rn := by
    ring
  have hX : (L / 2 + max Rad 0 + 8 * β / ℓ₀) / Real.sqrt Rn < (L + 1) / Real.sqrt Rn :=
    div_lt_div_of_pos_right (by linarith) hs
  have hfin : dσ ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (le_self_add.trans hdσ)
  have hsplit : ENNReal.ofReal (L / 2 / Real.sqrt Rn) + (ENNReal.ofReal (Rad / Real.sqrt q) +
      ENNReal.ofReal (8 * β / (ℓ₀ / Real.sqrt q * q))) ≤
      ENNReal.ofReal ((L / 2 + max Rad 0 + 8 * β / ℓ₀) / Real.sqrt Rn) := by
    rw [← hsum, ENNReal.ofReal_add ha0 (add_nonneg hb0 hc0'), ENNReal.ofReal_add hb0 hc0']
    exact add_le_add le_rfl (add_le_add (ENNReal.ofReal_le_ofReal hb) (ENNReal.ofReal_le_ofReal hc))
  have hgate : dσ + ENNReal.ofReal (L / 2 / Real.sqrt Rn) + ENNReal.ofReal (Rad / Real.sqrt q) +
      ENNReal.ofReal (8 * β / (ℓ₀ / Real.sqrt q * q)) < ENNReal.ofReal (A * r) := by
    calc dσ + ENNReal.ofReal (L / 2 / Real.sqrt Rn) + ENNReal.ofReal (Rad / Real.sqrt q) +
          ENNReal.ofReal (8 * β / (ℓ₀ / Real.sqrt q * q))
        = dσ + (ENNReal.ofReal (L / 2 / Real.sqrt Rn) + (ENNReal.ofReal (Rad / Real.sqrt q) +
          ENNReal.ofReal (8 * β / (ℓ₀ / Real.sqrt q * q)))) := by simp only [add_assoc]
      _ ≤ dσ + ENNReal.ofReal ((L / 2 + max Rad 0 + 8 * β / ℓ₀) / Real.sqrt Rn) :=
          add_le_add le_rfl hsplit
      _ < dσ + ENNReal.ofReal ((L + 1) / Real.sqrt Rn) :=
          ENNReal.add_lt_add_left hfin
            ((ENNReal.ofReal_lt_ofReal_iff (div_pos (by linarith) hs)).2 hX)
      _ ≤ ENNReal.ofReal (A * r) := hdσ
  exact pickedBallKappa_of_fresh_C11PK K hW haT hTn htime hsmall hvol hnr hclock seedTrace j v w
    ha ht h1 h2 (pickedBallFootprint_of_distortion_C11PK K j hvj (div_pos hℓ₀ hsq) hw hRic hgate)
    hρ hκ

end G1

section G2

theorem hκPB_of_fresh_C11PK {θ₀ : ℝ} (hθ₀ : 0 < θ₀) {κ : ℝ} (hκ : 0 ≤ κ) {nr : ℝ → ℝ}
    {A Tκ ℓ₀ : ℝ} (hℓ₀ : 0 < ℓ₀) {K : ℕ → RetainedCoreHistory.{u}}
    (hWK : ∀ n, KappaSeedWindowFwd_C11PK nr A κ Tκ (K n).toHistory)
    (σ : ∀ n, Icc (0 : ℝ) (K n).toHistory.horizon)
    (y : ∀ n, ((K n).toHistory.stageAt (σ n)).Carrier) (R : ℕ → ℝ) (hRpos : ∀ n, 0 < R n)
    (Tn aSeed : ∀ n, Icc (0 : ℝ) (K n).toHistory.horizon) (haT : ∀ n, aSeed n ≤ Tn n)
    (hsT : ∀ n, σ n ≤ Tn n) (has : ∀ n, aSeed n ≤ σ n)
    (pT : ∀ n, ((K n).toHistory.stageAt (Tn n)).Carrier)
    (seedTrace : ∀ n, BackwardPointTrace (K n).toHistory ((K n).toHistory.activeStage (aSeed n))
      ((K n).toHistory.activeStage (Tn n)) ((K n).toHistory.activeStage_mono (haT n)) (pT n))
    (L : ℕ → ℝ) (hL : Tendsto L atTop atTop) (ρV : ℕ → ℝ) (r : ℕ → ℝ)
    (hTκ : ∀ᶠ n in atTop, Tκ ≤ (Tn n : ℝ)) (htimeS : ∀ n, 2 * r n ^ 2 < (Tn n : ℝ))
    (hsmallS : ∀ n, DifferentialGeometry.RicciFlow.LongTime.hasSmallParabolicCurvature (K n).toHistory (Tn n) (pT n) (r n))
    (hvolS : ∀ n, ENNReal.ofReal (A⁻¹ * r n ^ 3) ≤ ballVolume ((K n).toHistory.stageMetric
      ((K n).toHistory.activeStage (Tn n)) (Tn n)) (pT n) (r n))
    (hnrS : ∀ n (w : ℝ), (Tn n : ℝ) - r n ^ 2 / 2 ≤ w → w ≤ (Tn n : ℝ) → nr w ≤ r n)
    (hclock : ∀ n, (aSeed n : ℝ) = (Tn n : ℝ) - r n ^ 2)
    (hwinF : ∀ T : ℝ, 0 < T → ∀ᶠ n in atTop, (Tn n : ℝ) - r n ^ 2 / 2 ≤ (σ n : ℝ) - T / R n)
    (hρr : ∀ᶠ n in atTop, ρV n < r n / 100)
    (hdσ : ∀ᶠ n in atTop,
      riemannianEDistOf ((K n).toHistory.stageMetric ((K n).toHistory.activeStage (σ n)) (σ n))
          ((seedTrace n).point ((K n).toHistory.activeStage (σ n))
            ((K n).toHistory.activeStage_mono (has n))
            ((K n).toHistory.activeStage_mono (hsT n))) (y n) +
        ENNReal.ofReal ((L n + 1) / Real.sqrt (R n)) ≤ ENNReal.ofReal (A * r n))
    (hRicPB : ∀ Rad σ₁ σ₂ : ℝ, σ₁ ≤ σ₂ → σ₂ < 0 → ∀ φ : ℕ → ℕ, StrictMono φ →
      ∀ Dw Dd T Kc : ℝ, 0 < Dw → 0 < Dd → -σ₁ < T → 0 ≤ Kc →
      (∀ᶠ n in map φ atTop, (K n).toHistory.isTracedRegion (σ n) (y n) (2 * Dw / Real.sqrt (R n))
        (T / R n) (Kc * R n)) → ∀ᶠ n in map φ atTop,
      ∀ (j' : Fin (K n).toHistory.eventCount) (v : ℝ), (K n).toHistory.time j'.castSucc < v →
        v < (K n).toHistory.time j'.succ → (σ n : ℝ) + σ₁ / R n ≤ v → v ≤ σ n + σ₂ / R n →
      ∀ x₁ ∈ riemannianBallOf ((K n).toHistory.stageMetric ((K n).toHistory.activeStage (σ n))
          (σ n)) (y n)
          (Dw / Real.sqrt (R n)),
      ∀ (hjσ : j'.castSucc ≤ (K n).toHistory.activeStage (σ n))
        (tr : BackwardPointTrace (K n).toHistory j'.castSucc ((K n).toHistory.activeStage
            (σ n)) hjσ x₁),
      ∀ (h1 : (K n).toHistory.activeStage (aSeed n) ≤ j'.castSucc)
        (h2 : j'.castSucc ≤ (K n).toHistory.activeStage (Tn n)) (w :
            ((K n).toHistory.stage j'.castSucc).Carrier),
        riemannianEDistOf (((K n).toHistory.event j').incoming.flow.base.metric v)
            ((seedTrace n).point j'.castSucc h1 h2) w ≤
          riemannianEDistOf ((K n).toHistory.stageMetric ((K n).toHistory.activeStage (σ n)) (σ n))
              ((seedTrace n).point ((K n).toHistory.activeStage (σ n))
                  ((K n).toHistory.activeStage_mono (has n))
                ((K n).toHistory.activeStage_mono (hsT n))) (y n) +
            ENNReal.ofReal (L n / 2 / Real.sqrt (R n)) →
        riemannianEDistOf (((K n).toHistory.event j').incoming.flow.base.metric v)
            (tr.point j'.castSucc le_rfl hjσ) w < ENNReal.ofReal (Dd / Real.sqrt (R n)) →
        R n ≤ ((K n).toHistory.event j').incoming.flow.scalar v w →
          PickedBallEndpointRicci_C11PK
            (ℓ₀ / Real.sqrt (((K n).toHistory.event j').incoming.flow.scalar v w)) θ₀ Rad (K n)
            j' v w ((seedTrace n).point j'.castSucc h1 h2)) :
    ∀ Rad σ₁ σ₂ : ℝ, σ₁ ≤ σ₂ → σ₂ < 0 → ∀ φ : ℕ → ℕ, StrictMono φ →
      ∀ Dw Dd T Kc : ℝ, 0 < Dw → 0 < Dd → -σ₁ < T → 0 ≤ Kc →
      (∀ᶠ n in map φ atTop, (K n).toHistory.isTracedRegion (σ n) (y n) (2 * Dw / Real.sqrt (R n))
        (T / R n) (Kc * R n)) → ∀ᶠ n in map φ atTop,
      ∀ (j' : Fin (K n).toHistory.eventCount) (v : ℝ), (K n).toHistory.time j'.castSucc < v →
        v < (K n).toHistory.time j'.succ → (σ n : ℝ) + σ₁ / R n ≤ v → v ≤ σ n + σ₂ / R n →
      ∀ x₁ ∈ riemannianBallOf ((K n).toHistory.stageMetric ((K n).toHistory.activeStage (σ n))
          (σ n)) (y n)
          (Dw / Real.sqrt (R n)),
      ∀ (hjσ : j'.castSucc ≤ (K n).toHistory.activeStage (σ n))
        (tr : BackwardPointTrace (K n).toHistory j'.castSucc ((K n).toHistory.activeStage
            (σ n)) hjσ x₁),
      ∀ (h1 : (K n).toHistory.activeStage (aSeed n) ≤ j'.castSucc)
        (h2 : j'.castSucc ≤ (K n).toHistory.activeStage (Tn n)) (w :
            ((K n).toHistory.stage j'.castSucc).Carrier),
        riemannianEDistOf (((K n).toHistory.event j').incoming.flow.base.metric v)
            ((seedTrace n).point j'.castSucc h1 h2) w ≤
          riemannianEDistOf ((K n).toHistory.stageMetric ((K n).toHistory.activeStage (σ n)) (σ n))
              ((seedTrace n).point ((K n).toHistory.activeStage (σ n))
                  ((K n).toHistory.activeStage_mono (has n))
                ((K n).toHistory.activeStage_mono (hsT n))) (y n) +
            ENNReal.ofReal (L n / 2 / Real.sqrt (R n)) →
        riemannianEDistOf (((K n).toHistory.event j').incoming.flow.base.metric v)
            (tr.point j'.castSucc le_rfl hjσ) w < ENNReal.ofReal (Dd / Real.sqrt (R n)) →
        R n ≤ ((K n).toHistory.event j').incoming.flow.scalar v w →
          PickedBallKappa_C11PB θ₀ Rad (ρV n) κ (K n) j' v w := by
  intro Rad σ₁ σ₂ h12 hσ₂ φ hφ Dw Dd T Kc hDw hDd hT hKc htr
  have hθσ : 0 < θ₀ - σ₁ := by linarith
  filter_upwards [hRicPB Rad σ₁ σ₂ h12 hσ₂ φ hφ Dw Dd T Kc hDw hDd hT hKc htr,
    hφ.tendsto_atTop hTκ, hφ.tendsto_atTop (hwinF (θ₀ - σ₁) hθσ), hφ.tendsto_atTop hρr,
    hφ.tendsto_atTop hdσ,
    hφ.tendsto_atTop (hL.eventually_ge_atTop (2 * (max Rad 0 + 8 * θ₀ / ℓ₀)))]
    with n hRic hTn hwn hρn hdn hLn
  intro j' v hv1 hv2 hvσ1 hvσ2 x₁ hx₁ hjσ tr h1 h2 w hw hzw hRw
  have hRn := hRpos n
  have hθq : θ₀ / ((K n).toHistory.event j').incoming.flow.scalar v w ≤ θ₀ / R n :=
    div_le_div_of_nonneg_left hθ₀.le hRn hRw
  have hσR : (θ₀ - σ₁) / R n = θ₀ / R n - σ₁ / R n := sub_div _ _ _
  have hσ2R : σ₂ / R n < 0 := div_neg_of_neg_of_pos hσ₂ hRn
  have hσT : (σ n : ℝ) ≤ (Tn n : ℝ) := hsT n
  exact pickedBallKappa_of_fresh_distortion_C11PK (K n) (hWK n) (haT n) (hsT n) (has n) hTn
    (htimeS n) (hsmallS n) (hvolS n) (hnrS n) (hclock n) (seedTrace n) (y n) hRn hℓ₀ hdn j' v w
    hθ₀.le hLn hRw hv2 (by linarith) (by linarith) h1 h2 hw
    (hRic j' v hv1 hv2 hvσ1 hvσ2 x₁ hx₁ hjσ tr h1 h2 w hw hzw hRw) hρn hκ

end G2

section G2consumer

theorem ObservedHistory.shallowSliceRC_of_pickedBall_fresh_C11PK
    {θ₀ : ℝ} (hθ₀ : 0 < θ₀) (hθ₀2 : θ₀ ≤ 1 / 2)
    {ε : ℝ} (hεle : ε ≤ coneAccuracy) {κ C1 C2 : ℝ} (hκ : 0 < κ) {Ctime Cgrad : ℝ≥0}
    {phi : ℝ → ℝ} (hphi : Perelman.AdmissiblePinchingFunction phi)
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
    (hgood : ObservedHistory.HgoodCg_C11SH Cg (fun n => (K n).toHistory) Tn aSeed σ haT hsT has pT
      seedTrace y R L ε C1 C2 Ctg)
    (hC2 : C2 ≤ (Cgrad : ℝ))
    (hseedPB : ∀ Rad σ₁ σ₂ : ℝ, σ₁ ≤ σ₂ → σ₂ < 0 → ∀ φ : ℕ → ℕ, StrictMono φ →
      ∀ Dw Dd T Kc : ℝ, 0 < Dw → 0 < Dd → -σ₁ < T → 0 ≤ Kc →
      (∀ᶠ n in map φ atTop, (K n).toHistory.isTracedRegion (σ n) (y n) (2 * Dw / Real.sqrt (R n))
        (T / R n) (Kc * R n)) → ∀ᶠ n in map φ atTop,
      ∀ (j' : Fin (K n).toHistory.eventCount) (v : ℝ), (K n).toHistory.time j'.castSucc < v →
        v < (K n).toHistory.time j'.succ → (σ n : ℝ) + σ₁ / R n ≤ v → v ≤ σ n + σ₂ / R n →
      ∀ x₁ ∈ riemannianBallOf ((K n).toHistory.stageMetric ((K n).toHistory.activeStage (σ n))
          (σ n)) (y n)
          (Dw / Real.sqrt (R n)),
      ∀ (hjσ : j'.castSucc ≤ (K n).toHistory.activeStage (σ n))
        (tr : BackwardPointTrace (K n).toHistory j'.castSucc ((K n).toHistory.activeStage
            (σ n)) hjσ x₁),
      ∀ (h1 : (K n).toHistory.activeStage (aSeed n) ≤ j'.castSucc)
        (h2 : j'.castSucc ≤ (K n).toHistory.activeStage (Tn n)) (w :
            ((K n).toHistory.stage j'.castSucc).Carrier),
        riemannianEDistOf (((K n).toHistory.event j').incoming.flow.base.metric v)
            ((seedTrace n).point j'.castSucc h1 h2) w ≤
          riemannianEDistOf ((K n).toHistory.stageMetric ((K n).toHistory.activeStage (σ n)) (σ n))
              ((seedTrace n).point ((K n).toHistory.activeStage (σ n))
                  ((K n).toHistory.activeStage_mono (has n))
                ((K n).toHistory.activeStage_mono (hsT n))) (y n) +
            ENNReal.ofReal (L n / 2 / Real.sqrt (R n)) →
        riemannianEDistOf (((K n).toHistory.event j').incoming.flow.base.metric v)
            (tr.point j'.castSucc le_rfl hjσ) w < ENNReal.ofReal (Dd / Real.sqrt (R n)) →
        R n ≤ ((K n).toHistory.event j').incoming.flow.scalar v w →
          PickedBallWindowSeed_C11PB θ₀ Rad (Cg * R n) (K n) j' v w
            ((seedTrace n).point j'.castSucc h1 h2)
            (riemannianEDistOf ((K n).toHistory.stageMetric ((K n).toHistory.activeStage (σ n))
                (σ n)) ((seedTrace n).point ((K n).toHistory.activeStage (σ n))
                  ((K n).toHistory.activeStage_mono (has n))
                  ((K n).toHistory.activeStage_mono (hsT n))) (y n) +
              ENNReal.ofReal (L n / Real.sqrt (R n))))
    {nr : ℝ → ℝ} {A Tκ ℓ₀ : ℝ} (hℓ₀ : 0 < ℓ₀)
    (hWK : ∀ n, KappaSeedWindowFwd_C11PK nr A κ Tκ (K n).toHistory) (r : ℕ → ℝ)
    (hTκ : ∀ᶠ n in atTop, Tκ ≤ (Tn n : ℝ)) (htimeS : ∀ n, 2 * r n ^ 2 < (Tn n : ℝ))
    (hsmallS : ∀ n, DifferentialGeometry.RicciFlow.LongTime.hasSmallParabolicCurvature (K n).toHistory (Tn n) (pT n) (r n))
    (hvolS : ∀ n, ENNReal.ofReal (A⁻¹ * r n ^ 3) ≤ ballVolume ((K n).toHistory.stageMetric
      ((K n).toHistory.activeStage (Tn n)) (Tn n)) (pT n) (r n))
    (hnrS : ∀ n (w : ℝ), (Tn n : ℝ) - r n ^ 2 / 2 ≤ w → w ≤ (Tn n : ℝ) → nr w ≤ r n)
    (hclock : ∀ n, (aSeed n : ℝ) = (Tn n : ℝ) - r n ^ 2)
    (hwinF : ∀ T : ℝ, 0 < T → ∀ᶠ n in atTop, (Tn n : ℝ) - r n ^ 2 / 2 ≤ (σ n : ℝ) - T / R n)
    (hρr : ∀ᶠ n in atTop, ρV n < r n / 100)
    (hdσ : ∀ᶠ n in atTop,
      riemannianEDistOf ((K n).toHistory.stageMetric ((K n).toHistory.activeStage (σ n)) (σ n))
          ((seedTrace n).point ((K n).toHistory.activeStage (σ n))
            ((K n).toHistory.activeStage_mono (has n))
            ((K n).toHistory.activeStage_mono (hsT n))) (y n) +
        ENNReal.ofReal ((L n + 1) / Real.sqrt (R n)) ≤ ENNReal.ofReal (A * r n))
    (hRicPB : ∀ Rad σ₁ σ₂ : ℝ, σ₁ ≤ σ₂ → σ₂ < 0 → ∀ φ : ℕ → ℕ, StrictMono φ →
      ∀ Dw Dd T Kc : ℝ, 0 < Dw → 0 < Dd → -σ₁ < T → 0 ≤ Kc →
      (∀ᶠ n in map φ atTop, (K n).toHistory.isTracedRegion (σ n) (y n) (2 * Dw / Real.sqrt (R n))
        (T / R n) (Kc * R n)) → ∀ᶠ n in map φ atTop,
      ∀ (j' : Fin (K n).toHistory.eventCount) (v : ℝ), (K n).toHistory.time j'.castSucc < v →
        v < (K n).toHistory.time j'.succ → (σ n : ℝ) + σ₁ / R n ≤ v → v ≤ σ n + σ₂ / R n →
      ∀ x₁ ∈ riemannianBallOf ((K n).toHistory.stageMetric ((K n).toHistory.activeStage (σ n))
          (σ n)) (y n)
          (Dw / Real.sqrt (R n)),
      ∀ (hjσ : j'.castSucc ≤ (K n).toHistory.activeStage (σ n))
        (tr : BackwardPointTrace (K n).toHistory j'.castSucc ((K n).toHistory.activeStage
            (σ n)) hjσ x₁),
      ∀ (h1 : (K n).toHistory.activeStage (aSeed n) ≤ j'.castSucc)
        (h2 : j'.castSucc ≤ (K n).toHistory.activeStage (Tn n)) (w :
            ((K n).toHistory.stage j'.castSucc).Carrier),
        riemannianEDistOf (((K n).toHistory.event j').incoming.flow.base.metric v)
            ((seedTrace n).point j'.castSucc h1 h2) w ≤
          riemannianEDistOf ((K n).toHistory.stageMetric ((K n).toHistory.activeStage (σ n)) (σ n))
              ((seedTrace n).point ((K n).toHistory.activeStage (σ n))
                  ((K n).toHistory.activeStage_mono (has n))
                ((K n).toHistory.activeStage_mono (hsT n))) (y n) +
            ENNReal.ofReal (L n / 2 / Real.sqrt (R n)) →
        riemannianEDistOf (((K n).toHistory.event j').incoming.flow.base.metric v)
            (tr.point j'.castSucc le_rfl hjσ) w < ENNReal.ofReal (Dd / Real.sqrt (R n)) →
        R n ≤ ((K n).toHistory.event j').incoming.flow.scalar v w →
          PickedBallEndpointRicci_C11PK
            (ℓ₀ / Real.sqrt (((K n).toHistory.event j').incoming.flow.scalar v w)) θ₀ Rad (K n)
            j' v w ((seedTrace n).point j'.castSucc h1 h2)) :
    ObservedHistory.ShallowSliceRC_C11SH η₃ Lc (fun n => (K n).toHistory) σ y R :=
  ObservedHistory.shallowSliceRC_of_pickedBall_seed_C11PB hθ₀ hθ₀2 hεle hκ hphi hCg hη₃ hLc htj
    recordsF hHI hcanK hδF hacc hrad hord hscaleK hbirthA hpinchK0 hslabK σ y R hσ hRpos hqR hT₀
    Tn aSeed haT hsT has pT seedTrace L hL hwin ρV hρV hdistQC hgood hC2 hseedPB
    (hκPB_of_fresh_C11PK hθ₀ hκ.le hℓ₀ hWK σ y R hRpos Tn aSeed haT hsT has pT seedTrace L hL ρV
      r hTκ htimeS hsmallS hvolS hnrS hclock hwinF hρr hdσ hRicPB)

end G2consumer

end DifferentialGeometry.RicciFlow.Surgery.Topology

namespace DifferentialGeometry.RicciFlow.LongTime

open Set Filter DifferentialGeometry _root_.MeasureTheory
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Collapse
open DifferentialGeometry.RicciFlow DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.RicciFlow.Surgery

universe u

theorem kappaSeedWindowFwd_of_retention_C11PK {P : OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g}
    (N : Pre841NativeData_C11K (fun n => (F.tower.history n).toHistory))
    (rad Df εf cap : ℕ → ℝ) (mf : ℕ → ℕ) (hrad : ∀ m, 0 < rad m)
    (hnr1 : ∀ s, 0 ≤ s → N.params.neckRadius s ≤ 1)
    (hev : ∀ n (j : Fin (F.tower.history n).toHistory.eventCount), ∃ m : ℕ,
      preparedSpatialHorizon m < (F.tower.history n).toHistory.time j.succ ∧
      (F.tower.history n).toHistory.time j.succ ≤ (3 : ℝ) ^ m ∧
      N.params.delta ((F.tower.history n).toHistory.time j.succ) ≤ cap m ∧
      (∀ T ∈ Icc ((F.tower.history n).toHistory.time j.succ)
          (2 * (F.tower.history n).toHistory.time j.succ),
        rad (m + 1) ≤ N.params.neckRadius T) ∧
      (∀ A : ℝ, 0 < A → N.params.delta ((F.tower.history n).toHistory.time j.succ) <
        diagonalAccuracy_C11S N.params.delta A ((F.tower.history n).toHistory.time j.succ) →
        A < 12 * (3 : ℝ) ^ m) ∧
      ∀ b', ∃ raw : ((F.tower.history n).toHistory.event j).PresentedStaticCap N.params.fixed
          (Df m) (mf m) (εf m) b',
        raw.hasCanonicalWindow ∧ raw.neck.scale = ((N.records n j).static b').neck.scale ∧
        ∀ z, raw.inclusion (raw.witness.cap z) =
          ((N.records n j).static b').inclusion (((N.records n j).static b').witness.cap z))
    (hdomK3 : ∀ m : ℕ,
      (k3BlockConsts_C11Q6 P g N.params.recenterConstant N.Ctime m (rad (m + 1))).2.2.1 ≤ Df m ∧
      (k3BlockConsts_C11Q6 P g N.params.recenterConstant N.Ctime m (rad (m + 1))).2.2.2 ≤ mf m ∧
      εf m ≤ (k3BlockConsts_C11Q6 P g N.params.recenterConstant N.Ctime m (rad (m + 1))).2.1 ∧
      cap m ≤ (k3BlockConsts_C11Q6 P g N.params.recenterConstant N.Ctime m (rad (m + 1))).1 ∧
      (k3BlockConsts_C11Q6 P g N.params.recenterConstant N.Ctime m (rad (m + 1))).2.2.1 ≤
        Df (m + 1) ∧
      (k3BlockConsts_C11Q6 P g N.params.recenterConstant N.Ctime m (rad (m + 1))).2.2.2 ≤
        mf (m + 1) ∧
      εf (m + 1) ≤
        (k3BlockConsts_C11Q6 P g N.params.recenterConstant N.Ctime m (rad (m + 1))).2.1 ∧
      cap (m + 1) ≤
        (k3BlockConsts_C11Q6 P g N.params.recenterConstant N.Ctime m (rad (m + 1))).1)
    (hdomE : ∀ m : ℕ,
      (eventBlockRequest_C11Q6 P g N.params.recenterConstant N.Ctime m (rad (m + 1))).2.1 ≤ Df m ∧
      (eventBlockRequest_C11Q6 P g N.params.recenterConstant N.Ctime m (rad (m + 1))).2.2.1 ≤ mf m ∧
      εf m ≤ (eventBlockRequest_C11Q6 P g N.params.recenterConstant N.Ctime m (rad (m + 1))).1 ∧
      cap m ≤
        (eventBlockRequest_C11Q6 P g N.params.recenterConstant N.Ctime m (rad (m + 1))).2.2.2)
    (hdomU : ∀ m : ℕ,
      (ureBlockRequest_C11Q6 P g N.params.recenterConstant N.Ctime m (rad (m + 1))).2.1 ≤ Df m ∧
      (ureBlockRequest_C11Q6 P g N.params.recenterConstant N.Ctime m (rad (m + 1))).2.2.1 ≤ mf m ∧
      εf m ≤ (ureBlockRequest_C11Q6 P g N.params.recenterConstant N.Ctime m (rad (m + 1))).1 ∧
      cap m ≤
        (ureBlockRequest_C11Q6 P g N.params.recenterConstant N.Ctime m (rad (m + 1))).2.2.2)
    {A : ℝ} (hA : 0 < A) (hP3 : CollarWindowSupply_C11E.{u} N.params)
    (hprof : ModelConstraintsSupply_C11E N.params εProf_C11E.{u})
    (hacc₀ : N.params.modelAccuracy ≤ epsilon0_C11FR N.epsilon N.C1 N.C2 P) :
    ∃ κ : ℝ, 0 < κ ∧ ∃ T : ℝ, 0 < T ∧ ∀ n,
      KappaSeedWindowFwd_C11PK (fun w => N.params.neckRadius (4 * w / 3)) A κ T
        (F.tower.history n).toHistory := by
  obtain ⟨v, hK5⟩ :=
    seedReducedVolumeFwd_of_retention_C11FR N rad Df εf cap mf hrad hnr1 hev hdomK3 hdomE hdomU
  have hloc : LocalKappaSupply_P6B F N.params.delta (diagonalAccuracy_C11S N.params.delta)
      N.params.neckRadius :=
    localKappaP6B_of_reducedVolumeScaled_C11Q4 (seedReducedVolumeScaled_of_fwd_C11FR hK5)
  obtain ⟨κ', hκ', hsmallSeed⟩ :=
    (hsmallSeedFwd_of_wideFwdSupply_C11FR.{u} N.epsilon N.C1 N.C2 P).choose_spec.2 hA hP3 hprof
      hacc₀ N.records N.canonical_windows N.delta_antitone N.radius_antitone N.canonical
      (localKappaWideFwd_of_reducedVolumeFwd_C11FR hK5)
  obtain ⟨κ₁, hκ₁, hW₁⟩ := localKappaWindow_of_late_P6B
    (localKappaLateSupply_of_envelope_P6B
      (largerBallAccuracySupply_diagonal_C11S N.params N.delta_antitone) hloc) A hA
  obtain ⟨T, hT, hK⟩ := localKappaWindow_zero_of_window_and_smallFwd_C11FR hW₁ hsmallSeed
  exact ⟨min κ₁ κ', lt_min hκ₁ hκ', T, hT, fun n => hK n⟩

end DifferentialGeometry.RicciFlow.LongTime
