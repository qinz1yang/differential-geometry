module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.NeckSeparation
public import DifferentialGeometry.Analysis.Order.Archimedean
public import DifferentialGeometry.Analysis.Asymptotics.EventualBounds

public section


set_option autoImplicit false

noncomputable section

open Set Filter Manifold
open DifferentialGeometry
open scoped Manifold ContDiff Topology ENNReal NNReal

namespace DifferentialGeometry.RicciFlow.LongTime
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

theorem riemannianEDist_le_add_of_isTracedRegion :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧
    ∀ (K : ℕ → Surgery.Topology.RetainedCoreHistory.{u}),
    let Kh : ℕ → EventData.ObservedHistory.{u} := fun n => (K n).toHistory
    ∀ (σ : ∀ n, Icc (0 : ℝ) (Kh n).horizon) (y : ∀ n, ((Kh n).stageAt (σ n)).Carrier)
      (R r L : ℕ → ℝ) (Tn aSeed : ∀ n, Icc (0 : ℝ) (Kh n).horizon)
      (haT : ∀ n, aSeed n ≤ Tn n) (hsT : ∀ n, σ n ≤ Tn n) (has : ∀ n, aSeed n ≤ σ n)
      (pT : ∀ n, ((Kh n).stageAt (Tn n)).Carrier)
      (seedTrace : ∀ n, Surgery.Topology.BackwardPointTrace (Kh n) ((Kh n).activeStage (aSeed n))
        ((Kh n).activeStage (Tn n)) ((Kh n).activeStage_mono (haT n)) (pT n)),
      (∀ᶠ n in atTop, 0 < R n) → Tendsto L atTop atTop →
      (∀ n, DifferentialGeometry.RicciFlow.LongTime.hasSmallParabolicCurvature (Kh n) (Tn n) (pT n) (r n)) →
      (∀ n, (aSeed n : ℝ) = (Tn n : ℝ) - r n ^ 2) →
      Tendsto (fun n => R n * r n ^ 2) atTop atTop →
      ∀ {a₀ : ℝ}, 0 ≤ a₀ →
      (∀ n (τ' : Icc (0 : ℝ) (Kh n).horizon) (x : ((Kh n).stageAt τ').Carrier),
        Surgery.Topology.InFixedHamiltonIveyRegion ((Kh n).stageMetric ((Kh n).activeStage τ') τ') (a₀ + τ') x) →
    ∀ (q : ℕ → Surgery.Topology.CutoffParameters) (T₀ : ℕ → ℝ)
      (recordsK : ∀ n (i : Fin (K n).eventCount), T₀ n ≤ (K n).time i.succ →
        Surgery.Topology.GeometricCutoffRecord (K n).toHistory i (q n)),
      (∀ n (i : Fin (K n).eventCount) (hi : T₀ n ≤ (K n).time i.succ) b,
        ((recordsK n i hi).static b).hasCanonicalWindow) →
      (∀ n, (q n).modelAccuracy ≤ ε₀) → (∀ n, 2 ≤ (q n).modelOrder) →
      (∀ n, DifferentialGeometry.Geometry.Neck.transitionEnd + 10 < (q n).modelRadius) →
      (∀ T : ℝ, 0 < T → ∀ᶠ n in atTop, (aSeed n : ℝ) ≤ (σ n : ℝ) - T / R n) →
      (∀ T : ℝ, 0 < T → ∀ᶠ n in atTop, 1 ≤ R n * ((σ n : ℝ) - T / R n)) →
      (∀ T : ℝ, 0 < T → ∀ C : ℝ, 0 ≤ C → ∀ᶠ n in atTop,
        ∀ (i : Fin (K n).eventCount) (hi : T₀ n ≤ (K n).time i.succ) b,
          (σ n : ℝ) - T / R n < (K n).time i.succ →
          2 * max (3 / r n ^ 2) (C * R n) < ((recordsK n i hi).static b).neck.scale) →
      (∀ T : ℝ, 0 < T → ∀ᶠ n in atTop, T₀ n ≤ (σ n : ℝ) - T / R n) →
      ∀ φ : ℕ → ℕ, StrictMono φ → ∀ D T Kc : ℝ, 0 < D → 0 < T → 0 ≤ Kc →
      (∀ᶠ n in map φ atTop, (Kh n).isTracedRegion (σ n) (y n) (2 * D / Real.sqrt (R n))
        (T / R n) (Kc * R n)) → ∀ᶠ n in map φ atTop,
      ∀ x ∈ riemannianBallOf ((Kh n).stageMetric ((Kh n).activeStage (σ n)) (σ n)) (y n)
          (D / Real.sqrt (R n)),
      ∀ (v : Icc (0 : ℝ) (Kh n).horizon) (hav : aSeed n ≤ v) (hvs : v ≤ σ n),
        (σ n : ℝ) - T / R n ≤ v →
      ∀ tr : Surgery.Topology.BackwardPointTrace (Kh n) ((Kh n).activeStage v) ((Kh n).activeStage (σ n))
          ((Kh n).activeStage_mono hvs) x,
        riemannianEDistOf ((Kh n).stageMetric ((Kh n).activeStage v) v)
            ((seedTrace n).point ((Kh n).activeStage v) ((Kh n).activeStage_mono hav)
              ((Kh n).activeStage_mono (hvs.trans (hsT n))))
            (tr.point ((Kh n).activeStage v) le_rfl ((Kh n).activeStage_mono hvs)) ≤
          riemannianEDistOf ((Kh n).stageMetric ((Kh n).activeStage (σ n)) (σ n))
              ((seedTrace n).point ((Kh n).activeStage (σ n)) ((Kh n).activeStage_mono (has n))
                ((Kh n).activeStage_mono (hsT n))) (y n) +
            ENNReal.ofReal (L n / Real.sqrt (R n)) := by
  obtain ⟨ε₀, hε₀, hC⟩ := LongTime.Dist.hdist_rel_pointwise_radius_uniform.{u}
  refine ⟨ε₀, hε₀, ?_⟩
  intro K Kh σ y R r L Tn aSeed haT hsT has pT seedTrace hR hL hsmallK hclockK hRr a₀ ha₀ hpinK
    q T₀ recordsK hcanK hacc0 hm hDm hwin hlate hsepWK hT₀ φ hφ D T Kc hD hT hKc htr
  have hφt : Tendsto φ atTop atTop := hφ.tendsto_atTop
  obtain ⟨ℓ₀, hℓ₀, hℓ₀1, hℓD⟩ := LongTime.Dist.exists_radius (T := T) (Kc := Kc) hD
  have hRφ : ∀ᶠ m in atTop, 0 < R (φ m) := hφt.eventually hR
  have htrφ : ∀ᶠ m in atTop, (Kh (φ m)).isTracedRegion (σ (φ m)) (y (φ m))
      (2 * D / Real.sqrt (R (φ m))) (T / R (φ m)) (Kc * R (φ m)) :=
    Filter.eventually_map.mp htr
  have hscal := EventData.ObservedHistory.exists_hscal_of_isTracedRegion
    (Hs := fun m => Kh (φ m)) (s := fun m => σ (φ m)) (y := fun m => y (φ m))
    (aSeed := fun m => aSeed (φ m)) (R := fun m => R (φ m)) hRφ hKc hℓ₀ hℓD htrφ
  have hmain := hC ℓ₀ hℓ₀ hℓ₀1 (fun m => Kh (φ m)) (fun m => Tn (φ m)) (fun m => pT (φ m))
    (fun m => aSeed (φ m)) (fun m => haT (φ m)) (fun m => seedTrace (φ m)) (fun m => σ (φ m))
    (fun m => hsT (φ m)) (fun m => has (φ m)) (fun m => y (φ m)) (fun m => R (φ m))
    (fun m => r (φ m)) (fun m => L (φ m)) hRφ (hL.comp hφt) (fun m => hsmallK (φ m))
    (fun m => hclockK (φ m)) (hRr.comp hφt) ha₀ (fun m => hpinK (φ m)) (fun m => q (φ m))
    (fun m => T₀ (φ m)) (fun m => recordsK (φ m)) (fun m => hcanK (φ m))
    (fun m => hacc0 (φ m)) (fun m => hm (φ m)) (fun m => hDm (φ m)) D T hD hT
    (hφt.eventually (hwin T hT)) (hφt.eventually (hlate T hT)) hscal
    (fun C hC' => hφt.eventually (hsepWK T hT C hC')) (hφt.eventually (hT₀ T hT))
  exact Filter.eventually_map.mpr hmain

theorem hdistC :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧
    ∀ (K : ℕ → Surgery.Topology.RetainedCoreHistory.{u}) (t : ℕ → ℝ)
      (_htl : ∀ n, (K n).time (Fin.last (K n).eventCount) < t n)
      (_htK : ∀ n, t n < (K n).horizon),
    let Kh : ℕ → EventData.ObservedHistory.{u} := fun n => (K n).toHistory
    ∀ (σ : ∀ n, Icc (0 : ℝ) (Kh n).horizon) (y : ∀ n, ((Kh n).stageAt (σ n)).Carrier)
      (R r L : ℕ → ℝ) (Tn aSeed : ∀ n, Icc (0 : ℝ) (Kh n).horizon)
      (haT : ∀ n, aSeed n ≤ Tn n) (hsT : ∀ n, σ n ≤ Tn n) (has : ∀ n, aSeed n ≤ σ n)
      (pT : ∀ n, ((Kh n).stageAt (Tn n)).Carrier)
      (seedTrace : ∀ n, Surgery.Topology.BackwardPointTrace (Kh n) ((Kh n).activeStage (aSeed n))
        ((Kh n).activeStage (Tn n)) ((Kh n).activeStage_mono (haT n)) (pT n)),
      (∀ n, (σ n : ℝ) ≤ t n) →
      (∀ n, (Tn n : ℝ) - r n ^ 2 / 2 ≤ (σ n : ℝ)) → (∀ n, 2 * r n ^ 2 < (Tn n : ℝ)) →
      (∀ᶠ n in atTop, 0 < R n) → Tendsto L atTop atTop →
      (∀ n, DifferentialGeometry.RicciFlow.LongTime.hasSmallParabolicCurvature (Kh n) (Tn n) (pT n) (r n)) →
      (∀ n, (aSeed n : ℝ) = (Tn n : ℝ) - r n ^ 2) →
      Tendsto (fun n => R n * r n ^ 2) atTop atTop →
      ∀ {a₀ : ℝ}, 0 ≤ a₀ →
      (∀ n (τ' : Icc (0 : ℝ) (Kh n).horizon) (x : ((Kh n).stageAt τ').Carrier),
        Surgery.Topology.InFixedHamiltonIveyRegion ((Kh n).stageMetric ((Kh n).activeStage τ') τ') (a₀ + τ') x) →
    ∀ (q : ℕ → Surgery.Topology.CutoffParameters) (T₀ : ℕ → ℝ)
      (recordsK : ∀ n (i : Fin (K n).eventCount), T₀ n ≤ (K n).time i.succ →
        Surgery.Topology.GeometricCutoffRecord (K n).toHistory i (q n)),
      (∀ n (i : Fin (K n).eventCount) (hi : T₀ n ≤ (K n).time i.succ) b,
        ((recordsK n i hi).static b).hasCanonicalWindow) →
      (∀ n, (q n).modelAccuracy ≤ ε₀) → (∀ n, 2 ≤ (q n).modelOrder) →
      (∀ n, DifferentialGeometry.Geometry.Neck.transitionEnd + 10 < (q n).modelRadius) →
      (∀ T : ℝ, 0 < T → ∀ C : ℝ, 0 ≤ C → ∀ᶠ n in atTop,
        ∀ (i : Fin (K n).eventCount) (hi : T₀ n ≤ (K n).time i.succ) b,
          (σ n : ℝ) - T / R n < (K n).time i.succ →
          2 * max (3 / (r n / 100) ^ 2) (C * R n) < ((recordsK n i hi).static b).neck.scale) →
      (∀ T : ℝ, 0 < T → ∀ᶠ n in atTop, T₀ n ≤ (σ n : ℝ) - T / R n) →
      ∀ φ : ℕ → ℕ, StrictMono φ → ∀ D T Kc : ℝ, 0 < D → 0 < T → 0 ≤ Kc →
      (∀ᶠ n in map φ atTop, (Kh n).isTracedRegion (σ n) (y n) (2 * D / Real.sqrt (R n))
        (T / R n) (Kc * R n)) → ∀ᶠ n in map φ atTop,
      ∀ x ∈ riemannianBallOf ((Kh n).stageMetric ((Kh n).activeStage (σ n)) (σ n)) (y n)
          (D / Real.sqrt (R n)),
      ∀ (v : Icc (0 : ℝ) (Kh n).horizon) (hav : aSeed n ≤ v) (hvs : v ≤ σ n),
        (σ n : ℝ) - T / R n ≤ v →
      ∀ tr : Surgery.Topology.BackwardPointTrace (Kh n) ((Kh n).activeStage v) ((Kh n).activeStage (σ n))
          ((Kh n).activeStage_mono hvs) x,
        riemannianEDistOf ((Kh n).stageMetric ((Kh n).activeStage v) v)
            ((seedTrace n).point ((Kh n).activeStage v) ((Kh n).activeStage_mono hav)
              ((Kh n).activeStage_mono (hvs.trans (hsT n))))
            (tr.point ((Kh n).activeStage v) le_rfl ((Kh n).activeStage_mono hvs)) ≤
          riemannianEDistOf ((Kh n).stageMetric ((Kh n).activeStage (σ n)) (σ n))
              ((seedTrace n).point ((Kh n).activeStage (σ n)) ((Kh n).activeStage_mono (has n))
                ((Kh n).activeStage_mono (hsT n))) (y n) +
            ENNReal.ofReal (L n / Real.sqrt (R n)) := by
  obtain ⟨ε₀, hε₀, hC⟩ := riemannianEDist_le_add_of_isTracedRegion.{u}
  refine ⟨ε₀, hε₀, ?_⟩
  intro K _t _htl _htK Kh σ y R r L Tn aSeed haT hsT has pT seedTrace _hσt hhalf htime hR hL
    hsmallK hclockK hRr a₀ ha₀ hpinK q T₀ recordsK hcanK hacc0 hm hDm hsepWK hT₀ φ hφ D T Kc hD hT
    hKc htr
  have hφt : Tendsto φ atTop atTop := hφ.tendsto_atTop
  have hshift := fun n => DifferentialGeometry.RicciFlow.LongTime.earlier_seed_small_on_half_depth (haT n) (pT n)
    (r n) (htime n) (hclockK n) (hsmallK n) (seedTrace n) (σ n) (has n) (hsT n) (hhalf n)
  choose a' haa' hav' tr' hclk' hsm' hR2' hpt' using hshift
  have hRr' : Tendsto (fun n => R n * (r n / 100) ^ 2) atTop atTop := by
    refine ((hRr.atTop_div_const (by norm_num : (0 : ℝ) < 10000)).congr fun n => ?_)
    ring
  have hwin' : ∀ T : ℝ, 0 < T → ∀ᶠ n in atTop, (a' n : ℝ) ≤ (σ n : ℝ) - T / R n := by
    intro T hT
    filter_upwards [hR, hRr'.eventually_ge_atTop T] with n hRn hn
    rw [hclk' n]
    have : T / R n ≤ (r n / 100) ^ 2 := by
      rw [div_le_iff₀ hRn]
      linarith
    linarith
  have hlate' : ∀ T : ℝ, 0 < T → ∀ᶠ n in atTop, 1 ≤ R n * ((σ n : ℝ) - T / R n) := by
    intro T hT
    filter_upwards [hR, hRr'.eventually_ge_atTop (T + 1)] with n hRn hn
    have h1 : R n * (2 * (r n / 100) ^ 2) < R n * (σ n : ℝ) :=
      mul_lt_mul_of_pos_left (hR2' n) hRn
    have h2 : R n * ((σ n : ℝ) - T / R n) = R n * (σ n : ℝ) - T := by
      field_simp
    rw [h2]
    linarith
  have hmain := hC K σ y R (fun n => r n / 100) L σ a' hav' (fun n => le_rfl) hav'
    (fun n => (seedTrace n).point ((Kh n).activeStage (σ n)) ((Kh n).activeStage_mono (has n))
      ((Kh n).activeStage_mono (hsT n))) tr' hR hL hsm' hclk' hRr' ha₀ hpinK q T₀ recordsK
    hcanK hacc0 hm hDm hwin' hlate' hsepWK hT₀ φ hφ D T Kc hD hT hKc htr
  filter_upwards [hmain, Filter.Eventually.filter_mono hφt (hwin' T hT)] with n hn hw
  intro x hx v hav hvs hvT tr
  have hav'' : a' n ≤ v := by
    have h1 : (a' n : ℝ) ≤ v := hw.trans hvT
    exact h1
  have h := hn x hx v hav'' hvs hvT tr
  rw [hpt' n v hav'' hvs, hpt' n (σ n) (hav' n) le_rfl] at h
  exact h

theorem riemannianEDist_le_add_of_separation {K : ℕ → Surgery.Topology.RetainedCoreHistory.{u}} {t : ℕ → ℝ}
    (htl : ∀ n, (K n).time (Fin.last (K n).eventCount) < t n)
    (htK : ∀ n, t n < (K n).horizon)
    {Kh : ℕ → EventData.ObservedHistory.{u}} (hKh : Kh = fun n => (K n).toHistory)
    (σ : ∀ n, Icc (0 : ℝ) (Kh n).horizon) (y : ∀ n, ((Kh n).stageAt (σ n)).Carrier)
    (R : ℕ → ℝ) (hσ : ∀ n, (σ n : ℝ) = t n) (hRpos : ∀ n, 0 < R n)
    {a₀ : ℝ} (ha₀ : 0 ≤ a₀)
    (hpin : ∀ n (τ' : Icc (0 : ℝ) (Kh n).horizon) (x : ((Kh n).stageAt τ').Carrier),
      Surgery.Topology.InFixedHamiltonIveyRegion ((Kh n).stageMetric ((Kh n).activeStage τ') τ') (a₀ + τ') x)
    (Tn aSeed : ∀ n, Icc (0 : ℝ) (Kh n).horizon) (haT : ∀ n, aSeed n ≤ Tn n)
    (hsT : ∀ n, σ n ≤ Tn n) (has : ∀ n, aSeed n ≤ σ n)
    (pT : ∀ n, ((Kh n).stageAt (Tn n)).Carrier)
    (seedTrace : ∀ n, Surgery.Topology.BackwardPointTrace (Kh n) ((Kh n).activeStage (aSeed n))
      ((Kh n).activeStage (Tn n)) ((Kh n).activeStage_mono (haT n)) (pT n))
    (r L : ℕ → ℝ) (hL : Tendsto L atTop atTop)
    (hroom : ∀ n, (Tn n : ℝ) - r n ^ 2 / 2 ≤ σ n - L n ^ 2 / R n)
    (htime : ∀ n, 2 * r n ^ 2 < (Tn n : ℝ))
    (hsmall : ∀ n, DifferentialGeometry.RicciFlow.LongTime.hasSmallParabolicCurvature (Kh n) (Tn n) (pT n) (r n))
    (hclock : ∀ n, (aSeed n : ℝ) = (Tn n : ℝ) - r n ^ 2)
    (hRr : Tendsto (fun n => R n * r n ^ 2) atTop atTop)
    {p : ℕ → Surgery.Topology.CutoffParameters} {T₀ : ℕ → ℝ}
    (recordsK : ∀ n (i : Fin (K n).eventCount), T₀ n ≤ (K n).time i.succ →
      Surgery.Topology.GeometricCutoffRecord (K n).toHistory i (p n))
    (hcanK : ∀ n i hi b, ((recordsK n i hi).static b).hasCanonicalWindow)
    (hacc : ∀ n : ℕ, (p n).modelAccuracy ≤ 1 / ((n : ℝ) + 1))
    (hrad : ∀ n : ℕ, (n : ℝ) + 1 ≤ (p n).modelRadius)
    (hord : ∀ n : ℕ, n + 2 ≤ (p n).modelOrder)
    (hT₀ : ∀ B : ℝ, ∀ᶠ n in atTop, T₀ n ≤ (σ n : ℝ) - B / R n)
    (hsepWK : ∀ T : ℝ, 0 < T → ∀ C : ℝ, 0 ≤ C → ∀ᶠ n in atTop,
      ∀ (i : Fin (K n).eventCount) (hi : T₀ n ≤ (K n).time i.succ) b,
        (σ n : ℝ) - T / R n < (K n).time i.succ →
        2 * max (3 / (r n / 100) ^ 2) (C * R n) < ((recordsK n i hi).static b).neck.scale) :
    ∀ φ : ℕ → ℕ, StrictMono φ → ∀ D T Kc : ℝ, 0 < D → 0 < T → 0 ≤ Kc →
      (∀ᶠ n in map φ atTop, (Kh n).isTracedRegion (σ n) (y n) (2 * D / Real.sqrt (R n))
        (T / R n) (Kc * R n)) → ∀ᶠ n in map φ atTop,
      ∀ x ∈ riemannianBallOf ((Kh n).stageMetric ((Kh n).activeStage (σ n)) (σ n)) (y n)
          (D / Real.sqrt (R n)),
      ∀ (v : Icc (0 : ℝ) (Kh n).horizon) (hav : aSeed n ≤ v) (hvs : v ≤ σ n),
        (σ n : ℝ) - T / R n ≤ v →
      ∀ tr : Surgery.Topology.BackwardPointTrace (Kh n) ((Kh n).activeStage v) ((Kh n).activeStage (σ n))
          ((Kh n).activeStage_mono hvs) x,
        riemannianEDistOf ((Kh n).stageMetric ((Kh n).activeStage v) v)
            ((seedTrace n).point ((Kh n).activeStage v) ((Kh n).activeStage_mono hav)
              ((Kh n).activeStage_mono (hvs.trans (hsT n))))
            (tr.point ((Kh n).activeStage v) le_rfl ((Kh n).activeStage_mono hvs)) ≤
          riemannianEDistOf ((Kh n).stageMetric ((Kh n).activeStage (σ n)) (σ n))
              ((seedTrace n).point ((Kh n).activeStage (σ n)) ((Kh n).activeStage_mono (has n))
                ((Kh n).activeStage_mono (hsT n))) (y n) +
            ENNReal.ofReal (L n / 4 / Real.sqrt (R n)) := by
  subst hKh
  obtain ⟨ε₀, hε₀, hC⟩ := hdistC.{u}
  obtain ⟨N, hN⟩ := DifferentialGeometry.Analysis.Order.exists_add_nat_inv_le_and_lt hε₀ (DifferentialGeometry.Geometry.Neck.transitionEnd + 10)
  have hhalf : ∀ n, (Tn n : ℝ) - r n ^ 2 / 2 ≤ (σ n : ℝ) := fun n => by
    have : 0 ≤ L n ^ 2 / R n := div_nonneg (sq_nonneg _) (hRpos n).le
    linarith [hroom n]
  have hLsh : Tendsto (fun m => L (m + N) / 4) atTop atTop :=
    (tendsto_add_atTop_iff_nat (f := fun n => L n / 4) N).2 (hL.atTop_div_const (by norm_num))
  have hRrsh : Tendsto (fun m => R (m + N) * r (m + N) ^ 2) atTop atTop :=
    (tendsto_add_atTop_iff_nat (f := fun n => R n * r n ^ 2) N).2 hRr
  have hacc' : ∀ m : ℕ, (p (m + N)).modelAccuracy ≤ ε₀ := fun m =>
    (hacc (m + N)).trans (hN m).1
  have hord' : ∀ m : ℕ, 2 ≤ (p (m + N)).modelOrder := fun m => by
    have := hord (m + N)
    omega
  have hrad' : ∀ m : ℕ, DifferentialGeometry.Geometry.Neck.transitionEnd + 10 < (p (m + N)).modelRadius := fun m =>
    (hN m).2.trans_le (hrad (m + N))
  intro φ hφ D T Kc hD hT hKc htr
  have hφ' : StrictMono (fun m => φ (m + N) - N) := fun a b hab => by
    have h1 : φ (a + N) < φ (b + N) := hφ (Nat.add_lt_add_right hab N)
    have h2 : a + N ≤ φ (a + N) := hφ.id_le (a + N)
    exact Nat.sub_lt_sub_right ((Nat.le_add_left N a).trans h2) h1
  have htr' := (DifferentialGeometry.Analysis.eventually_map_shift_strictMono N hφ).1 htr
  have key := hC (fun m => K (m + N)) (fun m => t (m + N)) (fun m => htl (m + N))
    (fun m => htK (m + N)) (fun m => σ (m + N)) (fun m => y (m + N))
    (fun m => R (m + N)) (fun m => r (m + N)) (fun m => L (m + N) / 4) (fun m => Tn (m + N))
    (fun m => aSeed (m + N)) (fun m => haT (m + N)) (fun m => hsT (m + N))
    (fun m => has (m + N)) (fun m => pT (m + N)) (fun m => seedTrace (m + N))
    (fun m => (hσ (m + N)).le) (fun m => hhalf (m + N)) (fun m => htime (m + N))
    (Eventually.of_forall fun m => hRpos (m + N)) hLsh (fun m => hsmall (m + N))
    (fun m => hclock (m + N)) hRrsh ha₀
    (fun m => hpin (m + N)) (fun m => p (m + N)) (fun m => T₀ (m + N))
    (fun m => recordsK (m + N)) (fun m => hcanK (m + N)) hacc' hord' hrad'
    (fun T' hT' C hC' => (tendsto_add_atTop_nat N).eventually (hsepWK T' hT' C hC'))
    (fun T' _ => (tendsto_add_atTop_nat N).eventually (hT₀ T')) _ hφ' D T Kc hD hT hKc htr'
  refine (DifferentialGeometry.Analysis.eventually_map_shift_strictMono N hφ).2 ?_
  exact key

theorem neck_scale_gt_of_nominal_radius_small {K : ℕ → Surgery.Topology.RetainedCoreHistory.{u}} {T₀ : ℕ → ℝ}
    {p : ℕ → Surgery.Topology.CutoffParameters}
    (recordsK : ∀ n (i : Fin (K n).eventCount), T₀ n ≤ (K n).time i.succ →
      Surgery.Topology.GeometricCutoffRecord (K n).toHistory i (p n))
    {s t Tn r R ρn : ℕ → ℝ}
    (htl : ∀ n, (K n).time (Fin.last (K n).eventCount) < t n) (htT : ∀ n, t n ≤ Tn n)
    (hhalf : ∀ n, Tn n - r n ^ 2 / 2 ≤ s n) (htime : ∀ n, 2 * r n ^ 2 < Tn n)
    (hRpos : ∀ n, 0 < R n) (hRr : Tendsto (fun n => R n * r n ^ 2) atTop atTop)
    (hsel4 : ∀ n, R n ≤ (ρn n ^ 2)⁻¹)
    (hδ : ∀ᶠ n in atTop, ∀ (i : Fin (K n).eventCount),
      (K n).time i.succ ∈ Icc (Tn n / 2) (Tn n) →
      (p n).recenterConstant * (p n).delta ((K n).time i.succ) ≤ 1 / 2)
    (hsm : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ (i : Fin (K n).eventCount),
      (K n).time i.succ ∈ Icc (Tn n / 2) (Tn n) → ∀ (hi : T₀ n ≤ (K n).time i.succ) h,
        (recordsK n i hi).nominalRadius h ≤ ε * ρn n) :
    ∀ T : ℝ, ∀ C : ℝ, ∀ᶠ n in atTop,
      ∀ (i : Fin (K n).eventCount) (hi : T₀ n ≤ (K n).time i.succ) b,
        s n - T / R n < (K n).time i.succ →
        2 * max (3 / (r n / 100) ^ 2) (C * R n) < ((recordsK n i hi).static b).neck.scale := by
  intro T C
  set M : ℝ := max C 1 with hMdef
  have hM1 : 1 ≤ M := le_max_right _ _
  have hM0 : 0 < M := by linarith
  set ε : ℝ := 1 / (4 * M) with hεdef
  have hε : 0 < ε := by positivity
  have h4 : 4 * M * ε = 1 := by
    rw [hεdef]
    field_simp
  have hε1 : ε < 1 := by nlinarith
  filter_upwards [hsm ε hε, hδ, hRr.eventually_ge_atTop (max 30000 (4 * T))] with n hsmn hδn hRrn
  intro i hi b hwin
  have hR := hRpos n
  have hx : 30000 ≤ R n * r n ^ 2 := (le_max_left _ _).trans hRrn
  have hx4 : 4 * T ≤ R n * r n ^ 2 := (le_max_right _ _).trans hRrn
  have hr2 : 0 < r n ^ 2 := by
    rcases (sq_nonneg (r n)).lt_or_eq with h | h
    · exact h
    · rw [← h, mul_zero] at hx
      linarith
  have hTR : T / R n ≤ r n ^ 2 / 4 := by
    rw [div_le_iff₀ hR]
    nlinarith
  have hle : i.succ ≤ Fin.last (K n).eventCount := Fin.le_last _
  have hti_hi : (K n).time i.succ ≤ Tn n :=
    ((K n).time_strictMono.monotone hle).trans ((htl n).le.trans (htT n))
  have hti_lo : Tn n / 2 ≤ (K n).time i.succ := by
    have h1 := hhalf n
    have h2 := htime n
    have h3 := sq_nonneg (r n)
    linarith
  have hnom := hsmn i ⟨hti_lo, hti_hi⟩ hi ⟨b.1.1⟩
  have hS := static_scale_ge_of_recenter (recordsK n i hi) (hδn i ⟨hti_lo, hti_hi⟩) b
  set rn := (recordsK n i hi).nominalRadius ⟨b.1.1⟩
  have hrn : 0 < rn := (recordsK n i hi).nominal_pos _
  set ρ0 := ρn n
  have hερ : 0 < ε * ρ0 := hrn.trans_le hnom
  have hρ : 0 < ρ0 := pos_of_mul_pos_right hερ hε.le
  have hRρ : R n * ρ0 ^ 2 ≤ 1 := by
    have h := mul_le_mul_of_nonneg_right (hsel4 n) (sq_nonneg ρ0)
    rwa [inv_mul_cancel₀ (pow_pos hρ 2).ne'] at h
  have hrn2 : rn ^ 2 ≤ ε ^ 2 * ρ0 ^ 2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ hrn.le hnom 2
  have h3 : 3 / (r n / 100) ^ 2 ≤ R n := by
    have hpos : 0 < (r n / 100) ^ 2 := by
      have e : (r n / 100) ^ 2 = r n ^ 2 / 10000 := by ring
      rw [e]
      exact div_pos hr2 (by norm_num)
    rw [div_le_iff₀ hpos]
    have e : R n * (r n / 100) ^ 2 = R n * r n ^ 2 / 10000 := by ring
    rw [e]
    linarith
  have hmax : max (3 / (r n / 100) ^ 2) (C * R n) ≤ M * R n :=
    max_le (h3.trans (le_mul_of_one_le_left hR.le hM1))
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hR.le)
  have hkey : 2 * (M * R n) * (2 * rn ^ 2) < 1 := by
    have h4MR : 0 ≤ 4 * M * R n := mul_nonneg (mul_nonneg (by norm_num) hM0.le) hR.le
    calc 2 * (M * R n) * (2 * rn ^ 2) = 4 * M * R n * rn ^ 2 := by ring
      _ ≤ 4 * M * R n * (ε ^ 2 * ρ0 ^ 2) := mul_le_mul_of_nonneg_left hrn2 h4MR
      _ = (4 * M * ε) * ε * (R n * ρ0 ^ 2) := by ring
      _ ≤ (4 * M * ε) * ε * 1 :=
        mul_le_mul_of_nonneg_left hRρ (mul_nonneg (by rw [h4]; norm_num) hε.le)
      _ = ε := by rw [h4]; ring
      _ < 1 := hε1
  have hpos2 : 0 < 2 * rn ^ 2 := mul_pos two_pos (pow_pos hrn 2)
  have hlt : 2 * (M * R n) < (2 * rn ^ 2)⁻¹ := by
    rw [← one_div]
    exact (lt_div_iff₀ hpos2).2 hkey
  calc 2 * max (3 / (r n / 100) ^ 2) (C * R n) ≤ 2 * (M * R n) := by linarith
    _ < (2 * rn ^ 2)⁻¹ := hlt
    _ ≤ ((recordsK n i hi).static b).neck.scale := hS

end DifferentialGeometry.RicciFlow.LongTime
