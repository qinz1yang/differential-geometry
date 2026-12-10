module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.LastSlabClosure

public section

set_option autoImplicit false


open Set Function Filter
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold NNReal Topology ContDiff ENNReal

namespace DifferentialGeometry.RicciFlow.LongTime
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

theorem _root_.DifferentialGeometry.RicciFlow.EventData.ObservedHistory.first_exit_distance_backward_on_terminal_slab (H : EventData.ObservedHistory.{u})
    {a t ℓ : ℝ} (hℓ : 0 < ℓ) (hat : a ≤ t) (ha : H.time (Fin.last H.eventCount) ≤ a)
    (ht : t < H.horizon) (p q : (H.stage (Fin.last H.eventCount)).Carrier) {X : ℝ≥0∞}
    (hmargin : riemannianEDistOf (H.stageMetric (Fin.last H.eventCount) t) p q +
      ENNReal.ofReal ((8 / ℓ) * (t - a)) < X)
    (hRic : ∀ s ∈ Ioo a t,
      riemannianEDistOf (H.stageMetric (Fin.last H.eventCount) s) p q < X →
      ∀ z : (H.stage (Fin.last H.eventCount)).Carrier, ∀ ξ : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel z,
      (riemannianEDistOf (H.stageMetric (Fin.last H.eventCount) s) p z < ENNReal.ofReal ℓ ∨
        riemannianEDistOf (H.stageMetric (Fin.last H.eventCount) s) q z < ENNReal.ofReal ℓ) →
      ricciTensor (H.stageMetric (Fin.last H.eventCount) s) z ξ ξ ≤
        (3 / ℓ ^ 2) * (H.stageMetric (Fin.last H.eventCount) s).inner z ξ ξ) :
    ∀ s ∈ Icc a t, riemannianEDistOf (H.stageMetric (Fin.last H.eventCount) s) p q ≤
      riemannianEDistOf (H.stageMetric (Fin.last H.eventCount) t) p q +
        ENNReal.ofReal ((8 / ℓ) * (t - s)) := by
  refine DifferentialGeometry.Analysis.ODE.le_add_of_forall_lt_ennreal
    (f := fun s => riemannianEDistOf (H.stageMetric (Fin.last H.eventCount) s) p q)
    (a := a) (t := t) (C := 8 / ℓ) (X := X) hat ?_ ?_ ?_ ?_
  · positivity
  · intro s hs hgood
    exact H.edist_le_add_of_ricci hℓ hs.2 (ha.trans hs.1) ht.le p q
      (fun r hr z ξ hz => hRic r ⟨lt_of_le_of_lt hs.1 hr.1, hr.2⟩ (hgood r hr) z ξ hz)
  · intro s hs hX
    have hlt : H.time (Fin.last H.eventCount) < H.horizon :=
      lt_of_le_of_lt ha (hat.trans_lt ht)
    have hmid : a < (a + s) / 2 := by linarith [hs.1]
    have hmidlt : (a + s) / 2 < s := by linarith [hs.1]
    have hmidreg : H.time (Fin.last H.eventCount) < (a + s) / 2 := lt_of_le_of_lt ha hmid
    have hX' : riemannianEDistOf ((H.finalSlab hlt).flow.metric s) p q < X := by
      rwa [EventData.ObservedHistory.stageMetric_last_of_lt (h := hlt)] at hX
    obtain ⟨s₁, has₁, hs₁, hnear⟩ := Local.edist_lt_near_left (H.finalSlab hlt).flow
      (H.finalSlab hlt).equation hmidlt
      (fun r hr => ⟨hmidreg.trans_le hr.1, lt_of_le_of_lt (hr.2.trans hs.2) ht⟩) p q hX'
    refine ⟨s₁, ⟨hmid.le.trans has₁, hs₁⟩, fun u hu => ?_⟩
    rw [EventData.ObservedHistory.stageMetric_last_of_lt (h := hlt)]
    exact hnear u hu
  · exact hmargin

theorem _root_.DifferentialGeometry.RicciFlow.EventData.ObservedHistory.seed_trace_distance_on_first_exit_window (H : EventData.ObservedHistory.{u})
    {Tn aSeed : Icc (0 : ℝ) H.horizon} (haT : aSeed ≤ Tn) {pT : (H.stageAt Tn).Carrier} {r : ℝ}
    (hsmall : DifferentialGeometry.RicciFlow.LongTime.hasSmallParabolicCurvature H Tn pT r)
    (hclock : (aSeed : ℝ) = (Tn : ℝ) - r ^ 2)
    (seedTrace : Surgery.Topology.BackwardPointTrace H (H.activeStage aSeed) (H.activeStage Tn)
      (H.activeStage_mono haT) pT)
    {a₀ : ℝ} (ha₀ : 0 ≤ a₀)
    (hpin : ∀ (t : Icc (0 : ℝ) H.horizon) (x : (H.stageAt t).Carrier),
      Surgery.Topology.InFixedHamiltonIveyRegion (H.stageMetric (H.activeStage t) t) (a₀ + t) x)
    (h1 : H.activeStage aSeed ≤ Fin.last H.eventCount)
    (h2 : Fin.last H.eventCount ≤ H.activeStage Tn)
    (y x : (H.stage (Fin.last H.eventCount)).Carrier)
    {dσ : ℝ≥0∞} {A R L C D T τ σ : ℝ} (hdσ : dσ = ENNReal.ofReal A) (hA : 0 ≤ A)
    (hR : 0 < R) (hC1 : 1 ≤ C)
    (hRr : 2500 * max 1 (2 * Real.sqrt 3 * (C / 2 + max C (2 * Real.exp 4))) ≤ R * r ^ 2)
    (hL : max D 0 +
      8 * Real.sqrt (max 1 (2 * Real.sqrt 3 * (C / 2 + max C (2 * Real.exp 4)))) * max T 0 ≤ L)
    (hyO : riemannianEDistOf (H.stageMetric (Fin.last H.eventCount) σ)
      (seedTrace.point (Fin.last H.eventCount) h1 h2) y ≤ dσ)
    (hxy : x ∈ riemannianBallOf (H.stageMetric (Fin.last H.eventCount) σ) y (D / Real.sqrt R))
    (hτT : σ - T / R ≤ τ) (hτσ : τ ≤ σ) (hτ1 : H.time (Fin.last H.eventCount) ≤ τ)
    (hσ2 : σ < H.horizon) (haτ : (aSeed : ℝ) ≤ τ) (hσT : σ ≤ Tn) (hRτ : 1 ≤ R * τ)
    (hscal : ∀ s : ℝ, σ - T / R < s → s < σ → H.time (Fin.last H.eventCount) < s →
      riemannianEDistOf (H.stageMetric (Fin.last H.eventCount) s)
          (seedTrace.point (Fin.last H.eventCount) h1 h2) x ≤
        dσ + ENNReal.ofReal (L / Real.sqrt R) →
      ∀ z : (H.stage (Fin.last H.eventCount)).Carrier,
        riemannianEDistOf (H.stageMetric (Fin.last H.eventCount) s) x z <
          ENNReal.ofReal (1 / Real.sqrt (C * R)) →
        metricScalarAt (H.stageMetric (Fin.last H.eventCount) s) z ≤ C * R) :
    riemannianEDistOf (H.stageMetric (Fin.last H.eventCount) τ)
        (seedTrace.point (Fin.last H.eventCount) h1 h2) x ≤
      dσ + ENNReal.ofReal (L / Real.sqrt R) := by
  set K := max 1 (2 * Real.sqrt 3 * (C / 2 + max C (2 * Real.exp 4))) with hKdef
  have hK1 : 1 ≤ K := le_max_left _ _
  have hC : 0 ≤ C := by linarith
  have : 1 ≤ Real.sqrt 3 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_le_sqrt (by norm_num)
  have hCK : C ≤ K := by
    refine le_trans ?_ (le_max_right _ _)
    have : C ≤ max C (2 * Real.exp 4) := le_max_left _ _
    nlinarith
  have hr : 0 < r := hsmall.1
  obtain ⟨hℓr, hKr, hKℓ, -⟩ := LongTime.Dist.seq_scale_bounds hK1 hR hr hRr
  have : 0 < Real.sqrt K := Real.sqrt_pos.2 (by linarith)
  have hsR : 0 < Real.sqrt R := Real.sqrt_pos.2 hR
  have hℓ : 0 < 1 / Real.sqrt K / Real.sqrt R := by positivity
  have hℓCR : 1 / Real.sqrt K / Real.sqrt R ≤ 1 / Real.sqrt (C * R) := by
    have hCR : Real.sqrt (C * R) ≤ Real.sqrt K * Real.sqrt R := by
      rw [← Real.sqrt_mul (by linarith)]
      exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hCK hR.le)
    rw [div_div]
    exact one_div_le_one_div_of_le (Real.sqrt_pos.2 (by positivity)) hCR
  have hKC : 2 * Real.sqrt 3 * (C / 2 + max C (2 * Real.exp 4)) * R ≤ K * R :=
    mul_le_mul_of_nonneg_right (le_max_right _ _) hR.le
  have : 0 ≤ max D 0 := le_max_right _ _
  have : 0 ≤ max T 0 := le_max_right _ _
  have : 0 ≤ L := by
    have : 0 ≤ 8 * Real.sqrt K * max T 0 := by positivity
    linarith
  have := Local.drift_le (by linarith : (0 : ℝ) < K) hR le_rfl hτT
  have hdr0 : 0 ≤ 8 / (1 / Real.sqrt K / Real.sqrt R) * (σ - τ) :=
    mul_nonneg (by positivity) (by linarith)
  have hyx : riemannianEDistOf (H.stageMetric (Fin.last H.eventCount) σ) y x <
      ENNReal.ofReal (max D 0 / Real.sqrt R) :=
    lt_of_lt_of_le hxy (ENNReal.ofReal_le_ofReal
      (div_le_div_of_nonneg_right (le_max_left _ _) hsR.le))
  have hyO' : riemannianEDistOf (H.stageMetric (Fin.last H.eventCount) σ)
      (seedTrace.point (Fin.last H.eventCount) h1 h2) y ≤ ENNReal.ofReal A := hdσ ▸ hyO
  have hd2 : riemannianEDistOf (H.stageMetric (Fin.last H.eventCount) σ)
        (seedTrace.point (Fin.last H.eventCount) h1 h2) y +
      riemannianEDistOf (H.stageMetric (Fin.last H.eventCount) σ) y x <
      ENNReal.ofReal A + ENNReal.ofReal (max D 0 / Real.sqrt R) :=
    ENNReal.add_lt_add_of_le_of_lt (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hyO') hyO' hyx
  have hd3 : ENNReal.ofReal A + ENNReal.ofReal (max D 0 / Real.sqrt R) +
        ENNReal.ofReal (8 / (1 / Real.sqrt K / Real.sqrt R) * (σ - τ)) ≤
      dσ + ENNReal.ofReal (L / Real.sqrt R) := by
    rw [← ENNReal.ofReal_add hA (by positivity), ← ENNReal.ofReal_add (by positivity) hdr0, hdσ,
      ← ENNReal.ofReal_add hA (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have : max D 0 / Real.sqrt R + 8 * Real.sqrt K * max T 0 / Real.sqrt R =
        (max D 0 + 8 * Real.sqrt K * max T 0) / Real.sqrt R := by ring
    have : (max D 0 + 8 * Real.sqrt K * max T 0) / Real.sqrt R ≤ L / Real.sqrt R :=
      div_le_div_of_nonneg_right hL hsR.le
    linarith
  have hmargin : riemannianEDistOf (H.stageMetric (Fin.last H.eventCount) σ)
        (seedTrace.point (Fin.last H.eventCount) h1 h2) x +
      ENNReal.ofReal (8 / (1 / Real.sqrt K / Real.sqrt R) * (σ - τ)) <
      dσ + ENNReal.ofReal (L / Real.sqrt R) :=
    calc riemannianEDistOf (H.stageMetric (Fin.last H.eventCount) σ)
          (seedTrace.point (Fin.last H.eventCount) h1 h2) x +
          ENNReal.ofReal (8 / (1 / Real.sqrt K / Real.sqrt R) * (σ - τ)) ≤
        (riemannianEDistOf (H.stageMetric (Fin.last H.eventCount) σ)
            (seedTrace.point (Fin.last H.eventCount) h1 h2) y +
          riemannianEDistOf (H.stageMetric (Fin.last H.eventCount) σ) y x) +
          ENNReal.ofReal (8 / (1 / Real.sqrt K / Real.sqrt R) * (σ - τ)) :=
          add_le_add (riemannianEDistOf_triangle _ _ _ _) le_rfl
      _ < ENNReal.ofReal A + ENNReal.ofReal (max D 0 / Real.sqrt R) +
          ENNReal.ofReal (8 / (1 / Real.sqrt K / Real.sqrt R) * (σ - τ)) :=
          ENNReal.add_lt_add_right ENNReal.ofReal_ne_top hd2
      _ ≤ dσ + ENNReal.ofReal (L / Real.sqrt R) := hd3
  have hfe := H.first_exit_distance_backward_on_terminal_slab hℓ hτσ hτ1 hσ2
    (seedTrace.point (Fin.last H.eventCount) h1 h2) x hmargin
    (fun s hs hgood => H.ricciTensor_le_of_seed_trace_or_scalar_bound haT hsmall hclock seedTrace ha₀ hpin h1 h2 x
      hR hℓ hKℓ hℓr hKr hC hKC (hτ1.trans_lt hs.1) (haτ.trans hs.1.le)
      (hs.2.le.trans hσT) (hRτ.trans (mul_le_mul_of_nonneg_left hs.1.le hR.le))
      (fun z hz => hscal s (lt_of_le_of_lt hτT hs.1) hs.2 (hτ1.trans_lt hs.1) hgood.le z
        (hz.trans_le (ENNReal.ofReal_le_ofReal hℓCR)))) τ ⟨le_rfl, hτσ⟩
  exact (lt_of_le_of_lt hfe hmargin).le

theorem _root_.DifferentialGeometry.RicciFlow.EventData.ObservedHistory.edist_le_add_of_scalar_bound_on_stage (H : EventData.ObservedHistory.{u})
    {Tn aSeed : Icc (0 : ℝ) H.horizon} (haT : aSeed ≤ Tn) {pT : (H.stageAt Tn).Carrier} {r : ℝ}
    (hsmall : DifferentialGeometry.RicciFlow.LongTime.hasSmallParabolicCurvature H Tn pT r)
    (hclock : (aSeed : ℝ) = (Tn : ℝ) - r ^ 2)
    (seedTrace : Surgery.Topology.BackwardPointTrace H (H.activeStage aSeed) (H.activeStage Tn)
      (H.activeStage_mono haT) pT)
    {a₀ : ℝ} (ha₀ : 0 ≤ a₀)
    (hpin : ∀ (t : Icc (0 : ℝ) H.horizon) (x : (H.stageAt t).Carrier),
      Surgery.Topology.InFixedHamiltonIveyRegion (H.stageMetric (H.activeStage t) t) (a₀ + t) x)
    {kv kσ : Fin (H.eventCount + 1)} (hkk : kv = kσ) (he : kσ = Fin.last H.eventCount)
    (h1v : H.activeStage aSeed ≤ kv) (h2v : kv ≤ H.activeStage Tn)
    (h1σ : H.activeStage aSeed ≤ kσ) (h2σ : kσ ≤ H.activeStage Tn) (hle : kv ≤ kσ)
    (y x : (H.stage kσ).Carrier) (tr : Surgery.Topology.BackwardPointTrace H kv kσ hle x)
    {A R L C D T v σ : ℝ}
    (hdσ : riemannianEDistOf (H.stageMetric kσ σ) (seedTrace.point kσ h1σ h2σ) y =
      ENNReal.ofReal A) (hA : 0 ≤ A) (hR : 0 < R) (hC1 : 1 ≤ C)
    (hRr : 2500 * max 1 (2 * Real.sqrt 3 * (C / 2 + max C (2 * Real.exp 4))) ≤ R * r ^ 2)
    (hL : max D 0 +
      8 * Real.sqrt (max 1 (2 * Real.sqrt 3 * (C / 2 + max C (2 * Real.exp 4)))) * max T 0 ≤ L)
    (hxy : x ∈ riemannianBallOf (H.stageMetric kσ σ) y (D / Real.sqrt R))
    (hvT : σ - T / R ≤ v) (hvσ : v ≤ σ) (hv1 : H.time kσ ≤ v) (hσ2 : σ < H.horizon)
    (hav : (aSeed : ℝ) ≤ v) (hσT : σ ≤ Tn) (hRv : 1 ≤ R * v)
    (hscal : ∀ s : ℝ, σ - T / R < s → s < σ → H.time kσ < s →
      riemannianEDistOf (H.stageMetric kσ s) (seedTrace.point kσ h1σ h2σ) x ≤
        riemannianEDistOf (H.stageMetric kσ σ) (seedTrace.point kσ h1σ h2σ) y +
          ENNReal.ofReal (L / Real.sqrt R) →
      ∀ z : (H.stage kσ).Carrier,
        riemannianEDistOf (H.stageMetric kσ s) x z < ENNReal.ofReal (1 / Real.sqrt (C * R)) →
        metricScalarAt (H.stageMetric kσ s) z ≤ C * R) :
    riemannianEDistOf (H.stageMetric kv v) (seedTrace.point kv h1v h2v) (tr.point kv le_rfl hle) ≤
      riemannianEDistOf (H.stageMetric kσ σ) (seedTrace.point kσ h1σ h2σ) y +
        ENNReal.ofReal (L / Real.sqrt R) := by
  subst hkk
  subst he
  have hpt : tr.point (Fin.last H.eventCount) le_rfl hle = x := tr.endpoint_eq
  rw [hpt]
  exact H.seed_trace_distance_on_first_exit_window haT hsmall hclock seedTrace ha₀ hpin h1σ h2σ y x hdσ
    hA hR hC1 hRr hL le_rfl hxy hvT hvσ hv1 hσ2 hav hσT hRv
    (fun s hs1 hs2 hs3 hs4 z hz => hscal s hs1 hs2 hs3 hs4 z hz)

theorem _root_.DifferentialGeometry.RicciFlow.EventData.ObservedHistory.uniform_seed_trace_distance_of_first_exit_on_stage (Kh : ℕ → EventData.ObservedHistory.{u})
    (Tn aSeed σ : ∀ n, Icc (0 : ℝ) (Kh n).horizon)
    (haT : ∀ n, aSeed n ≤ Tn n) (hsT : ∀ n, σ n ≤ Tn n) (has : ∀ n, aSeed n ≤ σ n)
    (pT : ∀ n, ((Kh n).stageAt (Tn n)).Carrier)
    (seedTrace : ∀ n, Surgery.Topology.BackwardPointTrace (Kh n) ((Kh n).activeStage (aSeed n))
      ((Kh n).activeStage (Tn n)) ((Kh n).activeStage_mono (haT n)) (pT n))
    (y : ∀ n, ((Kh n).stageAt (σ n)).Carrier) (R L : ℕ → ℝ) (hR : ∀ n, 0 < R n)
    (r : ℕ → ℝ) (hL : Tendsto L atTop atTop)
    (hsmall : ∀ n, DifferentialGeometry.RicciFlow.LongTime.hasSmallParabolicCurvature (Kh n) (Tn n) (pT n) (r n))
    (hclock : ∀ n, (aSeed n : ℝ) = (Tn n : ℝ) - r n ^ 2)
    (hRr : Tendsto (fun n => R n * r n ^ 2) atTop atTop)
    (hwin : ∀ T : ℝ, 0 < T → ∀ᶠ n in atTop, (aSeed n : ℝ) ≤ σ n - T / R n)
    {a₀ : ℝ} (ha₀ : 0 ≤ a₀)
    (hpin : ∀ n (τ' : Icc (0 : ℝ) (Kh n).horizon) (x : ((Kh n).stageAt τ').Carrier),
      Surgery.Topology.InFixedHamiltonIveyRegion ((Kh n).stageMetric ((Kh n).activeStage τ') τ') (a₀ + τ') x)
    (hσfin : ∀ n, (Kh n).activeStage (σ n) = Fin.last (Kh n).eventCount)
    (hσlt : ∀ n, (σ n : ℝ) < (Kh n).horizon)
    (hscalW : EventData.ObservedHistory.hscalW Kh Tn aSeed σ haT hsT has pT seedTrace y R L) :
    ∀ D T : ℝ, 0 < D → 0 < T → ∀ᶠ n in atTop,
      ∀ x ∈ riemannianBallOf ((Kh n).stageMetric ((Kh n).activeStage (σ n)) (σ n)) (y n)
          (D / Real.sqrt (R n)),
      ∀ (v : Icc (0 : ℝ) (Kh n).horizon) (hav : aSeed n ≤ v) (hvs : v ≤ σ n),
        (σ n : ℝ) - T / R n ≤ v →
        (Kh n).activeStage v = (Kh n).activeStage (σ n) →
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
  intro D T hD hT
  obtain ⟨C, hC, hev⟩ := EventData.ObservedHistory.anchor_scalar_bound_of_last_slab Kh Tn aSeed σ haT hsT has pT
    seedTrace y R L hσfin hscalW D T hD hT
  filter_upwards [hev, hwin (T + 1) (by linarith),
    hL.eventually_ge_atTop (max D 0 +
      8 * Real.sqrt (max 1 (2 * Real.sqrt 3 * (C / 2 + max C (2 * Real.exp 4)))) * max T 0),
    hRr.eventually_ge_atTop
      (2500 * max 1 (2 * Real.sqrt 3 * (C / 2 + max C (2 * Real.exp 4))))]
    with n hn hwn hLn hrn
  intro x hx v hav hvs hvT hvσ tr
  have hRn := hR n
  by_cases htop : riemannianEDistOf ((Kh n).stageMetric ((Kh n).activeStage (σ n)) (σ n))
      ((seedTrace n).point ((Kh n).activeStage (σ n)) ((Kh n).activeStage_mono (has n))
        ((Kh n).activeStage_mono (hsT n))) (y n) = ⊤
  · rw [htop, top_add]
    exact le_top
  have hv1 : (Kh n).time ((Kh n).activeStage (σ n)) ≤ v := by
    have h := (Kh n).activeStage_time_le v
    rwa [hvσ] at h
  have hvσ' : (v : ℝ) ≤ σ n := hvs
  have hav' : (aSeed n : ℝ) ≤ v := hav
  have hRv : 1 ≤ R n * v := by
    have : (0 : ℝ) ≤ aSeed n := (aSeed n).2.1
    have e1 : R n * ((T + 1) / R n) = T + 1 := by field_simp
    have e2 : R n * (T / R n) = T := by field_simp
    have h3 : 0 ≤ R n * σ n - R n * ((T + 1) / R n) := by
      rw [← mul_sub]
      exact mul_nonneg hRn.le (by linarith)
    have h4 : R n * σ n - R n * (T / R n) ≤ R n * v := by
      rw [← mul_sub]
      exact mul_le_mul_of_nonneg_left hvT hRn.le
    rw [e1] at h3
    rw [e2] at h4
    linarith
  exact (Kh n).edist_le_add_of_scalar_bound_on_stage (haT n) (hsmall n) (hclock n) (seedTrace n) ha₀ (hpin n)
    hvσ (hσfin n) ((Kh n).activeStage_mono hav) ((Kh n).activeStage_mono (hvs.trans (hsT n)))
    ((Kh n).activeStage_mono (has n)) ((Kh n).activeStage_mono (hsT n))
    ((Kh n).activeStage_mono hvs) (y n) x tr (ENNReal.ofReal_toReal htop).symm
    ENNReal.toReal_nonneg hRn hC hrn hLn hx hvT hvσ' hv1 (hσlt n) hav' (hsT n) hRv (hn x hx)

theorem hfinalBranch_slab {K : ℕ → Surgery.Topology.RetainedCoreHistory.{u}} {t : ℕ → ℝ}
    (htl : ∀ n, (K n).time (Fin.last (K n).eventCount) < t n) (htK : ∀ n, t n < (K n).horizon)
    (Kh : ℕ → EventData.ObservedHistory.{u}) (hKh : Kh = fun n => (K n).toHistory)
    (σ : ∀ n, Icc (0 : ℝ) (Kh n).horizon) (hσ : ∀ n, (σ n : ℝ) = t n) :
    (∀ n, (Kh n).activeStage (σ n) = Fin.last (Kh n).eventCount) ∧
      ∀ n, (σ n : ℝ) < (Kh n).horizon := by
  subst hKh
  refine ⟨fun n => ?_, fun n => ?_⟩
  · exact (K n).toHistory.activeStage_eq_last_of_time_last_le (σ n)
      (by rw [hσ n]; exact (htl n).le)
  · rw [hσ n]
    exact htK n

end DifferentialGeometry.RicciFlow.LongTime
