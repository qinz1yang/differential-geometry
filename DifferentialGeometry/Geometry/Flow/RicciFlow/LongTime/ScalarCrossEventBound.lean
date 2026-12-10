module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.ScalarSameSlabBound
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.TracedBallSurvival

public section

set_option autoImplicit false

noncomputable section

open Set Filter
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open scoped Manifold NNReal Topology ContDiff ENNReal

namespace DifferentialGeometry.RicciFlow.EventData.ObservedHistory
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

universe u


open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

theorem scalar_le_of_normSq_le {M : Type*} [TopologicalSpace M]
    [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace M] [IsManifold DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ M] [T2Space M]
    (g : SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel M) (x : M) {C : ℝ}
    (h : normSq0S g x 4 (metricRm04At g x) ≤ C ^ 2) : metricScalarAt g x ≤ 9 * |C| := by
  have hfin : Module.finrank ℝ (TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel x) = 3 := by
    change Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3
    simp
  have h1 := scalar_abs_le_rm g x
  rw [hfin] at h1
  have h2 : Real.sqrt (normSq0S g x 4 (metricRm04At g x)) ≤ |C| := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt h
  have h3 := le_abs_self (metricScalarAt g x)
  push_cast at h1
  nlinarith

theorem scalar_le_crossEvent_of_isTracedRegion (H : ObservedHistory.{u})
    (s : Icc (0 : ℝ) H.horizon) (y : (H.stageAt s).Carrier) {ρ θ K r ℓ : ℝ}
    (htr : H.isTracedRegion s y ρ θ K) (hK : 0 ≤ K) (hℓ : 0 < ℓ)
    (hrad : r + Real.exp (9 * K * θ) * ℓ ≤ ρ)
    (x : (H.stageAt s).Carrier)
    (hx : x ∈ riemannianBallOf (H.stageMetric (H.activeStage s) s) y r)
    (v : Icc (0 : ℝ) H.horizon) (hvs : v ≤ s) (hvθ : (s : ℝ) - θ ≤ v)
    (tr : Surgery.Topology.BackwardPointTrace H (H.activeStage v) (H.activeStage s) (H.activeStage_mono hvs) x)
    (e : Fin H.eventCount) (h3 : H.activeStage v ≤ e.castSucc)
    (h4 : e.succ ≤ H.activeStage s) (t' : ℝ)
    (hvt : (v : ℝ) < t') (hlo : H.time e.castSucc < t') (hhi : t' < H.time e.succ)
    (z : (H.stage e.castSucc).Carrier)
    (hz : riemannianEDistOf (H.stageMetric e.castSucc t')
        (tr.point e.castSucc h3 (e.castSucc_lt_succ.le.trans h4)) z < ENNReal.ofReal ℓ) :
    metricScalarAt (H.stageMetric e.castSucc t') z ≤ 9 * K := by
  have hjs : e.castSucc ≤ H.activeStage s := e.castSucc_lt_succ.le.trans h4
  have ht's : t' ≤ s := by
    have h1 := H.time_strictMono.monotone h4
    have h2 := H.activeStage_time_le s
    linarith
  have hdom : t' ∈ H.stageDomain e.castSucc := by
    simp only [ObservedHistory.stageDomain, Fin.lastCases_castSucc, Set.mem_Ico]
    exact ⟨hlo.le, hhi⟩
  obtain ⟨-, -, -, -, -, hRm⟩ := H.exists_traced_ball_survival s y htr hK hℓ hrad x hx
    e.castSucc hjs (tr.restrictFirst h3 hjs) t' (by linarith) ht's hdom z hz
  have h := scalar_le_of_normSq_le (H.stageMetric e.castSucc t') z hRm
  rwa [abs_of_nonneg hK] at h

theorem hscal_crossEvent_of_traced {Hs : ℕ → ObservedHistory.{u}}
    {s : ∀ n, Icc (0 : ℝ) (Hs n).horizon} {y : ∀ n, ((Hs n).stageAt (s n)).Carrier}
    {aSeed : ∀ n, Icc (0 : ℝ) (Hs n).horizon} {R : ℕ → ℝ}
    {l : Filter ℕ} (hR : ∀ᶠ n in l, 0 < R n) {D T K ℓ₀ : ℝ} (hK : 0 ≤ K) (hℓ₀ : 0 < ℓ₀)
    (hℓD : ℓ₀ * Real.exp (9 * K * T) ≤ D)
    (htr : ∀ᶠ n in l, (Hs n).isTracedRegion (s n) (y n) (2 * D / Real.sqrt (R n)) (T / R n)
      (K * R n)) :
    ∀ᶠ n in l,
      ∀ x ∈ riemannianBallOf ((Hs n).stageMetric ((Hs n).activeStage (s n)) (s n)) (y n)
          (D / Real.sqrt (R n)),
        ∀ (v : Icc (0 : ℝ) (Hs n).horizon) (_hav : aSeed n ≤ v) (hvs : v ≤ s n),
          (s n : ℝ) - T / R n ≤ v →
        ∀ tr : Surgery.Topology.BackwardPointTrace (Hs n) ((Hs n).activeStage v) ((Hs n).activeStage (s n))
          ((Hs n).activeStage_mono hvs) x,
        ∀ (e : Fin (Hs n).eventCount) (h3 : (Hs n).activeStage v ≤ e.castSucc)
          (h4 : e.succ ≤ (Hs n).activeStage (s n)) (t' : ℝ),
          (v : ℝ) < t' → (Hs n).time e.castSucc < t' → t' < (Hs n).time e.succ →
        ∀ z : ((Hs n).stage e.castSucc).Carrier,
          riemannianEDistOf ((Hs n).stageMetric e.castSucc t')
              (tr.point e.castSucc h3 (e.castSucc_lt_succ.le.trans h4)) z <
            ENNReal.ofReal (ℓ₀ / Real.sqrt (R n)) →
          metricScalarAt ((Hs n).stageMetric e.castSucc t') z ≤ 9 * K * R n := by
  filter_upwards [hR, htr] with n hRn hn
  intro x hx v _ hvs hvT tr e h3 h4 t' b1 b2 b3 z hz
  have hsq : 0 < Real.sqrt (R n) := Real.sqrt_pos.2 hRn
  have hexp : Real.exp (9 * (K * R n) * (T / R n)) = Real.exp (9 * K * T) := by
    congr 1
    field_simp
  have hrad : D / Real.sqrt (R n) + Real.exp (9 * (K * R n) * (T / R n)) *
      (ℓ₀ / Real.sqrt (R n)) ≤ 2 * D / Real.sqrt (R n) := by
    rw [hexp, show Real.exp (9 * K * T) * (ℓ₀ / Real.sqrt (R n)) =
      ℓ₀ * Real.exp (9 * K * T) / Real.sqrt (R n) by ring, ← add_div]
    exact div_le_div_of_nonneg_right (by linarith) hsq.le
  have h := scalar_le_crossEvent_of_isTracedRegion (Hs n) (s n) (y n) hn
    (mul_nonneg hK hRn.le) (div_pos hℓ₀ hsq) hrad x hx v hvs hvT tr e h3 h4 t' b1 b2 b3 z hz
  linarith

theorem exists_hscal_of_isTracedRegion {Hs : ℕ → ObservedHistory.{u}}
    {s : ∀ n, Icc (0 : ℝ) (Hs n).horizon} {y : ∀ n, ((Hs n).stageAt (s n)).Carrier}
    {aSeed : ∀ n, Icc (0 : ℝ) (Hs n).horizon} {R : ℕ → ℝ} (hR : ∀ᶠ n in atTop, 0 < R n)
    {D T K ℓ₀ : ℝ} (hK : 0 ≤ K) (hℓ₀ : 0 < ℓ₀) (hℓD : ℓ₀ * Real.exp (9 * K * T) ≤ D)
    (htr : ∀ᶠ n in atTop, (Hs n).isTracedRegion (s n) (y n) (2 * D / Real.sqrt (R n)) (T / R n)
      (K * R n)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop,
      (∀ x ∈ riemannianBallOf ((Hs n).stageMetric ((Hs n).activeStage (s n)) (s n)) (y n)
          (D / Real.sqrt (R n)),
        ∀ τ : ℝ, (s n : ℝ) - T / R n < τ → (Hs n).time ((Hs n).activeStage (s n)) < τ →
          τ < s n →
        ∀ z : ((Hs n).stageAt (s n)).Carrier,
          riemannianEDistOf ((Hs n).stageMetric ((Hs n).activeStage (s n)) τ) x z <
            ENNReal.ofReal (ℓ₀ / Real.sqrt (R n)) →
          metricScalarAt ((Hs n).stageMetric ((Hs n).activeStage (s n)) τ) z ≤ C * R n) ∧
      (∀ x ∈ riemannianBallOf ((Hs n).stageMetric ((Hs n).activeStage (s n)) (s n)) (y n)
          (D / Real.sqrt (R n)),
        ∀ (v : Icc (0 : ℝ) (Hs n).horizon) (_hav : aSeed n ≤ v) (hvs : v ≤ s n),
          (s n : ℝ) - T / R n ≤ v →
        ∀ tr : Surgery.Topology.BackwardPointTrace (Hs n) ((Hs n).activeStage v) ((Hs n).activeStage (s n))
          ((Hs n).activeStage_mono hvs) x,
        ∀ (e : Fin (Hs n).eventCount) (h3 : (Hs n).activeStage v ≤ e.castSucc)
          (h4 : e.succ ≤ (Hs n).activeStage (s n)) (t' : ℝ),
          (v : ℝ) < t' → (Hs n).time e.castSucc < t' → t' < (Hs n).time e.succ →
        ∀ z : ((Hs n).stage e.castSucc).Carrier,
          riemannianEDistOf ((Hs n).stageMetric e.castSucc t')
              (tr.point e.castSucc h3 (e.castSucc_lt_succ.le.trans h4)) z <
            ENNReal.ofReal (ℓ₀ / Real.sqrt (R n)) →
          metricScalarAt ((Hs n).stageMetric e.castSucc t') z ≤ C * R n) :=
  exists_hscal_of_isTracedRegion_of_crossEvent (aSeed := aSeed) (C₂ := 9 * K) hR hK hℓ₀ hℓD
    htr (hscal_crossEvent_of_traced (aSeed := aSeed) hR hK hℓ₀ hℓD htr)



section UniformTracedScalarControl

open Set Filter
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open scoped _root_.Manifold NNReal _root_.Topology ContDiff ENNReal


open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

theorem scalar_le_of_traced_region_twoStep (H : ObservedHistory.{u})
    (σ : Icc (0 : ℝ) H.horizon) (y : (H.stageAt σ).Carrier) {ρ θ K r ℓ₁ ℓ₂ : ℝ}
    (htr : H.isTracedRegion σ y ρ θ K) (hK : 0 ≤ K) (hℓ₁ : 0 < ℓ₁) (hℓ₂ : 0 < ℓ₂)
    (hrad : r + Real.exp (9 * K * θ) * ℓ₁ + Real.exp (9 * K * θ) * ℓ₂ ≤ ρ)
    (x₁ : (H.stageAt σ).Carrier)
    (hx₁ : x₁ ∈ riemannianBallOf (H.stageMetric (H.activeStage σ) σ) y r)
    (j : Fin H.eventCount) (hjσ : j.castSucc ≤ H.activeStage σ)
    (tr : Surgery.Topology.BackwardPointTrace H j.castSucc (H.activeStage σ) hjσ x₁)
    (v : ℝ) (hvθ : (σ : ℝ) - θ ≤ v) (hvσ : v ≤ σ) (hv1 : H.time j.castSucc ≤ v)
    (hv2 : v < H.time j.succ) (x : (H.stage j.castSucc).Carrier)
    (hx : riemannianEDistOf ((H.event j).incoming.flow.metric v)
      (tr.point j.castSucc le_rfl hjσ) x < ENNReal.ofReal ℓ₁)
    (τ : ℝ) (hτθ : (σ : ℝ) - θ ≤ τ) (hτσ : τ ≤ σ) (hτ1 : H.time j.castSucc ≤ τ)
    (hτ2 : τ < H.time j.succ) (z : (H.stage j.castSucc).Carrier)
    (hz : riemannianEDistOf ((H.event j).incoming.flow.metric τ) x z < ENNReal.ofReal ℓ₂) :
    (H.event j).incoming.flow.scalar τ z ≤ 9 * K := by
  set L : ℝ := Real.exp (9 * K * θ) with hLdef
  have hL : 0 < L := Real.exp_pos _
  have hdomv : v ∈ H.stageDomain j.castSucc := by
    simpa only [ObservedHistory.stageDomain, Fin.lastCases_castSucc] using
      (show v ∈ Ico (H.time j.castSucc) (H.time j.succ) from ⟨hv1, hv2⟩)
  have hdomτ : τ ∈ H.stageDomain j.castSucc := by
    simpa only [ObservedHistory.stageDomain, Fin.lastCases_castSucc] using
      (show τ ∈ Ico (H.time j.castSucc) (H.time j.succ) from ⟨hτ1, hτ2⟩)
  have hx' : riemannianEDistOf (H.stageMetric j.castSucc v) (tr.point j.castSucc le_rfl hjσ) x <
      ENNReal.ofReal ℓ₁ := by
    rw [ObservedHistory.stageMetric_castSucc_apply]
    exact hx
  have hrad1 : r + L * ℓ₁ ≤ ρ := by nlinarith [mul_pos hL hℓ₂]
  obtain ⟨x', -, hxx', A, hA, -⟩ := H.exists_traced_ball_survival σ y htr hK hℓ₁ hrad1 x₁ hx₁
    j.castSucc hjσ tr v hvθ hvσ hdomv x hx'
  have hr : 0 ≤ r := by
    have h0 : riemannianEDistOf (H.stageMetric (H.activeStage σ) σ) y x₁ < ENNReal.ofReal r := hx₁
    by_contra hneg
    rw [ENNReal.ofReal_of_nonpos (by linarith)] at h0
    exact (ENNReal.not_lt_zero h0).elim
  have hx'r : x' ∈ riemannianBallOf (H.stageMetric (H.activeStage σ) σ) y (r + L * ℓ₁) := by
    change riemannianEDistOf _ y x' < ENNReal.ofReal (r + L * ℓ₁)
    have h0 : riemannianEDistOf (H.stageMetric (H.activeStage σ) σ) y x₁ < ENNReal.ofReal r := hx₁
    calc riemannianEDistOf (H.stageMetric (H.activeStage σ) σ) y x'
        ≤ riemannianEDistOf (H.stageMetric (H.activeStage σ) σ) y x₁ +
          riemannianEDistOf (H.stageMetric (H.activeStage σ) σ) x₁ x' :=
          riemannianEDistOf_triangle _ _ _ _
      _ < ENNReal.ofReal r + ENNReal.ofReal (L * ℓ₁) :=
          ENNReal.add_lt_add_of_lt_of_le
            (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hxx') h0 hxx'
      _ = ENNReal.ofReal (r + L * ℓ₁) := (ENNReal.ofReal_add hr (mul_pos hL hℓ₁).le).symm
  have hrad2 : r + L * ℓ₁ + L * ℓ₂ ≤ ρ := hrad
  have hz' : riemannianEDistOf (H.stageMetric j.castSucc τ) (A.point j.castSucc le_rfl hjσ) z <
      ENNReal.ofReal ℓ₂ := by
    rw [hA, ObservedHistory.stageMetric_castSucc_apply]
    exact hz
  obtain ⟨-, -, -, -, -, hRm⟩ := H.exists_traced_ball_survival σ y htr hK hℓ₂ hrad2 x' hx'r
    j.castSucc hjσ A τ hτθ hτσ hdomτ z hz'
  have h := scalar_le_of_normSq_le (H.stageMetric j.castSucc τ) z hRm
  rw [abs_of_nonneg hK, ObservedHistory.stageMetric_castSucc_apply] at h
  exact h



theorem j16_of_uniformK (Kh : ℕ → ObservedHistory.{u})
    (Tn aSeed σ : ∀ n, Icc (0 : ℝ) (Kh n).horizon)
    (haT : ∀ n, aSeed n ≤ Tn n) (hsT : ∀ n, σ n ≤ Tn n) (has : ∀ n, aSeed n ≤ σ n)
    (pT : ∀ n, ((Kh n).stageAt (Tn n)).Carrier)
    (seedTrace : ∀ n, Surgery.Topology.BackwardPointTrace (Kh n) ((Kh n).activeStage (aSeed n))
      ((Kh n).activeStage (Tn n)) ((Kh n).activeStage_mono (haT n)) (pT n))
    (y : ∀ n, ((Kh n).stageAt (σ n)).Carrier) (R L : ℕ → ℝ) (hR : ∀ n, 0 < R n)
    (huni : ∀ θ : ℝ, 0 < θ → ∃ K : ℝ, 0 ≤ K ∧ ∀ A : ℝ, 0 < A → ∀ᶠ n in atTop,
      (Kh n).isTracedRegion (σ n) (y n) (A / Real.sqrt (R n)) (θ / R n) (K * R n)) :
    ∀ Rad B σ₁ σ₂ : ℝ, σ₁ ≤ σ₂ → σ₂ < 0 → ∀ Dw Dd : ℝ, 0 < Dw → 0 < Dd →
        ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ n in atTop,
        ∀ (j' : Fin (Kh n).eventCount) (v : ℝ), (Kh n).time j'.castSucc < v →
          v < (Kh n).time j'.succ → (σ n : ℝ) + σ₁ / R n ≤ v → v ≤ σ n + σ₂ / R n →
        ∀ x₁ ∈ riemannianBallOf ((Kh n).stageMetric ((Kh n).activeStage (σ n)) (σ n)) (y n)
            (Dw / Real.sqrt (R n)),
        ∀ (hjσ : j'.castSucc ≤ (Kh n).activeStage (σ n))
          (tr : Surgery.Topology.BackwardPointTrace (Kh n) j'.castSucc ((Kh n).activeStage (σ n)) hjσ x₁),
        ∀ (h1 : (Kh n).activeStage (aSeed n) ≤ j'.castSucc)
          (h2 : j'.castSucc ≤ (Kh n).activeStage (Tn n)) (w : ((Kh n).stage j'.castSucc).Carrier),
          riemannianEDistOf (((Kh n).event j').incoming.flow.metric v)
              ((seedTrace n).point j'.castSucc h1 h2) w ≤
            riemannianEDistOf ((Kh n).stageMetric ((Kh n).activeStage (σ n)) (σ n))
                ((seedTrace n).point ((Kh n).activeStage (σ n)) ((Kh n).activeStage_mono (has n))
                  ((Kh n).activeStage_mono (hsT n))) (y n) +
              ENNReal.ofReal (L n / 2 / Real.sqrt (R n)) →
          riemannianEDistOf (((Kh n).event j').incoming.flow.metric v)
              (tr.point j'.castSucc le_rfl hjσ) w < ENNReal.ofReal (Dd / Real.sqrt (R n)) →
          R n ≤ ((Kh n).event j').incoming.flow.scalar v w →
          ∀ x ∈ riemannianBallOf (((Kh n).event j').incoming.flow.metric v) w
              (Rad / Real.sqrt (((Kh n).event j').incoming.flow.scalar v w)),
          ∀ s : ℝ, v - B / ((Kh n).event j').incoming.flow.scalar v w ≤ s → s ≤ v →
            (Kh n).time j'.castSucc < s →
            riemannianEDistOf (((Kh n).event j').incoming.flow.metric s)
                ((seedTrace n).point j'.castSucc h1 h2) x ≤
              riemannianEDistOf ((Kh n).stageMetric ((Kh n).activeStage (σ n)) (σ n))
                  ((seedTrace n).point ((Kh n).activeStage (σ n)) ((Kh n).activeStage_mono (has n))
                    ((Kh n).activeStage_mono (hsT n))) (y n) +
                ENNReal.ofReal (L n / Real.sqrt (R n)) →
            ∀ z : ((Kh n).stage j'.castSucc).Carrier,
              riemannianEDistOf (((Kh n).event j').incoming.flow.metric s) x z <
                  ENNReal.ofReal
                    (1 / Real.sqrt (C * ((Kh n).event j').incoming.flow.scalar v w)) →
                ((Kh n).event j').incoming.flow.scalar s z ≤
                  C * ((Kh n).event j').incoming.flow.scalar v w := by
  intro Rad B σ₁ σ₂ h12 hσ₂ Dw Dd hDw hDd
  have hθ : 0 < max B 0 - σ₁ + 1 := by linarith [le_max_right B 0]
  obtain ⟨K, hK, hev⟩ := huni (max B 0 - σ₁ + 1) hθ
  set θb : ℝ := max B 0 - σ₁ + 1 with hθbdef
  set E : ℝ := Real.exp (9 * K * θb) with hEdef
  have hE : 0 < E := Real.exp_pos _
  have hM : 0 ≤ max Rad 0 := le_max_right _ _
  have hρb : 0 < Dw + E * (Dd + max Rad 0) + E * 1 := by
    have := mul_pos hE (show 0 < Dd + max Rad 0 by linarith)
    linarith
  refine ⟨max (9 * K) 1, le_max_right _ _, ?_⟩
  filter_upwards [hev _ hρb] with n htrn
  intro j' v hv1 hv2 hvσ1 hvσ2 x₁ hx₁ hjσ tr h1 h2 w _hwseed hwnear hRw x hx s hs hsv hs1
    _hxseed z hz
  set C : ℝ := max (9 * K) 1 with hCdef
  have hC1 : 1 ≤ C := le_max_right _ _
  have hC9 : 9 * K ≤ C := le_max_left _ _
  have hRn := hR n
  have hsR : 0 < Real.sqrt (R n) := Real.sqrt_pos.2 hRn
  set Rw : ℝ := ((Kh n).event j').incoming.flow.scalar v w with hRwdef
  have hRw0 : 0 < Rw := hRn.trans_le hRw
  have hrad' : Rad / Real.sqrt Rw ≤ max Rad 0 / Real.sqrt (R n) :=
    (div_le_div_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _)).trans
      (div_le_div_of_nonneg_left hM hsR (Real.sqrt_le_sqrt hRw))
  have hzx : riemannianEDistOf (((Kh n).event j').incoming.flow.metric v)
      (tr.point j'.castSucc le_rfl hjσ) x < ENNReal.ofReal ((Dd + max Rad 0) / Real.sqrt (R n)) :=
    calc riemannianEDistOf (((Kh n).event j').incoming.flow.metric v)
          (tr.point j'.castSucc le_rfl hjσ) x
        ≤ riemannianEDistOf (((Kh n).event j').incoming.flow.metric v)
            (tr.point j'.castSucc le_rfl hjσ) w +
          riemannianEDistOf (((Kh n).event j').incoming.flow.metric v) w x :=
          riemannianEDistOf_triangle _ _ _ _
      _ < ENNReal.ofReal (Dd / Real.sqrt (R n)) + ENNReal.ofReal (max Rad 0 / Real.sqrt (R n)) :=
          ENNReal.add_lt_add hwnear (lt_of_lt_of_le hx (ENNReal.ofReal_le_ofReal hrad'))
      _ = ENNReal.ofReal ((Dd + max Rad 0) / Real.sqrt (R n)) := by
          rw [← ENNReal.ofReal_add (div_nonneg hDd.le hsR.le) (div_nonneg hM hsR.le), ← add_div]
  have hball : 1 / Real.sqrt (C * Rw) ≤ 1 / Real.sqrt (R n) := by
    apply one_div_le_one_div_of_le hsR
    apply Real.sqrt_le_sqrt
    nlinarith
  have hz' : riemannianEDistOf (((Kh n).event j').incoming.flow.metric s) x z <
      ENNReal.ofReal (1 / Real.sqrt (R n)) :=
    lt_of_lt_of_le hz (ENNReal.ofReal_le_ofReal hball)
  have hB : B / Rw ≤ max B 0 / R n :=
    (div_le_div_of_nonneg_right (le_max_left _ _) hRw0.le).trans
      (div_le_div_of_nonneg_left (le_max_right _ _) hRn hRw)
  have hθR : θb / R n = max B 0 / R n - σ₁ / R n + 1 / R n := by
    rw [hθbdef]
    ring
  have h1R : 0 < 1 / R n := one_div_pos.2 hRn
  have hB0 : 0 ≤ max B 0 / R n := div_nonneg (le_max_right _ _) hRn.le
  have hvθ : (σ n : ℝ) - θb / R n ≤ v := by linarith
  have hsθ : (σ n : ℝ) - θb / R n ≤ s := by linarith
  have hvσ : v ≤ (σ n : ℝ) := by
    have : σ₂ / R n < 0 := div_neg_of_neg_of_pos hσ₂ hRn
    linarith
  have hexp : Real.exp (9 * (K * R n) * (θb / R n)) = E := by
    rw [hEdef]
    congr 1
    field_simp
  have hrad : Dw / Real.sqrt (R n) +
      Real.exp (9 * (K * R n) * (θb / R n)) * ((Dd + max Rad 0) / Real.sqrt (R n)) +
      Real.exp (9 * (K * R n) * (θb / R n)) * (1 / Real.sqrt (R n)) ≤
      (Dw + E * (Dd + max Rad 0) + E * 1) / Real.sqrt (R n) := by
    rw [hexp]
    apply le_of_eq
    ring
  have hsc := EventData.ObservedHistory.scalar_le_of_traced_region_twoStep (Kh n) (σ n) (y n) htrn
    (mul_nonneg hK hRn.le) (div_pos (by linarith) hsR) (div_pos one_pos hsR) hrad x₁ hx₁ j' hjσ
    tr v hvθ hvσ hv1.le hv2 x hzx s hsθ (hsv.trans hvσ) hs1.le (lt_of_le_of_lt hsv hv2) z hz'
  calc ((Kh n).event j').incoming.flow.scalar s z ≤ 9 * (K * R n) := hsc
    _ = 9 * K * R n := by ring
    _ ≤ C * R n := mul_le_mul_of_nonneg_right hC9 hRn.le
    _ ≤ C * Rw := mul_le_mul_of_nonneg_left hRw (by linarith)

end UniformTracedScalarControl

end DifferentialGeometry.RicciFlow.EventData.ObservedHistory
