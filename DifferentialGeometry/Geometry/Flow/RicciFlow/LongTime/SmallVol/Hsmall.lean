module

public import DifferentialGeometry.Analysis.Estimates.ENNReal
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.SmallVol.SmallVolumeWindow
public import DifferentialGeometry.Analysis.Integration.MetricBall
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.SmallVol.BishopGromovVolume
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Noncollapsing.HistoryDegreeBound
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.HistoryBallVolume
public import DifferentialGeometry.Geometry.Comparison.Volume.RecenteredBall
public import DifferentialGeometry.Topology.Manifold.Background
public import DifferentialGeometry.Geometry.Curvature.DimensionThree.Norm
import all DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.HistoryBallVolume

public section

set_option autoImplicit false
noncomputable section

open Set MeasureTheory
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
open DifferentialGeometry.RicciFlow DifferentialGeometry.RicciFlow.Surgery.Topology
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

section CurvatureContactVolume

open DifferentialGeometry.RicciFlow.EventData.ObservedHistory (volume_lower_bound_of_smaller_controlled_radii)

theorem witness_ball_control_near_contact {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    {w y : P.Carrier} {ε C1 C2 σ : ℝ} (V : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness g ε C1 C2 w) (hσ : 0 < σ)
    (hcurv : σ ^ 4 * normSq0S g w 4 (metricRm04At g w) ≤ 1)
    (hyw : riemannianEDistOf g y w ≤ ENNReal.ofReal (σ / 100)) :
    riemannianBallOf g w (σ / 100) ⊆ riemannianBallOf g y (σ / 50) ∧
    ∀ u ∈ riemannianBallOf g y (σ / 50),
      Real.sqrt (normSq0S g u 4 (metricRm04At g u)) ≤ 9 * max C2 1 / σ ^ 2 := by
  have hs : 0 < σ / 100 := by positivity
  have hwy : riemannianEDistOf g w y ≤ ENNReal.ofReal (σ / 100) := by
    rw [riemannianEDistOf_comm]
    exact hyw
  refine ⟨?_, ?_⟩
  · intro u hu
    change riemannianEDistOf g y u < ENNReal.ofReal (σ / 50)
    calc
      riemannianEDistOf g y u ≤ riemannianEDistOf g y w + riemannianEDistOf g w u :=
        riemannianEDistOf_triangle g y w u
      _ ≤ ENNReal.ofReal (σ / 100) + riemannianEDistOf g w u := add_le_add hyw le_rfl
      _ < ENNReal.ofReal (σ / 100) + ENNReal.ofReal (σ / 100) :=
        ENNReal.add_lt_add_left ENNReal.ofReal_ne_top hu
      _ = ENNReal.ofReal (σ / 50) := by
        rw [← ENNReal.ofReal_add hs.le hs.le]
        congr 1
        ring
  · have hQ := V.Q_pos
    have hsQ : 0 < Real.sqrt (metricScalarAt g w) := Real.sqrt_pos.mpr hQ
    have hthree := DimensionThree.sqrt_scalarAt_mul_le_three_of_rm_le g w hcurv
    have hrad : 3 * σ / 100 ≤ V.radius := by
      refine le_trans ?_ V.radius_lower
      rw [inv_eq_one_div]
      apply (le_div_iff₀ hsQ).mpr
      nlinarith
    have hQσ : metricScalarAt g w ≤ 9 / σ ^ 2 := by
      apply (le_div_iff₀ (pow_pos hσ 2)).mpr
      have hh := (sq_le_sq₀ (mul_nonneg (Real.sqrt_nonneg _) hσ.le)
        (by norm_num : (0 : ℝ) ≤ 3)).mpr hthree
      rwa [mul_pow, Real.sq_sqrt hQ.le, show (3 : ℝ) ^ 2 = 9 by norm_num] at hh
    have hC2B : C2 ≤ max C2 1 := le_max_left _ _
    have hB : 0 ≤ max C2 1 := zero_le_one.trans (le_max_right _ _)
    intro u hu
    have hdom : u ∈ V.domain.carrier := by
      apply V.ball_inside
      apply riemannianBallOf_mono g w hrad
      change riemannianEDistOf g w u < ENNReal.ofReal (3 * σ / 100)
      calc
        riemannianEDistOf g w u ≤ riemannianEDistOf g w y + riemannianEDistOf g y u :=
          riemannianEDistOf_triangle g w y u
        _ ≤ ENNReal.ofReal (σ / 100) + riemannianEDistOf g y u := add_le_add hwy le_rfl
        _ < ENNReal.ofReal (σ / 100) + ENNReal.ofReal (σ / 50) :=
          ENNReal.add_lt_add_left ENNReal.ofReal_ne_top hu
        _ = ENNReal.ofReal (3 * σ / 100) := by
          rw [← ENNReal.ofReal_add hs.le (by positivity)]
          congr 1
          ring
    calc
      Real.sqrt (normSq0S g u 4 (metricRm04At g u)) ≤ C2 * metricScalarAt g w :=
        V.rm_bound u hdom
      _ ≤ max C2 1 * metricScalarAt g w := mul_le_mul_of_nonneg_right hC2B hQ.le
      _ ≤ max C2 1 * (9 / σ ^ 2) := mul_le_mul_of_nonneg_left hQσ hB
      _ = 9 * max C2 1 / σ ^ 2 := by ring

theorem volume_near_contact_of_witness_seed {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    {w y : P.Carrier} {ε C1 C2 σ κw ρ : ℝ} (V : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness g ε C1 C2 w)
    (hσ : 0 < σ) (hcurv : σ ^ 4 * normSq0S g w 4 (metricRm04At g w) ≤ 1)
    (hyw : riemannianEDistOf g y w ≤ ENNReal.ofReal (σ / 100))
    (hseed : ENNReal.ofReal (κw * (σ / 100) ^ 3) ≤
      riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel P.Carrier g (riemannianBallOf g w (σ / 100)))
    (hρ : 0 < ρ) (hρD : ρ ≤ σ / 50) :
    ENNReal.ofReal (κw / 100 ^ 3 * Real.exp (-(2 * (7 * Real.sqrt (max C2 1)) * (1 / 50))) /
        (8 * (1 / 50) ^ 3) * ρ ^ 3) ≤
      riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel P.Carrier g (riemannianBallOf g y ρ) := by
  have hctrl := witness_ball_control_near_contact V hσ hcurv hyw
  have he : κw / 100 ^ 3 * Real.exp (-(2 * (7 * Real.sqrt (max C2 1)) * (1 / 50))) /
      (8 * (1 / 50) ^ 3) = κw / 64 * Real.exp (-(7 * Real.sqrt (max C2 1) / 25)) := by
    field_simp
    ring_nf
  rw [he]
  exact DifferentialGeometry.Geometry.Comparison.volume_lower_of_canonicalWitness_seed
    g (RiemannianMetricComplete.of_compact g) hσ hyw hseed hctrl.2 hρ hρD

theorem terminal_volume_of_curvature_contact_seed (C2 κw : ℝ) (hκw : 0 < κw) :
    ∃ κ : ℝ, 0 < κ ∧
    ∀ (H : EventData.ObservedHistory.{u}) (t : Icc (0 : ℝ) H.horizon) (p : (H.stageAt t).Carrier)
      {σ : ℝ}, 0 < σ →
      (∀ q : ℝ, 0 < q → q < σ → H.isParabolicallyRmControlledBall t p q) →
      ∀ (a : Icc (0 : ℝ) H.horizon) (hat : a ≤ t), (a : ℝ) < (t : ℝ) - σ ^ 2 →
      (∀ x ∈ riemannianClosedBallOf (H.stageMetric (H.activeStage t) t) p σ,
        Nonempty (BackwardPointTrace H (H.activeStage a) (H.activeStage t)
          (H.activeStage_mono hat) x)) →
      ∀ x ∈ riemannianClosedBallOf (H.stageMetric (H.activeStage t) t) p σ,
      ∀ (A : BackwardPointTrace H (H.activeStage a) (H.activeStage t)
          (H.activeStage_mono hat) x)
        (v : Icc (0 : ℝ) H.horizon) (hav : a ≤ v) (hvt : v ≤ t), (t : ℝ) - σ ^ 2 ≤ v →
      σ ^ 4 * normSq0S (H.stageMetric (H.activeStage v) v)
          (A.point (H.activeStage v) (H.activeStage_mono hav) (H.activeStage_mono hvt)) 4
          (metricRm04At (H.stageMetric (H.activeStage v) v)
            (A.point (H.activeStage v) (H.activeStage_mono hav) (H.activeStage_mono hvt))) ≤ 1 →
      ∀ {ε C1 : ℝ}, DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness (H.stageMetric (H.activeStage v) v) ε C1 C2
          (A.point (H.activeStage v) (H.activeStage_mono hav) (H.activeStage_mono hvt)) →
      ENNReal.ofReal (κw * (σ / 100) ^ 3) ≤
        riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel (H.stageAt v).Carrier
          (H.stageMetric (H.activeStage v) v)
          (riemannianBallOf (H.stageMetric (H.activeStage v) v)
            (A.point (H.activeStage v) (H.activeStage_mono hav) (H.activeStage_mono hvt))
            (σ / 100)) →
      ∀ r : ℝ, 0 < r → r ≤ σ →
        ENNReal.ofReal κ * ENNReal.ofReal r ^ 3 ≤
          riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel (H.stageAt t).Carrier
            (H.stageMetric (H.activeStage t) t)
            (riemannianBallOf (H.stageMetric (H.activeStage t) t) p r) := by
  set c₂ : ℝ := κw / 100 ^ 3 * Real.exp (-(2 * (7 * Real.sqrt (max C2 1)) * (1 / 50))) /
    (8 * (1 / 50) ^ 3) with hc₂
  set α₁ : ℝ := Real.exp (-9) * (Real.exp (-9) / 100) / 8 with hα₁
  set κ₀ : ℝ := Real.exp (-27) * c₂ * α₁ ^ 3 with hκ₀
  have hc₂pos : 0 < c₂ := by rw [hc₂]; positivity
  have hκ₀pos : 0 < κ₀ := by rw [hκ₀, hα₁]; positivity
  refine ⟨κ₀ / (8 * Real.exp 6), by positivity, ?_⟩
  intro H t p σ hσ hsmall a hat ha htrace x hx A v hav hvt hv hcurv ε C1 V hseed
  set r₀ : ℝ := Real.exp (-9) / 100 * σ with hr₀
  have hr₀pos : 0 < r₀ := by rw [hr₀]; positivity
  have he9 : Real.exp (-9) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
  have hr₀σ : r₀ ≤ σ := by
    rw [hr₀]
    nlinarith [Real.exp_pos (-9)]
  have hinward := H.exists_inward_point_with_earlier_volume_comparison a v t hav hvt p hσ
    hr₀pos hr₀σ ha hv hsmall htrace x hx
    (A.restrictFirst (H.activeStage_mono hav) (H.activeStage_mono hvt))
  obtain ⟨z, hz, hprotect, hdist, -, -, hvolT⟩ := hinward
  generalize hy : H.backwardSurvivorMap (H.activeStage v) (H.activeStage t)
    (H.activeStage_mono hvt) (H.activeStage v) le_rfl (H.activeStage_mono hvt) ⟨z, hz⟩ = y
    at hdist hvolT
  have hstep : Real.exp 9 * r₀ = σ / 100 := by
    rw [hr₀]
    have hh : Real.exp 9 * Real.exp (-9) = 1 := by rw [← Real.exp_add]; norm_num
    calc Real.exp 9 * (Real.exp (-9) / 100 * σ) = (Real.exp 9 * Real.exp (-9)) * σ / 100 := by
          ring
      _ = σ / 100 := by rw [hh]; ring
  have hyw : riemannianEDistOf (H.stageMetric (H.activeStage v) v) y
      (A.point (H.activeStage v) (H.activeStage_mono hav) (H.activeStage_mono hvt)) ≤
        ENNReal.ofReal (σ / 100) := by
    rw [← hstep]
    exact hdist
  have hρ₁ : 0 < Real.exp (-9) * r₀ / 8 := by positivity
  have hρ₁D : Real.exp (-9) * r₀ / 8 ≤ σ / 50 := by
    rw [hr₀]
    have h1 : Real.exp (-9) * (Real.exp (-9) / 100 * σ) ≤ 1 * (1 / 100 * σ) := by
      apply mul_le_mul he9 _ (by positivity) zero_le_one
      nlinarith
    nlinarith
  have hBG : ENNReal.ofReal (c₂ * (Real.exp (-9) * r₀ / 8) ^ 3) ≤
      riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel (H.stageAt v).Carrier
        (H.stageMetric (H.activeStage v) v)
        (riemannianBallOf (H.stageMetric (H.activeStage v) v) y (Real.exp (-9) * r₀ / 8)) :=
    volume_near_contact_of_witness_seed V hσ hcurv hyw hseed hρ₁ hρ₁D
  have hsub : riemannianBallOf (H.stageMetric (H.activeStage t) t) z (r₀ / 2) ⊆
      riemannianBallOf (H.stageMetric (H.activeStage t) t) p σ := by
    intro u hu
    apply hprotect
    change riemannianEDistOf (H.stageMetric (H.activeStage t) t) z u ≤ ENNReal.ofReal (r₀ / 2)
    exact le_of_lt hu
  have hbound := (mul_le_mul' (le_refl (ENNReal.ofReal (Real.exp (-27)))) hBG).trans
    (hvolT.trans (measure_mono hsub))
  have hρα : Real.exp (-9) * r₀ / 8 = α₁ * σ := by rw [hr₀, hα₁]; ring
  have he : ENNReal.ofReal κ₀ * ENNReal.ofReal σ ^ 3 =
      ENNReal.ofReal (Real.exp (-27)) * ENNReal.ofReal (c₂ * (Real.exp (-9) * r₀ / 8) ^ 3) := by
    rw [← ENNReal.ofReal_pow hσ.le, ← ENNReal.ofReal_mul hκ₀pos.le,
      ← ENNReal.ofReal_mul (Real.exp_pos _).le, hρα, hκ₀]
    congr 1
    ring
  have hseedT := he ▸ hbound
  intro r hr hrσ
  exact EventData.ObservedHistory.volume_lower_bound_of_smaller_controlled_radii H t p hr hrσ hsmall hseedT

theorem curvature_scale_hundredth {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    {w : P.Carrier} {σ : ℝ} (hσ : 0 < σ)
    (hcurv : σ ^ 4 * normSq0S g w 4 (metricRm04At g w) ≤ 1) :
    (σ / 100) ^ 4 * normSq0S g w 4 (metricRm04At g w) ≤ 1 := by
  have hle : (σ / 100) ^ 4 ≤ σ ^ 4 := pow_le_pow_left₀ (by positivity) (by linarith) 4
  exact (mul_le_mul_of_nonneg_right hle (normSq0S_nonneg _ _ _ _)).trans hcurv

theorem terminal_volume_of_curvature_contact_of_degree (ε C1 C2 : ℝ) (N : ℕ)
    (hN : 0 < N) :
    ∃ κ : ℝ, 0 < κ ∧
    ∀ (H : EventData.ObservedHistory.{u}) (t : Icc (0 : ℝ) H.horizon) (p : (H.stageAt t).Carrier)
      {σ : ℝ}, 0 < σ →
      (∀ q : ℝ, 0 < q → q < σ → H.isParabolicallyRmControlledBall t p q) →
      ∀ (a : Icc (0 : ℝ) H.horizon) (hat : a ≤ t), (a : ℝ) < (t : ℝ) - σ ^ 2 →
      (∀ x ∈ riemannianClosedBallOf (H.stageMetric (H.activeStage t) t) p σ,
        Nonempty (BackwardPointTrace H (H.activeStage a) (H.activeStage t)
          (H.activeStage_mono hat) x)) →
      ∀ x ∈ riemannianClosedBallOf (H.stageMetric (H.activeStage t) t) p σ,
      ∀ (A : BackwardPointTrace H (H.activeStage a) (H.activeStage t)
          (H.activeStage_mono hat) x)
        (v : Icc (0 : ℝ) H.horizon) (hav : a ≤ v) (hvt : v ≤ t), (t : ℝ) - σ ^ 2 ≤ v →
      σ ^ 4 * normSq0S (H.stageMetric (H.activeStage v) v)
          (A.point (H.activeStage v) (H.activeStage_mono hav) (H.activeStage_mono hvt)) 4
          (metricRm04At (H.stageMetric (H.activeStage v) v)
            (A.point (H.activeStage v) (H.activeStage_mono hav) (H.activeStage_mono hvt))) ≤ 1 →
      (∃ V : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness (H.stageMetric (H.activeStage v) v) ε C1 C2
          (A.point (H.activeStage v) (H.activeStage_mono hav) (H.activeStage_mono hvt)),
        V.capTubeHasNeckChart ε) →
      DifferentialGeometry.RicciFlow.Surgery.StageFiniteDegreeBound (H.stage (H.activeStage v)) N →
      ∀ r : ℝ, 0 < r → r ≤ σ →
        ENNReal.ofReal κ * ENNReal.ofReal r ^ 3 ≤
          riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel (H.stageAt t).Carrier
            (H.stageMetric (H.activeStage t) t)
            (riemannianBallOf (H.stageMetric (H.activeStage t) t) p r) := by
  obtain ⟨κN, hκN, hconsumer⟩ :=
    DifferentialGeometry.RicciFlow.Surgery.exists_uniform_ball_volume_lower_of_canonicalWitness_stageDegreeBound.{u} ε C1 C2 N hN
  obtain ⟨κ, hκ, hcore⟩ := terminal_volume_of_curvature_contact_seed.{u} C2 κN hκN
  refine ⟨κ, hκ, ?_⟩
  intro H t p σ hσ hsmall a hat ha htrace x hx A v hav hvt hv hcurv hcan hdeg
  obtain ⟨V, hV⟩ := hcan
  have hseed := hconsumer V hV hdeg (σ / 100) (by positivity)
    (curvature_scale_hundredth hσ hcurv)
  exact hcore H t p hσ hsmall a hat ha htrace x hx A v hav hvt hv hcurv V hseed

theorem terminal_volume_of_curvature_contact_of_nonround (ε C1 C2 : ℝ) :
    ∃ κ : ℝ, 0 < κ ∧
    ∀ (H : EventData.ObservedHistory.{u}) (t : Icc (0 : ℝ) H.horizon) (p : (H.stageAt t).Carrier)
      {σ : ℝ}, 0 < σ →
      (∀ q : ℝ, 0 < q → q < σ → H.isParabolicallyRmControlledBall t p q) →
      ∀ (a : Icc (0 : ℝ) H.horizon) (hat : a ≤ t), (a : ℝ) < (t : ℝ) - σ ^ 2 →
      (∀ x ∈ riemannianClosedBallOf (H.stageMetric (H.activeStage t) t) p σ,
        Nonempty (BackwardPointTrace H (H.activeStage a) (H.activeStage t)
          (H.activeStage_mono hat) x)) →
      ∀ x ∈ riemannianClosedBallOf (H.stageMetric (H.activeStage t) t) p σ,
      ∀ (A : BackwardPointTrace H (H.activeStage a) (H.activeStage t)
          (H.activeStage_mono hat) x)
        (v : Icc (0 : ℝ) H.horizon) (hav : a ≤ v) (hvt : v ≤ t), (t : ℝ) - σ ^ 2 ≤ v →
      σ ^ 4 * normSq0S (H.stageMetric (H.activeStage v) v)
          (A.point (H.activeStage v) (H.activeStage_mono hav) (H.activeStage_mono hvt)) 4
          (metricRm04At (H.stageMetric (H.activeStage v) v)
            (A.point (H.activeStage v) (H.activeStage_mono hav) (H.activeStage_mono hvt))) ≤ 1 →
      (∃ V : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness (H.stageMetric (H.activeStage v) v) ε C1 C2
          (A.point (H.activeStage v) (H.activeStage_mono hav) (H.activeStage_mono hvt)),
        V.capTubeHasNeckChart ε ∧ V.alternative.requiresVolume) →
      ∀ r : ℝ, 0 < r → r ≤ σ →
        ENNReal.ofReal κ * ENNReal.ofReal r ^ 3 ≤
          riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel (H.stageAt t).Carrier
            (H.stageMetric (H.activeStage t) t)
            (riemannianBallOf (H.stageMetric (H.activeStage t) t) p r) := by
  obtain ⟨κw, hκw, hwit⟩ := exists_ball_volume_of_spatialCanonicalWitness.{u} ε C1 C2
  obtain ⟨κ, hκ, hcore⟩ := terminal_volume_of_curvature_contact_seed.{u} C2 κw hκw
  refine ⟨κ, hκ, ?_⟩
  intro H t p σ hσ hsmall a hat ha htrace x hx A v hav hvt hv hcurv hcan
  obtain ⟨V, hV, hreq⟩ := hcan
  have hseed := hwit V hV hreq (σ / 100) (by positivity)
    (curvature_scale_hundredth hσ hcurv)
  exact hcore H t p hσ hsmall a hat ha htrace x hx A v hav hvt hv hcurv V hseed

theorem terminal_volume_of_curvature_contact_of_ricci_lower_bound (ε C1 C2 K : ℝ)
    (hC1 : 1 ≤ C1) (hC2 : 1 ≤ C2) (hK : 0 ≤ K) :
    ∃ κ : ℝ, 0 < κ ∧
    ∀ (H : EventData.ObservedHistory.{u}) (t : Icc (0 : ℝ) H.horizon) (p : (H.stageAt t).Carrier)
      {σ : ℝ}, 0 < σ →
      (∀ q : ℝ, 0 < q → q < σ → H.isParabolicallyRmControlledBall t p q) →
      ∀ (a : Icc (0 : ℝ) H.horizon) (hat : a ≤ t), (a : ℝ) < (t : ℝ) - σ ^ 2 →
      (∀ x ∈ riemannianClosedBallOf (H.stageMetric (H.activeStage t) t) p σ,
        Nonempty (BackwardPointTrace H (H.activeStage a) (H.activeStage t)
          (H.activeStage_mono hat) x)) →
      ∀ x ∈ riemannianClosedBallOf (H.stageMetric (H.activeStage t) t) p σ,
      ∀ (A : BackwardPointTrace H (H.activeStage a) (H.activeStage t)
          (H.activeStage_mono hat) x)
        (v : Icc (0 : ℝ) H.horizon) (hav : a ≤ v) (hvt : v ≤ t), (t : ℝ) - σ ^ 2 ≤ v →
      σ ^ 4 * normSq0S (H.stageMetric (H.activeStage v) v)
          (A.point (H.activeStage v) (H.activeStage_mono hav) (H.activeStage_mono hvt)) 4
          (metricRm04At (H.stageMetric (H.activeStage v) v)
            (A.point (H.activeStage v) (H.activeStage_mono hav) (H.activeStage_mono hvt))) ≤ 1 →
      ∀ V : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness (H.stageMetric (H.activeStage v) v) ε C1 C2
          (A.point (H.activeStage v) (H.activeStage_mono hav) (H.activeStage_mono hvt)),
      V.alternative.requiresVolume →
      (∀ y ∈ riemannianBallOf (H.stageMetric (H.activeStage v) v)
          (A.point (H.activeStage v) (H.activeStage_mono hav) (H.activeStage_mono hvt))
          (2 * C1 / Real.sqrt (metricScalarAt (H.stageMetric (H.activeStage v) v)
            (A.point (H.activeStage v) (H.activeStage_mono hav) (H.activeStage_mono hvt)))),
        ∀ X : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel y,
          -(2 * K * metricScalarAt (H.stageMetric (H.activeStage v) v)
            (A.point (H.activeStage v) (H.activeStage_mono hav) (H.activeStage_mono hvt))) *
              (H.stageMetric (H.activeStage v) v).inner y X X ≤
            ricciTensor (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (H.stageMetric (H.activeStage v) v) y X X) →
      ∀ r : ℝ, 0 < r → r ≤ σ →
        ENNReal.ofReal κ * ENNReal.ofReal r ^ 3 ≤
          riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel (H.stageAt t).Carrier
            (H.stageMetric (H.activeStage t) t)
            (riemannianBallOf (H.stageMetric (H.activeStage t) t) p r) := by
  have hκw : 0 < Real.exp (-(4 * C1 * Real.sqrt K)) / (64 * C1 ^ 3 * C2) := by
    have : 0 < C1 := by linarith
    have : 0 < C2 := by linarith
    positivity
  obtain ⟨κ, hκ, hcore⟩ := terminal_volume_of_curvature_contact_seed.{u} C2 _ hκw
  refine ⟨κ, hκ, ?_⟩
  intro H t p σ hσ hsmall a hat ha htrace x hx A v hav hvt hv hcurv V hnr hRic
  have hsQ : 0 < Real.sqrt (metricScalarAt (H.stageMetric (H.activeStage v) v)
      (A.point (H.activeStage v) (H.activeStage_mono hav) (H.activeStage_mono hvt))) :=
    Real.sqrt_pos.mpr V.Q_pos
  have hthree := DimensionThree.sqrt_scalarAt_mul_le_three_of_rm_le _ _ hcurv
  have hρQ : σ / 100 ≤ (Real.sqrt (metricScalarAt (H.stageMetric (H.activeStage v) v)
      (A.point (H.activeStage v) (H.activeStage_mono hav) (H.activeStage_mono hvt))))⁻¹ := by
    rw [inv_eq_one_div]
    apply (le_div_iff₀ hsQ).mpr
    nlinarith
  have hseed := vol_ball_ge_of_nonround_witness V hnr hK hRic (by positivity) hρQ
  exact hcore H t p hσ hsmall a hat ha htrace x hx A v hav hvt hv hcurv V hseed

section Unified

open DifferentialGeometry.RicciFlow

theorem contact_volume_of_top (D : ℝ) (hD : 4 * DifferentialGeometry.Geometry.Neck.transitionEnd + 6 ≤ D)
    (ε C1 C2 : ℝ) (N : ℕ) (hN : 0 < N) :
    ∃ ε₀ κ : ℝ, 0 < ε₀ ∧ 0 < κ ∧
    ∀ (H : EventData.ObservedHistory.{u}) (t : Icc (0 : ℝ) H.horizon) (p : (H.stageAt t).Carrier)
      {q₀ R : ℝ}, H.isParabolicallyRmControlledBall t p q₀ → q₀ < R → R ^ 2 ≤ (t : ℝ) →
      (∀ i : Fin H.eventCount, (t : ℝ) - R ^ 2 < H.time i.succ → H.time i.succ ≤ t →
        (H.event i).old = (H.event i).transition.trace.retainedCore) →
      (∀ (i : Fin H.eventCount) (b : (H.event i).RetainedBoundaryIndex),
        (t : ℝ) - R ^ 2 ≤ H.time i.succ → H.time i.succ ≤ t →
        ∃ (fixed : DifferentialGeometry.Geometry.Neck.StaticCap.StaticCapScaffold) (m : ℕ) (η : ℝ)
          (S : (H.event i).PresentedStaticCap fixed D m η b),
          η ≤ ε₀ ∧ 2 ≤ m ∧ S.hasCanonicalWindow) →
      (∀ v : Icc (0 : ℝ) H.horizon, v ≤ t → ∀ (w : (H.stageAt v).Carrier) (s : ℝ),
        0 < s → s < R → (t : ℝ) - s ^ 2 ≤ v →
        s ^ 4 * normSq0S (H.stageMetric (H.activeStage v) v) w 4
          (metricRm04At (H.stageMetric (H.activeStage v) v) w) = 1 →
        ∃ V : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness (H.stageMetric (H.activeStage v) v) ε C1 C2 w,
          V.capTubeHasNeckChart ε) →
      (∀ j, DifferentialGeometry.RicciFlow.Surgery.StageFiniteDegreeBound (H.stage j) N) →
      ∀ {κT : ℝ},
      ((∀ q : ℝ, 0 < q → q < R → H.isParabolicallyRmControlledBall t p q) →
        ENNReal.ofReal κT * ENNReal.ofReal q₀ ^ 3 ≤
          riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel (H.stageAt t).Carrier
            (H.stageMetric (H.activeStage t) t)
            (riemannianBallOf (H.stageMetric (H.activeStage t) t) p q₀)) →
      ENNReal.ofReal (min κ κT) * ENNReal.ofReal q₀ ^ 3 ≤
        riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel (H.stageAt t).Carrier
          (H.stageMetric (H.activeStage t) t)
          (riemannianBallOf (H.stageMetric (H.activeStage t) t) p q₀) := by
  obtain ⟨ε₀, κcap, hε₀, -, hκcap, hcapVol⟩ :=
    EventData.ObservedHistory.exists_uniform_terminal_ball_volume_lower_of_cap_contact D hD
  obtain ⟨κcurv, hκcurv, hcurvVol⟩ :=
    terminal_volume_of_curvature_contact_of_degree.{u} ε C1 C2 N hN
  refine ⟨ε₀, min κcap κcurv, hε₀, lt_min hκcap hκcurv, ?_⟩
  intro H t p q₀ R hq₀ hq₀R hRt hOld hcapS hcan hdeg κT htop
  have hq₀pos : 0 < q₀ := hq₀.1
  have htri := H.csSup_parabolicallyRmControlledBall_eq_or_cap_or_curvature_eq t p hq₀ hq₀R.le
    hRt hOld
  obtain ⟨hσmem, hcases⟩ := htri
  set σ := sSup {r ∈ Icc q₀ R | H.isParabolicallyRmControlledBall t p r} with hσdef
  have hσpos : 0 < σ := hq₀pos.trans_le hσmem.1
  have hsmallσ : ∀ q : ℝ, 0 < q → q < σ → H.isParabolicallyRmControlledBall t p q :=
    fun q hq hqσ => H.isParabolicallyRmControlledBall_of_lt_csSup hq₀ hq₀R.le hq hqσ
  by_cases hσR : σ = R
  · have hall : ∀ q : ℝ, 0 < q → q < R → H.isParabolicallyRmControlledBall t p q := by
      intro q hq hqR
      exact hsmallσ q hq (hσR ▸ hqR)
    exact (mul_le_mul' (ENNReal.ofReal_le_ofReal (min_le_right _ _)) le_rfl).trans (htop hall)
  have hσR' : σ < R := lt_of_le_of_ne hσmem.2 hσR
  rcases hcases with htop' | hcapc | hcurvc
  · exact (hσR htop').elim
  · obtain ⟨x, hx, i, hl, A, b, z, hbirth, hkt, -, hpres, -⟩ := hcapc
    have hσ2 : σ ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ hσpos.le hσmem.2 2
    have hcapData := hcapS i b (by linarith) hkt
    obtain ⟨fixed, m, η, S, hη, hm, hwin⟩ := hcapData
    have hvol := hcapVol H t p hσpos hsmallσ i hl x hx A hbirth hkt hη hm S hwin z hpres q₀
      hq₀pos hσmem.1
    refine (mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl).trans hvol
    exact (min_le_left _ _).trans (min_le_left _ _)
  · obtain ⟨a, hat, ha, htrace, x, hx, A, v, hav, hvt, hv, hcont⟩ := hcurvc
    have hwit := hcan v hvt _ σ hσpos hσR' hv hcont
    have hvol := hcurvVol H t p hσpos hsmallσ a hat ha htrace x hx A v hav hvt hv hcont.le hwit
      (hdeg _) q₀ hq₀pos hσmem.1
    refine (mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl).trans hvol
    exact (min_le_left _ _).trans (min_le_right _ _)

theorem top_volume_of_seed (H : EventData.ObservedHistory.{u}) (t : Icc (0 : ℝ) H.horizon)
    (p : (H.stageAt t).Carrier) {q₀ R θ κR : ℝ} (hq₀ : 0 < q₀) (hq₀R : q₀ < R) (hθ : θ < 1)
    (hκR : 0 ≤ κR)
    (hseed : ∀ q : ℝ, θ * R ≤ q → q < R → H.isParabolicallyRmControlledBall t p q →
      ENNReal.ofReal κR * ENNReal.ofReal q ^ 3 ≤
        riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel (H.stageAt t).Carrier
          (H.stageMetric (H.activeStage t) t)
          (riemannianBallOf (H.stageMetric (H.activeStage t) t) p q))
    (hall : ∀ q : ℝ, 0 < q → q < R → H.isParabolicallyRmControlledBall t p q) :
    ENNReal.ofReal (κR / (8 * Real.exp 6)) * ENNReal.ofReal q₀ ^ 3 ≤
      riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel (H.stageAt t).Carrier
        (H.stageMetric (H.activeStage t) t)
        (riemannianBallOf (H.stageMetric (H.activeStage t) t) p q₀) := by
  have hR : 0 < R := hq₀.trans hq₀R
  by_cases hθq : θ * R ≤ q₀
  · have h := hseed q₀ hθq hq₀R (hall q₀ hq₀ hq₀R)
    refine (mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl).trans h
    have he : 1 ≤ 8 * Real.exp 6 := by
      have := Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 6)
      linarith
    exact div_le_self hκR he
  · have hlt : q₀ < θ * R := lt_of_not_ge hθq
    have hθpos : 0 < θ * R := hq₀.trans hlt
    have hθR : θ * R < R := by nlinarith
    have hs := hseed (θ * R) le_rfl hθR (hall _ hθpos hθR)
    exact EventData.ObservedHistory.volume_lower_bound_of_smaller_controlled_radii H t p hq₀ hlt.le
      (fun q hq hqθ => hall q hq (hqθ.trans hθR)) hs

theorem contact_volume_trichotomy (D : ℝ) (hD : 4 * DifferentialGeometry.Geometry.Neck.transitionEnd + 6 ≤ D)
    (ε C1 C2 : ℝ) (N : ℕ) (hN : 0 < N) :
    ∃ ε₀ κ : ℝ, 0 < ε₀ ∧ 0 < κ ∧
    ∀ (H : EventData.ObservedHistory.{u}) (t : Icc (0 : ℝ) H.horizon) (p : (H.stageAt t).Carrier)
      {q₀ R : ℝ}, H.isParabolicallyRmControlledBall t p q₀ → q₀ < R → R ^ 2 ≤ (t : ℝ) →
      (∀ i : Fin H.eventCount, (t : ℝ) - R ^ 2 < H.time i.succ → H.time i.succ ≤ t →
        (H.event i).old = (H.event i).transition.trace.retainedCore) →
      (∀ (i : Fin H.eventCount) (b : (H.event i).RetainedBoundaryIndex),
        (t : ℝ) - R ^ 2 ≤ H.time i.succ → H.time i.succ ≤ t →
        ∃ (fixed : DifferentialGeometry.Geometry.Neck.StaticCap.StaticCapScaffold) (m : ℕ) (η : ℝ)
          (S : (H.event i).PresentedStaticCap fixed D m η b),
          η ≤ ε₀ ∧ 2 ≤ m ∧ S.hasCanonicalWindow) →
      (∀ v : Icc (0 : ℝ) H.horizon, v ≤ t → ∀ (w : (H.stageAt v).Carrier) (s : ℝ),
        0 < s → s < R → (t : ℝ) - s ^ 2 ≤ v →
        s ^ 4 * normSq0S (H.stageMetric (H.activeStage v) v) w 4
          (metricRm04At (H.stageMetric (H.activeStage v) v) w) = 1 →
        ∃ V : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness (H.stageMetric (H.activeStage v) v) ε C1 C2 w,
          V.capTubeHasNeckChart ε) →
      (∀ j, DifferentialGeometry.RicciFlow.Surgery.StageFiniteDegreeBound (H.stage j) N) →
      ∀ {θ κR : ℝ}, θ < 1 → 0 ≤ κR →
      (∀ q : ℝ, θ * R ≤ q → q < R → H.isParabolicallyRmControlledBall t p q →
        ENNReal.ofReal κR * ENNReal.ofReal q ^ 3 ≤
          riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel (H.stageAt t).Carrier
            (H.stageMetric (H.activeStage t) t)
            (riemannianBallOf (H.stageMetric (H.activeStage t) t) p q)) →
      ENNReal.ofReal (min κ (κR / (8 * Real.exp 6))) * ENNReal.ofReal q₀ ^ 3 ≤
        riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel (H.stageAt t).Carrier
          (H.stageMetric (H.activeStage t) t)
          (riemannianBallOf (H.stageMetric (H.activeStage t) t) p q₀) := by
  obtain ⟨ε₀, κ, hε₀, hκ, hcore⟩ := contact_volume_of_top.{u} D hD ε C1 C2 N hN
  refine ⟨ε₀, κ, hε₀, hκ, ?_⟩
  intro H t p q₀ R hq₀ hq₀R hRt hOld hcapS hcan hdeg θ κR hθ hκR hseed
  exact hcore H t p hq₀ hq₀R hRt hOld hcapS hcan hdeg
    (top_volume_of_seed H t p hq₀.1 hq₀R hθ hκR hseed)

theorem contact_volume_of_initial_or_trichotomy (P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}) (g : P.Metric)
    (D : ℝ) (hD : 4 * DifferentialGeometry.Geometry.Neck.transitionEnd + 6 ≤ D) (ε C1 C2 : ℝ) (N : ℕ) (hN : 0 < N) :
    ∃ ε₀ ρ₀ κ : ℝ, 0 < ε₀ ∧ 0 < ρ₀ ∧ 0 < κ ∧
    ∀ (H : EventData.ObservedHistory.{u}), InitialIdentification P g H →
    ∀ (t : Icc (0 : ℝ) H.horizon) (p : (H.stageAt t).Carrier)
      {q₀ R : ℝ}, H.isParabolicallyRmControlledBall t p q₀ → q₀ < R → R ≤ ρ₀ →
      (∀ i : Fin H.eventCount, (t : ℝ) - R ^ 2 < H.time i.succ → H.time i.succ ≤ t →
        (H.event i).old = (H.event i).transition.trace.retainedCore) →
      (∀ (i : Fin H.eventCount) (b : (H.event i).RetainedBoundaryIndex),
        (t : ℝ) - R ^ 2 ≤ H.time i.succ → H.time i.succ ≤ t →
        ∃ (fixed : DifferentialGeometry.Geometry.Neck.StaticCap.StaticCapScaffold) (m : ℕ) (η : ℝ)
          (S : (H.event i).PresentedStaticCap fixed D m η b),
          η ≤ ε₀ ∧ 2 ≤ m ∧ S.hasCanonicalWindow) →
      (∀ v : Icc (0 : ℝ) H.horizon, v ≤ t → ∀ (w : (H.stageAt v).Carrier) (s : ℝ),
        0 < s → s < R → (t : ℝ) - s ^ 2 ≤ v →
        s ^ 4 * normSq0S (H.stageMetric (H.activeStage v) v) w 4
          (metricRm04At (H.stageMetric (H.activeStage v) v) w) = 1 →
        ∃ V : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness (H.stageMetric (H.activeStage v) v) ε C1 C2 w,
          V.capTubeHasNeckChart ε) →
      (∀ j, DifferentialGeometry.RicciFlow.Surgery.StageFiniteDegreeBound (H.stage j) N) →
      ∀ {θ κR : ℝ}, θ < 1 → 0 ≤ κR →
      (∀ q : ℝ, θ * R ≤ q → q < R → H.isParabolicallyRmControlledBall t p q →
        ENNReal.ofReal κR * ENNReal.ofReal q ^ 3 ≤
          riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel (H.stageAt t).Carrier
            (H.stageMetric (H.activeStage t) t)
            (riemannianBallOf (H.stageMetric (H.activeStage t) t) p q)) →
      ENNReal.ofReal (min κ (κR / (8 * Real.exp 6))) * ENNReal.ofReal q₀ ^ 3 ≤
        riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel (H.stageAt t).Carrier
          (H.stageMetric (H.activeStage t) t)
          (riemannianBallOf (H.stageMetric (H.activeStage t) t) p q₀) := by
  obtain ⟨ε₀, κ, hε₀, hκ, hcore⟩ := contact_volume_of_top.{u} D hD ε C1 C2 N hN
  obtain ⟨ρ₀, κ₀, hρ₀, hκ₀, hinit⟩ :=
    EventData.ObservedHistory.exists_uniform_terminal_ball_volume_lower_of_initial_time_contact P g
  refine ⟨ε₀, ρ₀, min κ κ₀, hε₀, hρ₀, lt_min hκ hκ₀, ?_⟩
  intro H hI t p q₀ R hq₀ hq₀R hRρ hOld hcapS hcan hdeg θ κR hθ hκR hseed
  have hq₀pos : 0 < q₀ := hq₀.1
  have hq₀t : q₀ ^ 2 ≤ (t : ℝ) := hq₀.radius_sq_le_time H
  have ht0 : 0 ≤ (t : ℝ) := t.property.1
  have hmono : ENNReal.ofReal (min (min κ κ₀) (κR / (8 * Real.exp 6))) ≤
      ENNReal.ofReal (min κ (κR / (8 * Real.exp 6))) :=
    ENNReal.ofReal_le_ofReal (min_le_min_right _ (min_le_left _ _))
  have hinitial : ∀ {σ : ℝ}, 0 < σ → σ ≤ ρ₀ → (t : ℝ) = σ ^ 2 → q₀ ≤ σ →
      (∀ q : ℝ, 0 < q → q < σ → H.isParabolicallyRmControlledBall t p q) →
      ENNReal.ofReal (min (min κ κ₀) (κR / (8 * Real.exp 6))) * ENNReal.ofReal q₀ ^ 3 ≤
        riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel (H.stageAt t).Carrier
          (H.stageMetric (H.activeStage t) t)
          (riemannianBallOf (H.stageMetric (H.activeStage t) t) p q₀) := by
    intro σ hσ hσρ htime hq₀σ hall
    refine (mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl).trans
      (hinit H hI t p hσ hσρ htime hall q₀ hq₀pos hq₀σ)
    exact (min_le_left _ _).trans (min_le_right _ _)
  rcases lt_or_ge (R ^ 2) (t : ℝ) with hRt | hRt
  · exact (mul_le_mul' hmono le_rfl).trans
      (hcore H t p hq₀ hq₀R hRt.le hOld hcapS hcan hdeg
        (top_volume_of_seed H t p hq₀pos hq₀R hθ hκR hseed))
  · set R' := Real.sqrt (t : ℝ) with hR'
    have hR'sq : R' ^ 2 = (t : ℝ) := Real.sq_sqrt ht0
    have hR'R : R' ≤ R := by
      rw [hR']
      exact Real.sqrt_le_iff.mpr ⟨(hq₀pos.trans hq₀R).le, hRt⟩
    have hq₀R' : q₀ ≤ R' := Real.le_sqrt_of_sq_le hq₀t
    have hR'pos : 0 < R' := hq₀pos.trans_le hq₀R'
    rcases lt_or_eq_of_le hq₀R' with hlt | heq
    · have hsq : R ^ 2 ≥ R' ^ 2 := pow_le_pow_left₀ hR'pos.le hR'R 2
      have htop' : (∀ q : ℝ, 0 < q → q < R' → H.isParabolicallyRmControlledBall t p q) →
          ENNReal.ofReal κ₀ * ENNReal.ofReal q₀ ^ 3 ≤
            riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel (H.stageAt t).Carrier
              (H.stageMetric (H.activeStage t) t)
              (riemannianBallOf (H.stageMetric (H.activeStage t) t) p q₀) := fun hall =>
        hinit H hI t p hR'pos (hR'R.trans hRρ) hR'sq.symm hall q₀ hq₀pos hlt.le
      have hOld' : ∀ i : Fin H.eventCount, (t : ℝ) - R' ^ 2 < H.time i.succ →
          H.time i.succ ≤ t → (H.event i).old = (H.event i).transition.trace.retainedCore :=
        fun i hi hit => hOld i (by linarith) hit
      have h := hcore H t p hq₀ hlt hR'sq.le hOld'
        (fun i b hi hit => hcapS i b (by linarith) hit)
        (fun v hvt w s hs hsR => hcan v hvt w s hs (hsR.trans_le hR'R)) hdeg htop'
      refine (mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl).trans h
      exact min_le_left _ _
    · refine (mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl).trans
        (hinit H hI t p hq₀pos (hq₀R.le.trans hRρ) (by rw [heq, hR'sq])
          (fun q hq hqq => hq₀.mono_radius H hq hqq.le) q₀ hq₀pos le_rfl)
      exact (min_le_left _ _).trans (min_le_right _ _)

end Unified
end CurvatureContactVolume

theorem seedRatio_lt_one {A : ℝ} (hA : 0 < A) :
    max (1 / 2) ((A + 1 / 100) / (A + 1)) < 1 := by
  refine max_lt (by norm_num) ?_
  rw [div_lt_one (by linarith)]
  linarith

theorem seed_volume_of_containment {Q : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : Q.Metric}
    {O x : Q.Carrier} {A r q : ℝ} (hA : 0 < A) (hr : 0 < r)
    (hx : x ∈ riemannianBallOf g O (A * r)) (hqlow : (A + 1 / 100) * r ≤ q)
    (hqup : q ≤ (A + 1) * r)
    (hO : ENNReal.ofReal (A⁻¹ * Real.exp (-57) / 512 * (r / 100) ^ 3) ≤
      DifferentialGeometry.Geometry.Measure.ballVolume g O (r / 100)) :
    ENNReal.ofReal (A⁻¹ * Real.exp (-57) / 512 / (100 * (A + 1)) ^ 3 * q ^ 3) ≤
      DifferentialGeometry.Geometry.Measure.ballVolume g x q := by
  let : MeasurableSpace Q.Carrier := borel Q.Carrier
  let : PseudoEMetricSpace Q.Carrier :=
    (DifferentialGeometry.inducedEMetricSpace g).toPseudoEMetricSpace
  have hball (y : Q.Carrier) (s : ℝ) :
      riemannianBallOf g y s = Metric.eball y (ENNReal.ofReal s) := by
    ext z
    rw [Metric.mem_eball]
    change riemannianEDistOf g y z < ENNReal.ofReal s ↔
      riemannianEDistOf g z y < ENNReal.ofReal s
    rw [DifferentialGeometry.riemannianEDistOf_comm g z y]
  have hx' : edist x O < ENNReal.ofReal (A * r) := by
    change riemannianEDistOf g O x < ENNReal.ofReal (A * r) at hx
    change riemannianEDistOf g x O < ENNReal.ofReal (A * r)
    rw [DifferentialGeometry.riemannianEDistOf_comm g x O]
    exact hx
  have hO' : ENNReal.ofReal (A⁻¹ * Real.exp (-57) / 512 * (r / 100) ^ 3) ≤
      riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel Q.Carrier g
        (Metric.eball O (ENNReal.ofReal (r / 100))) := by
    simpa [DifferentialGeometry.Geometry.Measure.ballVolume, hball O (r / 100)] using hO
  have h := DifferentialGeometry.measure_ball_lower_of_mem_ball
    (μ := riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel Q.Carrier g)
    (O := O) (x := x) (A := A) (r := r) (q := q)
    (c := A⁻¹ * Real.exp (-57) / 512) hA hr hx' hqlow hqup hO'
  simpa [DifferentialGeometry.Geometry.Measure.ballVolume, hball x q] using h

theorem window_of_wide_window {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {nr : ℝ → ℝ} {A κ : ℝ} (hA : 0 < A)
    (hW : ∃ T : ℝ, 0 < T ∧
      ∀ n, let H := (F.tower.history n).toHistory;
      ∀ (t : Icc (0 : ℝ) H.horizon) (p : (H.stageAt t).Carrier) (r : ℝ),
        T ≤ (t : ℝ) → 2 * r ^ 2 < (t : ℝ) → hasSmallParabolicCurvature H t p r →
        ENNReal.ofReal (A⁻¹ * r ^ 3) ≤ DifferentialGeometry.Geometry.Measure.ballVolume (H.stageMetric (H.activeStage t) t) p r →
        ∀ (aSeed : Icc (0 : ℝ) H.horizon) (haT : aSeed ≤ t), (aSeed : ℝ) = (t : ℝ) - r ^ 2 →
        ∀ seedTrace : BackwardPointTrace H (H.activeStage aSeed) (H.activeStage t)
          (H.activeStage_mono haT) p,
        ∀ (v : Icc (0 : ℝ) H.horizon) (hav : aSeed ≤ v) (hvt : v ≤ t),
          (t : ℝ) - r ^ 2 / 2 ≤ (v : ℝ) →
        ∀ x ∈ riemannianBallOf (H.stageMetric (H.activeStage v) v)
          (seedTrace.point (H.activeStage v) (H.activeStage_mono hav) (H.activeStage_mono hvt))
          (A * r),
        ∀ ρ' : ℝ, nr v / 100 ≤ ρ' → ρ' ≤ (A + 1) * r →
          H.isParabolicallyRmControlledBall v x ρ' →
          ENNReal.ofReal (κ * ρ' ^ 3) ≤ DifferentialGeometry.Geometry.Measure.ballVolume (H.stageMetric (H.activeStage v) v) x ρ') :
    LocalKappaWindowAt F nr A κ := by
  obtain ⟨T, hT, hK⟩ := hW
  refine ⟨T, hT, ?_⟩
  intro n H t p r hTt hr hsm hvol aSeed haT hclock seedTrace v hav hvt hv x hx ρ' hlow hup hball
  have hr0 : 0 < r := hsm.1
  exact hK n t p r hTt hr hsm hvol aSeed haT hclock seedTrace v hav hvt hv x hx ρ' hlow
    (by nlinarith) hball

theorem wideWindow_of_wideLate {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {nr : ℝ → ℝ} {A κ : ℝ} (hA : 0 < A)
    (hL : ∃ T : ℝ, 0 < T ∧
      ∀ n, let H := (F.tower.history n).toHistory;
      ∀ (t : Icc (0 : ℝ) H.horizon) (p : (H.stageAt t).Carrier) (r : ℝ),
        T ≤ (t : ℝ) → 2 * r ^ 2 < (t : ℝ) → hasSmallParabolicCurvature H t p r →
        ENNReal.ofReal ((51200 * Real.exp 57 * A)⁻¹ * r ^ 3) ≤
          DifferentialGeometry.Geometry.Measure.ballVolume (H.stageMetric (H.activeStage t) t) p r →
        ∀ x ∈ riemannianBallOf (H.stageMetric (H.activeStage t) t) p (51200 * Real.exp 57 * A * r),
        ∀ ρ' : ℝ, nr t / 100 ≤ ρ' → ρ' ≤ 100 * (A + 1) * r →
          H.isParabolicallyRmControlledBall t x ρ' →
          ENNReal.ofReal (κ * ρ' ^ 3) ≤ DifferentialGeometry.Geometry.Measure.ballVolume (H.stageMetric (H.activeStage t) t) x ρ') :
    ∃ T : ℝ, 0 < T ∧
      ∀ n, let H := (F.tower.history n).toHistory;
      ∀ (t : Icc (0 : ℝ) H.horizon) (p : (H.stageAt t).Carrier) (r : ℝ),
        T ≤ (t : ℝ) → 2 * r ^ 2 < (t : ℝ) → hasSmallParabolicCurvature H t p r →
        ENNReal.ofReal (A⁻¹ * r ^ 3) ≤ DifferentialGeometry.Geometry.Measure.ballVolume (H.stageMetric (H.activeStage t) t) p r →
        ∀ (aSeed : Icc (0 : ℝ) H.horizon) (haT : aSeed ≤ t), (aSeed : ℝ) = (t : ℝ) - r ^ 2 →
        ∀ seedTrace : BackwardPointTrace H (H.activeStage aSeed) (H.activeStage t)
          (H.activeStage_mono haT) p,
        ∀ (v : Icc (0 : ℝ) H.horizon) (hav : aSeed ≤ v) (hvt : v ≤ t),
          (t : ℝ) - r ^ 2 / 2 ≤ (v : ℝ) →
        ∀ x ∈ riemannianBallOf (H.stageMetric (H.activeStage v) v)
          (seedTrace.point (H.activeStage v) (H.activeStage_mono hav) (H.activeStage_mono hvt))
          (A * r),
        ∀ ρ' : ℝ, nr v / 100 ≤ ρ' → ρ' ≤ (A + 1) * r →
          H.isParabolicallyRmControlledBall v x ρ' →
          ENNReal.ofReal (κ * ρ' ^ 3) ≤ DifferentialGeometry.Geometry.Measure.ballVolume (H.stageMetric (H.activeStage v) v) x ρ' := by
  obtain ⟨T', hT', hK⟩ := hL
  refine ⟨4 / 3 * T', by positivity, ?_⟩
  intro n H t p r hTt hr hsmall hvol aSeed haT hclock seedTrace v hav hvt hv x hx ρ' hlow hup
    hball
  have hr0 : 0 < r := hsmall.1
  have hshift := hasSmallParabolicCurvature.earlier_seed_on_half_depth haT p r A hr hclock hsmall hvol seedTrace v hav
    hvt hv
  obtain ⟨hseedV, hvolV, htimeV⟩ := hshift
  have hexp : 1 ≤ Real.exp 57 := Real.one_le_exp (by norm_num)
  have hTv : T' ≤ (v : ℝ) := by nlinarith
  have hinv : (51200 * Real.exp 57 * A)⁻¹ ≤ A⁻¹ * Real.exp (-57) / 512 := by
    rw [Real.exp_neg, mul_inv, mul_inv]
    have : (51200 : ℝ)⁻¹ ≤ 1 / 512 := by norm_num
    calc (51200 : ℝ)⁻¹ * (Real.exp 57)⁻¹ * A⁻¹ ≤ 1 / 512 * (Real.exp 57)⁻¹ * A⁻¹ := by
          gcongr
      _ = A⁻¹ * (Real.exp 57)⁻¹ / 512 := by ring
  have hvolA' : ENNReal.ofReal ((51200 * Real.exp 57 * A)⁻¹ * (r / 100) ^ 3) ≤
      DifferentialGeometry.Geometry.Measure.ballVolume (H.stageMetric (H.activeStage v) v)
        (seedTrace.point (H.activeStage v) (H.activeStage_mono hav) (H.activeStage_mono hvt))
        (r / 100) :=
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hinv (by positivity))).trans hvolV
  have hball' : A * r ≤ 51200 * Real.exp 57 * A * (r / 100) := by
    have h1 : 1 ≤ 512 * Real.exp 57 := by nlinarith
    nlinarith [mul_pos hA hr0]
  have hx' := riemannianBallOf_mono _ _ hball' hx
  have hup' : ρ' ≤ 100 * (A + 1) * (r / 100) := by
    have he : 100 * (A + 1) * (r / 100) = (A + 1) * r := by ring
    rw [he]
    exact hup
  exact hK n v _ (r / 100) hTv htimeV hseedV hvolA' x hx' ρ' hlow hup' hball

theorem hsmall_of_wide_window (D : ℝ) (hD : 4 * DifferentialGeometry.Geometry.Neck.transitionEnd + 6 ≤ D)
    (ε C1 C2 : ℝ) (N : ℕ) (hN : 0 < N) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧
    ∀ {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric} {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g}
      {nr : ℝ → ℝ} {A κ M : ℝ}, 0 < A → 0 < κ → (∀ s, nr s ≤ M) →
      (∃ T : ℝ, 0 < T ∧
        ∀ n, let H := (F.tower.history n).toHistory;
        ∀ (t : Icc (0 : ℝ) H.horizon) (p : (H.stageAt t).Carrier) (r : ℝ),
          T ≤ (t : ℝ) → 2 * r ^ 2 < (t : ℝ) → hasSmallParabolicCurvature H t p r →
          ENNReal.ofReal (A⁻¹ * r ^ 3) ≤ DifferentialGeometry.Geometry.Measure.ballVolume (H.stageMetric (H.activeStage t) t) p r →
          ∀ (aSeed : Icc (0 : ℝ) H.horizon) (haT : aSeed ≤ t), (aSeed : ℝ) = (t : ℝ) - r ^ 2 →
          ∀ seedTrace : BackwardPointTrace H (H.activeStage aSeed) (H.activeStage t)
            (H.activeStage_mono haT) p,
          ∀ (v : Icc (0 : ℝ) H.horizon) (hav : aSeed ≤ v) (hvt : v ≤ t),
            (t : ℝ) - r ^ 2 / 2 ≤ (v : ℝ) →
          ∀ x ∈ riemannianBallOf (H.stageMetric (H.activeStage v) v)
            (seedTrace.point (H.activeStage v) (H.activeStage_mono hav) (H.activeStage_mono hvt))
            (A * r),
          ∀ ρ' : ℝ, nr v / 100 ≤ ρ' → ρ' ≤ (A + 1) * r →
            H.isParabolicallyRmControlledBall v x ρ' →
            ENNReal.ofReal (κ * ρ' ^ 3) ≤ DifferentialGeometry.Geometry.Measure.ballVolume (H.stageMetric (H.activeStage v) v) x ρ') →
      (∀ n, let H := (F.tower.history n).toHistory;
        ∀ (i : Fin H.eventCount) (b : (H.event i).RetainedBoundaryIndex),
          ∃ (fixed : DifferentialGeometry.Geometry.Neck.StaticCap.StaticCapScaffold) (m : ℕ) (η : ℝ)
            (S : (H.event i).PresentedStaticCap fixed D m η b),
            η ≤ ε₀ ∧ 2 ≤ m ∧ S.hasCanonicalWindow) →
      (∀ n, let H := (F.tower.history n).toHistory;
        ∀ v v' : Icc (0 : ℝ) H.horizon, v' ≤ v → ∀ (w : (H.stageAt v').Carrier) (s : ℝ),
          0 < s → s < nr v / 50 → (v : ℝ) - s ^ 2 ≤ v' →
          s ^ 4 * normSq0S (H.stageMetric (H.activeStage v') v') w 4
            (metricRm04At (H.stageMetric (H.activeStage v') v') w) = 1 →
          ∃ V : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness (H.stageMetric (H.activeStage v') v') ε C1 C2 w,
            V.capTubeHasNeckChart ε) →
      (∀ n j, DifferentialGeometry.RicciFlow.Surgery.StageFiniteDegreeBound ((F.tower.history n).toHistory.stage j) N) →
      ∃ κ' : ℝ, 0 < κ' ∧ ∃ T : ℝ, 0 < T ∧
        ∀ n, let H := (F.tower.history n).toHistory;
        ∀ (t : Icc (0 : ℝ) H.horizon) (p : (H.stageAt t).Carrier) (r : ℝ),
          T ≤ (t : ℝ) →
          2 * r ^ 2 < (t : ℝ) →
          hasSmallParabolicCurvature H t p r →
          ENNReal.ofReal (A⁻¹ * r ^ 3) ≤ DifferentialGeometry.Geometry.Measure.ballVolume (H.stageMetric (H.activeStage t) t) p r →
          ∀ (aSeed : Icc (0 : ℝ) H.horizon) (haT : aSeed ≤ t),
            (aSeed : ℝ) = (t : ℝ) - r ^ 2 →
          ∀ seedTrace : BackwardPointTrace H (H.activeStage aSeed) (H.activeStage t)
            (H.activeStage_mono haT) p,
          ∀ (v : Icc (0 : ℝ) H.horizon) (hav : aSeed ≤ v) (hvt : v ≤ t),
            (t : ℝ) - r ^ 2 / 2 ≤ (v : ℝ) →
          ∀ x ∈ riemannianBallOf (H.stageMetric (H.activeStage v) v)
            (seedTrace.point (H.activeStage v) (H.activeStage_mono hav) (H.activeStage_mono hvt))
            (A * r),
          ∀ ρ' : ℝ, 0 < ρ' → ρ' < nr v / 100 → ρ' < r / 100 →
            H.isParabolicallyRmControlledBall v x ρ' →
            ENNReal.ofReal (κ' * ρ' ^ 3) ≤
              DifferentialGeometry.Geometry.Measure.ballVolume (H.stageMetric (H.activeStage v) v) x ρ' := by
  obtain ⟨ε₀, κU, hε₀, hκU, hU⟩ := contact_volume_trichotomy.{u} D hD ε C1 C2 N hN
  refine ⟨ε₀, hε₀, ?_⟩
  intro P g F nr A κ M hA hκ hnrM hW hcapS hcan hdeg
  obtain ⟨T, hT, hK⟩ := hW
  set κC : ℝ := A⁻¹ * Real.exp (-57) / 512 / (100 * (A + 1)) ^ 3 with hκC
  have hκCpos : 0 < κC := by rw [hκC]; positivity
  set κR : ℝ := min κ κC with hκR
  have hκRpos : 0 < κR := lt_min hκ hκCpos
  refine ⟨min κU (κR / (8 * Real.exp 6)), lt_min hκU (by positivity),
    max T (2 * (M / 50) ^ 2), lt_max_of_lt_left hT, ?_⟩
  intro n H t p r hTt hr hsm hvol aSeed haT hclock seedTrace v hav hvt hv x hx ρ' hρ' hρnr hρr
    hball
  have hr0 : 0 < r := hsm.1
  have hnrpos : 0 < nr v := by linarith
  set R : ℝ := min (nr v / 50) ((A + 1) * r) with hRdef
  have hρR : ρ' < R := lt_min (by linarith) (by nlinarith)
  have hRnr : R ≤ nr v / 50 := min_le_left _ _
  have hRv : R ^ 2 ≤ (v : ℝ) := by
    have hR0 : 0 ≤ R := hρ'.le.trans hρR.le
    have hRM : R ≤ M / 50 := hRnr.trans (by linarith [hnrM v])
    have hsq : R ^ 2 ≤ (M / 50) ^ 2 := pow_le_pow_left₀ hR0 hRM 2
    have hTM : 2 * (M / 50) ^ 2 ≤ (t : ℝ) := (le_max_right _ _).trans hTt
    nlinarith
  have hθ := seedRatio_lt_one hA
  have hseed : ∀ q : ℝ, max (1 / 2) ((A + 1 / 100) / (A + 1)) * R ≤ q → q < R →
      H.isParabolicallyRmControlledBall v x q →
      ENNReal.ofReal κR * ENNReal.ofReal q ^ 3 ≤
        riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel (H.stageAt v).Carrier
          (H.stageMetric (H.activeStage v) v)
          (riemannianBallOf (H.stageMetric (H.activeStage v) v) x q) := by
    intro q hθq hqR hc
    have hq0 : 0 < q := hc.1
    rw [DifferentialGeometry.Analysis.Estimates.ofReal_mul_ofReal_cube κR hq0.le]
    have hR0 : 0 ≤ R := hρ'.le.trans hρR.le
    by_cases hcase : nr v / 50 ≤ (A + 1) * r
    · have hRe : R = nr v / 50 := min_eq_left hcase
      have hlow : nr v / 100 ≤ q := by
        have h1 : 1 / 2 * R ≤ max (1 / 2) ((A + 1 / 100) / (A + 1)) * R :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) hR0
        rw [hRe] at h1 hθq
        linarith
      have hup : q ≤ (A + 1) * r := hqR.le.trans (min_le_right _ _)
      have h := hK n t p r ((le_max_left _ _).trans hTt) hr hsm hvol aSeed haT hclock seedTrace
        v hav hvt hv x hx q hlow hup hc
      exact (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (min_le_left _ _)
        (pow_nonneg hq0.le 3))).trans h
    · have hRe : R = (A + 1) * r := min_eq_right (le_of_lt (lt_of_not_ge hcase))
      have hlow : (A + 1 / 100) * r ≤ q := by
        have h1 : (A + 1 / 100) / (A + 1) * R ≤ max (1 / 2) ((A + 1 / 100) / (A + 1)) * R :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) hR0
        have he : (A + 1 / 100) / (A + 1) * R = (A + 1 / 100) * r := by
          rw [hRe]
          field_simp
        linarith
      have hup : q ≤ (A + 1) * r := hRe ▸ hqR.le
      have hshift := hasSmallParabolicCurvature.earlier_seed_on_half_depth haT p r A hr hclock hsm hvol seedTrace v hav
        hvt hv
      have h := seed_volume_of_containment hA hr0 hx hlow hup hshift.2.1
      exact (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (min_le_right _ _)
        (pow_nonneg hq0.le 3))).trans h
  have hmain := hU H v x hball hρR hRv (fun i _ _ => rfl)
    (fun i b _ _ => hcapS n i b)
    (fun v' hv'v w s hs hsR hvs hcont => hcan n v v' hv'v w s hs (hsR.trans_le hRnr) hvs hcont)
    (hdeg n) hθ hκRpos.le hseed
  rw [DifferentialGeometry.Analysis.Estimates.ofReal_mul_ofReal_cube _ hρ'.le] at hmain
  exact hmain

theorem localKappaWindow_zero_of_wide_window (D : ℝ)
    (hD : 4 * DifferentialGeometry.Geometry.Neck.transitionEnd + 6 ≤ D) (ε C1 C2 : ℝ) (N : ℕ) (hN : 0 < N) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧
    ∀ {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric} {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g}
      {nr : ℝ → ℝ} {A κ M : ℝ}, 0 < A → 0 < κ → (∀ s, nr s ≤ M) →
      (∃ T : ℝ, 0 < T ∧
        ∀ n, let H := (F.tower.history n).toHistory;
        ∀ (t : Icc (0 : ℝ) H.horizon) (p : (H.stageAt t).Carrier) (r : ℝ),
          T ≤ (t : ℝ) → 2 * r ^ 2 < (t : ℝ) → hasSmallParabolicCurvature H t p r →
          ENNReal.ofReal (A⁻¹ * r ^ 3) ≤ DifferentialGeometry.Geometry.Measure.ballVolume (H.stageMetric (H.activeStage t) t) p r →
          ∀ (aSeed : Icc (0 : ℝ) H.horizon) (haT : aSeed ≤ t), (aSeed : ℝ) = (t : ℝ) - r ^ 2 →
          ∀ seedTrace : BackwardPointTrace H (H.activeStage aSeed) (H.activeStage t)
            (H.activeStage_mono haT) p,
          ∀ (v : Icc (0 : ℝ) H.horizon) (hav : aSeed ≤ v) (hvt : v ≤ t),
            (t : ℝ) - r ^ 2 / 2 ≤ (v : ℝ) →
          ∀ x ∈ riemannianBallOf (H.stageMetric (H.activeStage v) v)
            (seedTrace.point (H.activeStage v) (H.activeStage_mono hav) (H.activeStage_mono hvt))
            (A * r),
          ∀ ρ' : ℝ, nr v / 100 ≤ ρ' → ρ' ≤ (A + 1) * r →
            H.isParabolicallyRmControlledBall v x ρ' →
            ENNReal.ofReal (κ * ρ' ^ 3) ≤ DifferentialGeometry.Geometry.Measure.ballVolume (H.stageMetric (H.activeStage v) v) x ρ') →
      (∀ n, let H := (F.tower.history n).toHistory;
        ∀ (i : Fin H.eventCount) (b : (H.event i).RetainedBoundaryIndex),
          ∃ (fixed : DifferentialGeometry.Geometry.Neck.StaticCap.StaticCapScaffold) (m : ℕ) (η : ℝ)
            (S : (H.event i).PresentedStaticCap fixed D m η b),
            η ≤ ε₀ ∧ 2 ≤ m ∧ S.hasCanonicalWindow) →
      (∀ n, let H := (F.tower.history n).toHistory;
        ∀ v v' : Icc (0 : ℝ) H.horizon, v' ≤ v → ∀ (w : (H.stageAt v').Carrier) (s : ℝ),
          0 < s → s < nr v / 50 → (v : ℝ) - s ^ 2 ≤ v' →
          s ^ 4 * normSq0S (H.stageMetric (H.activeStage v') v') w 4
            (metricRm04At (H.stageMetric (H.activeStage v') v') w) = 1 →
          ∃ V : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness (H.stageMetric (H.activeStage v') v') ε C1 C2 w,
            V.capTubeHasNeckChart ε) →
      (∀ n j, DifferentialGeometry.RicciFlow.Surgery.StageFiniteDegreeBound ((F.tower.history n).toHistory.stage j) N) →
      ∃ κ'' : ℝ, 0 < κ'' ∧ LocalKappaWindowAt F (fun _ => 0) A κ'' := by
  obtain ⟨ε₀, hε₀, hS⟩ := hsmall_of_wide_window.{u} D hD ε C1 C2 N hN
  refine ⟨ε₀, hε₀, ?_⟩
  intro P g F nr A κ M hA hκ hnrM hW hcapS hcan hdeg
  obtain ⟨κ', hκ', hsmall⟩ := hS hA hκ hnrM hW hcapS hcan hdeg
  exact ⟨min κ κ', lt_min hκ hκ',
    localKappaWindow_zero_of_window_and_small (window_of_wide_window hA hW) hsmall⟩

end DifferentialGeometry.RicciFlow.LongTime
