import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitnessBallVolume
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.HistoryParabolicBall
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch11.P6PickedBallSeedClosureC11SC

set_option autoImplicit false

noncomputable section

open Set Function
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
open scoped Manifold NNReal Topology ContDiff ENNReal

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

open Perelman.CanonicalNeighborhood.FiniteHorn (SpatialCanonicalWitness
  SpatialCanonicalAlternative exists_ball_volume_of_spatialCanonicalWitness)

theorem rm_le_of_controlledBall_P6HK (H : ObservedHistory.{u}) {τ : Icc (0 : ℝ) H.horizon}
    {p : (H.stageAt τ).Carrier} {b : ℝ} (h : H.isParabolicallyRmControlledBall τ p b) :
    b ^ 4 * normSq0S (H.stageMetric (H.activeStage τ) τ) p 4
      (metricRm04At (H.stageMetric (H.activeStage τ) τ) p) ≤ 1 := by
  obtain ⟨hb, a, hat, -, htr⟩ := h
  have hp : p ∈ riemannianBallOf (H.stageMetric (H.activeStage τ) τ) p b := by
    change riemannianEDistOf (H.stageMetric (H.activeStage τ) τ) p p < ENNReal.ofReal b
    rw [riemannianEDistOf_self]
    exact ENNReal.ofReal_pos.mpr hb
  obtain ⟨A, hA⟩ := htr p hp
  have h1 := hA.1 τ hat le_rfl
  have he : A.point (H.activeStage τ) (H.activeStage_mono hat) (H.activeStage_mono le_rfl) = p :=
    A.endpoint_eq
  rw [he] at h1
  exact h1

theorem requiresVolume_of_low_point_P6HK {P : OrientedThreeStage.{u}} {g : P.Metric}
    {ε C1 C2 : ℝ} {x : P.Carrier} (W : SpatialCanonicalWitness g ε C1 C2 x) (p : P.Carrier)
    (hp : p ∈ connectedComponent x)
    (hlow : metricScalarAt g p < C2⁻¹ * metricScalarAt g x) :
    W.alternative.requiresVolume := by
  cases hA : W.alternative with
  | round whole data =>
    exfalso
    have hpD : p ∈ W.domain.carrier := whole ▸ hp
    exact absurd (W.scalar_bounds p hpD).1 (not_le.mpr hlow)
  | neck data => trivial
  | cap data deep => trivial
  | positive whole data sec => trivial

theorem exists_kappa_hi_P6HK (ε C1 C2 : ℝ) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ (H : ObservedHistory.{u}) (τ : Icc (0 : ℝ) H.horizon)
      (zz : (H.stageAt τ).Carrier) (b : ℝ)
      (W : SpatialCanonicalWitness (H.stageMetric (H.activeStage τ) τ) ε C1 C2 zz),
      W.capTubeHasNeckChart ε → W.alternative.requiresVolume →
      H.isParabolicallyRmControlledBall τ zz b →
      ENNReal.ofReal κ * ENNReal.ofReal b ^ 3 ≤
        riemannianVolumeMeasure ThreeModel (H.stageAt τ).Carrier
          (H.stageMetric (H.activeStage τ) τ)
          (riemannianBallOf (H.stageMetric (H.activeStage τ) τ) zz b) := by
  obtain ⟨κ, hκ, hvol⟩ := exists_ball_volume_of_spatialCanonicalWitness.{u} ε C1 C2
  refine ⟨κ, hκ, ?_⟩
  intro H τ zz b W hchart hreq hball
  have hb : 0 < b := hball.1
  have h := hvol W hchart hreq b hb (rm_le_of_controlledBall_P6HK H hball)
  rw [ENNReal.ofReal_mul hκ.le, ENNReal.ofReal_pow hb.le] at h
  exact h

theorem gradient_of_witness_P6HK {P : OrientedThreeStage.{u}} {a s : ℝ}
    (G : P.IncomingSlab a s) {ε C1 C2 : ℝ} {Cgrad : ℝ≥0} (hC2 : C2 ≤ (Cgrad : ℝ)) {v : ℝ}
    {x : P.Carrier} (W : SpatialCanonicalWitness (G.flow.base.metric v) ε C1 C2 x)
    (ξ : TangentSpace ThreeModel x) :
    |scalarDifferential G.flow v x ξ| ≤
      Cgrad * G.flow.scalar v x * Real.sqrt (G.flow.scalar v x) *
        Real.sqrt ((G.flow.base.metric v).inner x ξ ξ) := by
  have hR0 : 0 ≤ G.flow.scalar v x := W.Q_pos.le
  exact (W.gradient ξ).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hC2 hR0) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))

theorem ObservedHistory.scalar_le_two_mul_forward_P6HK (H : ObservedHistory.{u})
    (j : Fin H.eventCount) {Ctime : ℝ≥0} {qcan : ℝ}
    (hder : (H.event j).incoming.DerivativeBoundBefore Ctime qcan (H.time j.succ))
    {v M s : ℝ} (hM : 0 < M) (hqcan : qcan ≤ M) (hv2 : v < H.time j.succ)
    (hs1 : H.time j.castSucc ≤ s) (hsv : s ≤ v) (hbud : (Ctime : ℝ) * M * (v - s) ≤ 1 / 2)
    (y : (H.stage j.castSucc).Carrier) (hy : (H.event j).incoming.flow.scalar s y ≤ M) :
    (H.event j).incoming.flow.scalar v y ≤ 2 * M := by
  have hL := (H.event j).incoming.lipschitzOnWith_inv_max_scalar_of_derivativeBoundBefore_P6L
    hM hqcan hv2 y (fun r hr hR => hder y r ⟨hr.1, hr.2.trans hv2⟩ hR)
  have hd := hL.dist_le_mul v ⟨hs1.trans hsv, le_rfl⟩ s ⟨hs1, hsv⟩
  have hvs : |v - s| = v - s := abs_of_nonneg (by linarith)
  rw [Real.dist_eq, Real.dist_eq, hvs] at hd
  exact le_two_mul_of_abs_inv_max_sub_le_C11SC hM hy hd hbud

end DifferentialGeometry.RicciFlow.Surgery.Topology
