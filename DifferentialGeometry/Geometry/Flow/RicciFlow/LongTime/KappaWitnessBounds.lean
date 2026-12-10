module

public import DifferentialGeometry.Analysis.Integration.ChangeOfVariables.Quadratic
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitnessBallVolume
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.CrossingScalarEvolutionRate

public section

set_option autoImplicit false

noncomputable section

open Set Function
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
open scoped Manifold NNReal Topology ContDiff ENNReal

namespace DifferentialGeometry.RicciFlow.LongTime
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood (
   exists_ball_volume_of_spatialCanonicalWitness)
open DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood (SpatialCanonicalWitness)
open DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood (SpatialCanonicalAlternative)

theorem rm_le_of_controlledBall (H : EventData.ObservedHistory.{u}) {τ : Icc (0 : ℝ) H.horizon}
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

theorem requiresVolume_of_low_point {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    {ε C1 C2 : ℝ} {x : P.Carrier} (W : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness g ε C1 C2 x) (p : P.Carrier)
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

theorem exists_kappa_hi (ε C1 C2 : ℝ) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ (H : EventData.ObservedHistory.{u}) (τ : Icc (0 : ℝ) H.horizon)
      (zz : (H.stageAt τ).Carrier) (b : ℝ)
      (W : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness (H.stageMetric (H.activeStage τ) τ) ε C1 C2 zz),
      W.capTubeHasNeckChart ε → W.alternative.requiresVolume →
      H.isParabolicallyRmControlledBall τ zz b →
      ENNReal.ofReal κ * ENNReal.ofReal b ^ 3 ≤
        riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel (H.stageAt τ).Carrier
          (H.stageMetric (H.activeStage τ) τ)
          (riemannianBallOf (H.stageMetric (H.activeStage τ) τ) zz b) := by
  obtain ⟨κ, hκ, hvol⟩ := exists_ball_volume_of_spatialCanonicalWitness.{u} ε C1 C2
  refine ⟨κ, hκ, ?_⟩
  intro H τ zz b W hchart hreq hball
  have hb : 0 < b := hball.1
  have h := hvol W hchart hreq b hb (rm_le_of_controlledBall H hball)
  rw [ENNReal.ofReal_mul hκ.le, ENNReal.ofReal_pow hb.le] at h
  exact h

theorem gradient_of_witness {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {a s : ℝ}
    (G : P.IncomingSlab a s) {ε C1 C2 : ℝ} {Cgrad : ℝ≥0} (hC2 : C2 ≤ (Cgrad : ℝ)) {v : ℝ}
    {x : P.Carrier} (W : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness (G.flow.metric v) ε C1 C2 x)
    (ξ : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel x) :
    |Evolution.Curvature.scalarDifferential G.flow v x ξ| ≤
      Cgrad * G.flow.scalar v x * Real.sqrt (G.flow.scalar v x) *
        Real.sqrt ((G.flow.metric v).inner x ξ ξ) := by
  have hR0 : 0 ≤ G.flow.scalar v x := W.Q_pos.le
  exact (W.gradient ξ).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hC2 hR0) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))

theorem _root_.DifferentialGeometry.RicciFlow.EventData.ObservedHistory.scalar_le_two_mul_forward (H : EventData.ObservedHistory.{u})
    (j : Fin H.eventCount) {Ctime : ℝ≥0} {qcan : ℝ}
    (hder : (H.event j).incoming.DerivativeBoundBefore Ctime qcan (H.time j.succ))
    {v M s : ℝ} (hM : 0 < M) (hqcan : qcan ≤ M) (hv2 : v < H.time j.succ)
    (hs1 : H.time j.castSucc ≤ s) (hsv : s ≤ v) (hbud : (Ctime : ℝ) * M * (v - s) ≤ 1 / 2)
    (y : (H.stage j.castSucc).Carrier) (hy : (H.event j).incoming.flow.scalar s y ≤ M) :
    (H.event j).incoming.flow.scalar v y ≤ 2 * M := by
  let G := (H.event j).incoming
  let f : ℝ → ℝ := fun t => G.flow.scalar t y
  let f' : ℝ → ℝ := fun t => derivWithin f (Iic t) t
  have hsub : Icc s v ⊆ Ico (H.time j.castSucc) (H.time j.succ) := fun t ht =>
    ⟨hs1.trans ht.1, lt_of_le_of_lt ht.2 hv2⟩
  have hcont : ContinuousOn f (Icc s v) := by
    intro t ht
    exact (G.equation.scalarTime (K := Ico (H.time j.castSucc) (H.time j.succ))
      (hsub ht) (fun _ hh => hh) y).continuousWithinAt.mono hsub
  have hd : ∀ t ∈ Ioo s v, qcan < f t → HasDerivAt f (f' t) t := by
    intro t ht _
    have ht' : t ∈ Ioo (H.time j.castSucc) (H.time j.succ) :=
      ⟨lt_of_le_of_lt hs1 ht.1, lt_trans ht.2 hv2⟩
    have hG : HasDerivAt f (scalarEvolutionRate (G.flow.metric t) y) t :=
      G.hasDerivAt_scalar_scalarEvolutionRate ht' y
    change HasDerivAt f (derivWithin f (Iic t) t) t
    rw [hG.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Iic t)]
    exact hG
  have hb : ∀ t ∈ Ioo s v, qcan < f t → |f' t| ≤ (Ctime : ℝ) * f t ^ 2 := by
    intro t ht hqt
    exact hder y t ⟨lt_of_le_of_lt hs1 ht.1, lt_trans ht.2 hv2⟩ hqt
  have hmain := DifferentialGeometry.Analysis.ODE.le_two_mul_of_initial_bound_of_quadratic_deriv_bound
    (r := f) (r' := f') (a := s) (b := v) (q := qcan) (A := M) (t := v)
    hM hqcan hcont hd hb hy ⟨hsv, le_rfl⟩ (by nlinarith)
  exact hmain

end DifferentialGeometry.RicciFlow.LongTime
