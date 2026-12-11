module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.History.PreparedSpatial.ReserveQualityData
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.History.PreparedSpatialRecentCutoff
import all DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.History.PreparedSpatialRecentCutoff
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.SmallTestReserveVolume
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitnessBallVolume
public import DifferentialGeometry.Geometry.Curvature.DimensionThree.Norm
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.SpatialBoundedCurvatureAtDistance
public import DifferentialGeometry.Geometry.Metric.Distance.Finiteness
public import DifferentialGeometry.Geometry.Metric.Distance.FirstContact
public import DifferentialGeometry.Analysis.LinearAlgebra.FinrankIdentities
public import DifferentialGeometry.Analysis.Integration.ChangeOfVariables.Quadratic
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.TracedRegionAncientLimitData
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.EventDistanceTransport
import all DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.SmallTestReserveVolume
import all DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Noncollapsing.SpatialWitnessTransport

public section

open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

set_option autoImplicit false
noncomputable section

open Set DifferentialGeometry DifferentialGeometry.RicciFlow
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow.Surgery.Topology
open scoped Manifold ContDiff NNReal

namespace DifferentialGeometry.RicciFlow.LongTime.History.PreparedSpatial
universe u

namespace PreparedSpatialChain

open DifferentialGeometry.RicciFlow.LongTime.History.PreparedSpatialChain (activation)

private theorem _root_.DifferentialGeometry.RicciFlow.LongTime.History.PreparedSpatialChain.exists_query_activation_class
    {pBase : CutoffParameters} {C : Surgery.ClosedBirthConstants}
    {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    (S : PreparedSpatialChain pBase C P g)
    (hshift0 : (S.state 0).shift = 0)
    (hradius0 : ∀ t : ℝ, (S.state 0).parameters.neckRadius t = (S.state 0).radius)
    (hshift : ∀ n, (S.state (n + 1)).shift =
      (S.state n).history.time (Fin.last (S.state n).history.eventCount))
    {T : ℝ} (hT : 0 < T) :
    let σ := (CutoffParameters.diagonal (fun n => (S.observation n).parameters)).neckRadius T
    ∃ j : ℕ,
      σ = (S.state j).radius ∧
      (j = 0 ∧ T ≤ (5 / 6 : ℝ) ∨
        ∃ k : ℕ, j = k + 1 ∧ (5 / 6 : ℝ) * 3 ^ k < T ∧
          T ≤ (5 / 6 : ℝ) * 3 ^ (k + 1)) ∧
      (S.state j).shift < T / 2 ∧ T < (3 : ℝ) ^ j := by
  classical
  dsimp only
  by_cases hfirst : T ≤ (5 / 6 : ℝ)
  · have hradius : ∀ m : ℕ,
        (S.state m).parameters.neckRadius T = (S.state 0).radius := by
      intro m
      induction m with
      | zero => exact hradius0 T
      | succ m ih =>
        have hp : (1 : ℝ) ≤ 3 ^ m := one_le_pow₀ (by norm_num)
        have hact : T ≤ (5 / 6 : ℝ) * 3 ^ m := by nlinarith
        exact ((S.successor m).radius_before_activation T hact).trans ih
    refine ⟨0, ?_, Or.inl ⟨rfl, hfirst⟩, ?_, ?_⟩
    · change (S.state (Nat.ceil T + 1)).parameters.neckRadius T = _
      exact hradius _
    · rw [hshift0]
      exact div_pos hT (by norm_num)
    · simpa only [pow_zero] using hfirst.trans_lt (by norm_num : (5 / 6 : ℝ) < 1)
  · have hafter : activation 0 < T := by
      simpa only [activation, pow_zero, mul_one] using lt_of_not_ge hfirst
    have hband : ∃ k : ℕ, activation k < T ∧ T ≤ activation (k + 1) := by
      by_cases hgeo : activation 1 ≤ T
      · obtain ⟨k, _, hleft, hright⟩ :=
          DifferentialGeometry.Analysis.Order.exists_geometric_band_ge
            (r := 3) (c := 5 / 6) (N := 0) (by norm_num) (by norm_num)
            (by simpa only [activation] using hgeo)
        exact ⟨k, hleft, hright⟩
      · exact ⟨0, hafter, by simpa only [activation, pow_zero, mul_one] using le_of_not_ge hgeo⟩
    obtain ⟨k, hleft, hright⟩ := hband
    have hkT : (k : ℝ) < T := (PreparedSpatialChain.nat_le_activation k).trans_lt hleft
    have hkceil : k ≤ Nat.ceil T := by
      exact_mod_cast hkT.le.trans (Nat.le_ceil T)
    have hhalf : Surgery.preparedSpatialHorizon k < T / 2 :=
      (PreparedSpatialChain.horizon_lt_half_activation k).trans (by linarith)
    have hlast : (S.state k).history.time (Fin.last (S.state k).history.eventCount) ≤
        Surgery.preparedSpatialHorizon k := by
      simpa only [(S.state k).horizon_eq] using (S.state k).history.time_le_horizon
    have hcapacity : T < (3 : ℝ) ^ (k + 1) := by
      have hp : (0 : ℝ) < 3 ^ (k + 1) := pow_pos (by norm_num) _
      dsimp only [activation] at hright
      nlinarith
    refine ⟨k + 1, ?_, Or.inr ⟨k, rfl, hleft, hright⟩, ?_, hcapacity⟩
    · change (S.state (Nat.ceil T + 1)).parameters.neckRadius T = _
      exact PreparedSpatialChain.radius_eq_on_activation_band S k (Nat.ceil T + 1)
        (Nat.succ_le_succ hkceil) hleft hright
    · rw [hshift k]
      exact hlast.trans_lt hhalf

end PreparedSpatialChain

theorem _root_.DifferentialGeometry.RicciFlow.LongTime.History.PreparedSpatialChain.exists_small_test_reserve_in_same_native_class
    {pBase : CutoffParameters} {C : Surgery.ClosedBirthConstants}
    {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric} {cMax : ℝ}
    (S : PreparedSpatialChain pBase C P g)
    (hcMax : 0 < cMax)
    (hfit : ∀ n, (S.state n).radius * Real.sqrt (S.state n).prepared.Qall ≤ 100 * cMax)
    (hshift0 : (S.state 0).shift = 0)
    (hradius0 : ∀ t : ℝ, (S.state 0).parameters.neckRadius t = (S.state 0).radius)
    (hshift : ∀ n, (S.state (n + 1)).shift =
      (S.state n).history.time (Fin.last (S.state n).history.eventCount))
    {T r : ℝ} (hr : 0 < r) (hT : 2 * r ^ 2 < T)
    (hsmall :
      (CutoffParameters.diagonal (fun n => (S.observation n).parameters)).neckRadius T / 100 < r) :
    let σ := (CutoffParameters.diagonal (fun n => (S.observation n).parameters)).neckRadius T
    ∃ j : ℕ,
      σ = (S.state j).radius ∧
      (j = 0 ∧ T ≤ (5 / 6 : ℝ) ∨
        ∃ k : ℕ, j = k + 1 ∧ (5 / 6 : ℝ) * 3 ^ k < T ∧
          T ≤ (5 / 6 : ℝ) * 3 ^ (k + 1)) ∧
      (S.state j).shift < T - (σ / 100) ^ 2 ∧
      T < (3 : ℝ) ^ j ∧
      0 < σ / 100 ∧
      σ / 100 ≤ cMax / Real.sqrt (S.state j).prepared.Qall ∧
      (let M := (S.state j).prepared.Qall
       let c := (σ / 100) * Real.sqrt M
       1 ≤ M ∧ (S.state j).prepared.qcan ≤ M ∧
       (S.state j).prepared.qs ≤ M ∧ (S.state j).prepared.Qbirth ≤ M ∧
       (S.state j).prepared.Qzero ≤ M ∧
       0 < c ∧ c ≤ cMax ∧ σ / 100 = c / Real.sqrt M ∧
       c ^ 2 / M < T - (S.state j).shift) := by
  let σ := (CutoffParameters.diagonal (fun n => (S.observation n).parameters)).neckRadius T
  let b := σ / 100
  have hTpos : 0 < T := lt_of_le_of_lt (by positivity) hT
  have hσ : 0 < σ :=
    (CutoffParameters.diagonal (fun n => (S.observation n).parameters)).neckRadius_pos
      T hTpos.le
  have hb : 0 < b := div_pos hσ (by norm_num)
  have hbr : b < r := hsmall
  have hbsq : b ^ 2 < r ^ 2 := by
    have hprod := mul_pos (sub_pos.mpr hbr) (add_pos hr hb)
    nlinarith
  have hwindow : T / 2 < T - b ^ 2 := by linarith
  obtain ⟨j, hσj, hband, hshiftHalf, hcapacity⟩ :=
    S.exists_query_activation_class hshift0 hradius0 hshift hTpos
  let M := (S.state j).prepared.Qall
  let c := b * Real.sqrt M
  have hM : 0 < M := (S.state j).prepared.Qall_pos
  have hsqrt : 0 < Real.sqrt M := Real.sqrt_pos.mpr hM
  have hfitj : σ * Real.sqrt M ≤ 100 * cMax := by
    have hσj' : σ = (S.state j).radius := hσj
    rw [hσj']
    exact hfit j
  have hc : 0 < c := mul_pos hb hsqrt
  have hc_le : c ≤ cMax := by
    have hdiv : c / cMax ≤ 1 := by
      dsimp only [c, b]
      rw [div_le_one hcMax]
      nlinarith [hfitj]
    exact (div_le_one hcMax).mp hdiv
  have hreserve : b ≤ cMax / Real.sqrt M :=
    (le_div_iff₀ hsqrt).mpr hc_le
  have hceq : b = c / Real.sqrt M := by
    apply (eq_div_iff (ne_of_gt hsqrt)).mpr
    rfl
  have hcsq : c ^ 2 / M = b ^ 2 := by
    dsimp only [c]
    rw [mul_pow, Real.sq_sqrt hM.le]
    field_simp [ne_of_gt hM]
  have hbirth : (S.state j).prepared.Qbirth ≤ M := by
    dsimp only [M]
    rw [(S.state j).prepared.Qall_eq]
    exact le_max_left _ _
  have hzero : (S.state j).prepared.Qzero ≤ M := by
    dsimp only [M]
    rw [(S.state j).prepared.Qall_eq]
    exact le_max_right _ _
  have hcanonical : max 1 (max (S.state j).prepared.qcan (S.state j).prepared.qs) ≤ M :=
    (S.state j).prepared.Qbirth_ge.trans hbirth
  have hone : 1 ≤ M := (le_max_left _ _).trans hcanonical
  have hcan : (S.state j).prepared.qcan ≤ M :=
    (le_max_left _ _).trans ((le_max_right _ _).trans hcanonical)
  have hspatial : (S.state j).prepared.qs ≤ M :=
    (le_max_right _ _).trans ((le_max_right _ _).trans hcanonical)
  refine ⟨j, hσj, hband, hshiftHalf.trans hwindow, hcapacity, hb, hreserve,
    hone, hcan, hspatial, hbirth, hzero, hc, hc_le, hceq, ?_⟩
  rw [hcsq]
  linarith [hshiftHalf.trans hwindow]

theorem _root_.DifferentialGeometry.RicciFlow.LongTime.History.PreparedSpatialChain.exists_small_test_reserve_in_same_native_class_with_reserve_quality
    {Dstar εReserve : ℝ}
    {pBase : CutoffParameters} {C : Surgery.ClosedBirthConstants}
    {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric} {cMax : ℝ}
    (S : PreparedSpatialChain pBase C P g)
    (hquality : ∀ n, (S.state n).prepared.HasReserveQuality Dstar εReserve)
    (hcMax : 0 < cMax)
    (hfit : ∀ n, (S.state n).radius * Real.sqrt (S.state n).prepared.Qall ≤ 100 * cMax)
    (hshift0 : (S.state 0).shift = 0)
    (hradius0 : ∀ t : ℝ, (S.state 0).parameters.neckRadius t = (S.state 0).radius)
    (hshift : ∀ n, (S.state (n + 1)).shift =
      (S.state n).history.time (Fin.last (S.state n).history.eventCount))
    {T r : ℝ} (hr : 0 < r) (hT : 2 * r ^ 2 < T)
    (hsmall :
      (CutoffParameters.diagonal (fun n => (S.observation n).parameters)).neckRadius T / 100 < r) :
    let σ := (CutoffParameters.diagonal (fun n => (S.observation n).parameters)).neckRadius T
    ∃ j : ℕ,
      (S.state j).prepared.HasReserveQuality Dstar εReserve ∧
      σ = (S.state j).radius ∧
      (j = 0 ∧ T ≤ (5 / 6 : ℝ) ∨
        ∃ k : ℕ, j = k + 1 ∧ (5 / 6 : ℝ) * 3 ^ k < T ∧
          T ≤ (5 / 6 : ℝ) * 3 ^ (k + 1)) ∧
      (S.state j).shift < T - (σ / 100) ^ 2 ∧
      T < (3 : ℝ) ^ j ∧
      0 < σ / 100 ∧
      σ / 100 ≤ cMax / Real.sqrt (S.state j).prepared.Qall ∧
      (let M := (S.state j).prepared.Qall
       let c := (σ / 100) * Real.sqrt M
       1 ≤ M ∧ (S.state j).prepared.qcan ≤ M ∧
       (S.state j).prepared.qs ≤ M ∧ (S.state j).prepared.Qbirth ≤ M ∧
       (S.state j).prepared.Qzero ≤ M ∧
       0 < c ∧ c ≤ cMax ∧ σ / 100 = c / Real.sqrt M ∧
       c ^ 2 / M < T - (S.state j).shift) := by
  obtain ⟨j, hj⟩ := S.exists_small_test_reserve_in_same_native_class
    hcMax hfit hshift0 hradius0 hshift hr hT hsmall
  exact ⟨j, hquality j, hj⟩

end DifferentialGeometry.RicciFlow.LongTime.History.PreparedSpatial

set_option autoImplicit false
noncomputable section
open Set DifferentialGeometry DifferentialGeometry.RicciFlow
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
open scoped Manifold ContDiff NNReal ENNReal

namespace DifferentialGeometry.RicciFlow.LongTime.History.PreparedSpatial
universe u

open DifferentialGeometry.RicciFlow.Surgery (overlapCastPoint overlapCastPoint_heq overlap_spatialWitness_transport)
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness (metricScalarAt_eq_of_heq)
open DifferentialGeometry.RicciFlow.LongTime.History.PreparedSpatial.PreparedSpatialStepRetention (exists_spatialWitness_at_own_threshold)
open DifferentialGeometry.RicciFlow.LongTime (seed_scalar_le_three_div_sq)

private theorem closed_ball_iff {P₀ P₁ : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {r : ℝ} (hP : P₀ = P₁)
    {g₀ : P₀.Metric} {g₁ : P₁.Metric} (hg : HEq g₀ g₁)
    {x₀ z₀ : P₀.Carrier} {x₁ z₁ : P₁.Carrier}
    (hx' : HEq x₀ x₁) (hz : HEq z₀ z₁) :
    z₀ ∈ riemannianClosedBallOf g₀ x₀ r ↔ z₁ ∈ riemannianClosedBallOf g₁ x₁ r := by
  cases hP
  cases eq_of_heq hg
  cases eq_of_heq hx'
  cases eq_of_heq hz
  rfl

private theorem scaled_sqrt_sq {r q : ℝ} (hq : 0 ≤ q) :
    r ^ 4 * q = (r ^ 2 * Real.sqrt q) ^ 2 := by
  rw [mul_pow, Real.sq_sqrt hq]
  ring

private theorem scaled_curvature_le_quarter {r K M c q : ℝ}
    (hK : 0 ≤ K) (hMr : M * r ^ 2 ≤ c ^ 2) (hCap : K * c ^ 2 ≤ 1 / 8)
    (hq : 0 ≤ q) (hsqrt : Real.sqrt q ≤ 4 * K * M) :
    r ^ 4 * q ≤ (1 : ℝ) / 4 := by
  have hscaled : r ^ 2 * Real.sqrt q ≤ 1 / 2 := by
    calc
      _ ≤ r ^ 2 * (4 * K * M) := mul_le_mul_of_nonneg_left hsqrt (sq_nonneg r)
      _ = 4 * (K * (M * r ^ 2)) := by ac_rfl
      _ ≤ 4 * (K * c ^ 2) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hMr hK) (by norm_num)
      _ ≤ 1 / 2 := by linarith only [hCap]
  calc
    _ = (r ^ 2 * Real.sqrt q) ^ 2 := scaled_sqrt_sq hq
    _ ≤ ((1 : ℝ) / 2) ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg (sq_nonneg r) (Real.sqrt_nonneg _)) hscaled 2
    _ = 1 / 4 := by norm_num

private theorem scaled_curvature_ne_one {r K M c q : ℝ}
    (hK : 0 ≤ K) (hMr : M * r ^ 2 ≤ c ^ 2) (hCap : K * c ^ 2 ≤ 1 / 8)
    (hq : 0 ≤ q) (hsqrt : Real.sqrt q ≤ K * M) :
    r ^ 4 * q ≠ 1 := by
  intro heq
  have hscaled : r ^ 2 * Real.sqrt q ≤ 1 / 8 := by
    calc
      _ ≤ r ^ 2 * (K * M) := mul_le_mul_of_nonneg_left hsqrt (sq_nonneg r)
      _ = K * (M * r ^ 2) := by ac_rfl
      _ ≤ K * c ^ 2 := mul_le_mul_of_nonneg_left hMr hK
      _ ≤ 1 / 8 := hCap
  have hup := pow_le_pow_left₀
    (mul_nonneg (sq_nonneg r) (Real.sqrt_nonneg q)) hscaled 2
  rw [← scaled_sqrt_sq hq, heq] at hup
  norm_num at hup

theorem exists_test_volume_in_same_observation_of_large_reserve
    (P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}) (g : P.Metric) (C : Surgery.ClosedBirthConstants) :
    ∃ cSpatial : ℝ, 0 < cSpatial ∧
    ∀ A : ℝ, 0 < A →
    ∃ κ : ℝ, 0 < κ ∧
    ∀ {pBase : CutoffParameters}
      (S : PreparedSpatialChain pBase C P g)
      (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (_hTower : F.tower = S.tower)
      (j : ℕ) {εcut Dcut : ℝ} {mcut : ℕ}
      (W : PreparedSpatialStepRetention (S.state j) (S.state (j + 1))
        (S.accuracy j) (1 / ((j : ℝ) + 2)) εcut Dcut mcut)
      (_hshift : (S.state (j + 1)).shift =
        (S.state j).history.time (Fin.last (S.state j).history.eventCount))
      (_hoffset : (S.state (j + 1)).offset = (S.state j).history.eventCount)
      (_hshift_nonneg : 0 ≤ (S.state j).shift)
      (_hfit : (S.state j).radius * Real.sqrt (S.state j).prepared.Qall ≤ 100 * cSpatial)
      (U : ℝ) (hU : 0 ≤ U)
      (T : Icc (0 : ℝ) (F.observation.observe U hU).horizon)
      (τ : Icc (0 : ℝ) W.oldNative.horizon)
      (_hclock : (T : ℝ) = (τ : ℝ) + (S.state j).shift)
      (_htop : (τ : ℝ) < W.oldNative.horizon)
      (p x : ((F.observation.observe U hU).stageAt T).Carrier)
      (r : ℝ)
      (_hseed : DifferentialGeometry.RicciFlow.LongTime.hasSmallParabolicCurvature (F.observation.observe U hU) T p r)
      (_hseedVolume : ENNReal.ofReal (A⁻¹ * r ^ 3) ≤
        riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel ((F.observation.observe U hU).stageAt T).Carrier
          ((F.observation.observe U hU).stageMetric
            ((F.observation.observe U hU).activeStage T) T)
          (riemannianBallOf ((F.observation.observe U hU).stageMetric
            ((F.observation.observe U hU).activeStage T) T) p r))
      (_hx : x ∈ riemannianBallOf ((F.observation.observe U hU).stageMetric
        ((F.observation.observe U hU).activeStage T) T) p (A * r))
      (_hreserve : r ≤ (S.state j).radius / 100),
    ∀ ρ : ℝ, ρ < r →
      (F.observation.observe U hU).isParabolicallyRmControlledBall T x ρ →
      ENNReal.ofReal (κ * ρ ^ 3) ≤
        riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel ((F.observation.observe U hU).stageAt T).Carrier
          ((F.observation.observe U hU).stageMetric
            ((F.observation.observe U hU).activeStage T) T)
          (riemannianBallOf ((F.observation.observe U hU).stageMetric
            ((F.observation.observe U hU).activeStage T) T) x ρ) := by
  classical
  obtain ⟨phi, hphi, hpinch⟩ := exists_uniform_pinching_for_same_full_native_steps P g
  let Kphi : ℝ := 4 * Real.sqrt 3 * (1 + phi 1 + phi 0)
  have hKphi : 0 < Kphi := by
    have h1 := hphi.pos 1
    have h0 := hphi.pos 0
    dsimp only [Kphi]
    positivity
  let cSpatial : ℝ := min 1 (min (1 / (4 * ((C.Cgrad : ℝ) + 1)))
    (1 / (8 * (Kphi + 1))))
  have hc : 0 < cSpatial := by dsimp only [cSpatial]; positivity
  have hcOne : cSpatial ≤ 1 := min_le_left _ _
  have hcGrad : cSpatial ≤ 1 / (4 * ((C.Cgrad : ℝ) + 1)) :=
    (min_le_right _ _).trans (min_le_left _ _)
  have hcPhi : cSpatial ≤ 1 / (8 * (Kphi + 1)) :=
    (min_le_right _ _).trans (min_le_right _ _)
  have hGradCap : (C.Cgrad : ℝ) * cSpatial ≤ 1 / 4 := by
    have h := (le_div_iff₀ (by positivity : 0 < 4 * ((C.Cgrad : ℝ) + 1))).mp hcGrad
    nlinarith only [h, hc.le]
  have hcSq : cSpatial ^ 2 ≤ cSpatial := by nlinarith only [hc.le, hcOne]
  have hPhiCap : Kphi * cSpatial ^ 2 ≤ 1 / 8 := by
    have h := (le_div_iff₀ (by positivity : 0 < 8 * (Kphi + 1))).mp hcPhi
    have hKc : Kphi * cSpatial ≤ 1 / 8 := by nlinarith only [h, hc.le]
    exact (mul_le_mul_of_nonneg_left hcSq hKphi.le).trans hKc
  refine ⟨cSpatial, hc, ?_⟩
  intro A hA
  let C1bar := max C.C1s C.Cbirth
  let C2bar := max C.C2s (max C.Cbirth (C.Cgrad : ℝ))
  obtain ⟨κlow, hκlow, hlowVolume⟩ :=
    exists_ball_volume_lower_of_seed_and_canonical_first_contacts.{u}
      C.epsilon C1bar C2bar A hA
  obtain ⟨κcan, hκcan, hcanonicalVolume⟩ :=
    exists_ball_volume_of_spatialCanonicalWitness.{u} C.epsilon C1bar C2bar
  obtain ⟨κwhole, hκwhole, hwholeVolume⟩ :=
    exists_ball_volume_lower_of_whole_canonical_component_and_seed.{u}
      C.epsilon C1bar C2bar A hA
  refine ⟨min κlow (min κcan κwhole), lt_min hκlow (lt_min hκcan hκwhole), ?_⟩
  intro pBase S F hTower j εcut Dcut mcut W hshift hoffset hshift_nonneg hfit
    U hU T τ hclock htop p x r hseed hseedVolume hx hreserve ρ hρr htest
  let H := F.observation.observe U hU
  let gT := H.stageMetric (H.activeStage T) T
  let N := W.oldNative
  let gN := N.toHistory.stageMetric (N.toHistory.activeStage τ) τ
  let M : ℝ := (S.state j).prepared.Qall
  have hr : 0 < r := hseed.1
  have hρ : 0 < ρ := htest.1
  have hseedScalar : metricScalarAt gT p ≤ 3 / r ^ 2 :=
    seed_scalar_le_three_div_sq H T p hseed
  have decrease {κ' : ℝ} (hκ' : min κlow (min κcan κwhole) ≤ κ')
      (hvol : ENNReal.ofReal (κ' * ρ ^ 3) ≤
        riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel (H.stageAt T).Carrier gT
          (riemannianBallOf gT x ρ)) :
      ENNReal.ofReal (min κlow (min κcan κwhole) * ρ ^ 3) ≤
        riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel (H.stageAt T).Carrier gT
          (riemannianBallOf gT x ρ) :=
    (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right hκ' (pow_nonneg hρ.le 3))).trans hvol
  obtain ⟨hstage, hmetric, _⟩ := S.native_query_transport_to_observation
    F hTower j W hshift hoffset U hU T τ hclock
  let y := overlapCastPoint hstage x
  have hpoint : HEq x y := (overlapCastPoint_heq hstage x).symm
  have hscalar : metricScalarAt gT x = metricScalarAt gN y :=
    metricScalarAt_eq_of_heq hstage hmetric hpoint
  by_cases hlow : metricScalarAt gT x ≤ M
  · have hM : 1 ≤ M := by
      apply le_trans ((le_max_left 1 (max (S.state j).prepared.qcan
        (S.state j).prepared.qs)).trans (S.state j).prepared.Qbirth_ge)
      change (S.state j).prepared.Qbirth ≤ (S.state j).prepared.Qall
      rw [(S.state j).prepared.Qall_eq]
      exact le_max_left _ _
    have hMpos : 0 < M := zero_lt_one.trans_le hM
    have hfitr : r * Real.sqrt M ≤ cSpatial := by
      have hsmall := mul_le_mul_of_nonneg_right hreserve (Real.sqrt_nonneg M)
      change (S.state j).radius * Real.sqrt M ≤ 100 * cSpatial at hfit
      nlinarith only [hsmall, hfit]
    have hMr : M * r ^ 2 ≤ cSpatial ^ 2 := by
      calc
        M * r ^ 2 = (r * Real.sqrt M) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt hMpos.le, mul_comm]
        _ ≤ cSpatial ^ 2 :=
          pow_le_pow_left₀ (mul_nonneg hr.le (Real.sqrt_nonneg M)) hfitr 2
    have hgradScale : (C.Cgrad : ℝ) * r * Real.sqrt M ≤ 1 / 4 := by
      calc
        (C.Cgrad : ℝ) * r * Real.sqrt M = C.Cgrad * (r * Real.sqrt M) :=
          mul_assoc _ _ _
        _ ≤ C.Cgrad * cSpatial := mul_le_mul_of_nonneg_left hfitr C.Cgrad.coe_nonneg
        _ ≤ 1 / 4 := hGradCap
    have hpinchN := hpinch W (S.successor j) hshift hoffset hshift_nonneg
    have hlast : N.toHistory.activeStage τ = Fin.last N.eventCount →
        ∃ h : N.time (Fin.last N.eventCount) < N.horizon,
          Perelman.PhiAlmostNonnegative (N.finalSlab h).flow
            (Icc (N.time (Fin.last N.eventCount)) N.horizon) phi := by
      intro hlast
      have hstart : N.time (Fin.last N.eventCount) ≤ (τ : ℝ) := by
        simpa only [hlast] using N.toHistory.activeStage_time_le τ
      have hfinal := hstart.trans_lt htop
      exact ⟨hfinal, hpinchN.2 hfinal⟩
    have hRm (z : (N.toHistory.stageAt τ).Carrier) :
        Real.sqrt (normSq0S gN z 4 (metricRm04At gN z)) ≤
          Kphi * max (metricScalarAt gN z) 1 :=
      N.sqrt_rmNormSq_stageMetric_le_of_pinched hphi hpinchN.1 τ hlast z
    obtain ⟨_, _, _, _, hpointGrad⟩ := W.own_threshold_native_certificates τ htop
    obtain ⟨s, G, _, _, _, hG, _, _, _, _⟩ :=
      W.oldNative_estimates.exists_outgoingSlab_of_lt_horizon τ htop
    have hgradNow : ∀ z, M < G.flow.scalar τ z → ∀ v : TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel z,
        |Evolution.Curvature.scalarDifferential G.flow τ z v| ≤
          C.Cgrad * G.flow.scalar τ z * Real.sqrt (G.flow.scalar τ z) *
            Real.sqrt ((G.flow.metric τ).inner z v v) := by
      intro z hz
      have hz' : M < metricScalarAt gN z := by
        change M < metricScalarAt (G.flow.metric τ) z at hz
        rwa [hG τ] at hz
      change ∀ v : TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel z,
        |(show ℝ from mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel 𝓘(ℝ, ℝ) (metricScalarAt (G.flow.metric τ)) z v)| ≤
          C.Cgrad * metricScalarAt (G.flow.metric τ) z *
            Real.sqrt (metricScalarAt (G.flow.metric τ) z) *
            Real.sqrt ((G.flow.metric τ).inner z v v)
      rw [hG τ]
      exact (hpointGrad z hz').2
    have hlowN : metricScalarAt gN y ≤ M := hscalar.symm.le.trans hlow
    have hmax : max (G.flow.scalar τ y) M = M := by
      apply max_eq_right
      change metricScalarAt (G.flow.metric τ) y ≤ M
      rw [hG τ]
      exact hlowN
    have hmaxPos : 0 < max (G.flow.scalar τ y) M := by
      rw [hmax]
      exact hMpos
    have hgradMax : (C.Cgrad : ℝ) * r * Real.sqrt (max (G.flow.scalar τ y) M) ≤ 1 / 4 := by
      rw [hmax]
      exact hgradScale
    have hspace : ∀ z ∈ riemannianClosedBallOf gN y r, metricScalarAt gN z ≤ 4 * M := by
      intro z hz
      have hzG : z ∈ riemannianClosedBallOf (G.flow.metric τ) y r := by
        rw [hG τ]
        exact hz
      have h := G.scalar_le_four_mul_max_of_gradient_bound_at_time_of_max_pos
        hgradNow hmaxPos hgradMax hzG
      rw [hmax] at h
      change metricScalarAt (G.flow.metric τ) z ≤ 4 * M at h
      rwa [hG τ] at h
    have hnearN : ∀ z ∈ riemannianClosedBallOf gN y r,
        r ^ 4 * normSq0S gN z 4 (metricRm04At gN z) ≤ (1 : ℝ) / 4 := by
      intro z hz
      have hmaxBound : max (metricScalarAt gN z) 1 ≤ 4 * M :=
        max_le (hspace z hz) (by linarith only [hM])
      have hsqrt : Real.sqrt (normSq0S gN z 4 (metricRm04At gN z)) ≤ 4 * Kphi * M := by
        calc
          _ ≤ Kphi * max (metricScalarAt gN z) 1 := hRm z
          _ ≤ Kphi * (4 * M) := mul_le_mul_of_nonneg_left hmaxBound hKphi.le
          _ = 4 * Kphi * M := by ac_rfl
      exact scaled_curvature_le_quarter hKphi.le hMr hPhiCap
        (normSq0S_nonneg _ _ _ _) hsqrt
    have hcontactN (z : (N.toHistory.stageAt τ).Carrier)
        (hz : r ^ 4 * normSq0S gN z 4 (metricRm04At gN z) = 1) :
        ∃ V : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness gN C.epsilon C1bar C2bar z,
          V.capTubeHasNeckChart C.epsilon := by
      have hhigh : M < metricScalarAt gN z := by
        by_contra hnot
        have hle : metricScalarAt gN z ≤ M := le_of_not_gt hnot
        have hmaxBound : max (metricScalarAt gN z) 1 ≤ M := max_le hle hM
        have hsqrt := (hRm z).trans (mul_le_mul_of_nonneg_left hmaxBound hKphi.le)
        exact scaled_curvature_ne_one hKphi.le hMr hPhiCap
          (normSq0S_nonneg _ _ _ _) hsqrt hz
      exact PreparedSpatialStepRetention.exists_spatialWitness_at_own_threshold W τ htop z hhigh
    have hnear : ∀ z ∈ riemannianClosedBallOf gT x r,
        r ^ 4 * normSq0S gT z 4 (metricRm04At gT z) ≤ (1 : ℝ) / 4 := by
      intro z hz
      let zN := overlapCastPoint hstage z
      have hzN : HEq z zN := (overlapCastPoint_heq hstage z).symm
      have hmem := (closed_ball_iff hstage hmetric hpoint hzN).mp hz
      exact (congrArg (fun q : ℝ => r ^ 4 * q)
          (DifferentialGeometry.RicciFlow.Surgery.Topology.curvature_normSq_eq_of_metric_heq
            (hP := hstage) (hg := hmetric) (hx := hzN))).le.trans
        (hnearN zN hmem)
    have hcontact (z : (H.stageAt T).Carrier)
        (hz : r ^ 4 * normSq0S gT z 4 (metricRm04At gT z) = 1) :
        ∃ V : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness gT C.epsilon C1bar C2bar z,
          V.capTubeHasNeckChart C.epsilon := by
      let zN := overlapCastPoint hstage z
      have hzN : HEq z zN := (overlapCastPoint_heq hstage z).symm
      have heq : r ^ 4 * normSq0S gN zN 4 (metricRm04At gN zN) = 1 :=
        (congrArg (fun q : ℝ => r ^ 4 * q)
          (DifferentialGeometry.RicciFlow.Surgery.Topology.curvature_normSq_eq_of_metric_heq
            (hP := hstage) (hg := hmetric) (hx := hzN))).symm.trans hz
      obtain ⟨V, hV⟩ := hcontactN zN heq
      obtain ⟨V', hV', _⟩ := overlap_spatialWitness_transport
        hstage.symm hmetric.symm hzN.symm V hV
      exact ⟨V', hV'⟩
    exact decrease (min_le_left _ _)
      (hlowVolume gT p x r ρ hr hρ hρr.le hx hseedScalar hseedVolume hnear hcontact)
  · have hhighNative : M < metricScalarAt gN y := (lt_of_not_ge hlow).trans_eq hscalar
    obtain ⟨Vnative, hVnative⟩ :=
      PreparedSpatialStepRetention.exists_spatialWitness_at_own_threshold W τ htop y hhighNative
    obtain ⟨V, hV, _⟩ := overlap_spatialWitness_transport
      hstage.symm hmetric.symm hpoint.symm Vnative hVnative
    by_cases hreq : V.alternative.requiresVolume
    · have hcenter : ρ ^ 4 * normSq0S gT x 4 (metricRm04At gT x) ≤ 1 :=
        htest.terminal_curvature_bound H x (by
          change riemannianEDistOf gT x x < ENNReal.ofReal ρ
          rw [riemannianEDistOf_self]
          exact ENNReal.ofReal_pos.mpr hρ)
      exact decrease ((min_le_right _ _).trans (min_le_left _ _))
        (hcanonicalVolume V hV hreq ρ hρ hcenter)
    · have hwhole : V.alternative.isWholeComponent := by
        cases hAlt : V.alternative with
        | neck _data => exact (hreq (by rw [hAlt]; trivial)).elim
        | cap _data _deep => exact (hreq (by rw [hAlt]; trivial)).elim
        | positive _whole _data _sec => exact (hreq (by rw [hAlt]; trivial)).elim
        | round _whole _data => trivial
      exact decrease ((min_le_right _ _).trans (min_le_right _ _))
        (hwholeVolume gT p x r ρ hr hρ hρr.le hx hseedScalar hseedVolume V hwhole)

end DifferentialGeometry.RicciFlow.LongTime.History.PreparedSpatial
