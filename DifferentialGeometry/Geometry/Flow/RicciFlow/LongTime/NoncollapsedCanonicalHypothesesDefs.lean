module

public import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.Scaling
public import DifferentialGeometry.Geometry.Curvature.CurvatureRadius.Balls
public import DifferentialGeometry.Geometry.Curvature.CurvatureRadius.Scaling
public import DifferentialGeometry.Geometry.Curvature.Metric.CurvatureDerivativeNorm
public import DifferentialGeometry.Geometry.Metric.Scaling.Volume
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.CanonicalCapWindows
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.HistoryParabolicBall

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Filter DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Collapse
open DifferentialGeometry.RicciFlow DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
open scoped Manifold ContDiff ENNReal NNReal Topology

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

structure CanonicalCurvatureHypotheses (H : ℕ → EventData.ObservedHistory.{u}) where
  params : CutoffParameters
  records : ∀ n (i : Fin (H n).eventCount), GeometricCutoffRecord (H n) i params
  canonical_windows : ∀ n i b, ((records n i).static b).hasCanonicalWindow
  radius_antitone : AntitoneOn params.neckRadius (Ici 0)
  delta_antitone : AntitoneOn params.delta (Ici 0)
  delta_tendsto : Tendsto params.delta atTop (𝓝 0)
  epsilon : ℝ
  epsilon_pos : 0 < epsilon
  epsilon_small : epsilon < 1 / 100
  C1 : ℝ
  C2 : ℝ
  C1_ge_one : 1 ≤ C1
  C2_ge_one : 1 ≤ C2
  canonical : ∀ (n : ℕ) (t : Icc (0 : ℝ) (H n).horizon) (x : ((H n).stageAt t).Carrier),
    (params.neckRadius t ^ 2)⁻¹ < metricScalarAt ((H n).stageMetric ((H n).activeStage t) t) x →
    ∃ W : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness ((H n).stageMetric ((H n).activeStage t) t) epsilon C1 C2 x,
      W.capTubeHasNeckChart epsilon
  Ctime : ℝ≥0
  time_derivative_event : ∀ n (j : Fin (H n).eventCount) (y : ((H n).stage j.castSucc).Carrier)
      (t : ℝ), t ∈ Ioo ((H n).time j.castSucc) ((H n).time j.succ) →
      (params.neckRadius t ^ 2)⁻¹ < ((H n).event j).incoming.flow.scalar t y →
      |derivWithin (fun v => ((H n).event j).incoming.flow.scalar v y) (Iic t) t| ≤
        Ctime * ((H n).event j).incoming.flow.scalar t y ^ 2
  time_derivative_horizonSlab : ∀ n (h : (H n).time (Fin.last (H n).eventCount) < (H n).horizon)
      (y : ((H n).stage (Fin.last (H n).eventCount)).Carrier) (t : ℝ),
      t ∈ Ioo ((H n).time (Fin.last (H n).eventCount)) (H n).horizon →
      (params.neckRadius t ^ 2)⁻¹ < ((H n).finalSlab h).flow.scalar t y →
      |derivWithin (fun v => ((H n).finalSlab h).flow.scalar v y) (Iic t) t| ≤
        Ctime * ((H n).finalSlab h).flow.scalar t y ^ 2
  scalarShift : ℝ
  scalarShift_pos : 0 < scalarShift
  scalar_lower : ∀ (n : ℕ) (t : Icc (0 : ℝ) (H n).horizon) (x : ((H n).stageAt t).Carrier),
    -3 / (2 * ((t : ℝ) + scalarShift)) ≤
      metricScalarAt ((H n).stageMetric ((H n).activeStage t) t) x
  pinchingShift : ℝ
  pinchingShift_pos : 0 < pinchingShift
  pinching : ∀ (n : ℕ) (t : Icc (0 : ℝ) (H n).horizon) (x : ((H n).stageAt t).Carrier),
    InFixedHamiltonIveyRegion ((H n).stageMetric ((H n).activeStage t) t)
      (pinchingShift + (t : ℝ)) x
  recent_cutoff_smallness : ∀ ε : ℝ, 0 < ε → ∃ T : ℝ, 0 < T ∧
    ∀ t, T ≤ t → ∀ n (i : Fin (H n).eventCount),
      (H n).time i.succ ∈ Icc (t / 2) t →
      ∀ h, (records n i).nominalRadius h ≤ ε * params.neckRadius t

structure NoncollapsedCanonicalHypotheses (H : ℕ → EventData.ObservedHistory.{u}) (t : ∀ n, Icc (0 : ℝ) (H n).horizon)
    (y : ∀ n, ((H n).stageAt (t n)).Carrier) (R : ℕ → ℝ) (hR : ∀ n, 0 < R n) where
  native : CanonicalCurvatureHypotheses H
  kappa : ℝ
  kappa_pos : 0 < kappa
  volume_ge : ∀ D L B : ℝ, 0 < D → 0 < L → 0 < B → ∀ᶠ n in atTop,
    ∀ x ∈ riemannianBallOf ((H n).stageMetric ((H n).activeStage (t n)) (t n)) (y n)
        (D / Real.sqrt (R n)),
    ∀ (v : Icc (0 : ℝ) (H n).horizon) (hvt : v ≤ t n), (t n : ℝ) - B / R n ≤ v →
    ∀ tr : BackwardPointTrace (H n) ((H n).activeStage v) ((H n).activeStage (t n))
      ((H n).activeStage_mono hvt) x,
    ∀ ϱ : ℝ, 0 < ϱ → ϱ ≤ L →
      (H n).isParabolicallyRmControlledBall v
        (tr.point ((H n).activeStage v) le_rfl ((H n).activeStage_mono hvt))
        (ϱ / Real.sqrt (R n)) →
      ENNReal.ofReal (kappa * ϱ ^ 3) ≤
        DifferentialGeometry.Geometry.Measure.ballVolume (scaleMetric (R n) (hR n) ((H n).stageMetric ((H n).activeStage v) v))
          (tr.point ((H n).activeStage v) le_rfl ((H n).activeStage_mono hvt)) ϱ

namespace CanonicalCurvatureHypotheses

variable {H : ℕ → EventData.ObservedHistory.{u}}

def comp (N : CanonicalCurvatureHypotheses H) (ψ : ℕ → ℕ) :
    CanonicalCurvatureHypotheses (fun n => H (ψ n)) where
  params := N.params
  records := fun n i => N.records (ψ n) i
  canonical_windows := fun n i b => N.canonical_windows (ψ n) i b
  radius_antitone := N.radius_antitone
  delta_antitone := N.delta_antitone
  delta_tendsto := N.delta_tendsto
  epsilon := N.epsilon
  epsilon_pos := N.epsilon_pos
  epsilon_small := N.epsilon_small
  C1 := N.C1
  C2 := N.C2
  C1_ge_one := N.C1_ge_one
  C2_ge_one := N.C2_ge_one
  canonical := fun n => N.canonical (ψ n)
  Ctime := N.Ctime
  time_derivative_event := fun n => N.time_derivative_event (ψ n)
  time_derivative_horizonSlab := fun n => N.time_derivative_horizonSlab (ψ n)
  scalarShift := N.scalarShift
  scalarShift_pos := N.scalarShift_pos
  scalar_lower := fun n => N.scalar_lower (ψ n)
  pinchingShift := N.pinchingShift
  pinchingShift_pos := N.pinchingShift_pos
  pinching := fun n => N.pinching (ψ n)
  recent_cutoff_smallness := fun ε hε => by
    obtain ⟨T, hT, h⟩ := N.recent_cutoff_smallness ε hε
    exact ⟨T, hT, fun t ht n i hi => h t ht (ψ n) i hi⟩

end CanonicalCurvatureHypotheses

namespace NoncollapsedCanonicalHypotheses

variable {H : ℕ → EventData.ObservedHistory.{u}} {t : ∀ n, Icc (0 : ℝ) (H n).horizon}
  {y : ∀ n, ((H n).stageAt (t n)).Carrier} {R : ℕ → ℝ} {hR : ∀ n, 0 < R n}

def weaken (d : NoncollapsedCanonicalHypotheses H t y R hR) {κ' : ℝ} (hκ' : 0 < κ') (hle : κ' ≤ d.kappa) :
    NoncollapsedCanonicalHypotheses H t y R hR where
  native := d.native
  kappa := κ'
  kappa_pos := hκ'
  volume_ge := fun D L B hD hL hB =>
    (d.volume_ge D L B hD hL hB).mono fun n hn x hx v hvt hv tr ϱ hϱ0 hϱL hball =>
      (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right hle (by positivity))).trans
        (hn x hx v hvt hv tr ϱ hϱ0 hϱL hball)

theorem volume_ge_anti (d : NoncollapsedCanonicalHypotheses H t y R hR) {D D₀ L L₀ B B₀ : ℝ}
    (hD₀ : 0 < D₀) (hL₀ : 0 < L₀) (hB₀ : 0 < B₀) (hD : D₀ ≤ D) (hL : L₀ ≤ L) (hB : B₀ ≤ B) :
    ∀ᶠ n in atTop,
    ∀ x ∈ riemannianBallOf ((H n).stageMetric ((H n).activeStage (t n)) (t n)) (y n)
        (D₀ / Real.sqrt (R n)),
    ∀ (v : Icc (0 : ℝ) (H n).horizon) (hvt : v ≤ t n), (t n : ℝ) - B₀ / R n ≤ v →
    ∀ tr : BackwardPointTrace (H n) ((H n).activeStage v) ((H n).activeStage (t n))
      ((H n).activeStage_mono hvt) x,
    ∀ ϱ : ℝ, 0 < ϱ → ϱ ≤ L₀ →
      (H n).isParabolicallyRmControlledBall v
        (tr.point ((H n).activeStage v) le_rfl ((H n).activeStage_mono hvt))
        (ϱ / Real.sqrt (R n)) →
      ENNReal.ofReal (d.kappa * ϱ ^ 3) ≤
        DifferentialGeometry.Geometry.Measure.ballVolume (scaleMetric (R n) (hR n) ((H n).stageMetric ((H n).activeStage v) v))
          (tr.point ((H n).activeStage v) le_rfl ((H n).activeStage_mono hvt)) ϱ :=
  (d.volume_ge D L B (hD₀.trans_le hD) (hL₀.trans_le hL) (hB₀.trans_le hB)).mono
    fun n hn x hx v hvt hv tr ϱ hϱ0 hϱL hball =>
      hn x (riemannianBallOf_mono _ _ (div_le_div_of_nonneg_right hD (Real.sqrt_nonneg _)) hx)
        v hvt (by linarith [div_le_div_of_nonneg_right hB (hR n).le]) tr ϱ hϱ0 (hϱL.trans hL)
        hball

def comp (d : NoncollapsedCanonicalHypotheses H t y R hR) (ψ : ℕ → ℕ) (hψ : Tendsto ψ atTop atTop) :
    NoncollapsedCanonicalHypotheses (fun n => H (ψ n)) (fun n => t (ψ n)) (fun n => y (ψ n))
      (fun n => R (ψ n)) (fun n => hR (ψ n)) where
  native := d.native.comp ψ
  kappa := d.kappa
  kappa_pos := d.kappa_pos
  volume_ge := fun D L B hD hL hB => hψ.eventually (d.volume_ge D L B hD hL hB)

def ofTracedKappa (N : CanonicalCurvatureHypotheses H) {κ : ℝ} (hκ : 0 < κ) {ρnc : ℕ → ℝ}
    (hradii : Tendsto (fun n => ρnc n * Real.sqrt (R n)) atTop atTop)
    (hkappa : ∀ D T : ℝ, 0 < D → 0 < T → ∀ᶠ n in atTop,
      ∀ x ∈ riemannianBallOf ((H n).stageMetric ((H n).activeStage (t n)) (t n)) (y n)
          (D / Real.sqrt (R n)),
      ∀ (v : Icc (0 : ℝ) (H n).horizon) (hvt : v ≤ t n), (t n : ℝ) - T / R n ≤ v →
      ∀ tr : BackwardPointTrace (H n) ((H n).activeStage v) ((H n).activeStage (t n))
        ((H n).activeStage_mono hvt) x,
      ∀ r'' : ℝ, 0 < r'' → r'' ≤ ρnc n →
        (H n).isParabolicallyRmControlledBall v
          (tr.point ((H n).activeStage v) le_rfl ((H n).activeStage_mono hvt)) r'' →
        ENNReal.ofReal (κ * r'' ^ 3) ≤
          DifferentialGeometry.Geometry.Measure.ballVolume ((H n).stageMetric ((H n).activeStage v) v)
            (tr.point ((H n).activeStage v) le_rfl ((H n).activeStage_mono hvt)) r'') :
    NoncollapsedCanonicalHypotheses H t y R hR where
  native := N
  kappa := κ
  kappa_pos := hκ
  volume_ge := fun D L B hD hL hB => by
    filter_upwards [hkappa D B hD hB, hradii.eventually_ge_atTop L] with n hn hρ
    intro x hx v hvt hv tr ϱ hϱ0 hϱL hball
    have hsR : 0 < Real.sqrt (R n) := Real.sqrt_pos.mpr (hR n)
    have hr : ϱ / Real.sqrt (R n) ≤ ρnc n := by
      rw [div_le_iff₀ hsR]
      linarith
    have h := hn x hx v hvt hv tr (ϱ / Real.sqrt (R n)) (div_pos hϱ0 hsR) hr hball
    have hfin : Module.finrank ℝ DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace = 3 := by simp
    have hconv := (DifferentialGeometry.Geometry.Metric.Scaling.le_ballVolume_scaleMetric_iff hfin (R n) (hR n)).2 h
    rwa [mul_div_cancel₀ _ hsR.ne'] at hconv

end NoncollapsedCanonicalHypotheses

end DifferentialGeometry.RicciFlow.LongTime
