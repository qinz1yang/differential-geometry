module

public import DifferentialGeometry.Analysis.Estimates.ElementaryBounds
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.EventSlabAnchorInputs
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.GuardedConeConstruction
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.WindowSeed

@[expose] public section


set_option autoImplicit false

noncomputable section

open Set Function Filter
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
open scoped Manifold NNReal Topology ContDiff ENNReal

namespace DifferentialGeometry.RicciFlow.LongTime
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

open DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood (SpatialCanonicalWitness)

section Contracts

def PickedBallWindowSeedGuarded (β Rad qthr : ℝ) (Ct : ℝ≥0) (K : Surgery.Topology.RetainedCoreHistory.{u})
    (j : Fin K.eventCount) (v : ℝ) (w : (K.stage j.castSucc).Carrier)
    (O : (K.stage j.castSucc).Carrier) (D : ℝ≥0∞) : Prop :=
  ∀ x ∈ riemannianBallOf ((K.toHistory.event j).incoming.flow.metric v) w
      (Rad / Real.sqrt ((K.toHistory.event j).incoming.flow.scalar v w)),
    ∀ v' ∈ Ioo (K.time j.castSucc) v,
    v - β / (K.toHistory.event j).incoming.flow.scalar v w ≤ v' →
    qthr < (K.toHistory.event j).incoming.flow.scalar v' x →
    DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.ScalarBackwardTimeGuard ((K.toHistory.event j).incoming.flow.scalar v) qthr Ct v v' x →
    riemannianEDistOf ((K.toHistory.event j).incoming.flow.metric v') O x ≤ D

def PickedBallGradGuarded (β Rad qthr : ℝ) (Ct Cgrad : ℝ≥0) (K : Surgery.Topology.RetainedCoreHistory.{u})
    (j : Fin K.eventCount) (v : ℝ) (w : (K.stage j.castSucc).Carrier) : Prop :=
  ∀ x ∈ riemannianBallOf ((K.toHistory.event j).incoming.flow.metric v) w
      (Rad / Real.sqrt ((K.toHistory.event j).incoming.flow.scalar v w)),
    ∀ v' ∈ Ioo (K.time j.castSucc) v,
    v - β / (K.toHistory.event j).incoming.flow.scalar v w ≤ v' →
    qthr < (K.toHistory.event j).incoming.flow.scalar v' x →
    DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.ScalarBackwardTimeGuard ((K.toHistory.event j).incoming.flow.scalar v) qthr Ct v v' x →
    ∀ ξ : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel x,
      |Evolution.Curvature.scalarDifferential (K.toHistory.event j).incoming.flow v' x ξ| ≤
        Cgrad * (K.toHistory.event j).incoming.flow.scalar v' x *
          Real.sqrt ((K.toHistory.event j).incoming.flow.scalar v' x) *
          Real.sqrt (((K.toHistory.event j).incoming.flow.metric v').inner x ξ ξ)

def PickedBallKappaGuarded (β Rad ρ κ qthr : ℝ) (Ct : ℝ≥0) (K : Surgery.Topology.RetainedCoreHistory.{u})
    (j : Fin K.eventCount) (v : ℝ) (w : (K.stage j.castSucc).Carrier) : Prop :=
  ∀ (τ : Icc (0 : ℝ) K.toHistory.horizon),
    v - β / (K.toHistory.event j).incoming.flow.scalar v w ≤ (τ : ℝ) → (τ : ℝ) ≤ v →
    K.time j.castSucc < τ → (τ : ℝ) < K.time j.succ →
    ∀ z ∈ riemannianBallOf ((K.toHistory.event j).incoming.flow.metric v) w
        (Rad / Real.sqrt ((K.toHistory.event j).incoming.flow.scalar v w)),
    DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.ScalarBackwardTimeGuard ((K.toHistory.event j).incoming.flow.scalar v) qthr Ct v τ z →
    ∀ zz : (K.toHistory.stageAt τ).Carrier, HEq zz z →
    ∀ b : ℝ, 0 < b → b ≤ ρ → K.toHistory.isParabolicallyRmControlledBall τ zz b →
      ENNReal.ofReal κ * ENNReal.ofReal b ^ 3 ≤
        riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel (K.toHistory.stageAt τ).Carrier
          (K.toHistory.stageMetric (K.toHistory.activeStage τ) τ)
          (riemannianBallOf (K.toHistory.stageMetric (K.toHistory.activeStage τ) τ) zz b)

theorem PickedBallWindowSeed.guarded {β Rad qthr : ℝ} (Ct : ℝ≥0)
    {K : Surgery.Topology.RetainedCoreHistory.{u}} {j : Fin K.eventCount} {v : ℝ}
    {w O : (K.stage j.castSucc).Carrier} {D : ℝ≥0∞}
    (h : PickedBallWindowSeed β Rad qthr K j v w O D) :
    PickedBallWindowSeedGuarded β Rad qthr Ct K j v w O D :=
  fun x hx v' hv' hw hq _ => h x hx v' hv' hw hq

theorem PickedBallGrad.guarded {β Rad qthr : ℝ} (Ct : ℝ≥0) {Cgrad : ℝ≥0}
    {K : Surgery.Topology.RetainedCoreHistory.{u}} {j : Fin K.eventCount} {v : ℝ}
    {w : (K.stage j.castSucc).Carrier}
    (h : PickedBallGrad β Rad qthr Cgrad K j v w) :
    PickedBallGradGuarded β Rad qthr Ct Cgrad K j v w :=
  fun x hx v' hv' hw hq _ ξ => h x hx v' hv' hw hq ξ

theorem pickedBallKappa_guarded {β Rad ρ κ qthr : ℝ} (Ct : ℝ≥0)
    {K : Surgery.Topology.RetainedCoreHistory.{u}} {j : Fin K.eventCount} {v : ℝ}
    {w : (K.stage j.castSucc).Carrier}
    (h : PickedBallKappa β Rad ρ κ K j v w) :
    PickedBallKappaGuarded β Rad ρ κ qthr Ct K j v w :=
  fun τ h1 h2 h3 h4 z hz _ zz hzz b hb hbρ hc => h τ h1 h2 h3 h4 z hz zz hzz b hb hbρ hc

theorem pickedBallWindowSeedGuarded_zero (β qthr : ℝ) (Ct : ℝ≥0)
    (K : Surgery.Topology.RetainedCoreHistory.{u}) (j : Fin K.eventCount) (v : ℝ)
    (w O : (K.stage j.castSucc).Carrier) (D : ℝ≥0∞) :
    PickedBallWindowSeedGuarded β 0 qthr Ct K j v w O D :=
  (pickedBallWindowSeed_zero β qthr K j v w O D).guarded Ct

def TopAnchorInputsGuarded (β : ℝ) (H : ℕ → Surgery.Topology.RetainedCoreHistory.{u})
    (hend : ∀ n, (H n).time (Fin.last (H n).eventCount) = (H n).horizon) (s : ℕ → ℝ)
    (G : ∀ n, ((H n).stage (Fin.last (H n).eventCount)).IncomingSlab
      ((H n).time (Fin.last (H n).eventCount)) (s n))
    (hGi : ∀ n, (G n).flow.metric ((H n).time (Fin.last (H n).eventCount)) =
      (H n).initialMetric (Fin.last (H n).eventCount))
    (t : ℕ → ℝ) (y : ∀ n, ((H n).stage (Fin.last (H n).eventCount)).Carrier) : Prop :=
  ∃ ε : ℝ, ε ≤ Surgery.Topology.coneAccuracy ∧ ∃ κ C1 C2 : ℝ, 0 < κ ∧ ∃ (Ctime Cgrad : ℝ≥0) (phi : ℝ → ℝ),
  DifferentialGeometry.Analysis.AdmissiblePinchingFunction phi ∧ ∃ Cq : ℝ,
  ∀ A : ℝ, 0 < A → ∀ Λ Dcap Rrad ζ₀ Rad : ℝ, 1 ≤ Λ → DifferentialGeometry.Geometry.Neck.transitionEnd < Dcap →
  Dcap ≤ Rrad → 0 < ζ₀ → ∃ Qcap : ℝ, ∀ᶠ n in atTop,
  ∃ q ρ : ℝ, 0 < q ∧ q ≤ Cq * (G n).flow.scalar (t n) (y n) ∧
    Λ ≤ (G n).flow.scalar (t n) (y n) ∧ Λ ≤ (G n).flow.scalar (t n) (y n) * t n ∧
    ∃ (p : Surgery.Topology.CutoffParameters) (T₀ : ℝ), T₀ ≤ t n - β / (G n).flow.scalar (t n) (y n) ∧
    ∃ records : (∀ i : Fin (H n).eventCount, T₀ ≤ (H n).time i.succ →
        Surgery.Topology.GeometricCutoffRecord (H n).toHistory i p),
      (∀ i hT b, ((records i hT).static b).hasCanonicalWindow) ∧
      Rrad ≤ p.modelRadius ∧ 2 ≤ p.modelOrder ∧ p.modelAccuracy ≤ ζ₀ ∧
      ∃ U : Set ((H n).stage (Fin.last (H n).eventCount)).Carrier,
        (∀ w ∈ riemannianBallOf ((G n).flow.metric (t n)) (y n)
            (Rad / Real.sqrt ((G n).flow.scalar (t n) (y n))),
          w ∈ U) ∧
        (∀ x ∈ U, q < (G n).flow.scalar (t n) x →
          ∃ W : SpatialCanonicalWitness ((G n).flow.metric (t n)) ε C1 C2 x,
            W.capTubeHasNeckChart ε) ∧
        (∀ j : Fin (H n).eventCount,
          ∀ (first : Fin ((H n).eventCount + 1)) (hf : first ≤ j.castSucc),
          ∀ z ∈ U, ∀ B : Surgery.Topology.BackwardPointTrace (H n).toHistory first (Fin.last (H n).eventCount)
            (Fin.le_last first) z,
          ∀ v ∈ Ioo ((H n).time j.castSucc) ((H n).time j.succ),
          t n - β / (G n).flow.scalar (t n) (y n) ≤ v →
          q < ((H n).toHistory.event j).incoming.flow.scalar v
            (B.point j.castSucc hf (Fin.le_last _)) →
          DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.ScalarBackwardTimeGuard ((G n).flow.scalar (t n)) q Ctime (t n) v z →
          |derivWithin (fun w => ((H n).toHistory.event j).incoming.flow.scalar w
            (B.point j.castSucc hf (Fin.le_last _))) (Iic v) v| ≤
            Ctime * ((H n).toHistory.event j).incoming.flow.scalar v
              (B.point j.castSucc hf (Fin.le_last _)) ^ 2) ∧
        (∀ x ∈ U, ∀ v ∈ Ioo ((H n).time (Fin.last (H n).eventCount)) (t n),
          t n - β / (G n).flow.scalar (t n) (y n) ≤ v →
          q < (G n).flow.scalar v x → DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.ScalarBackwardTimeGuard ((G n).flow.scalar (t n)) q Ctime (t n) v x →
          |derivWithin (fun w => (G n).flow.scalar w x) (Iic v) v| ≤
            Ctime * (G n).flow.scalar v x ^ 2) ∧
        (∀ x ∈ U, ∀ v ∈ Ioo ((H n).time (Fin.last (H n).eventCount)) (t n),
          t n - β / (G n).flow.scalar (t n) (y n) ≤ v →
          q < (G n).flow.scalar v x → DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.ScalarBackwardTimeGuard ((G n).flow.scalar (t n)) q Ctime (t n) v x →
          ∀ w : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel x,
            |Evolution.Curvature.scalarDifferential (G n).flow v x w| ≤
              Cgrad * (G n).flow.scalar v x * Real.sqrt ((G n).flow.scalar v x) *
                Real.sqrt (((G n).flow.metric v).inner x w w)) ∧
        (∀ j : Fin (H n).eventCount,
          Perelman.PhiAlmostNonnegative ((H n).toHistory.event j).incoming.flow
            (Ico ((H n).time j.castSucc) ((H n).time j.succ) ∩
              Ici (t n - β / (G n).flow.scalar (t n) (y n))) phi) ∧
        Perelman.PhiAlmostNonnegative (G n).flow
          (Ico ((H n).time (Fin.last (H n).eventCount)) (s n) ∩
            Ici (t n - β / (G n).flow.scalar (t n) (y n))) phi ∧
        (∀ (T : ℝ) (hT : (H n).time (Fin.last (H n).eventCount) < T) (hTs : T < s n), T ≤ t n →
          t n - β / (G n).flow.scalar (t n) (y n) ≤ T →
          let B := (H n).extendHorizon T ((hend n) ▸ hT.le) ((G n).closedPrefix T hT hTs) (hGi n)
          let tm : Icc (0 : ℝ) B.horizon :=
            ⟨T, (H n).horizon_nonneg.trans ((hend n) ▸ hT.le), le_rfl⟩
          ∀ z ∈ U, DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.ScalarBackwardTimeGuard ((G n).flow.scalar (t n)) q Ctime (t n) T z →
          ∀ (yy : (B.toHistory.stageAt tm).Carrier), HEq yy z →
          ∀ (b : ℝ), 0 < b → b ≤ ρ →
            B.toHistory.isParabolicallyRmControlledBall tm yy b →
              ENNReal.ofReal κ * ENNReal.ofReal b ^ 3 ≤
                riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel (B.toHistory.stageAt tm).Carrier
                  (B.toHistory.stageMetric (B.toHistory.activeStage tm) tm)
                  (riemannianBallOf (B.toHistory.stageMetric (B.toHistory.activeStage tm) tm)
                    yy b)) ∧
        Λ ≤ ρ * Real.sqrt ((G n).flow.scalar (t n) (y n)) ∧
      ((∃ (j : Fin (H n).eventCount) (hT : T₀ ≤ (H n).time j.succ)
          (hl : j.succ ≤ Fin.last (H n).eventCount)
          (B : Surgery.Topology.BackwardPointTrace (H n).toHistory j.succ (Fin.last (H n).eventCount) hl (y n))
          (b : ((H n).toHistory.event j).RetainedBoundaryIndex)
          (x : DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow p.modelRadius),
          B.point j.succ le_rfl hl = ((records j hT).static b).window x ∧ ‖x.val‖ < Dcap + 1 ∧
            t n - (H n).time j.succ ≤ β * (((records j hT).static b).neck.scale)⁻¹) →
        ∀ z ∈ riemannianBallOf ((G n).flow.metric (t n)) (y n)
            (A / Real.sqrt ((G n).flow.scalar (t n) (y n))),
          (G n).flow.scalar (t n) z ≤ Qcap * (G n).flow.scalar (t n) (y n))

theorem TopAnchorInputs.toGuarded {β : ℝ} {s t : ℕ → ℝ}
    {H : ℕ → Surgery.Topology.RetainedCoreHistory.{u}}
    {hend : ∀ n, (H n).time (Fin.last (H n).eventCount) = (H n).horizon}
    {G : ∀ n, ((H n).stage (Fin.last (H n).eventCount)).IncomingSlab
      ((H n).time (Fin.last (H n).eventCount)) (s n)}
    {hGi : ∀ n, (G n).flow.metric ((H n).time (Fin.last (H n).eventCount)) =
      (H n).initialMetric (Fin.last (H n).eventCount)}
    {y : ∀ n, ((H n).stage (Fin.last (H n).eventCount)).Carrier}
    (h : TopAnchorInputs β H hend s G hGi t y) :
    TopAnchorInputsGuarded β H hend s G hGi t y := by
  obtain ⟨ε, hε, κ, C1, C2, hκ, Ctime, Cgrad, phi, hphi, Cq, h⟩ := h
  refine ⟨ε, hε, κ, C1, C2, hκ, Ctime, Cgrad, phi, hphi, Cq,
    fun A hA Λ Dcap Rrad ζ₀ Rad hΛ hD1 hD2 hζ => ?_⟩
  obtain ⟨Qcap, hcap⟩ := h A hA Λ Dcap Rrad ζ₀ Rad hΛ hD1 hD2 hζ
  refine ⟨Qcap, hcap.mono fun n hn => ?_⟩
  obtain ⟨q, ρ, hq, hqC, hΛR, hΛRt, p, T₀, hT₀, records, hcan, hRrad, hord, hacc, U, hU, hwit,
    hderE, hderT, hgrad, hpinE, hpinT, hkap, hΛρ, hcmp⟩ := hn
  refine ⟨q, ρ, hq, hqC, hΛR, hΛRt, p, T₀, hT₀, records, hcan, hRrad, hord, hacc, U, hU, hwit,
    fun i first hf z hz B v hv hav hqv _ => hderE i first hf z hz B v hv hav hqv,
    fun x hx v hv hav hqv _ => hderT x hx v hv hav hqv,
    fun x hx v hv hav hqv _ => hgrad x hx v hv hav hqv, hpinE, hpinT, ?_, hΛρ, hcmp⟩
  intro T hT hTs hTt haT _ _ z hz _
  exact hkap T hT hTs hTt haT z hz

theorem horizon_scalar_comparison_of_guarded_short_scalar_window {β : ℝ} (hX : DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.GuardedShortTimeScalarBound.{u} β)
    {s t : ℕ → ℝ} {H : ℕ → Surgery.Topology.RetainedCoreHistory.{u}}
    {G : ∀ n, ((H n).stage (Fin.last (H n).eventCount)).IncomingSlab
      ((H n).time (Fin.last (H n).eventCount)) (s n)}
    {y : ∀ n, ((H n).stage (Fin.last (H n).eventCount)).Carrier}
    (hend : ∀ n, (H n).time (Fin.last (H n).eventCount) = (H n).horizon)
    (hGi : ∀ n, (G n).flow.metric ((H n).time (Fin.last (H n).eventCount)) =
      (H n).initialMetric (Fin.last (H n).eventCount))
    (hat : ∀ n, (H n).time (Fin.last (H n).eventCount) < t n) (hts : ∀ n, t n < s n)
    (hin : TopAnchorInputsGuarded β H hend s G hGi t y) :
    ∀ A : ℝ, 0 < A → ∃ Q : ℝ, 2 ≤ Q ∧ ∀ᶠ n in atTop,
      ∀ z ∈ riemannianBallOf ((G n).flow.metric (t n)) (y n)
          (A / Real.sqrt ((G n).flow.scalar (t n) (y n))),
        (G n).flow.scalar (t n) z ≤ Q * (G n).flow.scalar (t n) (y n) := by
  obtain ⟨ε, hε, κ, C1, C2, hκ, Ctime, Cgrad, phi, hphi, Cq, hin⟩ := hin
  intro A hA
  obtain ⟨Q, Λ, Dcap, Rrad, ζ₀, Rad, -, hΛ, hD1, hD2, hζ, hX'⟩ :=
    hX hε κ C1 C2 hκ Ctime Cgrad hphi A hA Cq
  obtain ⟨Qcap, hcap⟩ := hin A hA Λ Dcap Rrad ζ₀ Rad hΛ hD1 hD2 hζ
  refine ⟨max (max Q Qcap) 2, le_max_right _ _, ?_⟩
  filter_upwards [hcap] with n hn
  obtain ⟨q, ρ, hq, hqC, hΛR, hΛRt, p, T₀, hT₀, records, hcan, hRrad, hord, hacc, U, hU, hwit,
    hderE, hderT, hgrad, hpinE, hpinT, hkap, hΛρ, hcmp⟩ := hn
  have hR0 : 0 ≤ (G n).flow.scalar (t n) (y n) := by
    linarith only [hΛ, hΛR, hq, hqC]
  intro z hz
  have hb1 := fun hc => (hcmp hc z hz).trans
    (mul_le_mul_of_nonneg_right ((le_max_right Q Qcap).trans (le_max_left _ 2)) hR0)
  have hb2 := fun hc => (hX' (H n) (hend n) (G n) (hGi n) (hat n) (hts n) (y n) q ρ hq hqC hΛR
    hΛRt T₀ hT₀ records hcan hRrad hord hacc U hU hwit hderE hderT hgrad hpinE hpinT hkap hΛρ hc z
    hz).trans (mul_le_mul_of_nonneg_right ((le_max_left Q Qcap).trans (le_max_left _ 2)) hR0)
  exact (Classical.em _).elim hb1 hb2

theorem hanchor0_of_topInputsGuarded {β : ℝ} (hβ : 0 < β)
    {K : ℕ → Surgery.Topology.RetainedCoreHistory.{u}} {t : ℕ → ℝ}
    (htl : ∀ n, (K n).time (Fin.last (K n).eventCount) < t n) (htK : ∀ n, t n < (K n).horizon)
    {yG : ∀ n, ((K n).stage (Fin.last (K n).eventCount)).Carrier}
    (hin : TopAnchorInputsGuarded β (fun n => (K n).prefixAt (Fin.last (K n).eventCount))
      (fun n => (K n).prefixAt_time_last _) (fun n => (K n).horizon)
      (fun n => ((K n).finalSlab ((htl n).trans (htK n))).restrictIncoming le_rfl
        ((htl n).trans (htK n)) le_rfl)
      (fun n => (K n).horizon_slab_initial_metric ((htl n).trans (htK n))) t yG) :
    ∀ A : ℝ, 0 < A → ∃ Q : ℝ, 2 ≤ Q ∧ ∀ᶠ n in atTop,
      ∀ z ∈ riemannianBallOf ((((K n).finalSlab ((htl n).trans (htK n))).restrictIncoming le_rfl
          ((htl n).trans (htK n)) le_rfl).flow.metric (t n)) (yG n)
          (A / Real.sqrt ((((K n).finalSlab ((htl n).trans (htK n))).restrictIncoming le_rfl
            ((htl n).trans (htK n)) le_rfl).flow.scalar (t n) (yG n))),
        (((K n).finalSlab ((htl n).trans (htK n))).restrictIncoming le_rfl
            ((htl n).trans (htK n)) le_rfl).flow.scalar (t n) z ≤
          Q * (((K n).finalSlab ((htl n).trans (htK n))).restrictIncoming le_rfl
            ((htl n).trans (htK n)) le_rfl).flow.scalar (t n) (yG n) :=
  horizon_scalar_comparison_of_guarded_short_scalar_window (DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.guardedShortTimeScalarBound_of_pos hβ)
    (H := fun n => (K n).prefixAt (Fin.last (K n).eventCount))
    (G := fun n => ((K n).finalSlab ((htl n).trans (htK n))).restrictIncoming le_rfl
      ((htl n).trans (htK n)) le_rfl)
    (s := fun n => (K n).horizon) (y := yG) (fun n => (K n).prefixAt_time_last _)
    (fun n => (K n).horizon_slab_initial_metric ((htl n).trans (htK n))) htl htK hin

theorem hanchor0_event_of_topInputsGuarded {β : ℝ} (hβ : 0 < β)
    {K : ℕ → Surgery.Topology.RetainedCoreHistory.{u}} {j : ∀ n, Fin (K n).eventCount} {t : ℕ → ℝ}
    (hjt : ∀ n, (K n).time (j n).castSucc < t n) (htj : ∀ n, t n < (K n).time (j n).succ)
    {yG : ∀ n, ((K n).stage (j n).castSucc).Carrier}
    (hin : TopAnchorInputsGuarded β (fun n => (K n).prefixAt (j n).castSucc)
      (fun n => (K n).prefixAt_time_last _) (fun n => (K n).time (j n).succ)
      (fun n => ((K n).toHistory.event (j n)).incoming) (fun n => (K n).event_initial (j n)) t
      yG) :
    ∀ A : ℝ, 0 < A → ∃ Q : ℝ, 2 ≤ Q ∧ ∀ᶠ n in atTop,
      ∀ z ∈ riemannianBallOf (((K n).toHistory.event (j n)).incoming.flow.metric (t n))
          (yG n)
          (A / Real.sqrt (((K n).toHistory.event (j n)).incoming.flow.scalar (t n) (yG n))),
        ((K n).toHistory.event (j n)).incoming.flow.scalar (t n) z ≤
          Q * ((K n).toHistory.event (j n)).incoming.flow.scalar (t n) (yG n) :=
  horizon_scalar_comparison_of_guarded_short_scalar_window (DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.guardedShortTimeScalarBound_of_pos hβ)
    (H := fun n => (K n).prefixAt (j n).castSucc)
    (G := fun n => ((K n).toHistory.event (j n)).incoming) (s := fun n => (K n).time (j n).succ)
    (y := yG) (fun n => (K n).prefixAt_time_last _) (fun n => (K n).event_initial (j n)) hjt htj
    hin

end Contracts

section Producers

theorem pickedBallGrad_guarded {Cg β : ℝ} {Ct Cgrad : ℝ≥0} (K : ℕ → Surgery.Topology.RetainedCoreHistory.{u})
    {Tn aSeed σ : ∀ n, Icc (0 : ℝ) (K n).toHistory.horizon}
    {haT : ∀ n, aSeed n ≤ Tn n} {hsT : ∀ n, σ n ≤ Tn n} {has : ∀ n, aSeed n ≤ σ n}
    {pT : ∀ n, ((K n).toHistory.stageAt (Tn n)).Carrier}
    {seedTrace : ∀ n, Surgery.Topology.BackwardPointTrace (K n).toHistory ((K n).toHistory.activeStage (aSeed n))
      ((K n).toHistory.activeStage (Tn n)) ((K n).toHistory.activeStage_mono (haT n)) (pT n)}
    {y : ∀ n, ((K n).toHistory.stageAt (σ n)).Carrier} {R L : ℕ → ℝ} {eps C1 C2 : ℝ}
    {Ctg : ℝ≥0}
    (hgood : EventData.ObservedHistory.HgoodCg Cg (fun n => (K n).toHistory) Tn aSeed σ haT hsT has pT
      seedTrace y R L eps C1 C2 Ctg)
    (hC2 : C2 ≤ (Cgrad : ℝ)) (n : ℕ) (j : Fin (K n).eventCount) (v : ℝ)
    (hv2 : v < (K n).time j.succ)
    (h1 : (K n).toHistory.activeStage (aSeed n) ≤ j.castSucc)
    (h2 : j.castSucc ≤ (K n).toHistory.activeStage (Tn n))
    (w : ((K n).stage j.castSucc).Carrier) {Rad : ℝ}
    (hav : (aSeed n : ℝ) ≤ v - β / ((K n).toHistory.event j).incoming.flow.scalar v w)
    (hvs : v ≤ (σ n : ℝ))
    (hvL : (σ n : ℝ) - L n ^ 2 / R n ≤ v - β / ((K n).toHistory.event j).incoming.flow.scalar v w)
    (hseed : PickedBallWindowSeedGuarded β Rad (Cg * R n) Ct (K n) j v w
      ((seedTrace n).point j.castSucc h1 h2)
      (riemannianEDistOf ((K n).toHistory.stageMetric ((K n).toHistory.activeStage (σ n)) (σ n))
          ((seedTrace n).point ((K n).toHistory.activeStage (σ n))
            ((K n).toHistory.activeStage_mono (has n))
            ((K n).toHistory.activeStage_mono (hsT n))) (y n) +
        ENNReal.ofReal (L n / Real.sqrt (R n)))) :
    PickedBallGradGuarded β Rad (Cg * R n) Ct Cgrad (K n) j v w := by
  intro x hx v' hv' hwin hRx hg ξ
  have hd := hseed x hx v' hv' hwin hRx hg
  have hv'h : v' ≤ (K n).toHistory.horizon :=
    (hv'.2.le.trans hv2.le).trans ((K n).toHistory.time_le_horizon_at _)
  let τ : Icc (0 : ℝ) (K n).toHistory.horizon :=
    ⟨v', ((K n).toHistory.time_nonneg _).trans hv'.1.le, hv'h⟩
  have hact : (K n).toHistory.activeStage τ = j.castSucc :=
    (K n).activeStage_eq_castSucc j τ hv'.1 (hv'.2.trans hv2)
  have hav' : aSeed n ≤ τ := by
    change (aSeed n : ℝ) ≤ v'
    linarith only [hav, hwin, hvs, hvL, hv'.1, hv'.2]
  have hvs' : τ ≤ σ n := by
    change v' ≤ (σ n : ℝ)
    linarith only [hv'.2, hvs, hav, hwin]
  have hvL' : (σ n : ℝ) - L n ^ 2 / R n ≤ (τ : ℝ) := by
    change (σ n : ℝ) - L n ^ 2 / R n ≤ v'
    linarith only [hvL, hwin, hav, hvs, hv'.2]
  have key : ∀ (k : Fin ((K n).eventCount + 1)) (hk : (K n).toHistory.activeStage τ = k)
      (h1' : (K n).toHistory.activeStage (aSeed n) ≤ k)
      (h2' : k ≤ (K n).toHistory.activeStage (Tn n)) (x' : ((K n).toHistory.stage k).Carrier),
      riemannianEDistOf ((K n).toHistory.stageMetric k τ) ((seedTrace n).point k h1' h2') x' ≤
        riemannianEDistOf ((K n).toHistory.stageMetric ((K n).toHistory.activeStage (σ n)) (σ n))
            ((seedTrace n).point ((K n).toHistory.activeStage (σ n))
              ((K n).toHistory.activeStage_mono (has n))
              ((K n).toHistory.activeStage_mono (hsT n))) (y n) +
          ENNReal.ofReal (L n / Real.sqrt (R n)) →
      Cg * R n ≤ metricScalarAt ((K n).toHistory.stageMetric k τ) x' →
      ∃ W : SpatialCanonicalWitness ((K n).toHistory.stageMetric k τ) eps C1 C2 x',
        W.capTubeHasNeckChart eps := by
    intro k hk h1' h2' x' hd' hR'
    subst hk
    exact (hgood n τ hav' hvs' hvL' x' hd' hR').1
  have hd' : riemannianEDistOf ((K n).toHistory.stageMetric j.castSucc τ)
        ((seedTrace n).point j.castSucc h1 h2) x ≤
      riemannianEDistOf ((K n).toHistory.stageMetric ((K n).toHistory.activeStage (σ n)) (σ n))
          ((seedTrace n).point ((K n).toHistory.activeStage (σ n))
            ((K n).toHistory.activeStage_mono (has n))
            ((K n).toHistory.activeStage_mono (hsT n))) (y n) +
        ENNReal.ofReal (L n / Real.sqrt (R n)) := by
    rw [EventData.ObservedHistory.stageMetric_castSucc_apply]
    exact hd
  have hR' : Cg * R n ≤ metricScalarAt ((K n).toHistory.stageMetric j.castSucc τ) x := by
    rw [EventData.ObservedHistory.stageMetric_castSucc_apply]
    exact hRx.le
  have hres := key j.castSucc hact h1 h2 x hd' hR'
  rw [EventData.ObservedHistory.stageMetric_castSucc_apply] at hres
  obtain ⟨W, -⟩ := hres
  have hR0 : 0 ≤ ((K n).toHistory.event j).incoming.flow.scalar v' x := W.Q_pos.le
  exact (W.gradient ξ).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hC2 hR0) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))

theorem pickedBallDeriv_guarded {Cg β : ℝ} {Ct : ℝ≥0}
    (K : ℕ → Surgery.Topology.RetainedCoreHistory.{u})
    {Tn aSeed σ : ∀ n, Icc (0 : ℝ) (K n).toHistory.horizon}
    {haT : ∀ n, aSeed n ≤ Tn n} {hsT : ∀ n, σ n ≤ Tn n} {has : ∀ n, aSeed n ≤ σ n}
    {pT : ∀ n, ((K n).toHistory.stageAt (Tn n)).Carrier}
    {seedTrace : ∀ n, Surgery.Topology.BackwardPointTrace (K n).toHistory ((K n).toHistory.activeStage (aSeed n))
      ((K n).toHistory.activeStage (Tn n)) ((K n).toHistory.activeStage_mono (haT n)) (pT n)}
    {y : ∀ n, ((K n).toHistory.stageAt (σ n)).Carrier} {R L : ℕ → ℝ} {eps C1 C2 : ℝ}
    {Ctg : ℝ≥0}
    (hgood : EventData.ObservedHistory.HgoodCg Cg (fun n => (K n).toHistory) Tn aSeed σ haT hsT has pT
      seedTrace y R L eps C1 C2 Ctg)
    (n : ℕ) (j : Fin (K n).eventCount) (v : ℝ)
    (hv2 : v < (K n).time j.succ)
    (h1 : (K n).toHistory.activeStage (aSeed n) ≤ j.castSucc)
    (h2 : j.castSucc ≤ (K n).toHistory.activeStage (Tn n))
    (w : ((K n).stage j.castSucc).Carrier) {Rad : ℝ}
    (hav : (aSeed n : ℝ) ≤ v - β / ((K n).toHistory.event j).incoming.flow.scalar v w)
    (hvs : v ≤ (σ n : ℝ))
    (hvL : (σ n : ℝ) - L n ^ 2 / R n ≤ v - β / ((K n).toHistory.event j).incoming.flow.scalar v w)
    (hseed : PickedBallWindowSeedGuarded β Rad (Cg * R n) Ct (K n) j v w
      ((seedTrace n).point j.castSucc h1 h2)
      (riemannianEDistOf ((K n).toHistory.stageMetric ((K n).toHistory.activeStage (σ n)) (σ n))
          ((seedTrace n).point ((K n).toHistory.activeStage (σ n))
            ((K n).toHistory.activeStage_mono (has n))
            ((K n).toHistory.activeStage_mono (hsT n))) (y n) +
        ENNReal.ofReal (L n / Real.sqrt (R n)))) :
    ∀ x ∈ riemannianBallOf (((K n).toHistory.event j).incoming.flow.metric v) w
        (Rad / Real.sqrt (((K n).toHistory.event j).incoming.flow.scalar v w)),
      ∀ v' ∈ Ioo ((K n).time j.castSucc) v,
      v - β / ((K n).toHistory.event j).incoming.flow.scalar v w ≤ v' →
      Cg * R n < ((K n).toHistory.event j).incoming.flow.scalar v' x →
      DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.ScalarBackwardTimeGuard (((K n).toHistory.event j).incoming.flow.scalar v) (Cg * R n) Ct v v' x →
      |derivWithin (fun s => ((K n).toHistory.event j).incoming.flow.scalar s x) (Iic v') v'| ≤
        Ctg * ((K n).toHistory.event j).incoming.flow.scalar v' x ^ 2 := by
  intro x hx v' hv' hwin hRx hg
  have hd := hseed x hx v' hv' hwin hRx hg
  have hv'h : v' < (K n).toHistory.horizon :=
    (hv'.2.trans hv2).trans_le ((K n).toHistory.time_le_horizon_at _)
  let τ : Icc (0 : ℝ) (K n).toHistory.horizon :=
    ⟨v', ((K n).toHistory.time_nonneg _).trans hv'.1.le, hv'h.le⟩
  have hact : (K n).toHistory.activeStage τ = j.castSucc :=
    (K n).activeStage_eq_castSucc j τ hv'.1 (hv'.2.trans hv2)
  have hav' : aSeed n ≤ τ := by
    change (aSeed n : ℝ) ≤ v'
    linarith only [hav, hwin, hvs, hvL, hv'.1, hv'.2]
  have hvs' : τ ≤ σ n := by
    change v' ≤ (σ n : ℝ)
    linarith only [hv'.2, hvs, hav, hwin]
  have hvL' : (σ n : ℝ) - L n ^ 2 / R n ≤ (τ : ℝ) := by
    change (σ n : ℝ) - L n ^ 2 / R n ≤ v'
    linarith only [hvL, hwin, hav, hvs, hv'.2]
  have key : ∀ (k : Fin ((K n).eventCount + 1)) (hk : (K n).toHistory.activeStage τ = k)
      (h1' : (K n).toHistory.activeStage (aSeed n) ≤ k)
      (h2' : k ≤ (K n).toHistory.activeStage (Tn n)) (x' : ((K n).toHistory.stage k).Carrier),
      riemannianEDistOf ((K n).toHistory.stageMetric k τ) ((seedTrace n).point k h1' h2') x' ≤
        riemannianEDistOf ((K n).toHistory.stageMetric ((K n).toHistory.activeStage (σ n)) (σ n))
            ((seedTrace n).point ((K n).toHistory.activeStage (σ n))
              ((K n).toHistory.activeStage_mono (has n))
              ((K n).toHistory.activeStage_mono (hsT n))) (y n) +
          ENNReal.ofReal (L n / Real.sqrt (R n)) →
      Cg * R n ≤ metricScalarAt ((K n).toHistory.stageMetric k τ) x' →
      (K n).toHistory.time k < (τ : ℝ) → (τ : ℝ) < (K n).toHistory.horizon →
      |derivWithin (fun s => metricScalarAt ((K n).toHistory.stageMetric k s) x')
          (Iic (τ : ℝ)) τ| ≤
        Ctg * metricScalarAt ((K n).toHistory.stageMetric k τ) x' ^ 2 := by
    intro k hk h1' h2' x' hd' hR'
    subst hk
    exact (hgood n τ hav' hvs' hvL' x' hd' hR').2
  have hd' : riemannianEDistOf ((K n).toHistory.stageMetric j.castSucc τ)
        ((seedTrace n).point j.castSucc h1 h2) x ≤
      riemannianEDistOf ((K n).toHistory.stageMetric ((K n).toHistory.activeStage (σ n)) (σ n))
          ((seedTrace n).point ((K n).toHistory.activeStage (σ n))
            ((K n).toHistory.activeStage_mono (has n))
            ((K n).toHistory.activeStage_mono (hsT n))) (y n) +
        ENNReal.ofReal (L n / Real.sqrt (R n)) := by
    rw [EventData.ObservedHistory.stageMetric_castSucc_apply]
    exact hd
  have hR' : Cg * R n ≤ metricScalarAt ((K n).toHistory.stageMetric j.castSucc τ) x := by
    rw [EventData.ObservedHistory.stageMetric_castSucc_apply]
    exact hRx.le
  have hres := key j.castSucc hact h1 h2 x hd' hR' hv'.1 hv'h
  simp only [EventData.ObservedHistory.stageMetric_castSucc_apply] at hres
  exact hres

theorem pickedBallWindowSeedGuarded_top {Cg β Rad : ℝ} {Ct : ℝ≥0}
    (K : ℕ → Surgery.Topology.RetainedCoreHistory.{u})
    {Tn aSeed σ : ∀ n, Icc (0 : ℝ) (K n).toHistory.horizon}
    {haT : ∀ n, aSeed n ≤ Tn n} {hsT : ∀ n, σ n ≤ Tn n} {has : ∀ n, aSeed n ≤ σ n}
    {pT : ∀ n, ((K n).toHistory.stageAt (Tn n)).Carrier}
    {seedTrace : ∀ n, Surgery.Topology.BackwardPointTrace (K n).toHistory ((K n).toHistory.activeStage (aSeed n))
      ((K n).toHistory.activeStage (Tn n)) ((K n).toHistory.activeStage_mono (haT n)) (pT n)}
    {y : ∀ n, ((K n).toHistory.stageAt (σ n)).Carrier} {R L : ℕ → ℝ} {eps C1 C2 : ℝ}
    {Ctg : ℝ≥0}
    (hgood : EventData.ObservedHistory.HgoodCg Cg (fun n => (K n).toHistory) Tn aSeed σ haT hsT has pT
      seedTrace y R L eps C1 C2 Ctg)
    (hC2 : 0 ≤ C2)
    {j : ∀ n, Fin (K n).eventCount} {t : ℕ → ℝ}
    (hjt : ∀ n, (K n).time (j n).castSucc < t n) (htj : ∀ n, t n < (K n).time (j n).succ)
    {yG : ∀ n, ((K n).stage (j n).castSucc).Carrier}
    (hσ : ∀ n, (σ n : ℝ) = t n) (hyG : ∀ n, HEq (y n) (yG n))
    (hRn : ∀ n, R n = ((K n).toHistory.event (j n)).incoming.flow.scalar (t n) (yG n))
    (n : ℕ) (hR : 0 < R n) {r : ℝ}
    (hsmall : DifferentialGeometry.RicciFlow.LongTime.hasSmallParabolicCurvature (K n).toHistory (Tn n) (pT n) r)
    (hclock : (aSeed n : ℝ) = (Tn n : ℝ) - r ^ 2)
    {a₀ : ℝ} (ha₀ : 0 ≤ a₀)
    (hpin : ∀ (τ' : Icc (0 : ℝ) (K n).toHistory.horizon)
      (x : ((K n).toHistory.stageAt τ').Carrier),
      Surgery.Topology.InFixedHamiltonIveyRegion ((K n).toHistory.stageMetric ((K n).toHistory.activeStage τ') τ')
        (a₀ + τ') x)
    (h1 : (K n).toHistory.activeStage (aSeed n) ≤ (j n).castSucc)
    (h2 : (j n).castSucc ≤ (K n).toHistory.activeStage (Tn n))
    {θ C Lc : ℝ} (hCg : 0 < Cg) (hCt : 0 < (Ct : ℝ)) (hθ : 0 ≤ θ)
    (hθ2 : 1 ≤ 2 * (Ct : ℝ) * Cg * θ) (hbud : (Ctg : ℝ) * Cg * θ ≤ 1 / 2) (hC1 : 1 ≤ C)
    (hΛC : 6 * Cg ≤ C) (hρC : 2 * Cg ≤ localPropagationRadius C2 ^ 2 * C)
    (hRr : 2500 * max 1 (2 * Real.sqrt 3 * (C / 2 + max C (2 * Real.exp 4))) ≤ R n * r ^ 2)
    (hL : 2 + 16 * Real.sqrt (max 1 (2 * Real.sqrt 3 * (C / 2 + max C (2 * Real.exp 4)))) *
      max θ 0 ≤ Lc)
    (hρL : Lc + 2 * (localPropagationRadius C2 / Real.sqrt (2 * Cg)) ≤ L n)
    (hRadLc : 2 * Rad ≤ Lc)
    (hav : (aSeed n : ℝ) ≤ t n - θ / R n) (hθL : θ ≤ L n ^ 2)
    (hlate : 1 ≤ R n * (t n - θ / R n)) :
    PickedBallWindowSeedGuarded β Rad (Cg * R n) Ct (K n) (j n) (t n) (yG n)
      ((seedTrace n).point (j n).castSucc h1 h2)
      (riemannianEDistOf ((K n).toHistory.stageMetric ((K n).toHistory.activeStage (σ n)) (σ n))
          ((seedTrace n).point ((K n).toHistory.activeStage (σ n))
            ((K n).toHistory.activeStage_mono (has n))
            ((K n).toHistory.activeStage_mono (hsT n))) (y n) +
        ENNReal.ofReal (L n / Real.sqrt (R n))) := by
  intro x hx v' hv' _ _ hg
  unfold DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.ScalarBackwardTimeGuard at hg
  have hqM : Cg * R n ≤
      max (((K n).toHistory.event (j n)).incoming.flow.scalar (t n) x) (Cg * R n) :=
    le_max_right _ _
  have hxM : ((K n).toHistory.event (j n)).incoming.flow.scalar (t n) x ≤
      max (((K n).toHistory.event (j n)).incoming.flow.scalar (t n) x) (Cg * R n) :=
    le_max_left _ _
  set M := max (((K n).toHistory.event (j n)).incoming.flow.scalar (t n) x) (Cg * R n)
    with hMdef
  have hM : 0 < M := (mul_pos hCg hR).trans_le hqM
  have hCM : Cg * (M / Cg) = M := mul_div_cancel₀ M hCg.ne'
  have hRq : R n ≤ M / Cg := by
    rw [le_div_iff₀ hCg]
    linarith only [hqM, hxM, hM, hMdef]
  have hθq : θ / (M / Cg) ≤ θ / R n := div_le_div_of_nonneg_left hθ hR hRq
  have hθR : θ / R n ≤ L n ^ 2 / R n := div_le_div_of_nonneg_right hθL hR.le
  have hm : max (R n) (((K n).toHistory.event (j n)).incoming.flow.scalar (t n) x / Cg) =
      M / Cg := by
    rw [hMdef, max_comm, ← max_div_div_right hCg.le]
    congr 1
    field_simp
  have hmax : Cg * max (R n)
      (((K n).toHistory.event (j n)).incoming.flow.scalar (t n) x / Cg) = M := by
    rw [hm]
    exact mul_div_cancel₀ M hCg.ne'
  have hguard : 2 * (Ct : ℝ) * Cg * max (R n)
      (((K n).toHistory.event (j n)).incoming.flow.scalar (t n) x / Cg) * (t n - v') ≤ 1 := by
    calc
      2 * (Ct : ℝ) * Cg * max (R n)
          (((K n).toHistory.event (j n)).incoming.flow.scalar (t n) x / Cg) * (t n - v') =
          2 * (Ct : ℝ) * (Cg * max (R n)
            (((K n).toHistory.event (j n)).incoming.flow.scalar (t n) x / Cg)) *
            (t n - v') := by ring
      _ = 2 * (Ct : ℝ) * M * (t n - v') := by rw [hmax]
      _ ≤ 1 := hg
  have hwin : t n - θ / (M / Cg) ≤ v' := by
    have h := DifferentialGeometry.Analysis.Calculus.sub_div_max_le_of_two_mul_mul_max_mul_sub_le_one
      (a := R n) (b := ((K n).toHistory.event (j n)).incoming.flow.scalar (t n) x)
      (Λ := Cg) (C := (Ct : ℝ)) (θ := θ) (t := t n) (τ := v')
      hR hCg hCt hguard hθ2
    rwa [hm] at h
  have hlate' : 1 ≤ R n * (t n - θ / (M / Cg)) := by
    have := mul_le_mul_of_nonneg_left (sub_le_sub_left hθq (t n)) hR.le
    linarith only [this, hlate, hθq, hR, hMdef]
  have hv1 : (K n).time (j n).castSucc < σ n := by
    rw [hσ n]
    exact hjt n
  have hv2 : ((σ n : ℝ)) < (K n).time (j n).succ := by
    rw [hσ n]
    exact htj n
  have hact := (K n).activeStage_eq_castSucc (j n) (σ n) hv1 hv2
  have key : ∀ (k : Fin ((K n).eventCount + 1)) (hk : (K n).toHistory.activeStage (σ n) = k)
      (h1' : (K n).toHistory.activeStage (aSeed n) ≤ k)
      (h2' : k ≤ (K n).toHistory.activeStage (Tn n)) (x' yk : ((K n).toHistory.stage k).Carrier),
      HEq (y n) yk →
      x' ∈ riemannianBallOf ((K n).toHistory.stageMetric k (σ n)) yk (Rad / Real.sqrt (R n)) →
      riemannianEDistOf ((K n).toHistory.stageMetric k (σ n)) ((seedTrace n).point k h1' h2') x' ≤
        riemannianEDistOf ((K n).toHistory.stageMetric ((K n).toHistory.activeStage (σ n)) (σ n))
            ((seedTrace n).point ((K n).toHistory.activeStage (σ n))
              ((K n).toHistory.activeStage_mono (has n))
              ((K n).toHistory.activeStage_mono (hsT n))) (y n) +
          ENNReal.ofReal (Rad / Real.sqrt (R n)) := by
    intro k hk
    subst hk
    intro h1' h2' x' yk hy hx'
    obtain rfl := eq_of_heq hy
    exact (riemannianEDistOf_triangle _ _ _ _).trans (add_le_add le_rfl hx'.le)
  have hx' : x ∈ riemannianBallOf ((K n).toHistory.stageMetric (j n).castSucc (σ n)) (yG n)
      (Rad / Real.sqrt (R n)) := by
    rw [EventData.ObservedHistory.stageMetric_castSucc_apply, hσ n, hRn n]
    exact hx
  have hres := key (j n).castSucc hact h1 h2 x (yG n) (hyG n) hx'
  rw [EventData.ObservedHistory.stageMetric_castSucc_apply] at hres
  have hsq : 0 < Real.sqrt (R n) := Real.sqrt_pos.2 hR
  have hxG : riemannianEDistOf (((K n).toHistory.event (j n)).incoming.flow.metric (σ n))
      ((seedTrace n).point (j n).castSucc h1 h2) x ≤
        riemannianEDistOf
            ((K n).toHistory.stageMetric ((K n).toHistory.activeStage (σ n)) (σ n))
            ((seedTrace n).point ((K n).toHistory.activeStage (σ n))
              ((K n).toHistory.activeStage_mono (has n))
              ((K n).toHistory.activeStage_mono (hsT n))) (y n) +
          ENNReal.ofReal (Lc / 2 / Real.sqrt (R n)) :=
    hres.trans (add_le_add le_rfl (ENNReal.ofReal_le_ofReal
      (div_le_div_of_nonneg_right (by linarith only [hRadLc]) hsq.le)))
  have hxv : ((K n).toHistory.event (j n)).incoming.flow.scalar (σ n) x ≤ Cg * (M / Cg) := by
    rw [hCM, hσ n]
    exact hxM
  have hav' : (aSeed n : ℝ) ≤ (σ n : ℝ) - θ / (M / Cg) := by
    rw [hσ n]
    linarith only [hav, hθq, hMdef]
  have hσL : (σ n : ℝ) - L n ^ 2 / R n ≤ (σ n : ℝ) - θ / (M / Cg) := by
    linarith only [hθq, hθR, hMdef]
  have hlate'' : 1 ≤ R n * ((σ n : ℝ) - θ / (M / Cg)) := by
    rw [hσ n]
    exact hlate'
  have hwin' : (σ n : ℝ) - θ / (M / Cg) ≤ v' := by
    rw [hσ n]
    exact hwin
  have hv'v : v' ≤ (σ n : ℝ) := by
    rw [hσ n]
    exact hv'.2.le
  exact EventData.ObservedHistory.windowSeed_pointAnchor hC2 (K n).toHistory (haT n) (hsT n) (has n)
    hsmall hclock (seedTrace n) ha₀ hpin (y n) hR (hgood n) (j n) h1 h2 (v := (σ n : ℝ))
    (q := M / Cg) (Λ := Cg) (β := θ) (C := C) hv2 hRq hCg (by rw [hCM]; exact hqM) hbud hC1
    hΛC hρC hRr hL hρL hav' le_rfl hσL hlate'' x hxG hxv v' hwin' hv'v hv'.1

theorem hseedTopGuarded_seq {Cg β : ℝ} {Ct : ℝ≥0}
    (K : ℕ → Surgery.Topology.RetainedCoreHistory.{u})
    {Tn aSeed σ : ∀ n, Icc (0 : ℝ) (K n).toHistory.horizon}
    {haT : ∀ n, aSeed n ≤ Tn n} {hsT : ∀ n, σ n ≤ Tn n} {has : ∀ n, aSeed n ≤ σ n}
    {pT : ∀ n, ((K n).toHistory.stageAt (Tn n)).Carrier}
    {seedTrace : ∀ n, Surgery.Topology.BackwardPointTrace (K n).toHistory ((K n).toHistory.activeStage (aSeed n))
      ((K n).toHistory.activeStage (Tn n)) ((K n).toHistory.activeStage_mono (haT n)) (pT n)}
    {y : ∀ n, ((K n).toHistory.stageAt (σ n)).Carrier} {R L : ℕ → ℝ} {eps C1 C2 : ℝ}
    {Ctg : ℝ≥0}
    (hgood : EventData.ObservedHistory.HgoodCg Cg (fun n => (K n).toHistory) Tn aSeed σ haT hsT has pT
      seedTrace y R L eps C1 C2 Ctg)
    (hC2 : 0 ≤ C2)
    {j : ∀ n, Fin (K n).eventCount} {t : ℕ → ℝ}
    (hjt : ∀ n, (K n).time (j n).castSucc < t n) (htj : ∀ n, t n < (K n).time (j n).succ)
    {yG : ∀ n, ((K n).stage (j n).castSucc).Carrier}
    (hσ : ∀ n, (σ n : ℝ) = t n) (hyG : ∀ n, HEq (y n) (yG n))
    (hRn : ∀ n, R n = ((K n).toHistory.event (j n)).incoming.flow.scalar (t n) (yG n))
    (hRpos : ∀ n, 0 < R n) (hRt : Tendsto (fun n => R n * t n) atTop atTop)
    (hwin : ∀ T : ℝ, 0 < T → ∀ᶠ n in atTop, (aSeed n : ℝ) ≤ σ n - T / R n)
    (hL : Tendsto L atTop atTop) {r : ℕ → ℝ}
    (hsmall : ∀ n, DifferentialGeometry.RicciFlow.LongTime.hasSmallParabolicCurvature (K n).toHistory (Tn n) (pT n) (r n))
    (hclock : ∀ n, (aSeed n : ℝ) = (Tn n : ℝ) - r n ^ 2)
    (hRr : Tendsto (fun n => R n * r n ^ 2) atTop atTop) {a₀ : ℝ} (ha₀ : 0 ≤ a₀)
    (hpin : ∀ n (τ' : Icc (0 : ℝ) (K n).toHistory.horizon)
      (x : ((K n).toHistory.stageAt τ').Carrier),
      Surgery.Topology.InFixedHamiltonIveyRegion ((K n).toHistory.stageMetric ((K n).toHistory.activeStage τ') τ')
        (a₀ + τ') x)
    (hCg : 0 < Cg) (hCt : 0 < (Ct : ℝ)) (hCtg : (Ctg : ℝ) ≤ Ct) :
    ∀ Rad : ℝ, ∀ᶠ n in atTop,
      ∀ (h1 : (K n).toHistory.activeStage (aSeed n) ≤ (j n).castSucc)
        (h2 : (j n).castSucc ≤ (K n).toHistory.activeStage (Tn n)),
      PickedBallWindowSeedGuarded β Rad (Cg * R n) Ct (K n) (j n) (t n) (yG n)
        ((seedTrace n).point (j n).castSucc h1 h2)
        (riemannianEDistOf ((K n).toHistory.stageMetric ((K n).toHistory.activeStage (σ n)) (σ n))
            ((seedTrace n).point ((K n).toHistory.activeStage (σ n))
              ((K n).toHistory.activeStage_mono (has n))
              ((K n).toHistory.activeStage_mono (hsT n))) (y n) +
          ENNReal.ofReal (L n / Real.sqrt (R n))) := by
  intro Rad
  have hlpr := localPropagationRadius_pos hC2
  set θ : ℝ := 1 / (2 * (Ct : ℝ) * Cg) with hθdef
  have hθ0 : 0 < θ := by positivity
  have hθ1 : 2 * (Ct : ℝ) * Cg * θ = 1 := mul_one_div_cancel (by positivity)
  have hbud : (Ctg : ℝ) * Cg * θ ≤ 1 / 2 := by
    have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCtg hCg.le) hθ0.le
    linarith only [this, hθ1, hθ0, hθdef, hCg, hCtg, hCt]
  set C : ℝ := max (max 1 (6 * Cg)) (2 * Cg / localPropagationRadius C2 ^ 2) with hCdef
  have hC1 : 1 ≤ C := (le_max_left _ _).trans (le_max_left _ _)
  have hΛC : 6 * Cg ≤ C := (le_max_right _ _).trans (le_max_left _ _)
  have hρC : 2 * Cg ≤ localPropagationRadius C2 ^ 2 * C := by
    have hl2 : 0 < localPropagationRadius C2 ^ 2 := by positivity
    have h := (le_max_right (max 1 (6 * Cg)) (2 * Cg / localPropagationRadius C2 ^ 2))
    rw [← hCdef, div_le_iff₀ hl2] at h
    linarith only [h, hl2, hCdef]
  set Lc : ℝ := max (2 * Rad)
    (2 + 16 * Real.sqrt (max 1 (2 * Real.sqrt 3 * (C / 2 + max C (2 * Real.exp 4)))) * max θ 0)
    with hLcdef
  filter_upwards [hwin θ hθ0, hL.eventually_ge_atTop (max θ 1),
    hL.eventually_ge_atTop (Lc + 2 * (localPropagationRadius C2 / Real.sqrt (2 * Cg))),
    hRr.eventually_ge_atTop (2500 * max 1 (2 * Real.sqrt 3 * (C / 2 + max C (2 * Real.exp 4)))),
    hRt.eventually_ge_atTop (1 + θ)] with n ha hLθ hLc hRrn hRtn
  intro h1 h2
  have hL1 : 1 ≤ L n := (le_max_right θ 1).trans hLθ
  have hθL : θ ≤ L n ^ 2 := by
    have hθLn : θ ≤ L n := (le_max_left θ 1).trans hLθ
    calc θ ≤ L n := hθLn
      _ = L n * 1 := (mul_one _).symm
      _ ≤ L n * L n := mul_le_mul_of_nonneg_left hL1 (le_trans hθ0.le hθLn)
      _ = L n ^ 2 := (pow_two _).symm
  have hav : (aSeed n : ℝ) ≤ t n - θ / R n := by
    rw [← hσ n]
    exact ha
  have hRθ : R n * (θ / R n) = θ := mul_div_cancel₀ θ (hRpos n).ne'
  have hlate : 1 ≤ R n * (t n - θ / R n) := by
    rw [mul_sub, hRθ]
    linarith only [hRtn, hRθ, hRpos]
  exact pickedBallWindowSeedGuarded_top K hgood hC2 hjt htj hσ hyG hRn n (hRpos n) (hsmall n)
    (hclock n) ha₀ (hpin n) h1 h2 hCg hCt hθ0.le (le_of_eq hθ1.symm) hbud hC1 hΛC hρC hRrn
    (le_max_right _ _) hLc (le_max_left _ _) hav hθL hlate

theorem hgradG_seq {Cg β : ℝ} {Ct Cgrad : ℝ≥0}
    (K : ℕ → Surgery.Topology.RetainedCoreHistory.{u})
    {Tn aSeed σ : ∀ n, Icc (0 : ℝ) (K n).toHistory.horizon}
    {haT : ∀ n, aSeed n ≤ Tn n} {hsT : ∀ n, σ n ≤ Tn n} {has : ∀ n, aSeed n ≤ σ n}
    {pT : ∀ n, ((K n).toHistory.stageAt (Tn n)).Carrier}
    {seedTrace : ∀ n, Surgery.Topology.BackwardPointTrace (K n).toHistory ((K n).toHistory.activeStage (aSeed n))
      ((K n).toHistory.activeStage (Tn n)) ((K n).toHistory.activeStage_mono (haT n)) (pT n)}
    {y : ∀ n, ((K n).toHistory.stageAt (σ n)).Carrier} {R L : ℕ → ℝ} {eps C1 C2 : ℝ}
    {Ctg : ℝ≥0}
    (hgood : EventData.ObservedHistory.HgoodCg Cg (fun n => (K n).toHistory) Tn aSeed σ haT hsT has pT
      seedTrace y R L eps C1 C2 Ctg)
    (hC2 : C2 ≤ (Cgrad : ℝ)) (hC20 : 0 ≤ C2)
    {j : ∀ n, Fin (K n).eventCount} {t : ℕ → ℝ}
    (hjt : ∀ n, (K n).time (j n).castSucc < t n) (htj : ∀ n, t n < (K n).time (j n).succ)
    {yG : ∀ n, ((K n).stage (j n).castSucc).Carrier}
    (hσ : ∀ n, (σ n : ℝ) = t n) (hyG : ∀ n, HEq (y n) (yG n))
    (hRn : ∀ n, R n = ((K n).toHistory.event (j n)).incoming.flow.scalar (t n) (yG n))
    (hRpos : ∀ n, 0 < R n) (hβ : 0 < β) (hRt : Tendsto (fun n => R n * t n) atTop atTop)
    (hwin : ∀ T : ℝ, 0 < T → ∀ᶠ n in atTop, (aSeed n : ℝ) ≤ σ n - T / R n)
    (hL : Tendsto L atTop atTop) {r : ℕ → ℝ}
    (hsmall : ∀ n, DifferentialGeometry.RicciFlow.LongTime.hasSmallParabolicCurvature (K n).toHistory (Tn n) (pT n) (r n))
    (hclock : ∀ n, (aSeed n : ℝ) = (Tn n : ℝ) - r n ^ 2)
    (hRr : Tendsto (fun n => R n * r n ^ 2) atTop atTop) {a₀ : ℝ} (ha₀ : 0 ≤ a₀)
    (hpin : ∀ n (τ' : Icc (0 : ℝ) (K n).toHistory.horizon)
      (x : ((K n).toHistory.stageAt τ').Carrier),
      Surgery.Topology.InFixedHamiltonIveyRegion ((K n).toHistory.stageMetric ((K n).toHistory.activeStage τ') τ')
        (a₀ + τ') x)
    (hCg : 0 < Cg) (hCt : 0 < (Ct : ℝ)) (hCtg : (Ctg : ℝ) ≤ Ct) :
    ∀ Rad : ℝ, ∀ᶠ n in atTop,
      PickedBallGradGuarded β Rad (Cg * R n) Ct Cgrad (K n) (j n) (t n) (yG n) := by
  intro Rad
  filter_upwards [hseedTopGuarded_seq (β := β) K hgood hC20 hjt htj hσ hyG hRn hRpos hRt hwin
    hL hsmall hclock hRr ha₀ hpin hCg hCt hCtg Rad, hwin β hβ,
    hL.eventually_ge_atTop (max β 1)] with n hS ha hLn
  have hL1 : 1 ≤ L n := (le_max_right β 1).trans hLn
  have hβL : β ≤ L n ^ 2 := by
    have hβLn : β ≤ L n := (le_max_left β 1).trans hLn
    calc β ≤ L n := hβLn
      _ = L n * 1 := (mul_one _).symm
      _ ≤ L n * L n := mul_le_mul_of_nonneg_left hL1 (le_trans hβ.le hβLn)
      _ = L n ^ 2 := (pow_two _).symm
  have hdiv : β / R n ≤ L n ^ 2 / R n := div_le_div_of_nonneg_right hβL (hRpos n).le
  have hv1 : (K n).time (j n).castSucc < σ n := by
    rw [hσ n]
    exact hjt n
  have hv2 : ((σ n : ℝ)) < (K n).time (j n).succ := by
    rw [hσ n]
    exact htj n
  have hact := (K n).activeStage_eq_castSucc (j n) (σ n) hv1 hv2
  have h1 : (K n).toHistory.activeStage (aSeed n) ≤ (j n).castSucc :=
    hact ▸ (K n).toHistory.activeStage_mono (has n)
  have h2 : (j n).castSucc ≤ (K n).toHistory.activeStage (Tn n) :=
    hact ▸ (K n).toHistory.activeStage_mono (hsT n)
  have hav' : (aSeed n : ℝ) ≤ t n - β / ((K n).toHistory.event (j n)).incoming.flow.scalar (t n)
      (yG n) := by
    rw [← hRn n, ← hσ n]
    exact ha
  have hvL' : (σ n : ℝ) - L n ^ 2 / R n ≤
      t n - β / ((K n).toHistory.event (j n)).incoming.flow.scalar (t n) (yG n) := by
    rw [← hRn n, ← hσ n]
    linarith only [hdiv, hβ, hRpos]
  exact pickedBallGrad_guarded K hgood hC2 n (j n) (t n) (htj n) h1 h2 (yG n) hav'
    (hσ n).ge hvL' (hS h1 h2)

theorem picked_ball_time_deriv_on_guard_eventually {Cg β : ℝ} {Ct : ℝ≥0}
    (K : ℕ → Surgery.Topology.RetainedCoreHistory.{u})
    {Tn aSeed σ : ∀ n, Icc (0 : ℝ) (K n).toHistory.horizon}
    {haT : ∀ n, aSeed n ≤ Tn n} {hsT : ∀ n, σ n ≤ Tn n} {has : ∀ n, aSeed n ≤ σ n}
    {pT : ∀ n, ((K n).toHistory.stageAt (Tn n)).Carrier}
    {seedTrace : ∀ n, Surgery.Topology.BackwardPointTrace (K n).toHistory ((K n).toHistory.activeStage (aSeed n))
      ((K n).toHistory.activeStage (Tn n)) ((K n).toHistory.activeStage_mono (haT n)) (pT n)}
    {y : ∀ n, ((K n).toHistory.stageAt (σ n)).Carrier} {R L : ℕ → ℝ} {eps C1 C2 : ℝ}
    {Ctg : ℝ≥0}
    (hgood : EventData.ObservedHistory.HgoodCg Cg (fun n => (K n).toHistory) Tn aSeed σ haT hsT has pT
      seedTrace y R L eps C1 C2 Ctg)
    (hC20 : 0 ≤ C2)
    {j : ∀ n, Fin (K n).eventCount} {t : ℕ → ℝ}
    (hjt : ∀ n, (K n).time (j n).castSucc < t n) (htj : ∀ n, t n < (K n).time (j n).succ)
    {yG : ∀ n, ((K n).stage (j n).castSucc).Carrier}
    (hσ : ∀ n, (σ n : ℝ) = t n) (hyG : ∀ n, HEq (y n) (yG n))
    (hRn : ∀ n, R n = ((K n).toHistory.event (j n)).incoming.flow.scalar (t n) (yG n))
    (hRpos : ∀ n, 0 < R n) (hβ : 0 < β) (hRt : Tendsto (fun n => R n * t n) atTop atTop)
    (hwin : ∀ T : ℝ, 0 < T → ∀ᶠ n in atTop, (aSeed n : ℝ) ≤ σ n - T / R n)
    (hL : Tendsto L atTop atTop) {r : ℕ → ℝ}
    (hsmall : ∀ n, DifferentialGeometry.RicciFlow.LongTime.hasSmallParabolicCurvature (K n).toHistory (Tn n) (pT n) (r n))
    (hclock : ∀ n, (aSeed n : ℝ) = (Tn n : ℝ) - r n ^ 2)
    (hRr : Tendsto (fun n => R n * r n ^ 2) atTop atTop) {a₀ : ℝ} (ha₀ : 0 ≤ a₀)
    (hpin : ∀ n (τ' : Icc (0 : ℝ) (K n).toHistory.horizon)
      (x : ((K n).toHistory.stageAt τ').Carrier),
      Surgery.Topology.InFixedHamiltonIveyRegion ((K n).toHistory.stageMetric ((K n).toHistory.activeStage τ') τ')
        (a₀ + τ') x)
    (hCg : 0 < Cg) (hCt : 0 < (Ct : ℝ)) (hCtg : (Ctg : ℝ) ≤ Ct) :
    ∀ Rad : ℝ, ∀ᶠ n in atTop,
      ∀ x ∈ riemannianBallOf (((K n).toHistory.event (j n)).incoming.flow.metric (t n))
          (yG n)
          (Rad /
            Real.sqrt (((K n).toHistory.event (j n)).incoming.flow.scalar (t n) (yG n))),
        ∀ v ∈ Ioo ((K n).time (j n).castSucc) (t n),
        t n - β / ((K n).toHistory.event (j n)).incoming.flow.scalar (t n) (yG n) ≤ v →
        Cg * R n < ((K n).toHistory.event (j n)).incoming.flow.scalar v x →
        DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.ScalarBackwardTimeGuard (((K n).toHistory.event (j n)).incoming.flow.scalar (t n)) (Cg * R n) Ct
          (t n) v x →
        |derivWithin (fun w => ((K n).toHistory.event (j n)).incoming.flow.scalar w x)
            (Iic v) v| ≤
          Ctg * ((K n).toHistory.event (j n)).incoming.flow.scalar v x ^ 2 := by
  intro Rad
  filter_upwards [hseedTopGuarded_seq (β := β) K hgood hC20 hjt htj hσ hyG hRn hRpos hRt hwin
    hL hsmall hclock hRr ha₀ hpin hCg hCt hCtg Rad, hwin β hβ,
    hL.eventually_ge_atTop (max β 1)] with n hS ha hLn
  have hL1 : 1 ≤ L n := (le_max_right β 1).trans hLn
  have hβL : β ≤ L n ^ 2 := by
    have hβLn : β ≤ L n := (le_max_left β 1).trans hLn
    calc β ≤ L n := hβLn
      _ = L n * 1 := (mul_one _).symm
      _ ≤ L n * L n := mul_le_mul_of_nonneg_left hL1 (le_trans hβ.le hβLn)
      _ = L n ^ 2 := (pow_two _).symm
  have hdiv : β / R n ≤ L n ^ 2 / R n := div_le_div_of_nonneg_right hβL (hRpos n).le
  have hv1 : (K n).time (j n).castSucc < σ n := by
    rw [hσ n]
    exact hjt n
  have hv2 : ((σ n : ℝ)) < (K n).time (j n).succ := by
    rw [hσ n]
    exact htj n
  have hact := (K n).activeStage_eq_castSucc (j n) (σ n) hv1 hv2
  have h1 : (K n).toHistory.activeStage (aSeed n) ≤ (j n).castSucc :=
    hact ▸ (K n).toHistory.activeStage_mono (has n)
  have h2 : (j n).castSucc ≤ (K n).toHistory.activeStage (Tn n) :=
    hact ▸ (K n).toHistory.activeStage_mono (hsT n)
  have hav' : (aSeed n : ℝ) ≤ t n - β / ((K n).toHistory.event (j n)).incoming.flow.scalar (t n)
      (yG n) := by
    rw [← hRn n, ← hσ n]
    exact ha
  have hvL' : (σ n : ℝ) - L n ^ 2 / R n ≤
      t n - β / ((K n).toHistory.event (j n)).incoming.flow.scalar (t n) (yG n) := by
    rw [← hRn n, ← hσ n]
    linarith only [hdiv, hβ, hRpos]
  exact pickedBallDeriv_guarded K hgood n (j n) (t n) (htj n) h1 h2 (yG n) hav'
    (hσ n).ge hvL' (hS h1 h2)

theorem pickedBallTopDataGuarded {Cg : ℝ} (K : ℕ → Surgery.Topology.RetainedCoreHistory.{u})
    {Tn aSeed σ : ∀ n, Icc (0 : ℝ) (K n).toHistory.horizon}
    {haT : ∀ n, aSeed n ≤ Tn n} {hsT : ∀ n, σ n ≤ Tn n} {has : ∀ n, aSeed n ≤ σ n}
    {pT : ∀ n, ((K n).toHistory.stageAt (Tn n)).Carrier}
    {seedTrace : ∀ n, Surgery.Topology.BackwardPointTrace (K n).toHistory ((K n).toHistory.activeStage (aSeed n))
      ((K n).toHistory.activeStage (Tn n)) ((K n).toHistory.activeStage_mono (haT n)) (pT n)}
    {y : ∀ n, ((K n).toHistory.stageAt (σ n)).Carrier} {R L : ℕ → ℝ} {eps C1 C2 : ℝ}
    {Ctime : ℝ≥0}
    (hgood : EventData.ObservedHistory.HgoodCg Cg (fun n => (K n).toHistory) Tn aSeed σ haT hsT has pT
      seedTrace y R L eps C1 C2 Ctime)
    {j : ∀ n, Fin (K n).eventCount} {t : ℕ → ℝ}
    (hjt : ∀ n, (K n).time (j n).castSucc < t n) (htj : ∀ n, t n < (K n).time (j n).succ)
    {yG : ∀ n, ((K n).stage (j n).castSucc).Carrier}
    (hσ : ∀ n, (σ n : ℝ) = t n) (hyG : ∀ n, HEq (y n) (yG n))
    (hRn : ∀ n, R n = ((K n).toHistory.event (j n)).incoming.flow.scalar (t n) (yG n))
    (hRpos : ∀ n, 0 < R n) (hL : Tendsto L atTop atTop) {β κ : ℝ} {Ct Cgrad : ℝ≥0}
    {ρnc : ℕ → ℝ}
    (hgradPB : ∀ Rad : ℝ, ∀ᶠ n in atTop,
      PickedBallGradGuarded β Rad (Cg * R n) Ct Cgrad (K n) (j n) (t n) (yG n))
    (hκPB : ∀ Rad : ℝ, ∀ᶠ n in atTop,
      PickedBallKappa β Rad (ρnc n) κ (K n) (j n) (t n) (yG n)) :
    ∀ Rad : ℝ, ∀ᶠ n in atTop,
      (PickedBallWitness Rad (Cg * R n) eps C1 C2 (K n) (j n) (t n) (yG n) ∧
        PickedBallGradGuarded β Rad (Cg * R n) Ct Cgrad (K n) (j n) (t n) (yG n)) ∧
        PickedBallKappa β Rad (ρnc n) κ (K n) (j n) (t n) (yG n) := by
  intro Rad
  filter_upwards [hgradPB Rad, hκPB Rad, hL.eventually_ge_atTop (2 * max Rad 0)] with n hg hk hLn
  have hW := pickedBallWitness_top_of_hgood K hgood hjt htj hσ hyG hRn hRpos n
    (le_max_right Rad 0) (by linarith only [hLn, le_max_left Rad 0, le_max_right Rad 0])
  have hsub := riemannianBallOf_mono (((K n).toHistory.event (j n)).incoming.flow.metric (t n))
    (yG n) (div_le_div_of_nonneg_right (le_max_left Rad 0)
      (Real.sqrt_nonneg (((K n).toHistory.event (j n)).incoming.flow.scalar (t n) (yG n))))
  exact ⟨⟨fun x hx hqx => hW x (hsub hx) hqx, hg⟩, hk⟩

end Producers

section TopLocal

theorem topAnchorInputsGuarded_of_local {β : ℝ} {s t : ℕ → ℝ} {H : ℕ → Surgery.Topology.RetainedCoreHistory.{u}}
    {G : ∀ n, ((H n).stage (Fin.last (H n).eventCount)).IncomingSlab
      ((H n).time (Fin.last (H n).eventCount)) (s n)}
    {y : ∀ n, ((H n).stage (Fin.last (H n).eventCount)).Carrier}
    (hend : ∀ n, (H n).time (Fin.last (H n).eventCount) = (H n).horizon)
    (hGi : ∀ n, (G n).flow.metric ((H n).time (Fin.last (H n).eventCount)) =
      (H n).initialMetric (Fin.last (H n).eventCount))
    {p : ℕ → Surgery.Topology.CutoffParameters} {T₀ Dsel θsel : ℕ → ℝ}
    (records : ∀ n (i : Fin (H n).eventCount), T₀ n ≤ (H n).time i.succ →
      Surgery.Topology.GeometricCutoffRecord (H n).toHistory i (p n))
    (hcan : ∀ n i hi b, ((records n i hi).static b).hasCanonicalWindow)
    (hscale : ∀ n i hi b, 0 < ((records n i hi).static b).neck.scale)
    (hRlim : Tendsto (fun n => (G n).flow.scalar (t n) (y n)) atTop atTop)
    (hRt : Tendsto (fun n => (G n).flow.scalar (t n) (y n) * t n) atTop atTop)
    (hT₀ : ∀ᶠ n in atTop, T₀ n ≤ t n - β / (G n).flow.scalar (t n) (y n))
    (hDsel : Tendsto Dsel atTop atTop) (hDrad : ∀ n, Dsel n ≤ (p n).modelRadius)
    (hord : ∀ n, 2 ≤ (p n).modelOrder)
    (hacc : ∀ ζ : ℝ, 0 < ζ → ∀ᶠ n in atTop, (p n).modelAccuracy ≤ ζ)
    (hθ : ∀ᶠ n in atTop, β ≤ θsel n)
    (hnot : ∀ n, ¬ ∃ (j : Fin (H n).eventCount) (hT : T₀ n ≤ (H n).time j.succ)
      (hl : j.succ ≤ Fin.last (H n).eventCount)
      (B : Surgery.Topology.BackwardPointTrace (H n).toHistory j.succ (Fin.last (H n).eventCount) hl (y n))
      (b : ((H n).toHistory.event j).RetainedBoundaryIndex)
      (x : DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow (p n).modelRadius),
      B.point j.succ le_rfl hl = ((records n j hT).static b).window x ∧ ‖x.val‖ < Dsel n + 1 ∧
        t n - (H n).time j.succ ≤ θsel n * (((records n j hT).static b).neck.scale)⁻¹)
    (hlocal : ∃ ε : ℝ, ε ≤ Surgery.Topology.coneAccuracy ∧ ∃ κ C1 C2 : ℝ, 0 < κ ∧
      ∃ (Ctime Cgrad : ℝ≥0) (phi : ℝ → ℝ), DifferentialGeometry.Analysis.AdmissiblePinchingFunction phi ∧ ∃ Cq : ℝ,
      ∀ Λ Rad : ℝ, 1 ≤ Λ → ∀ᶠ n in atTop,
      ∃ q ρ : ℝ, 0 < q ∧ q ≤ Cq * (G n).flow.scalar (t n) (y n) ∧
      ∃ U : Set ((H n).stage (Fin.last (H n).eventCount)).Carrier,
        (∀ w ∈ riemannianBallOf ((G n).flow.metric (t n)) (y n)
            (Rad / Real.sqrt ((G n).flow.scalar (t n) (y n))),
          w ∈ U) ∧
        (∀ x ∈ U, q < (G n).flow.scalar (t n) x →
          ∃ W : SpatialCanonicalWitness ((G n).flow.metric (t n)) ε C1 C2 x,
            W.capTubeHasNeckChart ε) ∧
        (∀ j : Fin (H n).eventCount,
          ∀ (first : Fin ((H n).eventCount + 1)) (hf : first ≤ j.castSucc),
          ∀ z ∈ U, ∀ B : Surgery.Topology.BackwardPointTrace (H n).toHistory first (Fin.last (H n).eventCount)
            (Fin.le_last first) z,
          ∀ v ∈ Ioo ((H n).time j.castSucc) ((H n).time j.succ),
          t n - β / (G n).flow.scalar (t n) (y n) ≤ v →
          q < ((H n).toHistory.event j).incoming.flow.scalar v
            (B.point j.castSucc hf (Fin.le_last _)) →
          DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.ScalarBackwardTimeGuard ((G n).flow.scalar (t n)) q Ctime (t n) v z →
          |derivWithin (fun w => ((H n).toHistory.event j).incoming.flow.scalar w
            (B.point j.castSucc hf (Fin.le_last _))) (Iic v) v| ≤
            Ctime * ((H n).toHistory.event j).incoming.flow.scalar v
              (B.point j.castSucc hf (Fin.le_last _)) ^ 2) ∧
        (∀ x ∈ U, ∀ v ∈ Ioo ((H n).time (Fin.last (H n).eventCount)) (t n),
          t n - β / (G n).flow.scalar (t n) (y n) ≤ v →
          q < (G n).flow.scalar v x → DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.ScalarBackwardTimeGuard ((G n).flow.scalar (t n)) q Ctime (t n) v x →
          |derivWithin (fun w => (G n).flow.scalar w x) (Iic v) v| ≤
            Ctime * (G n).flow.scalar v x ^ 2) ∧
        (∀ x ∈ U, ∀ v ∈ Ioo ((H n).time (Fin.last (H n).eventCount)) (t n),
          t n - β / (G n).flow.scalar (t n) (y n) ≤ v →
          q < (G n).flow.scalar v x → DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.ScalarBackwardTimeGuard ((G n).flow.scalar (t n)) q Ctime (t n) v x →
          ∀ w : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel x,
            |Evolution.Curvature.scalarDifferential (G n).flow v x w| ≤
              Cgrad * (G n).flow.scalar v x * Real.sqrt ((G n).flow.scalar v x) *
                Real.sqrt (((G n).flow.metric v).inner x w w)) ∧
        (∀ j : Fin (H n).eventCount,
          Perelman.PhiAlmostNonnegative ((H n).toHistory.event j).incoming.flow
            (Ico ((H n).time j.castSucc) ((H n).time j.succ) ∩
              Ici (t n - β / (G n).flow.scalar (t n) (y n))) phi) ∧
        Perelman.PhiAlmostNonnegative (G n).flow
          (Ico ((H n).time (Fin.last (H n).eventCount)) (s n) ∩
            Ici (t n - β / (G n).flow.scalar (t n) (y n))) phi ∧
        (∀ (T : ℝ) (hT : (H n).time (Fin.last (H n).eventCount) < T) (hTs : T < s n), T ≤ t n →
          t n - β / (G n).flow.scalar (t n) (y n) ≤ T →
          let B := (H n).extendHorizon T ((hend n) ▸ hT.le) ((G n).closedPrefix T hT hTs) (hGi n)
          let tm : Icc (0 : ℝ) B.horizon :=
            ⟨T, (H n).horizon_nonneg.trans ((hend n) ▸ hT.le), le_rfl⟩
          ∀ z ∈ U, DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.ScalarBackwardTimeGuard ((G n).flow.scalar (t n)) q Ctime (t n) T z →
          ∀ (yy : (B.toHistory.stageAt tm).Carrier), HEq yy z →
          ∀ (b : ℝ), 0 < b → b ≤ ρ →
            B.toHistory.isParabolicallyRmControlledBall tm yy b →
              ENNReal.ofReal κ * ENNReal.ofReal b ^ 3 ≤
                riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel (B.toHistory.stageAt tm).Carrier
                  (B.toHistory.stageMetric (B.toHistory.activeStage tm) tm)
                  (riemannianBallOf (B.toHistory.stageMetric (B.toHistory.activeStage tm) tm)
                    yy b)) ∧
        Λ ≤ ρ * Real.sqrt ((G n).flow.scalar (t n) (y n))) :
    TopAnchorInputsGuarded β H hend s G hGi t y := by
  obtain ⟨ε, hε, κ, C1, C2, hκ, Ctime, Cgrad, phi, hphi, Cq, hloc⟩ := hlocal
  refine ⟨ε, hε, κ, C1, C2, hκ, Ctime, Cgrad, phi, hphi, Cq,
    fun _ _ Λ Dcap Rrad ζ₀ Rad hΛ _ hD2 hζ => ⟨0, ?_⟩⟩
  filter_upwards [hloc Λ Rad hΛ, hRlim.eventually_ge_atTop Λ, hRt.eventually_ge_atTop Λ, hT₀,
    hDsel.eventually_ge_atTop Rrad, hacc ζ₀ hζ, hθ] with n hl hR1 hR2 hT hD hac hθn
  obtain ⟨q, ρ, hq, hqC, U, hU, hwit, hderE, hderT, hgrad, hpinE, hpinT, hkap, hΛρ⟩ := hl
  exact ⟨q, ρ, hq, hqC, hR1, hR2, p n, T₀ n, hT, records n, hcan n, hD.trans (hDrad n), hord n,
    hac, U, hU, hwit, hderE, hderT, hgrad, hpinE, hpinT, hkap, hΛρ,
    fun hc => absurd hc (not_exists_standardCapWindowPoint_of_le (hscale n) (hD2.trans hD) hθn (hnot n))⟩

theorem hlocalGuarded_of_pickedBall_top {β : ℝ} {K : ℕ → Surgery.Topology.RetainedCoreHistory.{u}}
    {j : ∀ n, Fin (K n).eventCount} {t : ℕ → ℝ} {yG : ∀ n, ((K n).stage (j n).castSucc).Carrier}
    {ε : ℝ} (hε : ε ≤ Surgery.Topology.coneAccuracy) {κ C1 C2 Cq : ℝ} (hκ : 0 < κ) {Ctime Cgrad : ℝ≥0}
    {phi : ℝ → ℝ} (hphi : DifferentialGeometry.Analysis.AdmissiblePinchingFunction phi) {qthr ρnc : ℕ → ℝ}
    (hpinch : ∀ n, ((K n).prefixAt (j n).castSucc).EventSlabsPinched phi ∧
      Perelman.PhiAlmostNonnegative ((K n).toHistory.event (j n)).incoming.flow
        (Ico ((K n).time (j n).castSucc) ((K n).time (j n).succ)) phi)
    (hqthr : ∀ n, 0 < qthr n ∧
      qthr n ≤ Cq * ((K n).toHistory.event (j n)).incoming.flow.scalar (t n) (yG n))
    (hradii : Tendsto (fun n => ρnc n *
      Real.sqrt (((K n).toHistory.event (j n)).incoming.flow.scalar (t n) (yG n))) atTop atTop)
    (hpb : ∀ Rad : ℝ, ∀ᶠ n in atTop,
      (PickedBallWitness Rad (qthr n) ε C1 C2 (K n) (j n) (t n) (yG n) ∧
        PickedBallGradGuarded β Rad (qthr n) Ctime Cgrad (K n) (j n) (t n) (yG n)) ∧
        PickedBallKappa β Rad (ρnc n) κ (K n) (j n) (t n) (yG n))
    (hderE : ∀ Rad : ℝ, ∀ᶠ n in atTop,
      ∀ i : Fin ((K n).prefixAt (j n).castSucc).eventCount,
        ∀ (first : Fin (((K n).prefixAt (j n).castSucc).eventCount + 1))
          (hf : first ≤ i.castSucc),
        ∀ z ∈ riemannianBallOf (((K n).toHistory.event (j n)).incoming.flow.metric (t n))
            (yG n)
            (Rad / Real.sqrt (((K n).toHistory.event (j n)).incoming.flow.scalar (t n) (yG n))),
        ∀ B : Surgery.Topology.BackwardPointTrace ((K n).prefixAt (j n).castSucc).toHistory first
          (Fin.last ((K n).prefixAt (j n).castSucc).eventCount) (Fin.le_last first) z,
        ∀ v ∈ Ioo (((K n).prefixAt (j n).castSucc).time i.castSucc)
          (((K n).prefixAt (j n).castSucc).time i.succ),
        t n - β / ((K n).toHistory.event (j n)).incoming.flow.scalar (t n) (yG n) ≤ v →
        qthr n < (((K n).prefixAt (j n).castSucc).toHistory.event i).incoming.flow.scalar v
          (B.point i.castSucc hf (Fin.le_last _)) →
        |derivWithin (fun w =>
            (((K n).prefixAt (j n).castSucc).toHistory.event i).incoming.flow.scalar w
              (B.point i.castSucc hf (Fin.le_last _))) (Iic v) v| ≤
          Ctime * (((K n).prefixAt (j n).castSucc).toHistory.event i).incoming.flow.scalar v
            (B.point i.castSucc hf (Fin.le_last _)) ^ 2)
    (hderT : ∀ Rad : ℝ, ∀ᶠ n in atTop,
      ∀ x ∈ riemannianBallOf (((K n).toHistory.event (j n)).incoming.flow.metric (t n))
          (yG n)
          (Rad /
            Real.sqrt (((K n).toHistory.event (j n)).incoming.flow.scalar (t n) (yG n))),
        ∀ v ∈ Ioo ((K n).time (j n).castSucc) (t n),
        t n - β / ((K n).toHistory.event (j n)).incoming.flow.scalar (t n) (yG n) ≤ v →
        qthr n < ((K n).toHistory.event (j n)).incoming.flow.scalar v x →
        DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.ScalarBackwardTimeGuard (((K n).toHistory.event (j n)).incoming.flow.scalar (t n)) (qthr n) Ctime
          (t n) v x →
        |derivWithin (fun w => ((K n).toHistory.event (j n)).incoming.flow.scalar w x)
            (Iic v) v| ≤
          Ctime * ((K n).toHistory.event (j n)).incoming.flow.scalar v x ^ 2) :
    ∃ ε' : ℝ, ε' ≤ Surgery.Topology.coneAccuracy ∧ ∃ κ' C1' C2' : ℝ, 0 < κ' ∧
      ∃ (Ctime' Cgrad' : ℝ≥0) (phi' : ℝ → ℝ), DifferentialGeometry.Analysis.AdmissiblePinchingFunction phi' ∧
      ∃ Cq' : ℝ, ∀ Λ Rad : ℝ, 1 ≤ Λ → ∀ᶠ n in atTop,
      ∃ q ρ : ℝ, 0 < q ∧
        q ≤ Cq' * ((K n).toHistory.event (j n)).incoming.flow.scalar (t n) (yG n) ∧
      ∃ U : Set ((K n).stage (j n).castSucc).Carrier,
        (∀ w ∈ riemannianBallOf (((K n).toHistory.event (j n)).incoming.flow.metric (t n))
            (yG n)
            (Rad / Real.sqrt (((K n).toHistory.event (j n)).incoming.flow.scalar (t n) (yG n))),
          w ∈ U) ∧
        (∀ x ∈ U, q < ((K n).toHistory.event (j n)).incoming.flow.scalar (t n) x →
          ∃ W : SpatialCanonicalWitness
              (((K n).toHistory.event (j n)).incoming.flow.metric (t n)) ε' C1' C2' x,
            W.capTubeHasNeckChart ε') ∧
        (∀ i : Fin ((K n).prefixAt (j n).castSucc).eventCount,
          ∀ (first : Fin (((K n).prefixAt (j n).castSucc).eventCount + 1))
            (hf : first ≤ i.castSucc),
          ∀ z ∈ U, ∀ B : Surgery.Topology.BackwardPointTrace ((K n).prefixAt (j n).castSucc).toHistory first
            (Fin.last ((K n).prefixAt (j n).castSucc).eventCount) (Fin.le_last first) z,
          ∀ v ∈ Ioo (((K n).prefixAt (j n).castSucc).time i.castSucc)
            (((K n).prefixAt (j n).castSucc).time i.succ),
          t n - β / ((K n).toHistory.event (j n)).incoming.flow.scalar (t n) (yG n) ≤ v →
          q < (((K n).prefixAt (j n).castSucc).toHistory.event i).incoming.flow.scalar v
            (B.point i.castSucc hf (Fin.le_last _)) →
          DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.ScalarBackwardTimeGuard (((K n).toHistory.event (j n)).incoming.flow.scalar (t n)) q Ctime'
            (t n) v z →
          |derivWithin (fun w =>
              (((K n).prefixAt (j n).castSucc).toHistory.event i).incoming.flow.scalar w
                (B.point i.castSucc hf (Fin.le_last _))) (Iic v) v| ≤
            Ctime' * (((K n).prefixAt (j n).castSucc).toHistory.event i).incoming.flow.scalar v
              (B.point i.castSucc hf (Fin.le_last _)) ^ 2) ∧
        (∀ x ∈ U, ∀ v ∈ Ioo ((K n).time (j n).castSucc) (t n),
          t n - β / ((K n).toHistory.event (j n)).incoming.flow.scalar (t n) (yG n) ≤ v →
          q < ((K n).toHistory.event (j n)).incoming.flow.scalar v x →
          DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.ScalarBackwardTimeGuard (((K n).toHistory.event (j n)).incoming.flow.scalar (t n)) q Ctime'
            (t n) v x →
          |derivWithin (fun w => ((K n).toHistory.event (j n)).incoming.flow.scalar w x)
              (Iic v) v| ≤
            Ctime' * ((K n).toHistory.event (j n)).incoming.flow.scalar v x ^ 2) ∧
        (∀ x ∈ U, ∀ v ∈ Ioo ((K n).time (j n).castSucc) (t n),
          t n - β / ((K n).toHistory.event (j n)).incoming.flow.scalar (t n) (yG n) ≤ v →
          q < ((K n).toHistory.event (j n)).incoming.flow.scalar v x →
          DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.ScalarBackwardTimeGuard (((K n).toHistory.event (j n)).incoming.flow.scalar (t n)) q Ctime'
            (t n) v x →
          ∀ w : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel x,
            |Evolution.Curvature.scalarDifferential ((K n).toHistory.event (j n)).incoming.flow v x w| ≤
              Cgrad' * ((K n).toHistory.event (j n)).incoming.flow.scalar v x *
                Real.sqrt (((K n).toHistory.event (j n)).incoming.flow.scalar v x) *
                Real.sqrt ((((K n).toHistory.event (j n)).incoming.flow.metric v).inner x
                  w w)) ∧
        (∀ i : Fin ((K n).prefixAt (j n).castSucc).eventCount,
          Perelman.PhiAlmostNonnegative
            (((K n).prefixAt (j n).castSucc).toHistory.event i).incoming.flow
            (Ico (((K n).prefixAt (j n).castSucc).time i.castSucc)
                (((K n).prefixAt (j n).castSucc).time i.succ) ∩
              Ici (t n - β / ((K n).toHistory.event (j n)).incoming.flow.scalar (t n) (yG n)))
            phi') ∧
        Perelman.PhiAlmostNonnegative ((K n).toHistory.event (j n)).incoming.flow
          (Ico ((K n).time (j n).castSucc) ((K n).time (j n).succ) ∩
            Ici (t n - β / ((K n).toHistory.event (j n)).incoming.flow.scalar (t n) (yG n)))
          phi' ∧
        (∀ (T : ℝ) (hT : ((K n).prefixAt (j n).castSucc).time
              (Fin.last ((K n).prefixAt (j n).castSucc).eventCount) < T)
            (hTs : T < (K n).time (j n).succ), T ≤ t n →
          t n - β / ((K n).toHistory.event (j n)).incoming.flow.scalar (t n) (yG n) ≤ T →
          let B := ((K n).prefixAt (j n).castSucc).extendHorizon T
            (((K n).prefixAt_time_last (j n).castSucc) ▸ hT.le)
            (((K n).toHistory.event (j n)).incoming.closedPrefix T hT hTs)
            ((K n).event_initial (j n))
          let tm : Icc (0 : ℝ) B.horizon :=
            ⟨T, ((K n).prefixAt (j n).castSucc).horizon_nonneg.trans
              (((K n).prefixAt_time_last (j n).castSucc) ▸ hT.le), le_rfl⟩
          ∀ z ∈ U, DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.ScalarBackwardTimeGuard (((K n).toHistory.event (j n)).incoming.flow.scalar (t n)) q Ctime'
            (t n) T z →
          ∀ (yy : (B.toHistory.stageAt tm).Carrier), HEq yy z →
          ∀ (b : ℝ), 0 < b → b ≤ ρ →
            B.toHistory.isParabolicallyRmControlledBall tm yy b →
              ENNReal.ofReal κ' * ENNReal.ofReal b ^ 3 ≤
                riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel (B.toHistory.stageAt tm).Carrier
                  (B.toHistory.stageMetric (B.toHistory.activeStage tm) tm)
                  (riemannianBallOf (B.toHistory.stageMetric (B.toHistory.activeStage tm) tm)
                    yy b)) ∧
        Λ ≤ ρ * Real.sqrt (((K n).toHistory.event (j n)).incoming.flow.scalar (t n) (yG n)) := by
  refine ⟨ε, hε, κ, C1, C2, hκ, Ctime, Cgrad, phi, hphi, Cq, fun Λ Rad _ => ?_⟩
  filter_upwards [hpb Rad, hderE Rad, hderT Rad, hradii.eventually_ge_atTop Λ] with n hpbn hEn hTn
    hρn
  obtain ⟨⟨hwit, hgrad⟩, hkap⟩ := hpbn
  have hncB := (K n).tested_noncollapse_eventPrefix (j n) (κ := κ) (ρ := ρnc n)
    (a := t n - β / ((K n).toHistory.event (j n)).incoming.flow.scalar (t n) (yG n)) (t := t n)
    (riemannianBallOf (((K n).toHistory.event (j n)).incoming.flow.metric (t n)) (yG n)
      (Rad / Real.sqrt (((K n).toHistory.event (j n)).incoming.flow.scalar (t n) (yG n))))
    hkap ((K n).prefixAt_time_last _)
  refine ⟨qthr n, ρnc n, (hqthr n).1, (hqthr n).2,
    riemannianBallOf (((K n).toHistory.event (j n)).incoming.flow.metric (t n)) (yG n)
      (Rad / Real.sqrt (((K n).toHistory.event (j n)).incoming.flow.scalar (t n) (yG n))),
    fun w hw => hw, fun x hx hqx => hwit x hx hqx,
    fun i first hf z hz B v hv hvw hRv _ => hEn i first hf z hz B v hv hvw hRv,
    hTn,
    hgrad,
    fun i v hv => (hpinch n).1 i v hv.1, fun v hv => (hpinch n).2 v hv.1, ?_, hρn⟩
  intro T hT hTs hTt hTa _ _ z hz _
  exact hncB T hT hTs hTt hTa z hz

theorem topAnchorInputsGuarded_of_pickedBall_atEvent {β : ℝ} (hβ : β ≤ 1 / 2)
    {K : ℕ → Surgery.Topology.RetainedCoreHistory.{u}} {j : ∀ n, Fin (K n).eventCount} {t : ℕ → ℝ}
    {yG : ∀ n, ((K n).stage (j n).castSucc).Carrier}
    {D θcap qcan T₀ : ℕ → ℝ} {p : ℕ → Surgery.Topology.CutoffParameters} {δb : ℕ → ℝ}
    {records : ∀ n (i : Fin ((K n).prefixAt (j n).castSucc).eventCount),
      T₀ n ≤ ((K n).prefixAt (j n).castSucc).time i.succ →
      Surgery.Topology.GeometricCutoffRecord ((K n).prefixAt (j n).castSucc).toHistory i (p n)}
    (hcan : ∀ n i hi b, ((records n i hi).static b).hasCanonicalWindow)
    (hqcan : ∀ n : ℕ, (n : ℝ) + 1 ≤ qcan n)
    (hpar : ∀ n : ℕ, (p n).modelAccuracy ≤ 1 / ((n : ℝ) + 1) ∧ (n : ℝ) + 1 ≤ D n ∧
      D n ≤ (p n).modelRadius ∧ n + 2 ≤ (p n).modelOrder ∧ δb n ≤ 1 / ((n : ℝ) + 1))
    (hscale : ∀ (n : ℕ) i hi b,
      ((n : ℝ) + 1) * qcan n ≤ ((records n i hi).static b).neck.scale)
    (hθcap : ∀ n : ℕ, 1 - 1 / ((n : ℝ) + 2) ≤ θcap n)
    {Ctime : ℝ≥0} {phi : ℝ → ℝ} (hphi : DifferentialGeometry.Analysis.AdmissiblePinchingFunction phi)
    (hpinch : ∀ n, ((K n).prefixAt (j n).castSucc).EventSlabsPinched phi ∧
      Perelman.PhiAlmostNonnegative ((K n).toHistory.event (j n)).incoming.flow
        (Ico ((K n).time (j n).castSucc) ((K n).time (j n).succ)) phi)
    (hnot : ∀ n, ¬ ∃ (i : Fin ((K n).prefixAt (j n).castSucc).eventCount)
      (hi : T₀ n ≤ ((K n).prefixAt (j n).castSucc).time i.succ)
      (hl : i.succ ≤ Fin.last ((K n).prefixAt (j n).castSucc).eventCount)
      (A : Surgery.Topology.BackwardPointTrace ((K n).prefixAt (j n).castSucc).toHistory i.succ
        (Fin.last ((K n).prefixAt (j n).castSucc).eventCount) hl (yG n))
      (b : (((K n).prefixAt (j n).castSucc).toHistory.event i).RetainedBoundaryIndex)
      (x : DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow (p n).modelRadius),
      A.point i.succ le_rfl hl = ((records n i hi).static b).window x ∧ ‖x.val‖ < D n + 1 ∧
        t n - ((K n).prefixAt (j n).castSucc).time i.succ ≤
          θcap n * (((records n i hi).static b).neck.scale)⁻¹)
    (hT₀ : ∀ B : ℝ, ∀ᶠ n in atTop, T₀ n ≤
      t n - B / ((K n).toHistory.event (j n)).incoming.flow.scalar (t n) (yG n))
    (hRt : Tendsto (fun n => ((K n).toHistory.event (j n)).incoming.flow.scalar (t n) (yG n) *
      t n) atTop atTop)
    (hRlim : Tendsto (fun n => ((K n).toHistory.event (j n)).incoming.flow.scalar (t n) (yG n))
      atTop atTop)
    {ε : ℝ} (hε : ε ≤ Surgery.Topology.coneAccuracy) {κ C1 C2 Cq : ℝ} (hκ : 0 < κ) {Cgrad : ℝ≥0}
    {qthr ρnc : ℕ → ℝ}
    (hqthr : ∀ n, 0 < qthr n ∧
      qthr n ≤ Cq * ((K n).toHistory.event (j n)).incoming.flow.scalar (t n) (yG n))
    (hradii : Tendsto (fun n => ρnc n *
      Real.sqrt (((K n).toHistory.event (j n)).incoming.flow.scalar (t n) (yG n))) atTop atTop)
    (hpb : ∀ Rad : ℝ, ∀ᶠ n in atTop,
      (PickedBallWitness Rad (qthr n) ε C1 C2 (K n) (j n) (t n) (yG n) ∧
        PickedBallGradGuarded β Rad (qthr n) Ctime Cgrad (K n) (j n) (t n) (yG n)) ∧
        PickedBallKappa β Rad (ρnc n) κ (K n) (j n) (t n) (yG n))
    (hderE : ∀ Rad : ℝ, ∀ᶠ n in atTop,
      ∀ i : Fin ((K n).prefixAt (j n).castSucc).eventCount,
        ∀ (first : Fin (((K n).prefixAt (j n).castSucc).eventCount + 1))
          (hf : first ≤ i.castSucc),
        ∀ z ∈ riemannianBallOf (((K n).toHistory.event (j n)).incoming.flow.metric (t n))
            (yG n)
            (Rad / Real.sqrt (((K n).toHistory.event (j n)).incoming.flow.scalar (t n) (yG n))),
        ∀ B : Surgery.Topology.BackwardPointTrace ((K n).prefixAt (j n).castSucc).toHistory first
          (Fin.last ((K n).prefixAt (j n).castSucc).eventCount) (Fin.le_last first) z,
        ∀ v ∈ Ioo (((K n).prefixAt (j n).castSucc).time i.castSucc)
          (((K n).prefixAt (j n).castSucc).time i.succ),
        t n - β / ((K n).toHistory.event (j n)).incoming.flow.scalar (t n) (yG n) ≤ v →
        qthr n < (((K n).prefixAt (j n).castSucc).toHistory.event i).incoming.flow.scalar v
          (B.point i.castSucc hf (Fin.le_last _)) →
        |derivWithin (fun w =>
            (((K n).prefixAt (j n).castSucc).toHistory.event i).incoming.flow.scalar w
              (B.point i.castSucc hf (Fin.le_last _))) (Iic v) v| ≤
          Ctime * (((K n).prefixAt (j n).castSucc).toHistory.event i).incoming.flow.scalar v
            (B.point i.castSucc hf (Fin.le_last _)) ^ 2)
    (hderT : ∀ Rad : ℝ, ∀ᶠ n in atTop,
      ∀ x ∈ riemannianBallOf (((K n).toHistory.event (j n)).incoming.flow.metric (t n))
          (yG n)
          (Rad /
            Real.sqrt (((K n).toHistory.event (j n)).incoming.flow.scalar (t n) (yG n))),
        ∀ v ∈ Ioo ((K n).time (j n).castSucc) (t n),
        t n - β / ((K n).toHistory.event (j n)).incoming.flow.scalar (t n) (yG n) ≤ v →
        qthr n < ((K n).toHistory.event (j n)).incoming.flow.scalar v x →
        DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.ScalarBackwardTimeGuard (((K n).toHistory.event (j n)).incoming.flow.scalar (t n)) (qthr n) Ctime
          (t n) v x →
        |derivWithin (fun w => ((K n).toHistory.event (j n)).incoming.flow.scalar w x)
            (Iic v) v| ≤
          Ctime * ((K n).toHistory.event (j n)).incoming.flow.scalar v x ^ 2) :
    TopAnchorInputsGuarded β (fun n => (K n).prefixAt (j n).castSucc)
      (fun n => (K n).prefixAt_time_last _) (fun n => (K n).time (j n).succ)
      (fun n => ((K n).toHistory.event (j n)).incoming) (fun n => (K n).event_initial (j n)) t
      yG := by
  obtain ⟨hDlim, hDrad, hord, hacc, hθ⟩ := selectionSchedule_no hβ hpar hθcap
  have hscale0 : ∀ n i hi b, 0 < ((records n i hi).static b).neck.scale := fun n i hi b =>
    lt_of_lt_of_le (mul_pos (by positivity) (lt_of_lt_of_le (by positivity) (hqcan n)))
      (hscale n i hi b)
  exact topAnchorInputsGuarded_of_local (H := fun n => (K n).prefixAt (j n).castSucc)
    (G := fun n => ((K n).toHistory.event (j n)).incoming) (s := fun n => (K n).time (j n).succ)
    (y := yG) (fun n => (K n).prefixAt_time_last _) (fun n => (K n).event_initial (j n)) records
    hcan hscale0 hRlim hRt (hT₀ β) hDlim hDrad hord hacc hθ hnot
    (hlocalGuarded_of_pickedBall_top hε hκ hphi hpinch hqthr hradii hpb hderE hderT)

theorem topAnchorInputs_guarded {β : ℝ} (hβ0 : 0 < β) (hβ : β ≤ 1 / 2)
    {K : ℕ → Surgery.Topology.RetainedCoreHistory.{u}} {j : ∀ n, Fin (K n).eventCount} {t : ℕ → ℝ}
    (hjt : ∀ n, (K n).time (j n).castSucc < t n) (htj : ∀ n, t n < (K n).time (j n).succ)
    {yG : ∀ n, ((K n).stage (j n).castSucc).Carrier}
    {D θcap qcan T₀ : ℕ → ℝ} {p : ℕ → Surgery.Topology.CutoffParameters} {δb : ℕ → ℝ}
    {records : ∀ n (i : Fin ((K n).prefixAt (j n).castSucc).eventCount),
      T₀ n ≤ ((K n).prefixAt (j n).castSucc).time i.succ →
      Surgery.Topology.GeometricCutoffRecord ((K n).prefixAt (j n).castSucc).toHistory i (p n)}
    (hcan : ∀ n i hi b, ((records n i hi).static b).hasCanonicalWindow)
    (hqcan : ∀ n : ℕ, (n : ℝ) + 1 ≤ qcan n)
    (hpar : ∀ n : ℕ, (p n).modelAccuracy ≤ 1 / ((n : ℝ) + 1) ∧ (n : ℝ) + 1 ≤ D n ∧
      D n ≤ (p n).modelRadius ∧ n + 2 ≤ (p n).modelOrder ∧ δb n ≤ 1 / ((n : ℝ) + 1))
    (hscale : ∀ (n : ℕ) i hi b,
      ((n : ℝ) + 1) * qcan n ≤ ((records n i hi).static b).neck.scale)
    (hθcap : ∀ n : ℕ, 1 - 1 / ((n : ℝ) + 2) ≤ θcap n)
    {Ctime : ℝ≥0} {phi : ℝ → ℝ} (hphi : DifferentialGeometry.Analysis.AdmissiblePinchingFunction phi)
    (hpinch : ∀ n, ((K n).prefixAt (j n).castSucc).EventSlabsPinched phi ∧
      Perelman.PhiAlmostNonnegative ((K n).toHistory.event (j n)).incoming.flow
        (Ico ((K n).time (j n).castSucc) ((K n).time (j n).succ)) phi)
    (hnot : ∀ n, ¬ ∃ (i : Fin ((K n).prefixAt (j n).castSucc).eventCount)
      (hi : T₀ n ≤ ((K n).prefixAt (j n).castSucc).time i.succ)
      (hl : i.succ ≤ Fin.last ((K n).prefixAt (j n).castSucc).eventCount)
      (A : Surgery.Topology.BackwardPointTrace ((K n).prefixAt (j n).castSucc).toHistory i.succ
        (Fin.last ((K n).prefixAt (j n).castSucc).eventCount) hl (yG n))
      (b : (((K n).prefixAt (j n).castSucc).toHistory.event i).RetainedBoundaryIndex)
      (x : DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow (p n).modelRadius),
      A.point i.succ le_rfl hl = ((records n i hi).static b).window x ∧ ‖x.val‖ < D n + 1 ∧
        t n - ((K n).prefixAt (j n).castSucc).time i.succ ≤
          θcap n * (((records n i hi).static b).neck.scale)⁻¹)
    (hT₀ : ∀ B : ℝ, ∀ᶠ n in atTop, T₀ n ≤
      t n - B / ((K n).toHistory.event (j n)).incoming.flow.scalar (t n) (yG n))
    (hRt : Tendsto (fun n => ((K n).toHistory.event (j n)).incoming.flow.scalar (t n) (yG n) *
      t n) atTop atTop)
    {Cg : ℝ} (hCg : 0 < Cg)
    {Tn aSeed σ : ∀ n, Icc (0 : ℝ) (K n).toHistory.horizon}
    {haT : ∀ n, aSeed n ≤ Tn n} {hsT : ∀ n, σ n ≤ Tn n} {has : ∀ n, aSeed n ≤ σ n}
    {pT : ∀ n, ((K n).toHistory.stageAt (Tn n)).Carrier}
    {seedTrace : ∀ n, Surgery.Topology.BackwardPointTrace (K n).toHistory ((K n).toHistory.activeStage (aSeed n))
      ((K n).toHistory.activeStage (Tn n)) ((K n).toHistory.activeStage_mono (haT n)) (pT n)}
    {y : ∀ n, ((K n).toHistory.stageAt (σ n)).Carrier} {R L : ℕ → ℝ} {ε C1 C2 : ℝ}
    {Ctg : ℝ≥0}
    (hgood : EventData.ObservedHistory.HgoodCg Cg (fun n => (K n).toHistory) Tn aSeed σ haT hsT has pT
      seedTrace y R L ε C1 C2 Ctg)
    (hσ : ∀ n, (σ n : ℝ) = t n) (hyG : ∀ n, HEq (y n) (yG n))
    (hRn : ∀ n, R n = ((K n).toHistory.event (j n)).incoming.flow.scalar (t n) (yG n))
    (hR : ∀ n, 0 < R n) (hRlim : Tendsto R atTop atTop)
    (hslabSel : ∀ n, ((K n).prefixAt (j n).castSucc).EventSlabsDerivative Ctime (Cg * R n)
      (Fin.last ((K n).prefixAt (j n).castSucc).eventCount))
    (hL : Tendsto L atTop atTop) (hε : ε ≤ Surgery.Topology.coneAccuracy) {κ : ℝ} (hκ : 0 < κ) {Cgrad : ℝ≥0}
    {ρnc : ℕ → ℝ} (hradii : Tendsto (fun n => ρnc n * Real.sqrt (R n)) atTop atTop)
    (hC2 : C2 ≤ (Cgrad : ℝ))
    (hwin : ∀ T : ℝ, 0 < T → ∀ᶠ n in atTop, (aSeed n : ℝ) ≤ σ n - T / R n)
    (hC20 : 0 ≤ C2) {r : ℕ → ℝ}
    (hsmall : ∀ n, DifferentialGeometry.RicciFlow.LongTime.hasSmallParabolicCurvature (K n).toHistory (Tn n) (pT n) (r n))
    (hclock : ∀ n, (aSeed n : ℝ) = (Tn n : ℝ) - r n ^ 2)
    (hRr : Tendsto (fun n => R n * r n ^ 2) atTop atTop) {a₁ : ℝ} (ha₁ : 0 ≤ a₁)
    (hpin : ∀ n (τ' : Icc (0 : ℝ) (K n).toHistory.horizon)
      (x : ((K n).toHistory.stageAt τ').Carrier),
      Surgery.Topology.InFixedHamiltonIveyRegion ((K n).toHistory.stageMetric ((K n).toHistory.activeStage τ') τ')
        (a₁ + τ') x)
    (hkappa : ∀ D T : ℝ, 0 < D → 0 < T → ∀ᶠ n in atTop,
      ∀ x ∈ riemannianBallOf
          ((K n).toHistory.stageMetric ((K n).toHistory.activeStage (σ n)) (σ n)) (y n)
          (D / Real.sqrt (R n)),
      ∀ (v : Icc (0 : ℝ) (K n).toHistory.horizon) (hvt : v ≤ σ n), (σ n : ℝ) - T / R n ≤ v →
      ∀ tr : Surgery.Topology.BackwardPointTrace (K n).toHistory ((K n).toHistory.activeStage v)
        ((K n).toHistory.activeStage (σ n)) ((K n).toHistory.activeStage_mono hvt) x,
      ∀ r'' : ℝ, 0 < r'' → r'' ≤ ρnc n →
        (K n).toHistory.isParabolicallyRmControlledBall v
          (tr.point ((K n).toHistory.activeStage v) le_rfl
            ((K n).toHistory.activeStage_mono hvt)) r'' →
        ENNReal.ofReal (κ * r'' ^ 3) ≤
          DifferentialGeometry.Geometry.Measure.ballVolume
            ((K n).toHistory.stageMetric ((K n).toHistory.activeStage v) v)
            (tr.point ((K n).toHistory.activeStage v) le_rfl
              ((K n).toHistory.activeStage_mono hvt)) r'') :
    TopAnchorInputsGuarded β (fun n => (K n).prefixAt (j n).castSucc)
      (fun n => (K n).prefixAt_time_last _) (fun n => (K n).time (j n).succ)
      (fun n => ((K n).toHistory.event (j n)).incoming) (fun n => (K n).event_initial (j n)) t
      yG := by
  have hRlim' : Tendsto (fun n => ((K n).toHistory.event (j n)).incoming.flow.scalar (t n) (yG n))
      atTop atTop := hRlim.congr fun n => hRn n
  have hRt' : Tendsto (fun n => R n * t n) atTop atTop := hRt.congr fun n => by rw [hRn n]
  have hCt : (0 : ℝ) < ((Ctime + Ctg + 1 : ℝ≥0) : ℝ) := by positivity
  have hCtg : (Ctg : ℝ) ≤ ((Ctime + Ctg + 1 : ℝ≥0) : ℝ) := by
    push_cast
    linarith only [Ctime.coe_nonneg, Ctg.coe_nonneg]
  refine topAnchorInputsGuarded_of_pickedBall_atEvent hβ hcan hqcan hpar hscale hθcap hphi hpinch hnot
    hT₀ hRt hRlim' hε hκ (Cq := Cg) (qthr := fun n => Cg * R n) (ρnc := ρnc)
    (Ctime := Ctime + Ctg + 1) (fun n => ⟨mul_pos hCg (hR n), le_of_eq (by rw [hRn n])⟩) ?_
    (pickedBallTopDataGuarded K hgood hjt htj hσ hyG hRn hR hL
      (hgradG_seq K hgood hC2 hC20 hjt htj hσ hyG hRn hR hβ0 hRt' hwin hL hsmall hclock hRr
        ha₁ hpin hCg hCt hCtg)
      (pickedBallKappa_top_seq_of_hkappa hjt htj hσ hyG hRn hR hκ.le hkappa))
    (fun Rad => (hderE_of_slabSel (β := β) (yG := yG) hslabSel Rad).mono
      fun _ h i first hf z hz B v hv hvw hRv =>
        DifferentialGeometry.Analysis.Estimates.le_add_coe_mul_sq (DifferentialGeometry.Analysis.Estimates.le_add_coe_mul_sq (h i first hf z hz B v hv hvw hRv)))
    (fun Rad => (picked_ball_time_deriv_on_guard_eventually (β := β) K hgood hC20 hjt htj hσ hyG hRn hR hβ0 hRt' hwin hL hsmall
      hclock hRr ha₁ hpin hCg hCt hCtg Rad).mono fun _ h x hx v hv hvw hRv hg =>
        DifferentialGeometry.Analysis.Estimates.le_add_coe_mul_sq (DifferentialGeometry.Analysis.Estimates.le_add_coe_mul_sq' (h x hx v hv hvw hRv hg)))
  refine hradii.congr fun n => ?_
  rw [hRn n]

end TopLocal

end DifferentialGeometry.RicciFlow.LongTime
