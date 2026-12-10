module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.CapWindowDichotomy
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.PickedCenterNeighborhoodBounds
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.PickedCenterSelection
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.WindowSeed
import all Mathlib.Geometry.Manifold.LocalDiffeomorph

@[expose] public section

section GuardedPickT1

set_option autoImplicit false

noncomputable section

open Set Filter Function
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Geometry.Metric.Convergence
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
open scoped Manifold NNReal Topology ContDiff ENNReal

namespace DifferentialGeometry.RicciFlow.LongTime
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

open DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood (SpatialCanonicalWitness)

def PickedCenterNeighborhoodGuarded (Dw Dc Tc θ Rn qthr ρ κ ε C1 C2 : ℝ) (Ct Cgrad : ℝ≥0)
    (K : Surgery.Topology.RetainedCoreHistory.{u}) (σ : Icc (0 : ℝ) K.toHistory.horizon)
    (y : (K.toHistory.stageAt σ).Carrier) : Prop :=
  ∀ (j' : Fin K.eventCount) (v : ℝ), K.time j'.castSucc < v → v < K.time j'.succ →
    (σ : ℝ) - Tc / Rn ≤ v → v ≤ σ →
  ∀ x₁ ∈ riemannianBallOf (K.toHistory.stageMetric (K.toHistory.activeStage σ) σ) y
      (Dw / Real.sqrt Rn),
  ∀ (hjσ : j'.castSucc ≤ K.toHistory.activeStage σ)
    (tr : Surgery.Topology.BackwardPointTrace K.toHistory j'.castSucc (K.toHistory.activeStage σ) hjσ x₁),
  ∀ x ∈ riemannianBallOf ((K.toHistory.event j').incoming.flow.metric v)
      (tr.point j'.castSucc le_rfl hjσ) (Dc / Real.sqrt Rn),
    (qthr < (K.toHistory.event j').incoming.flow.scalar v x →
      ∃ W : SpatialCanonicalWitness ((K.toHistory.event j').incoming.flow.metric v)
        ε C1 C2 x, W.capTubeHasNeckChart ε) ∧
    (∀ v' ∈ Ioo (K.time j'.castSucc) v, v - θ / Rn ≤ v' →
      qthr < (K.toHistory.event j').incoming.flow.scalar v' x →
      DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.ScalarBackwardTimeGuard ((K.toHistory.event j').incoming.flow.scalar v) qthr Ct v v' x →
      ∀ ξ : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel x,
        |Evolution.Curvature.scalarDifferential (K.toHistory.event j').incoming.flow v' x ξ| ≤
          Cgrad * (K.toHistory.event j').incoming.flow.scalar v' x *
            Real.sqrt ((K.toHistory.event j').incoming.flow.scalar v' x) *
            Real.sqrt (((K.toHistory.event j').incoming.flow.metric v').inner x ξ ξ)) ∧
    (∀ (τ : Icc (0 : ℝ) K.toHistory.horizon),
      v - θ / Rn ≤ (τ : ℝ) → (τ : ℝ) ≤ v →
      K.time j'.castSucc < τ → (τ : ℝ) < K.time j'.succ →
      DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.ScalarBackwardTimeGuard ((K.toHistory.event j').incoming.flow.scalar v) qthr Ct v τ x →
      ∀ zz : (K.toHistory.stageAt τ).Carrier, HEq zz x →
      ∀ b : ℝ, 0 < b → b ≤ ρ → K.toHistory.isParabolicallyRmControlledBall τ zz b →
        ENNReal.ofReal κ * ENNReal.ofReal b ^ 3 ≤
          riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel (K.toHistory.stageAt τ).Carrier
            (K.toHistory.stageMetric (K.toHistory.activeStage τ) τ)
            (riemannianBallOf (K.toHistory.stageMetric (K.toHistory.activeStage τ) τ) zz b))

theorem PickedCenterNeighborhood.guarded {Dw Dc Tc θ Rn qthr ρ κ ε C1 C2 : ℝ}
    (Ct : ℝ≥0) {Cgrad : ℝ≥0} {K : Surgery.Topology.RetainedCoreHistory.{u}} {σ : Icc (0 : ℝ) K.toHistory.horizon}
    {y : (K.toHistory.stageAt σ).Carrier}
    (h : PickedCenterNeighborhood Dw Dc Tc θ Rn qthr ρ κ ε C1 C2 Cgrad K σ y) :
    PickedCenterNeighborhoodGuarded Dw Dc Tc θ Rn qthr ρ κ ε C1 C2 Ct Cgrad K σ y := by
  intro j' v hv1 hv2 hvT hvσ x₁ hx₁ hjσ tr x hx
  obtain ⟨h1, h2, h3⟩ := h j' v hv1 hv2 hvT hvσ x₁ hx₁ hjσ tr x hx
  exact ⟨h1, fun v' hv' hw hq _ ξ => h2 v' hv' hw hq ξ,
    fun τ t1 t2 t3 t4 _ zz hzz b hb hbρ hc => h3 τ t1 t2 t3 t4 zz hzz b hb hbρ hc⟩

theorem canonical_witness_and_scalar_differential_bound_and_volume_lower_bound_of_pickedCenter_guarded {Dw Dd Rad Tc θ₀ Rn Cg ρ κ ε C1 C2 : ℝ}
    {Ct Cgrad : ℝ≥0}
    {K : Surgery.Topology.RetainedCoreHistory.{u}} {σ : Icc (0 : ℝ) K.toHistory.horizon}
    {y : (K.toHistory.stageAt σ).Carrier} (hθ₀ : 0 ≤ θ₀) (hRn : 0 < Rn)
    (hPC : PickedCenterNeighborhoodGuarded Dw (Dd + Rad) Tc θ₀ Rn (Cg * Rn) ρ κ ε C1 C2 Ct
      Cgrad K σ y)
    (j' : Fin K.eventCount) (v : ℝ) (hv1 : K.time j'.castSucc < v) (hv2 : v < K.time j'.succ)
    (hvT : (σ : ℝ) - Tc / Rn ≤ v) (hvσ : v ≤ σ)
    (x₁ : (K.toHistory.stage (K.toHistory.activeStage σ)).Carrier)
    (hx₁ : x₁ ∈ riemannianBallOf (K.toHistory.stageMetric (K.toHistory.activeStage σ) σ) y
      (Dw / Real.sqrt Rn))
    (hjσ : j'.castSucc ≤ K.toHistory.activeStage σ)
    (tr : Surgery.Topology.BackwardPointTrace K.toHistory j'.castSucc (K.toHistory.activeStage σ) hjσ x₁)
    (w : (K.stage j'.castSucc).Carrier)
    (hzw : riemannianEDistOf ((K.toHistory.event j').incoming.flow.metric v)
      (tr.point j'.castSucc le_rfl hjσ) w < ENNReal.ofReal (Dd / Real.sqrt Rn))
    (hRw : Rn ≤ (K.toHistory.event j').incoming.flow.scalar v w) :
    (∀ x ∈ riemannianBallOf ((K.toHistory.event j').incoming.flow.metric v) w
          (Rad / Real.sqrt ((K.toHistory.event j').incoming.flow.scalar v w)),
      Cg * Rn < (K.toHistory.event j').incoming.flow.scalar v x →
      ∃ W : SpatialCanonicalWitness ((K.toHistory.event j').incoming.flow.metric v)
        ε C1 C2 x, W.capTubeHasNeckChart ε) ∧
    (∀ x ∈ riemannianBallOf ((K.toHistory.event j').incoming.flow.metric v) w
          (Rad / Real.sqrt ((K.toHistory.event j').incoming.flow.scalar v w)),
      ∀ v' ∈ Ioo (K.time j'.castSucc) v,
      v - θ₀ / (K.toHistory.event j').incoming.flow.scalar v w ≤ v' →
      Cg * Rn < (K.toHistory.event j').incoming.flow.scalar v' x →
      DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.ScalarBackwardTimeGuard ((K.toHistory.event j').incoming.flow.scalar v) (Cg * Rn) Ct v v' x →
      ∀ ξ : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel x,
        |Evolution.Curvature.scalarDifferential (K.toHistory.event j').incoming.flow v' x ξ| ≤
          Cgrad * (K.toHistory.event j').incoming.flow.scalar v' x *
            Real.sqrt ((K.toHistory.event j').incoming.flow.scalar v' x) *
            Real.sqrt (((K.toHistory.event j').incoming.flow.metric v').inner x ξ ξ)) ∧
    (∀ (τ : Icc (0 : ℝ) K.toHistory.horizon),
      v - θ₀ / (K.toHistory.event j').incoming.flow.scalar v w ≤ (τ : ℝ) → (τ : ℝ) ≤ v →
      K.time j'.castSucc < τ → (τ : ℝ) < K.time j'.succ →
      ∀ z ∈ riemannianBallOf ((K.toHistory.event j').incoming.flow.metric v) w
            (Rad / Real.sqrt ((K.toHistory.event j').incoming.flow.scalar v w)),
      DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.ScalarBackwardTimeGuard ((K.toHistory.event j').incoming.flow.scalar v) (Cg * Rn) Ct v τ z →
      ∀ zz : (K.toHistory.stageAt τ).Carrier, HEq zz z →
      ∀ b : ℝ, 0 < b → b ≤ ρ → K.toHistory.isParabolicallyRmControlledBall τ zz b →
        ENNReal.ofReal κ * ENNReal.ofReal b ^ 3 ≤
          riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel (K.toHistory.stageAt τ).Carrier
            (K.toHistory.stageMetric (K.toHistory.activeStage τ) τ)
            (riemannianBallOf (K.toHistory.stageMetric (K.toHistory.activeStage τ) τ) zz b)) := by
  have hθq : θ₀ / (K.toHistory.event j').incoming.flow.scalar v w ≤ θ₀ / Rn :=
    div_le_div_of_nonneg_left hθ₀ hRn hRw
  have hsub : ∀ x ∈ riemannianBallOf ((K.toHistory.event j').incoming.flow.metric v) w
      (Rad / Real.sqrt ((K.toHistory.event j').incoming.flow.scalar v w)),
      x ∈ riemannianBallOf ((K.toHistory.event j').incoming.flow.metric v)
        (tr.point j'.castSucc le_rfl hjσ) ((Dd + Rad) / Real.sqrt Rn) := by
    intro x hx
    have hx' : riemannianEDistOf ((K.toHistory.event j').incoming.flow.metric v) w x <
        ENNReal.ofReal (Rad / Real.sqrt ((K.toHistory.event j').incoming.flow.scalar v w)) := hx
    have hRad : 0 < Rad / Real.sqrt ((K.toHistory.event j').incoming.flow.scalar v w) :=
      ENNReal.ofReal_pos.mp (zero_le.trans_lt hx')
    have hRad0 : 0 ≤ Rad := by
      by_contra hneg
      have : Rad / Real.sqrt ((K.toHistory.event j').incoming.flow.scalar v w) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (not_le.mp hneg).le (Real.sqrt_nonneg _)
      linarith
    have hDd : 0 < Dd / Real.sqrt Rn := ENNReal.ofReal_pos.mp (zero_le.trans_lt hzw)
    have hRq : Rad / Real.sqrt ((K.toHistory.event j').incoming.flow.scalar v w) ≤
        Rad / Real.sqrt Rn :=
      div_le_div_of_nonneg_left hRad0 (Real.sqrt_pos.2 hRn) (Real.sqrt_le_sqrt hRw)
    change riemannianEDistOf ((K.toHistory.event j').incoming.flow.metric v)
      (tr.point j'.castSucc le_rfl hjσ) x < ENNReal.ofReal ((Dd + Rad) / Real.sqrt Rn)
    calc riemannianEDistOf ((K.toHistory.event j').incoming.flow.metric v)
          (tr.point j'.castSucc le_rfl hjσ) x
        ≤ riemannianEDistOf ((K.toHistory.event j').incoming.flow.metric v)
            (tr.point j'.castSucc le_rfl hjσ) w +
          riemannianEDistOf ((K.toHistory.event j').incoming.flow.metric v) w x :=
          riemannianEDistOf_triangle _ _ _ _
      _ < ENNReal.ofReal (Dd / Real.sqrt Rn) + ENNReal.ofReal (Rad / Real.sqrt Rn) :=
          ENNReal.add_lt_add hzw (hx'.trans_le (ENNReal.ofReal_le_ofReal hRq))
      _ = ENNReal.ofReal ((Dd + Rad) / Real.sqrt Rn) := by
          rw [← ENNReal.ofReal_add hDd.le (hRad.le.trans hRq), add_div]
  refine ⟨fun x hx hC => (hPC j' v hv1 hv2 hvT hvσ x₁ hx₁ hjσ tr x (hsub x hx)).1 hC,
    fun x hx v' hv' hθ' hC hg =>
      (hPC j' v hv1 hv2 hvT hvσ x₁ hx₁ hjσ tr x (hsub x hx)).2.1 v' hv' (by linarith) hC hg,
    fun τ hτ1 hτ2 hτ3 hτ4 z hz hg zz hzz b hb hbρ hctl =>
      (hPC j' v hv1 hv2 hvT hvσ x₁ hx₁ hjσ tr z (hsub z hz)).2.2 τ (by linarith) hτ2 hτ3 hτ4 hg
        zz hzz b hb hbρ hctl⟩

theorem _root_.DifferentialGeometry.RicciFlow.EventData.ObservedHistory.slice_scalar_bound_lateHamiltonIvey_core_pickedCenter_guarded
    {θ₀ : ℝ} (hθ₀ : 0 < θ₀) (hθ₀2 : θ₀ ≤ 1 / 2)
    {ε : ℝ} (hεle : ε ≤ Surgery.Topology.coneAccuracy) {κ C1 C2 : ℝ} (hκ : 0 < κ) {Ctime Cgrad : ℝ≥0}
    {phi : ℝ → ℝ} (hphi : DifferentialGeometry.Analysis.AdmissiblePinchingFunction phi)
    {Cg : ℝ} (hCg : 1 ≤ Cg) {η₃ Lc : ℝ}
    (hη₃ : 0 < η₃) (hLc : 0 < Lc)
    {K : ℕ → Surgery.Topology.RetainedCoreHistory.{u}} {j : ∀ n, Fin (K n).eventCount} {t : ℕ → ℝ}
    (htj : ∀ n, t n < (K n).time (j n).succ)
    {Q T₀ : ℕ → ℝ} {p pF : ℕ → Surgery.Topology.CutoffParameters}
    {recordsK : ∀ n (i : Fin (K n).eventCount), T₀ n ≤ (K n).time i.succ →
      Surgery.Topology.GeometricCutoffRecord (K n).toHistory i (p n)}
    (recordsF : ∀ n i, Surgery.Topology.GeometricCutoffRecord (K n).toHistory i (pF n))
    {a₀ : ℕ → ℝ}
    (hHI : ∀ n x, Surgery.Topology.InFixedHamiltonIveyRegion ((K n).initialMetric 0) (a₀ n) x ∧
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
    (seedTrace : ∀ n, Surgery.Topology.BackwardPointTrace (K n).toHistory ((K n).toHistory.activeStage (aSeed n))
      ((K n).toHistory.activeStage (Tn n)) ((K n).toHistory.activeStage_mono (haT n)) (pT n))
    (L : ℕ → ℝ) (hL : Tendsto L atTop atTop)
    (hwin : ∀ T : ℝ, 0 < T → ∀ᶠ n in atTop, (aSeed n : ℝ) ≤ σ n - T / R n)
    (ρV : ℕ → ℝ) (hρV : Tendsto (fun n => ρV n * Real.sqrt (R n)) atTop atTop)
 :
    ∀ A Dd : ℝ, 1 ≤ A → 0 < Dd → ∃ QB Dcap D₂ Rad : ℝ, 0 ≤ QB ∧
      Dcap + 1 + (2 * Dd * Lc * Real.sqrt (2 * A) + 1) ≤ D₂ ∧
      ∀ l : Filter ℕ, l ≤ atTop → ∀ σ₁ σ₂ : ℝ, σ₁ ≤ σ₂ → σ₂ < 0 → ∀ Dw : ℝ, 0 < Dw →
      (∀ᶠ n in l,
      ∀ x ∈ riemannianBallOf ((K n).toHistory.stageMetric ((K n).toHistory.activeStage (σ n))
          (σ n)) (y n)
          (Dw / Real.sqrt (R n)),
      ∀ (v : Icc (0 : ℝ) (K n).toHistory.horizon) (hav : aSeed n ≤ v) (hvs : v ≤ σ n),
        (σ n : ℝ) + σ₁ / R n ≤ v →
      ∀ tr : Surgery.Topology.BackwardPointTrace (K n).toHistory ((K n).toHistory.activeStage v)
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
            ENNReal.ofReal (L n / 4 / Real.sqrt (R n))) →
      (∀ᶠ n in l, PickedCenterNeighborhoodGuarded Dw (Dd + Rad) (-σ₁) θ₀ (R n) (Cg * R n)
        (ρV n) κ ε C1 C2 Ctime Cgrad (K n) (σ n) (y n)) →
      ∀ᶠ n in l,
      ∀ x₁ ∈ riemannianBallOf ((K n).toHistory.stageMetric ((K n).toHistory.activeStage (σ n))
          (σ n)) (y n)
          (Dw / Real.sqrt (R n)),
      ∀ (v : Icc (0 : ℝ) (K n).toHistory.horizon) (hvt : v ≤ σ n), (σ n : ℝ) + σ₁ / R n ≤ v →
        (v : ℝ) ≤ σ n + σ₂ / R n → (K n).toHistory.time ((K n).toHistory.activeStage v) < v →
      ∀ tr₁ : Surgery.Topology.BackwardPointTrace (K n).toHistory ((K n).toHistory.activeStage v)
          ((K n).toHistory.activeStage (σ n))
          ((K n).toHistory.activeStage_mono hvt) x₁,
        metricScalarAt ((K n).toHistory.stageMetric ((K n).toHistory.activeStage v) v)
          (tr₁.point ((K n).toHistory.activeStage v) le_rfl ((K n).toHistory.activeStage_mono hvt))
              ≤ A * R n →
        ∃ CWP : ((K n).toHistory.stage ((K n).toHistory.activeStage v)).Carrier → Prop,
          (∀ w, riemannianEDistOf ((K n).toHistory.stageMetric ((K n).toHistory.activeStage v) v)
              (tr₁.point ((K n).toHistory.activeStage v) le_rfl
                  ((K n).toHistory.activeStage_mono hvt)) w <
              ENNReal.ofReal (Dd / Real.sqrt (R n)) → ¬ CWP w →
            R n ≤ metricScalarAt ((K n).toHistory.stageMetric ((K n).toHistory.activeStage v) v)
                w → ∀ x,
            riemannianEDistOf ((K n).toHistory.stageMetric ((K n).toHistory.activeStage v) v) w x <
              ENNReal.ofReal ((2 * Dd * Real.sqrt A + 1) /
                Real.sqrt (metricScalarAt ((K n).toHistory.stageMetric
                    ((K n).toHistory.activeStage v) v) w)) →
            metricScalarAt ((K n).toHistory.stageMetric ((K n).toHistory.activeStage v) v) x ≤
              QB * metricScalarAt ((K n).toHistory.stageMetric ((K n).toHistory.activeStage v) v)
                  w) ∧
          (∀ w, riemannianEDistOf ((K n).toHistory.stageMetric ((K n).toHistory.activeStage v) v)
              (tr₁.point ((K n).toHistory.activeStage v) le_rfl
                  ((K n).toHistory.activeStage_mono hvt)) w <
              ENNReal.ofReal (Dd / Real.sqrt (R n)) → CWP w →
            ∃ (Ξ : DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow D₂ → ((K n).toHistory.stage
                ((K n).toHistory.activeStage v)).Carrier)
              (hΞ : IsLocalDiffeomorph DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ Ξ) (z₀ : DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow D₂),
              Injective Ξ ∧ Ξ z₀ = w ∧ ‖z₀.val‖ < Dcap + 1 ∧
              ∃ (lam : ℝ) (hlam : 0 < lam) (Q : StandardSolution) (τw : ℝ),
                τw ∈ Icc (0 : ℝ) (1 / 2) ∧
                ∀ (u : DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow D₂) (m : ℕ), m ≤ 2 →
                  metricDerivNorm m (localPullMetric (scaleMetric lam hlam
                      ((K n).toHistory.stageMetric ((K n).toHistory.activeStage v) v)) Ξ hΞ)
                    ((Q.val.metric τw).restrictOpen (DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow D₂))
                    (DifferentialGeometry.Geometry.Neck.metric.restrictOpen (DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow D₂)) u < η₃) := by
  intro A Dd hA hDd
  obtain ⟨QB, Dcap, D₂, Rad, hQB, hD₂, hcore⟩ :=
    EventData.ObservedHistory.slice_scalar_dichotomy_of_guardedKappaScalarWindow (C1 := C1) (C2 := C2) (Cgrad := Cgrad)
      (kswGuarded hθ₀ hθ₀2) hεle hκ hphi hCg hη₃ hLc htj recordsF hHI hcanK hδF hacc hrad hord
      hscaleK hbirthA hpinchK0 hslabK (fun n => (K n).toHistory) rfl σ y R hσ hRpos hqR hT₀ Tn
      aSeed haT hsT has pT seedTrace L hL hwin ρV hρV A Dd hA hDd
  refine ⟨QB, Dcap, D₂, Rad, hQB, hD₂, fun l hl σ₁ σ₂ h12 hσ₂ Dw hDw hdl hPC => ?_⟩
  refine hcore l hl σ₁ σ₂ h12 hσ₂ Dw hDw hdl ?_
  filter_upwards [hPC] with n hn
  intro j' v hv1 hv2 hvσ1 hvσ2 x₁ hx₁ hjσ tr _ _ w _ hzw hRw
  have hσ2R : σ₂ / R n < 0 := div_neg_of_neg_of_pos hσ₂ (hRpos n)
  have hvT : (σ n : ℝ) - -σ₁ / R n ≤ v := by
    rw [neg_div, sub_neg_eq_add]
    exact hvσ1
  exact canonical_witness_and_scalar_differential_bound_and_volume_lower_bound_of_pickedCenter_guarded hθ₀.le (hRpos n) hn j' v hv1 hv2 hvT (by linarith) x₁ hx₁
    hjσ tr w hzw hRw

end DifferentialGeometry.RicciFlow.LongTime

end

end GuardedPickT1

open DifferentialGeometry.Geometry.Metric.Convergence

set_option autoImplicit false

noncomputable section

open Set Filter Function
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
open scoped Manifold NNReal Topology ContDiff ENNReal

namespace DifferentialGeometry.RicciFlow.LongTime
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

open DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood (SpatialCanonicalWitness)

section GuardedPickSel

variable {K : ℕ → Surgery.Topology.RetainedCoreHistory.{u}}
  {Tn aSeed σ : ∀ n, Icc (0 : ℝ) (K n).toHistory.horizon}
  {haT : ∀ n, aSeed n ≤ Tn n} {hsT : ∀ n, σ n ≤ Tn n} {has : ∀ n, aSeed n ≤ σ n}
  {pT : ∀ n, ((K n).toHistory.stageAt (Tn n)).Carrier}
  {seedTrace : ∀ n, Surgery.Topology.BackwardPointTrace (K n).toHistory ((K n).toHistory.activeStage (aSeed n))
    ((K n).toHistory.activeStage (Tn n)) ((K n).toHistory.activeStage_mono (haT n)) (pT n)}
  {y : ∀ n, ((K n).toHistory.stageAt (σ n)).Carrier} {R L : ℕ → ℝ} {eps C1 C2 : ℝ}
  {Ctime : ℝ≥0} {Cg : ℝ}

theorem pickedCenterFootprintGuarded
    (hgood : EventData.ObservedHistory.HgoodCg Cg (fun n => (K n).toHistory) Tn aSeed σ haT hsT has pT
      seedTrace y R L eps C1 C2 Ctime)
    (n : ℕ) {Dw Dc Tc θw Λ Cw Lc A r qthr : ℝ} {Ct : ℝ≥0} (hRn : 0 < R n) (hDc : 0 ≤ Dc)
    (hC20 : 0 ≤ C2) {a₀ : ℝ} (ha₀ : 0 ≤ a₀)
    (hpin : ∀ (τ' : Icc (0 : ℝ) (K n).toHistory.horizon)
      (x : ((K n).toHistory.stageAt τ').Carrier),
      Surgery.Topology.InFixedHamiltonIveyRegion ((K n).toHistory.stageMetric ((K n).toHistory.activeStage τ') τ')
        (a₀ + τ') x)
    (hsmall : DifferentialGeometry.RicciFlow.LongTime.hasSmallParabolicCurvature (K n).toHistory (Tn n) (pT n) r)
    (hclock : (aSeed n : ℝ) = (Tn n : ℝ) - r ^ 2)
    (hθw : 0 ≤ θw) (hDcL : L n / 4 + Dc ≤ Lc / 2) (hTLw : Tc + θw ≤ L n ^ 2)
    (haSw : (aSeed n : ℝ) ≤ (σ n : ℝ) - (Tc + θw) / R n)
    (hlatew : 1 ≤ R n * ((σ n : ℝ) - (Tc + θw) / R n))
    (hΛ : 0 < Λ) (hCgΛ : Cg ≤ Λ) (hΛq : Λ * R n ≤ qthr)
    (hbud : (Ctime : ℝ) * Λ * θw ≤ 1 / 2) (hθ2 : 1 ≤ 2 * (Ctime : ℝ) * Λ * θw)
    (hC1 : 1 ≤ Cw) (hΛC : 6 * Λ ≤ Cw) (hρC : 2 * Λ ≤ localPropagationRadius C2 ^ 2 * Cw)
    (hRr : 2500 * max 1 (2 * Real.sqrt 3 * (Cw / 2 + max Cw (2 * Real.exp 4))) ≤ R n * r ^ 2)
    (hLw : 2 + 16 * Real.sqrt (max 1 (2 * Real.sqrt 3 * (Cw / 2 + max Cw (2 * Real.exp 4)))) * θw ≤
      Lc)
    (hρL : Lc + 2 * (localPropagationRadius C2 / Real.sqrt (2 * Λ)) ≤ L n)
    (hCt : (Ctime : ℝ) ≤ Ct)
    (hdl : ∀ x ∈ riemannianBallOf ((K n).toHistory.stageMetric ((K n).toHistory.activeStage (σ n))
          (σ n)) (y n) (Dw / Real.sqrt (R n)),
        ∀ (v : Icc (0 : ℝ) (K n).toHistory.horizon) (hav : aSeed n ≤ v) (hvs : v ≤ σ n),
          (σ n : ℝ) - Tc / R n ≤ v →
        ∀ tr : Surgery.Topology.BackwardPointTrace (K n).toHistory ((K n).toHistory.activeStage v)
            ((K n).toHistory.activeStage (σ n)) ((K n).toHistory.activeStage_mono hvs) x,
          riemannianEDistOf ((K n).toHistory.stageMetric ((K n).toHistory.activeStage v) v)
              ((seedTrace n).point ((K n).toHistory.activeStage v)
                  ((K n).toHistory.activeStage_mono hav)
                ((K n).toHistory.activeStage_mono (hvs.trans (hsT n))))
              (tr.point ((K n).toHistory.activeStage v) le_rfl
                  ((K n).toHistory.activeStage_mono hvs)) ≤
            riemannianEDistOf ((K n).toHistory.stageMetric ((K n).toHistory.activeStage (σ n))
                (σ n))
              ((seedTrace n).point ((K n).toHistory.activeStage (σ n))
                ((K n).toHistory.activeStage_mono (has n))
                ((K n).toHistory.activeStage_mono (hsT n))) (y n) +
              ENNReal.ofReal (L n / 4 / Real.sqrt (R n)))
    (haS : (aSeed n : ℝ) ≤ (σ n : ℝ) - Tc / R n)
    (O : ∀ j' : Fin (K n).eventCount, ((K n).stage j'.castSucc).Carrier)
    (hO : ∀ (j' : Fin (K n).eventCount)
      (h1 : (K n).toHistory.activeStage (aSeed n) ≤ j'.castSucc)
      (h2 : j'.castSucc ≤ (K n).toHistory.activeStage (Tn n)),
      O j' = (seedTrace n).point j'.castSucc h1 h2)
    (hdσ : riemannianEDistOf ((K n).toHistory.stageMetric ((K n).toHistory.activeStage (σ n))
          (σ n))
        ((seedTrace n).point ((K n).toHistory.activeStage (σ n))
          ((K n).toHistory.activeStage_mono (has n))
          ((K n).toHistory.activeStage_mono (hsT n))) (y n) +
      ENNReal.ofReal ((L n + 1) / Real.sqrt (R n)) ≤ ENNReal.ofReal (A * r))
    (j' : Fin (K n).eventCount) (v : ℝ) (hv1 : (K n).time j'.castSucc < v)
    (hv2 : v < (K n).time j'.succ) (hvT : (σ n : ℝ) - Tc / R n ≤ v) (hvσ : v ≤ σ n)
    (x₁ : ((K n).toHistory.stage ((K n).toHistory.activeStage (σ n))).Carrier)
    (hx₁ : x₁ ∈ riemannianBallOf ((K n).toHistory.stageMetric ((K n).toHistory.activeStage (σ n))
      (σ n)) (y n) (Dw / Real.sqrt (R n)))
    (hjσ : j'.castSucc ≤ (K n).toHistory.activeStage (σ n))
    (tr : Surgery.Topology.BackwardPointTrace (K n).toHistory j'.castSucc ((K n).toHistory.activeStage (σ n)) hjσ
      x₁)
    (x : ((K n).stage j'.castSucc).Carrier)
    (hx : x ∈ riemannianBallOf (((K n).toHistory.event j').incoming.flow.metric v)
      (tr.point j'.castSucc le_rfl hjσ) (Dc / Real.sqrt (R n)))
    (h1 : (K n).toHistory.activeStage (aSeed n) ≤ j'.castSucc)
    (h2 : j'.castSucc ≤ (K n).toHistory.activeStage (Tn n))
    (τ : ℝ) (hτ1 : (K n).time j'.castSucc < τ) (hτ2 : τ ≤ v)
    (hg : DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.ScalarBackwardTimeGuard (((K n).toHistory.event j').incoming.flow.scalar v) qthr Ct v τ x) :
    riemannianEDistOf (((K n).toHistory.event j').incoming.flow.metric τ)
        ((seedTrace n).point j'.castSucc h1 h2) x < ENNReal.ofReal (A * r) := by
  have hs : 0 < Real.sqrt (R n) := Real.sqrt_pos.2 hRn
  have hlp : 0 ≤ 2 * (localPropagationRadius C2 / Real.sqrt (2 * Λ)) := by
    have := localPropagationRadius_pos hC20
    positivity
  have hL0 : 0 ≤ L n := by linarith
  have hfin : riemannianEDistOf ((K n).toHistory.stageMetric ((K n).toHistory.activeStage (σ n))
          (σ n))
        ((seedTrace n).point ((K n).toHistory.activeStage (σ n))
          ((K n).toHistory.activeStage_mono (has n))
          ((K n).toHistory.activeStage_mono (hsT n))) (y n) ≠ ⊤ := by
    intro hT
    rw [hT, top_add] at hdσ
    exact ENNReal.ofReal_ne_top (top_le_iff.mp hdσ)
  rcases eq_or_lt_of_le hτ2 with hτv | hτv
  · rw [hτv]
    have hsl := seed_dist_slice_le (haT := haT) (hsT := hsT) (has := has) n hRn hL0 hDc hdl haS
      j' v hv1 hv2 hvT hvσ x₁ hx₁ hjσ tr x hx h1 h2
    refine lt_of_le_of_lt hsl (lt_of_lt_of_le ?_ hdσ)
    refine ENNReal.add_lt_add_left hfin ((ENNReal.ofReal_lt_ofReal_iff (div_pos ?_ hs)).2 ?_)
    · linarith
    · exact div_lt_div_of_pos_right (by linarith) hs
  · have hq0 : 0 < qthr := lt_of_lt_of_le (mul_pos hΛ hRn) hΛq
    have hΛΛ : Λ * (((K n).toHistory.event j').incoming.flow.scalar v x / Λ) =
        ((K n).toHistory.event j').incoming.flow.scalar v x := by
      field_simp
    have hΛM : Λ * max (R n) (((K n).toHistory.event j').incoming.flow.scalar v x / Λ) ≤
        max (((K n).toHistory.event j').incoming.flow.scalar v x) qthr := by
      rw [mul_max_of_nonneg _ _ hΛ.le, hΛΛ]
      exact max_le (hΛq.trans (le_max_right _ _)) (le_max_left _ _)
    have hCt0 : 0 < (Ctime : ℝ) := by
      rcases (Ctime.coe_nonneg).lt_or_eq with h | h
      · exact h
      · rw [← h] at hθ2
        norm_num at hθ2
    have hCt1 : 0 < (Ct : ℝ) := lt_of_lt_of_le hCt0 hCt
    have hd0 : 0 ≤ v - τ := by linarith
    unfold DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.ScalarBackwardTimeGuard at hg
    have hguard : 2 * (Ct : ℝ) * Λ *
        max (R n) (((K n).toHistory.event j').incoming.flow.scalar v x / Λ) * (v - τ) ≤ 1 := by
      calc
        2 * (Ct : ℝ) * Λ * max (R n)
            (((K n).toHistory.event j').incoming.flow.scalar v x / Λ) * (v - τ) =
            (2 * (Ct : ℝ) * (Λ * max (R n)
              (((K n).toHistory.event j').incoming.flow.scalar v x / Λ))) * (v - τ) := by ring
        _ ≤ (2 * (Ct : ℝ) *
            max (((K n).toHistory.event j').incoming.flow.scalar v x) qthr) * (v - τ) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hΛM (by positivity : (0 : ℝ) ≤ 2 * (Ct : ℝ))) hd0
        _ = 2 * (Ct : ℝ) *
            max (((K n).toHistory.event j').incoming.flow.scalar v x) qthr * (v - τ) := by ring
        _ ≤ 1 := hg
    have hbudCt : 1 ≤ 2 * (Ct : ℝ) * Λ * θw := by
      have h1 : 2 * (Ctime : ℝ) * Λ * θw ≤ 2 * (Ct : ℝ) * Λ * θw := by
        nlinarith [hCt, hΛ.le, hθw]
      exact hθ2.trans h1
    have hwin : v - θw / max (R n) (((K n).toHistory.event j').incoming.flow.scalar v x / Λ) ≤
        τ :=
      DifferentialGeometry.Analysis.Calculus.sub_div_max_le_of_two_mul_mul_max_mul_sub_le_one
        (a := R n) (b := ((K n).toHistory.event j').incoming.flow.scalar v x) (Λ := Λ)
        (C := (Ct : ℝ)) (θ := θw) (t := v) (τ := τ) hRn hΛ hCt1 hguard hbudCt
    have hf := pickedCenterFootprint_twoScale hC20 (K n) (haT n) (hsT n) (has n) hsmall
      hclock (seedTrace n) ha₀ hpin (y n) hRn (hgood n) hDc hθw hDcL hTLw haSw hlatew hΛ hCgΛ
      hbud hC1 hΛC hρC hRr hLw hρL hdl O hO hdσ j' v hv1 hv2 hvT hvσ x₁ hx₁ hjσ tr x hx τ
      ⟨hτ1, hτv⟩ hwin
    rw [hO j' h1 h2] at hf
    exact hf

theorem pickedCenterKappaGuarded_of_fresh (n : ℕ) {Dw Dc Tc θ ρ κ A r Tκ qthr : ℝ}
    {Ct : ℝ≥0}
    {nr : ℝ → ℝ} (hRn : 0 < R n) (hDc : 0 ≤ Dc)
    (hdσ : riemannianEDistOf ((K n).toHistory.stageMetric ((K n).toHistory.activeStage (σ n))
          (σ n))
        ((seedTrace n).point ((K n).toHistory.activeStage (σ n))
          ((K n).toHistory.activeStage_mono (has n))
          ((K n).toHistory.activeStage_mono (hsT n))) (y n) +
      ENNReal.ofReal ((L n + 1) / Real.sqrt (R n)) ≤ ENNReal.ofReal (A * r))
    (hdl : ∀ x ∈ riemannianBallOf ((K n).toHistory.stageMetric ((K n).toHistory.activeStage (σ n))
          (σ n)) (y n) (Dw / Real.sqrt (R n)),
        ∀ (v : Icc (0 : ℝ) (K n).toHistory.horizon) (hav : aSeed n ≤ v) (hvs : v ≤ σ n),
          (σ n : ℝ) - Tc / R n ≤ v →
        ∀ tr : Surgery.Topology.BackwardPointTrace (K n).toHistory ((K n).toHistory.activeStage v)
            ((K n).toHistory.activeStage (σ n)) ((K n).toHistory.activeStage_mono hvs) x,
          riemannianEDistOf ((K n).toHistory.stageMetric ((K n).toHistory.activeStage v) v)
              ((seedTrace n).point ((K n).toHistory.activeStage v)
                  ((K n).toHistory.activeStage_mono hav)
                ((K n).toHistory.activeStage_mono (hvs.trans (hsT n))))
              (tr.point ((K n).toHistory.activeStage v) le_rfl
                  ((K n).toHistory.activeStage_mono hvs)) ≤
            riemannianEDistOf ((K n).toHistory.stageMetric ((K n).toHistory.activeStage (σ n))
                (σ n))
              ((seedTrace n).point ((K n).toHistory.activeStage (σ n))
                ((K n).toHistory.activeStage_mono (has n))
                ((K n).toHistory.activeStage_mono (hsT n))) (y n) +
              ENNReal.ofReal (L n / 4 / Real.sqrt (R n)))
    (haS : (aSeed n : ℝ) ≤ (σ n : ℝ) - Tc / R n)
    (hgood : EventData.ObservedHistory.HgoodCg Cg (fun n => (K n).toHistory) Tn aSeed σ haT hsT has pT
      seedTrace y R L eps C1 C2 Ctime)
    (hC20 : 0 ≤ C2) {a₀ : ℝ} (ha₀ : 0 ≤ a₀)
    (hpin : ∀ (τ' : Icc (0 : ℝ) (K n).toHistory.horizon)
      (x : ((K n).toHistory.stageAt τ').Carrier),
      Surgery.Topology.InFixedHamiltonIveyRegion ((K n).toHistory.stageMetric ((K n).toHistory.activeStage τ') τ')
        (a₀ + τ') x)
    {Lc θw Λ Cw : ℝ} (hθw : 0 ≤ θw) (hDcL : L n / 4 + Dc ≤ Lc / 2) (hTLw : Tc + θw ≤ L n ^ 2)
    (haSw : (aSeed n : ℝ) ≤ (σ n : ℝ) - (Tc + θw) / R n)
    (hlatew : 1 ≤ R n * ((σ n : ℝ) - (Tc + θw) / R n))
    (hΛ : 0 < Λ) (hCgΛ : Cg ≤ Λ) (hΛq : Λ * R n ≤ qthr)
    (hbud : (Ctime : ℝ) * Λ * θw ≤ 1 / 2) (hθ2 : 1 ≤ 2 * (Ctime : ℝ) * Λ * θw)
    (hC1 : 1 ≤ Cw) (hΛC : 6 * Λ ≤ Cw) (hρC : 2 * Λ ≤ localPropagationRadius C2 ^ 2 * Cw)
    (hRr : 2500 * max 1 (2 * Real.sqrt 3 * (Cw / 2 + max Cw (2 * Real.exp 4))) ≤ R n * r ^ 2)
    (hLw : 2 + 16 * Real.sqrt (max 1 (2 * Real.sqrt 3 * (Cw / 2 + max Cw (2 * Real.exp 4)))) * θw ≤
      Lc)
    (hρL : Lc + 2 * (localPropagationRadius C2 / Real.sqrt (2 * Λ)) ≤ L n)
    (hCt : (Ctime : ℝ) ≤ Ct)
    (O : ∀ j' : Fin (K n).eventCount, ((K n).stage j'.castSucc).Carrier)
    (hO : ∀ (j' : Fin (K n).eventCount)
      (h1 : (K n).toHistory.activeStage (aSeed n) ≤ j'.castSucc)
      (h2 : j'.castSucc ≤ (K n).toHistory.activeStage (Tn n)),
      O j' = (seedTrace n).point j'.castSucc h1 h2)
    (hW : PickedBallKappaSeed.KappaSeedWindowFwd nr A κ Tκ (K n).toHistory) (hTκ : Tκ ≤ (Tn n : ℝ))
    (htime : 2 * r ^ 2 < (Tn n : ℝ))
    (hsmall : DifferentialGeometry.RicciFlow.LongTime.hasSmallParabolicCurvature (K n).toHistory (Tn n) (pT n) r)
    (hvol : ENNReal.ofReal (A⁻¹ * r ^ 3) ≤ DifferentialGeometry.Geometry.Measure.ballVolume ((K n).toHistory.stageMetric
      ((K n).toHistory.activeStage (Tn n)) (Tn n)) (pT n) r)
    (hnr : ∀ w : ℝ, (Tn n : ℝ) - r ^ 2 / 2 ≤ w → w ≤ (Tn n : ℝ) → nr w ≤ r)
    (hclock : (aSeed n : ℝ) = (Tn n : ℝ) - r ^ 2)
    (hwinF : (Tn n : ℝ) - r ^ 2 / 2 ≤ (σ n : ℝ) - (Tc + θ) / R n)
    (hρ : ρ < r / 100) (hκ : 0 ≤ κ)
    (j' : Fin (K n).eventCount) (v : ℝ) (hv1 : (K n).time j'.castSucc < v)
    (hv2 : v < (K n).time j'.succ) (hvT : (σ n : ℝ) - Tc / R n ≤ v) (hvσ : v ≤ σ n)
    (x₁ : ((K n).toHistory.stage ((K n).toHistory.activeStage (σ n))).Carrier)
    (hx₁ : x₁ ∈ riemannianBallOf ((K n).toHistory.stageMetric ((K n).toHistory.activeStage (σ n))
      (σ n)) (y n) (Dw / Real.sqrt (R n)))
    (hjσ : j'.castSucc ≤ (K n).toHistory.activeStage (σ n))
    (tr : Surgery.Topology.BackwardPointTrace (K n).toHistory j'.castSucc ((K n).toHistory.activeStage (σ n)) hjσ
      x₁)
    (x : ((K n).stage j'.castSucc).Carrier)
    (hx : x ∈ riemannianBallOf (((K n).toHistory.event j').incoming.flow.metric v)
      (tr.point j'.castSucc le_rfl hjσ) (Dc / Real.sqrt (R n)))
    (h1 : (K n).toHistory.activeStage (aSeed n) ≤ j'.castSucc)
    (h2 : j'.castSucc ≤ (K n).toHistory.activeStage (Tn n)) :
    ∀ (τ : Icc (0 : ℝ) (K n).toHistory.horizon),
      v - θ / R n ≤ (τ : ℝ) → (τ : ℝ) ≤ v →
      (K n).time j'.castSucc < τ → (τ : ℝ) < (K n).time j'.succ →
      DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.ScalarBackwardTimeGuard (((K n).toHistory.event j').incoming.flow.scalar v) qthr Ct v τ x →
      ∀ zz : ((K n).toHistory.stageAt τ).Carrier, HEq zz x →
      ∀ b : ℝ, 0 < b → b ≤ ρ → (K n).toHistory.isParabolicallyRmControlledBall τ zz b →
        ENNReal.ofReal κ * ENNReal.ofReal b ^ 3 ≤
          riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel ((K n).toHistory.stageAt τ).Carrier
            ((K n).toHistory.stageMetric ((K n).toHistory.activeStage τ) τ)
            (riemannianBallOf ((K n).toHistory.stageMetric ((K n).toHistory.activeStage τ) τ)
              zz b) := by
  intro τ hτ1 hτ2 hτ3 hτ4 hg zz hzz b hb hbρ hball
  have hr2 := sq_nonneg r
  have hθR : (Tc + θ) / R n = Tc / R n + θ / R n := add_div _ _ _
  have hσT : (σ n : ℝ) ≤ (Tn n : ℝ) := hsT n
  have hav : aSeed n ≤ τ := by
    change (aSeed n : ℝ) ≤ (τ : ℝ)
    linarith
  have hvt : τ ≤ Tn n := by
    change (τ : ℝ) ≤ (Tn n : ℝ)
    linarith
  have hact := (K n).activeStage_eq_castSucc j' τ hτ3 hτ4
  have key : ∀ (k : Fin ((K n).toHistory.eventCount + 1))
      (_hk : (K n).toHistory.activeStage τ = k)
      (h1' : (K n).toHistory.activeStage (aSeed n) ≤ k)
      (h2' : k ≤ (K n).toHistory.activeStage (Tn n))
      (z' : ((K n).toHistory.stage k).Carrier), HEq zz z' →
      riemannianEDistOf ((K n).toHistory.stageMetric k τ) ((seedTrace n).point k h1' h2') z' <
        ENNReal.ofReal (A * r) →
      zz ∈ riemannianBallOf ((K n).toHistory.stageMetric ((K n).toHistory.activeStage τ) τ)
        ((seedTrace n).point ((K n).toHistory.activeStage τ)
          ((K n).toHistory.activeStage_mono hav) ((K n).toHistory.activeStage_mono hvt))
        (A * r) := by
    intro k hk
    subst hk
    intro h1' h2' z' hzz' hd'
    rw [eq_of_heq hzz']
    exact hd'
  have hd' : riemannianEDistOf ((K n).toHistory.stageMetric j'.castSucc τ)
      ((seedTrace n).point j'.castSucc h1 h2) x < ENNReal.ofReal (A * r) := by
    rw [EventData.ObservedHistory.stageMetric_castSucc_apply]
    exact pickedCenterFootprintGuarded hgood n hRn hDc hC20 ha₀ hpin hsmall hclock hθw hDcL
      hTLw haSw hlatew hΛ hCgΛ hΛq hbud hθ2 hC1 hΛC hρC hRr hLw hρL hCt hdl haS O hO hdσ j' v
      hv1 hv2
      hvT hvσ x₁ hx₁ hjσ tr x hx h1 h2 τ hτ3 hτ2 hg
  have hx' := key j'.castSucc hact h1 h2 x hzz hd'
  have h := hW (Tn n) (pT n) r hTκ htime hsmall hvol hnr (aSeed n) (haT n) hclock (seedTrace n)
    τ hav hvt (by linarith) zz hx' b hb.le (by linarith) hball
  rw [ENNReal.ofReal_mul hκ, ENNReal.ofReal_pow hb.le] at h
  exact h

theorem pickedCenterNeighborhoodGuarded_of_hgood_fresh
    (hgood : EventData.ObservedHistory.HgoodCg Cg (fun n => (K n).toHistory) Tn aSeed σ haT hsT has pT
      seedTrace y R L eps C1 C2 Ctime)
    (n : ℕ) {Dw Dc Tc θ qthr ρ κ ℓ A r Tκ : ℝ} {nr : ℝ → ℝ} {Ct Cgrad : ℝ≥0}
    (hRn : 0 < R n) (hDc : 0 ≤ Dc) (hθ : 0 ≤ θ) (hℓ : 0 < ℓ)
    (hLR : 4 * (Dc + 8 * θ / (ℓ * Real.sqrt (R n))) ≤ 3 * L n)
    (hTL : Tc + θ ≤ L n ^ 2) (haS : (aSeed n : ℝ) ≤ (σ n : ℝ) - (Tc + θ) / R n)
    (hq : Cg * R n ≤ qthr) (hC2 : C2 ≤ (Cgrad : ℝ))
    (hdl : ∀ x ∈ riemannianBallOf ((K n).toHistory.stageMetric ((K n).toHistory.activeStage (σ n))
          (σ n)) (y n) (Dw / Real.sqrt (R n)),
        ∀ (v : Icc (0 : ℝ) (K n).toHistory.horizon) (hav : aSeed n ≤ v) (hvs : v ≤ σ n),
          (σ n : ℝ) - Tc / R n ≤ v →
        ∀ tr : Surgery.Topology.BackwardPointTrace (K n).toHistory ((K n).toHistory.activeStage v)
            ((K n).toHistory.activeStage (σ n)) ((K n).toHistory.activeStage_mono hvs) x,
          riemannianEDistOf ((K n).toHistory.stageMetric ((K n).toHistory.activeStage v) v)
              ((seedTrace n).point ((K n).toHistory.activeStage v)
                  ((K n).toHistory.activeStage_mono hav)
                ((K n).toHistory.activeStage_mono (hvs.trans (hsT n))))
              (tr.point ((K n).toHistory.activeStage v) le_rfl
                  ((K n).toHistory.activeStage_mono hvs)) ≤
            riemannianEDistOf ((K n).toHistory.stageMetric ((K n).toHistory.activeStage (σ n))
                (σ n))
              ((seedTrace n).point ((K n).toHistory.activeStage (σ n))
                ((K n).toHistory.activeStage_mono (has n))
                ((K n).toHistory.activeStage_mono (hsT n))) (y n) +
              ENNReal.ofReal (L n / 4 / Real.sqrt (R n)))
    (O : ∀ j' : Fin (K n).eventCount, ((K n).stage j'.castSucc).Carrier)
    (hO : ∀ (j' : Fin (K n).eventCount)
      (h1 : (K n).toHistory.activeStage (aSeed n) ≤ j'.castSucc)
      (h2 : j'.castSucc ≤ (K n).toHistory.activeStage (Tn n)),
      O j' = (seedTrace n).point j'.castSucc h1 h2)
    (hC20 : 0 ≤ C2) {a₀ : ℝ} (ha₀ : 0 ≤ a₀)
    (hpin : ∀ (τ' : Icc (0 : ℝ) (K n).toHistory.horizon)
      (x : ((K n).toHistory.stageAt τ').Carrier),
      Surgery.Topology.InFixedHamiltonIveyRegion ((K n).toHistory.stageMetric ((K n).toHistory.activeStage τ') τ')
        (a₀ + τ') x)
    {Lc θw Λ Cw : ℝ} (hθw : 0 ≤ θw) (hDcL : L n / 4 + Dc ≤ Lc / 2) (hTLw : Tc + θw ≤ L n ^ 2)
    (haSw : (aSeed n : ℝ) ≤ (σ n : ℝ) - (Tc + θw) / R n)
    (hlatew : 1 ≤ R n * ((σ n : ℝ) - (Tc + θw) / R n))
    (hΛ : 0 < Λ) (hCgΛ : Cg ≤ Λ) (hΛq : Λ * R n ≤ qthr)
    (hbud : (Ctime : ℝ) * Λ * θw ≤ 1 / 2) (hθ2 : 1 ≤ 2 * (Ctime : ℝ) * Λ * θw)
    (hC1 : 1 ≤ Cw) (hΛC : 6 * Λ ≤ Cw) (hρC : 2 * Λ ≤ localPropagationRadius C2 ^ 2 * Cw)
    (hRr : 2500 * max 1 (2 * Real.sqrt 3 * (Cw / 2 + max Cw (2 * Real.exp 4))) ≤ R n * r ^ 2)
    (hLw : 2 + 16 * Real.sqrt (max 1 (2 * Real.sqrt 3 * (Cw / 2 + max Cw (2 * Real.exp 4)))) * θw ≤
      Lc)
    (hρL : Lc + 2 * (localPropagationRadius C2 / Real.sqrt (2 * Λ)) ≤ L n)
    (hCt : (Ctime : ℝ) ≤ Ct)
    (hW : PickedBallKappaSeed.KappaSeedWindowFwd nr A κ Tκ (K n).toHistory) (hTκ : Tκ ≤ (Tn n : ℝ))
    (htime : 2 * r ^ 2 < (Tn n : ℝ))
    (hsmall : DifferentialGeometry.RicciFlow.LongTime.hasSmallParabolicCurvature (K n).toHistory (Tn n) (pT n) r)
    (hvol : ENNReal.ofReal (A⁻¹ * r ^ 3) ≤ DifferentialGeometry.Geometry.Measure.ballVolume ((K n).toHistory.stageMetric
      ((K n).toHistory.activeStage (Tn n)) (Tn n)) (pT n) r)
    (hnr : ∀ w : ℝ, (Tn n : ℝ) - r ^ 2 / 2 ≤ w → w ≤ (Tn n : ℝ) → nr w ≤ r)
    (hclock : (aSeed n : ℝ) = (Tn n : ℝ) - r ^ 2)
    (hwinF : (Tn n : ℝ) - r ^ 2 / 2 ≤ (σ n : ℝ) - (Tc + θ) / R n)
    (hρ : ρ < r / 100) (hκ : 0 ≤ κ)
    (hdσ : riemannianEDistOf ((K n).toHistory.stageMetric ((K n).toHistory.activeStage (σ n))
          (σ n))
        ((seedTrace n).point ((K n).toHistory.activeStage (σ n))
          ((K n).toHistory.activeStage_mono (has n))
          ((K n).toHistory.activeStage_mono (hsT n))) (y n) +
      ENNReal.ofReal ((L n + 1) / Real.sqrt (R n)) ≤ ENNReal.ofReal (A * r)) :
    PickedCenterNeighborhoodGuarded Dw Dc Tc θ (R n) qthr ρ κ eps C1 C2 Ct Cgrad (K n) (σ n)
      (y n) := by
  intro j' v hv1 hv2 hvT hvσ x₁ hx₁ hjσ tr x hx
  have hs : 0 < Real.sqrt (R n) := Real.sqrt_pos.2 hRn
  have hX0 : 0 ≤ 8 * θ / (ℓ * Real.sqrt (R n)) :=
    div_nonneg (by linarith) (mul_pos hℓ hs).le
  have hL0 : 0 ≤ L n := by linarith
  have hTR : Tc / R n ≤ (Tc + θ) / R n := div_le_div_of_nonneg_right (by linarith) hRn.le
  have hθR : (Tc + θ) / R n = Tc / R n + θ / R n := add_div _ _ _
  have hLR' : (Tc + θ) / R n ≤ L n ^ 2 / R n := div_le_div_of_nonneg_right hTL hRn.le
  have hvh : v ≤ (K n).toHistory.horizon := hvσ.trans (σ n).2.2
  let vI : Icc (0 : ℝ) (K n).toHistory.horizon :=
    ⟨v, ((K n).toHistory.time_nonneg _).trans hv1.le, hvh⟩
  have hact : (K n).toHistory.activeStage vI = j'.castSucc :=
    (K n).activeStage_eq_castSucc j' vI hv1 hv2
  have hav : aSeed n ≤ vI := by
    change (aSeed n : ℝ) ≤ v
    linarith
  have hvs : vI ≤ σ n := by
    change v ≤ (σ n : ℝ)
    exact hvσ
  have h1 : (K n).toHistory.activeStage (aSeed n) ≤ j'.castSucc := by
    rw [← hact]
    exact (K n).toHistory.activeStage_mono hav
  have h2 : j'.castSucc ≤ (K n).toHistory.activeStage (Tn n) := by
    rw [← hact]
    exact (K n).toHistory.activeStage_mono (hvs.trans (hsT n))
  have hslice := seed_dist_slice_le (haT := haT) (hsT := hsT) (has := has) n hRn hL0 hDc hdl
    (by linarith) j' v hv1 hv2 hvT hvσ x₁ hx₁ hjσ tr x hx h1 h2
  refine ⟨fun hqx => ?_, fun v' hv' hv'θ hqx hg ξ => ?_, ?_⟩
  · have hvL : (σ n : ℝ) - L n ^ 2 / R n ≤ (vI : ℝ) := by
      change (σ n : ℝ) - L n ^ 2 / R n ≤ v
      linarith
    exact witness_of_seedDist hgood n j' vI hv1 hv2 hav hvs hvL h1 h2 x
      (hslice.trans (add_le_add le_rfl (ENNReal.ofReal_le_ofReal
        (div_le_div_of_nonneg_right (by linarith) hs.le)))) (hq.trans hqx.le)
  · have hv'2 : v' < (K n).time j'.succ := hv'.2.trans hv2
    let τ : Icc (0 : ℝ) (K n).toHistory.horizon :=
      ⟨v', ((K n).toHistory.time_nonneg _).trans hv'.1.le,
        hv'2.le.trans ((K n).toHistory.time_le_horizon_at _)⟩
    have hav' : aSeed n ≤ τ := by
      change (aSeed n : ℝ) ≤ v'
      linarith
    have hvs' : τ ≤ σ n := by
      change v' ≤ (σ n : ℝ)
      linarith [hv'.2]
    have hvL' : (σ n : ℝ) - L n ^ 2 / R n ≤ (τ : ℝ) := by
      change (σ n : ℝ) - L n ^ 2 / R n ≤ v'
      linarith
    have hq0 : 0 < qthr := lt_of_lt_of_le (mul_pos hΛ hRn) hΛq
    have hMq : 0 ≤ max (((K n).toHistory.event j').incoming.flow.scalar v x) qthr :=
      hq0.le.trans (le_max_right _ _)
    have hvv : 0 ≤ v - v' := by linarith [hv'.2]
    have hg' : 2 * (Ctime : ℝ) * max (((K n).toHistory.event j').incoming.flow.scalar v x) qthr *
        (v - v') ≤ 1 := by
      unfold DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.ScalarBackwardTimeGuard at hg
      have h2' := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hCt (by norm_num : (0 : ℝ) ≤ 2)) hMq) hvv
      linarith
    have hd := pickedCenterWindowSeed_of_scalar_ceiling hC20 (K n) (haT n) (hsT n) (has n) hsmall
      hclock (seedTrace n) ha₀ hpin (y n) hRn (hgood n) hDc hθw hDcL hTLw haSw hlatew hΛ hCgΛ hbud
      hθ2 hC1 hΛC hρC hRr hLw hρL hdl O hO j' v hv1 hv2 hvT hvσ x₁ hx₁ hjσ tr x hx qthr hΛq v' hv'
      hg'
    rw [hO j' h1 h2] at hd
    obtain ⟨W, -⟩ := witness_of_seedDist hgood n j' τ hv'.1 hv'2 hav' hvs' hvL' h1 h2 x hd
      (hq.trans hqx.le)
    have hR0 : 0 ≤ ((K n).toHistory.event j').incoming.flow.scalar v' x := W.Q_pos.le
    exact (W.gradient ξ).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hC2 hR0) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))
  · exact pickedCenterKappaGuarded_of_fresh (haT := haT) (hsT := hsT) (has := has) n hRn hDc
      hdσ hdl (by linarith) hgood hC20 ha₀ hpin hθw hDcL hTLw haSw hlatew hΛ hCgΛ hΛq hbud hθ2 hC1
      hΛC hρC hRr hLw hρL hCt O hO hW hTκ htime hsmall hvol hnr hclock hwinF hρ hκ j' v hv1 hv2 hvT
      hvσ x₁ hx₁ hjσ tr x hx h1 h2

end GuardedPickSel

end DifferentialGeometry.RicciFlow.LongTime
