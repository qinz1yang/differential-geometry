module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.FixedWindowCanonicalNeighborhood
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.KappaScalarWindowShallowSlice

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Filter Function
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Geometry.Metric.Convergence
open scoped Manifold NNReal Topology ContDiff ENNReal

namespace DifferentialGeometry.RicciFlow.LongTime
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

open DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood (SpatialCanonicalWitness)

section Contract

def PickedCenterNeighborhood (Dw Dc Tc θ Rn qthr ρ κ ε C1 C2 : ℝ) (Cgrad : ℝ≥0)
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
      ∀ ξ : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel x,
        |Evolution.Curvature.scalarDifferential (K.toHistory.event j').incoming.flow v' x ξ| ≤
          Cgrad * (K.toHistory.event j').incoming.flow.scalar v' x *
            Real.sqrt ((K.toHistory.event j').incoming.flow.scalar v' x) *
            Real.sqrt (((K.toHistory.event j').incoming.flow.metric v').inner x ξ ξ)) ∧
    (∀ (τ : Icc (0 : ℝ) K.toHistory.horizon),
      v - θ / Rn ≤ (τ : ℝ) → (τ : ℝ) ≤ v →
      K.time j'.castSucc < τ → (τ : ℝ) < K.time j'.succ →
      ∀ zz : (K.toHistory.stageAt τ).Carrier, HEq zz x →
      ∀ b : ℝ, 0 < b → b ≤ ρ → K.toHistory.isParabolicallyRmControlledBall τ zz b →
        ENNReal.ofReal κ * ENNReal.ofReal b ^ 3 ≤
          riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel (K.toHistory.stageAt τ).Carrier
            (K.toHistory.stageMetric (K.toHistory.activeStage τ) τ)
            (riemannianBallOf (K.toHistory.stageMetric (K.toHistory.activeStage τ) τ) zz b))

theorem pickedCenterNeighborhood_zero_radius (Dw Tc θ Rn qthr ρ κ ε C1 C2 : ℝ) (Cgrad : ℝ≥0)
    (K : Surgery.Topology.RetainedCoreHistory.{u}) (σ : Icc (0 : ℝ) K.toHistory.horizon)
    (y : (K.toHistory.stageAt σ).Carrier) :
    PickedCenterNeighborhood Dw 0 Tc θ Rn qthr ρ κ ε C1 C2 Cgrad K σ y := by
  intro j' v _ _ _ _ x₁ _ hjσ tr x hx
  exfalso
  have hx' : riemannianEDistOf ((K.toHistory.event j').incoming.flow.metric v)
      (tr.point j'.castSucc le_rfl hjσ) x < ENNReal.ofReal (0 / Real.sqrt Rn) := hx
  rw [zero_div, ENNReal.ofReal_zero] at hx'
  exact ENNReal.not_lt_zero hx'

end Contract

section Payment

theorem canonical_witness_and_scalar_differential_bound_and_volume_lower_bound_of_pickedCenter {Dw Dd Rad Tc θ₀ Rn Cg ρ κ ε C1 C2 : ℝ} {Cgrad : ℝ≥0}
    {K : Surgery.Topology.RetainedCoreHistory.{u}} {σ : Icc (0 : ℝ) K.toHistory.horizon}
    {y : (K.toHistory.stageAt σ).Carrier} (hθ₀ : 0 ≤ θ₀) (hRn : 0 < Rn)
    (hPC : PickedCenterNeighborhood Dw (Dd + Rad) Tc θ₀ Rn (Cg * Rn) ρ κ ε C1 C2 Cgrad
      K σ y)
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
    have hRq : Rad / Real.sqrt ((K.toHistory.event j').incoming.flow.scalar v w) ≤
        Rad / Real.sqrt Rn :=
      div_le_div_of_nonneg_left hRad0 (Real.sqrt_pos.2 hRn) (Real.sqrt_le_sqrt hRw)
    have hmono : Dd / Real.sqrt Rn +
        Rad / Real.sqrt ((K.toHistory.event j').incoming.flow.scalar v w) ≤
        (Dd + Rad) / Real.sqrt Rn := by
      rw [add_div]
      exact add_le_add (le_refl _) hRq
    exact (DifferentialGeometry.riemannianBallOf_subset_of_edist_lt
      (g := (K.toHistory.event j').incoming.flow.metric v)
      (p := tr.point j'.castSucc le_rfl hjσ) (q := w)
      (r := Rad / Real.sqrt ((K.toHistory.event j').incoming.flow.scalar v w))
      (R := Dd / Real.sqrt Rn) hzw).trans
      (DifferentialGeometry.riemannianBallOf_mono
        ((K.toHistory.event j').incoming.flow.metric v)
        (tr.point j'.castSucc le_rfl hjσ) hmono) hx
  refine ⟨fun x hx hC => (hPC j' v hv1 hv2 hvT hvσ x₁ hx₁ hjσ tr x (hsub x hx)).1 hC,
    fun x hx v' hv' hθ' hC => (hPC j' v hv1 hv2 hvT hvσ x₁ hx₁ hjσ tr x (hsub x hx)).2.1 v' hv'
      (by linarith) hC,
    fun τ hτ1 hτ2 hτ3 hτ4 z hz zz hzz b hb hbρ hctl =>
      (hPC j' v hv1 hv2 hvT hvσ x₁ hx₁ hjσ tr z (hsub z hz)).2.2 τ (by linarith) hτ2 hτ3 hτ4 zz
        hzz b hb hbρ hctl⟩

end Payment

section T1

theorem _root_.DifferentialGeometry.RicciFlow.EventData.ObservedHistory.slice_scalar_bound_lateHamiltonIvey_core_pickedCenter
    {θ₀ : ℝ} (hθ₀ : 0 < θ₀)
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
      (∀ᶠ n in l, PickedCenterNeighborhood Dw (Dd + Rad) (-σ₁) θ₀ (R n) (Cg * R n) (ρV n) κ
        ε C1 C2 Cgrad (K n) (σ n) (y n)) →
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
    EventData.ObservedHistory.slice_scalar_bound_lateHamiltonIvey_core_short (C1 := C1) (C2 := C2) (Cgrad := Cgrad)
      (ksw_pos hθ₀) hεle hκ hphi hCg hη₃ hLc htj recordsF hHI hcanK hδF hacc hrad hord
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
  exact canonical_witness_and_scalar_differential_bound_and_volume_lower_bound_of_pickedCenter hθ₀.le (hRpos n) hn j' v hv1 hv2 hvT (by linarith) x₁ hx₁
    hjσ tr w hzw hRw

theorem _root_.DifferentialGeometry.RicciFlow.EventData.ObservedHistory.shallowSliceCurvatureBound_of_pickedCenter
    {θ₀ : ℝ} (hθ₀ : 0 < θ₀)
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
    (hdistQC : ∀ φ : ℕ → ℕ, StrictMono φ → ∀ D T Kc : ℝ, 0 < D → 0 < T → 0 ≤ Kc →
      (∀ᶠ n in map φ atTop, (K n).toHistory.isTracedRegion (σ n) (y n) (2 * D / Real.sqrt (R n))
        (T / R n) (Kc * R n)) → ∀ᶠ n in map φ atTop,
      ∀ x ∈ riemannianBallOf ((K n).toHistory.stageMetric ((K n).toHistory.activeStage (σ n))
          (σ n)) (y n)
          (D / Real.sqrt (R n)),
      ∀ (v : Icc (0 : ℝ) (K n).toHistory.horizon) (hav : aSeed n ≤ v) (hvs : v ≤ σ n),
        (σ n : ℝ) - T / R n ≤ v →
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
            ENNReal.ofReal (L n / 4 / Real.sqrt (R n)))
    (hPC : ∀ Rad σ₁ σ₂ : ℝ, σ₁ ≤ σ₂ → σ₂ < 0 → ∀ φ : ℕ → ℕ, StrictMono φ →
      ∀ Dw Dd T Kc : ℝ, 0 < Dw → 0 < Dd → -σ₁ < T → 0 ≤ Kc →
      (∀ᶠ n in map φ atTop, (K n).toHistory.isTracedRegion (σ n) (y n)
        (2 * Dw / Real.sqrt (R n)) (T / R n) (Kc * R n)) → ∀ᶠ n in map φ atTop,
      PickedCenterNeighborhood Dw (Dd + Rad) (-σ₁) θ₀ (R n) (Cg * R n) (ρV n) κ ε C1 C2
        Cgrad (K n) (σ n) (y n)) :
    EventData.ObservedHistory.shallowSliceCurvatureDichotomy η₃ Lc (fun n => (K n).toHistory) σ y R := by
  intro A Dd hA hDd
  obtain ⟨QB, Dcap, D₂, Rad, hQB, hD₂, hcore⟩ :=
    EventData.ObservedHistory.slice_scalar_bound_lateHamiltonIvey_core_pickedCenter (C1 := C1) (C2 := C2) (Cgrad := Cgrad)
      hθ₀ hεle hκ hphi hCg hη₃ hLc htj recordsF hHI hcanK hδF hacc hrad hord hscaleK hbirthA
      hpinchK0 hslabK σ y R hσ hRpos hqR hT₀ Tn aSeed haT hsT has pT seedTrace L hL hwin ρV hρV
      A Dd hA hDd
  refine ⟨QB, Dcap, D₂, hQB, hD₂, fun φ hφ σ₁ σ₂ h12 hσ₂ Dw hDw T Kc hT hKc htr => ?_⟩
  refine hcore (map φ atTop) hφ.tendsto_atTop σ₁ σ₂ h12 hσ₂ Dw hDw ?_
    (hPC Rad σ₁ σ₂ h12 hσ₂ φ hφ Dw Dd T Kc hDw hDd hT hKc htr)
  filter_upwards [hdistQC φ hφ Dw T Kc hDw (by linarith) hKc htr] with n hn
  intro x hx v hav hvs hv tr
  refine hn x hx v hav hvs ?_ tr
  have h1 : -T / R n ≤ σ₁ / R n := div_le_div_of_nonneg_right (by linarith) (hRpos n).le
  rw [sub_eq_add_neg, ← neg_div]
  linarith

end T1

end DifferentialGeometry.RicciFlow.LongTime
