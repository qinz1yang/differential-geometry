module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.PickedCenterNeighborhoodBounds
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.TerminalPickedCenterScalarBound
import all Mathlib.Geometry.Manifold.LocalDiffeomorph

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Filter Function
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
open scoped Manifold NNReal Topology ContDiff ENNReal

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn (SpatialCanonicalWitness)

section Contract

def PickedCenterNeighborhoodTerminal (Dw Dc Tc θ Rn qthr ρ κ ε C1 C2 : ℝ) (Cgrad : ℝ≥0)
    (K : RetainedCoreHistory.{u})
    (GF : (K.stage (Fin.last K.eventCount)).IncomingSlab (K.time (Fin.last K.eventCount))
      K.horizon)
    (σ : Icc (0 : ℝ) K.toHistory.horizon) (y : (K.toHistory.stageAt σ).Carrier) : Prop :=
  PickedCenterNeighborhood Dw Dc Tc θ Rn qthr ρ κ ε C1 C2 Cgrad K σ y ∧
  ∀ v : ℝ, K.time (Fin.last K.eventCount) < v → v < K.horizon →
    (σ : ℝ) - Tc / Rn ≤ v → v ≤ σ →
  ∀ x₁ ∈ riemannianBallOf (K.toHistory.stageMetric (K.toHistory.activeStage σ) σ) y
      (Dw / Real.sqrt Rn),
  ∀ (hjσ : Fin.last K.eventCount ≤ K.toHistory.activeStage σ)
    (tr : BackwardPointTrace K.toHistory (Fin.last K.eventCount) (K.toHistory.activeStage σ) hjσ
      x₁),
  ∀ x ∈ riemannianBallOf (GF.flow.base.metric v) (tr.point (Fin.last K.eventCount) le_rfl hjσ)
      (Dc / Real.sqrt Rn),
    (qthr < GF.flow.scalar v x →
      ∃ W : SpatialCanonicalWitness (GF.flow.base.metric v) ε C1 C2 x,
        W.capTubeHasNeckChart ε) ∧
    (∀ v' ∈ Ioo (K.time (Fin.last K.eventCount)) v, v - θ / Rn ≤ v' →
      qthr < GF.flow.scalar v' x →
      ∀ ξ : TangentSpace ThreeModel x,
        |scalarDifferential GF.flow v' x ξ| ≤
          Cgrad * GF.flow.scalar v' x * Real.sqrt (GF.flow.scalar v' x) *
            Real.sqrt ((GF.flow.base.metric v').inner x ξ ξ)) ∧
    (∀ (τ : Icc (0 : ℝ) K.toHistory.horizon),
      v - θ / Rn ≤ (τ : ℝ) → (τ : ℝ) ≤ v →
      K.time (Fin.last K.eventCount) < τ → (τ : ℝ) < K.horizon →
      ∀ zz : (K.toHistory.stageAt τ).Carrier, HEq zz x →
      ∀ b : ℝ, 0 < b → b ≤ ρ → K.toHistory.isParabolicallyRmControlledBall τ zz b →
        ENNReal.ofReal κ * ENNReal.ofReal b ^ 3 ≤
          riemannianVolumeMeasure ThreeModel (K.toHistory.stageAt τ).Carrier
            (K.toHistory.stageMetric (K.toHistory.activeStage τ) τ)
            (riemannianBallOf (K.toHistory.stageMetric (K.toHistory.activeStage τ) τ) zz b))

theorem pickedCenterNeighborhood_zero (Dw Tc θ Rn qthr ρ κ ε C1 C2 : ℝ)
    (Cgrad : ℝ≥0) (K : RetainedCoreHistory.{u})
    (GF : (K.stage (Fin.last K.eventCount)).IncomingSlab (K.time (Fin.last K.eventCount))
      K.horizon)
    (σ : Icc (0 : ℝ) K.toHistory.horizon) (y : (K.toHistory.stageAt σ).Carrier) :
    PickedCenterNeighborhoodTerminal Dw 0 Tc θ Rn qthr ρ κ ε C1 C2 Cgrad K GF σ y := by
  refine ⟨pickedCenterNeighborhood_zero_radius Dw Tc θ Rn qthr ρ κ ε C1 C2 Cgrad K σ y, ?_⟩
  intro v _ _ _ _ x₁ _ hjσ tr x hx
  exfalso
  have hx' : riemannianEDistOf (GF.flow.base.metric v)
      (tr.point (Fin.last K.eventCount) le_rfl hjσ) x < ENNReal.ofReal (0 / Real.sqrt Rn) := hx
  rw [zero_div, ENNReal.ofReal_zero] at hx'
  exact ENNReal.not_lt_zero hx'

theorem has_picked_center_neighborhood_of_window_le {Dw Dc Tc θ θ' Rn qthr ρ κ ε C1 C2 : ℝ}
    {Cgrad : ℝ≥0} {K : RetainedCoreHistory.{u}} {σ : Icc (0 : ℝ) K.toHistory.horizon}
    {y : (K.toHistory.stageAt σ).Carrier} (hθ : θ' ≤ θ) (hRn : 0 < Rn)
    (h : PickedCenterNeighborhood Dw Dc Tc θ Rn qthr ρ κ ε C1 C2 Cgrad K σ y) :
    PickedCenterNeighborhood Dw Dc Tc θ' Rn qthr ρ κ ε C1 C2 Cgrad K σ y := by
  intro j' v hv1 hv2 hvT hvσ x₁ hx₁ hjσ tr x hx
  obtain ⟨h1, h2, h3⟩ := h j' v hv1 hv2 hvT hvσ x₁ hx₁ hjσ tr x hx
  have hd : θ' / Rn ≤ θ / Rn := div_le_div_of_nonneg_right hθ hRn.le
  exact ⟨h1, fun v' hv' hle => h2 v' hv' (by linarith), fun τ hτ => h3 τ (by linarith)⟩

theorem pickedCenterNeighborhood_mono {Dw Dc Tc θ θ' Rn qthr ρ κ ε C1 C2 : ℝ}
    {Cgrad : ℝ≥0} {K : RetainedCoreHistory.{u}}
    {GF : (K.stage (Fin.last K.eventCount)).IncomingSlab (K.time (Fin.last K.eventCount))
      K.horizon}
    {σ : Icc (0 : ℝ) K.toHistory.horizon}
    {y : (K.toHistory.stageAt σ).Carrier} (hθ : θ' ≤ θ) (hRn : 0 < Rn)
    (h : PickedCenterNeighborhoodTerminal Dw Dc Tc θ Rn qthr ρ κ ε C1 C2 Cgrad K GF σ y) :
    PickedCenterNeighborhoodTerminal Dw Dc Tc θ' Rn qthr ρ κ ε C1 C2 Cgrad K GF σ y := by
  refine ⟨has_picked_center_neighborhood_of_window_le hθ hRn h.1, ?_⟩
  intro v hv1 hv2 hvT hvσ x₁ hx₁ hjσ tr x hx
  obtain ⟨h1, h2, h3⟩ := h.2 v hv1 hv2 hvT hvσ x₁ hx₁ hjσ tr x hx
  have hd : θ' / Rn ≤ θ / Rn := div_le_div_of_nonneg_right hθ hRn.le
  exact ⟨h1, fun v' hv' hle => h2 v' hv' (by linarith), fun τ hτ => h3 τ (by linarith)⟩

end Contract

section Payment

theorem spatialCanonicalWitness_and_gradient_and_parabolicNoncollapsing_of_pickedCenterTerminal {Dw Dd Rad Tc θ₀ Rn Cg ρ κ ε C1 C2 : ℝ}
    {Cgrad : ℝ≥0} {K : RetainedCoreHistory.{u}}
    {GF : (K.stage (Fin.last K.eventCount)).IncomingSlab (K.time (Fin.last K.eventCount))
      K.horizon}
    {σ : Icc (0 : ℝ) K.toHistory.horizon}
    {y : (K.toHistory.stageAt σ).Carrier} (hθ₀ : 0 ≤ θ₀) (hRn : 0 < Rn)
    (hPC : PickedCenterNeighborhoodTerminal Dw (Dd + Rad) Tc θ₀ Rn (Cg * Rn) ρ κ ε C1 C2
      Cgrad K GF σ y)
    (v : ℝ) (hv1 : K.time (Fin.last K.eventCount) < v) (hv2 : v < K.horizon)
    (hvT : (σ : ℝ) - Tc / Rn ≤ v) (hvσ : v ≤ σ)
    (x₁ : (K.toHistory.stage (K.toHistory.activeStage σ)).Carrier)
    (hx₁ : x₁ ∈ riemannianBallOf (K.toHistory.stageMetric (K.toHistory.activeStage σ) σ) y
      (Dw / Real.sqrt Rn))
    (hjσ : Fin.last K.eventCount ≤ K.toHistory.activeStage σ)
    (tr : BackwardPointTrace K.toHistory (Fin.last K.eventCount) (K.toHistory.activeStage σ) hjσ
      x₁)
    (w : (K.stage (Fin.last K.eventCount)).Carrier)
    (hzw : riemannianEDistOf (GF.flow.base.metric v)
      (tr.point (Fin.last K.eventCount) le_rfl hjσ) w < ENNReal.ofReal (Dd / Real.sqrt Rn))
    (hRw : Rn ≤ GF.flow.scalar v w) :
    (∀ x ∈ riemannianBallOf (GF.flow.base.metric v) w (Rad / Real.sqrt (GF.flow.scalar v w)),
      Cg * Rn < GF.flow.scalar v x →
      ∃ W : SpatialCanonicalWitness (GF.flow.base.metric v) ε C1 C2 x,
        W.capTubeHasNeckChart ε) ∧
    (∀ x ∈ riemannianBallOf (GF.flow.base.metric v) w (Rad / Real.sqrt (GF.flow.scalar v w)),
      ∀ v' ∈ Ioo (K.time (Fin.last K.eventCount)) v,
      v - θ₀ / GF.flow.scalar v w ≤ v' →
      Cg * Rn < GF.flow.scalar v' x →
      ∀ ξ : TangentSpace ThreeModel x,
        |scalarDifferential GF.flow v' x ξ| ≤
          Cgrad * GF.flow.scalar v' x * Real.sqrt (GF.flow.scalar v' x) *
            Real.sqrt ((GF.flow.base.metric v').inner x ξ ξ)) ∧
    (∀ (τ : Icc (0 : ℝ) K.toHistory.horizon),
      v - θ₀ / GF.flow.scalar v w ≤ (τ : ℝ) → (τ : ℝ) ≤ v →
      K.time (Fin.last K.eventCount) < τ → (τ : ℝ) < K.horizon →
      ∀ z ∈ riemannianBallOf (GF.flow.base.metric v) w (Rad / Real.sqrt (GF.flow.scalar v w)),
      ∀ zz : (K.toHistory.stageAt τ).Carrier, HEq zz z →
      ∀ b : ℝ, 0 < b → b ≤ ρ → K.toHistory.isParabolicallyRmControlledBall τ zz b →
        ENNReal.ofReal κ * ENNReal.ofReal b ^ 3 ≤
          riemannianVolumeMeasure ThreeModel (K.toHistory.stageAt τ).Carrier
            (K.toHistory.stageMetric (K.toHistory.activeStage τ) τ)
            (riemannianBallOf (K.toHistory.stageMetric (K.toHistory.activeStage τ) τ) zz b)) := by
  have hθq : θ₀ / GF.flow.scalar v w ≤ θ₀ / Rn := div_le_div_of_nonneg_left hθ₀ hRn hRw
  have hsub : ∀ x ∈ riemannianBallOf (GF.flow.base.metric v) w
      (Rad / Real.sqrt (GF.flow.scalar v w)),
      x ∈ riemannianBallOf (GF.flow.base.metric v)
        (tr.point (Fin.last K.eventCount) le_rfl hjσ) ((Dd + Rad) / Real.sqrt Rn) := by
    intro x hx
    have hx' : riemannianEDistOf (GF.flow.base.metric v) w x <
        ENNReal.ofReal (Rad / Real.sqrt (GF.flow.scalar v w)) := hx
    have hRad : 0 < Rad / Real.sqrt (GF.flow.scalar v w) :=
      ENNReal.ofReal_pos.mp (zero_le.trans_lt hx')
    have hRad0 : 0 ≤ Rad := by
      by_contra hneg
      have : Rad / Real.sqrt (GF.flow.scalar v w) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (not_le.mp hneg).le (Real.sqrt_nonneg _)
      linarith
    have hRq : Rad / Real.sqrt (GF.flow.scalar v w) ≤ Rad / Real.sqrt Rn :=
      div_le_div_of_nonneg_left hRad0 (Real.sqrt_pos.2 hRn) (Real.sqrt_le_sqrt hRw)
    have hmono : Dd / Real.sqrt Rn + Rad / Real.sqrt (GF.flow.scalar v w) ≤
        (Dd + Rad) / Real.sqrt Rn := by
      rw [add_div]
      exact add_le_add (le_refl _) hRq
    exact (DifferentialGeometry.riemannianBallOf_subset_of_edist_lt
      (g := GF.flow.base.metric v)
      (p := tr.point (Fin.last K.eventCount) le_rfl hjσ) (q := w)
      (r := Rad / Real.sqrt (GF.flow.scalar v w))
      (R := Dd / Real.sqrt Rn) hzw).trans
      (DifferentialGeometry.riemannianBallOf_mono
        (GF.flow.base.metric v)
        (tr.point (Fin.last K.eventCount) le_rfl hjσ) hmono) hx
  refine ⟨fun x hx hC => (hPC.2 v hv1 hv2 hvT hvσ x₁ hx₁ hjσ tr x (hsub x hx)).1 hC,
    fun x hx v' hv' hθ' hC => (hPC.2 v hv1 hv2 hvT hvσ x₁ hx₁ hjσ tr x (hsub x hx)).2.1 v' hv'
      (by linarith) hC,
    fun τ hτ1 hτ2 hτ3 hτ4 z hz zz hzz b hb hbρ hctl =>
      (hPC.2 v hv1 hv2 hvT hvσ x₁ hx₁ hjσ tr z (hsub z hz)).2.2 τ (by linarith) hτ2 hτ3 hτ4 zz
        hzz b hb hbρ hctl⟩

end Payment

section T1

theorem ObservedHistory.slice_scalar_dichotomy_of_pickedCenterNeighborhood
    {θ₀ : ℝ} (hθ₀ : 0 < θ₀)
    {ε : ℝ} (hεle : ε ≤ coneAccuracy) {κ C1 C2 : ℝ} (hκ : 0 < κ) {Ctime Cgrad : ℝ≥0}
    {phi : ℝ → ℝ} (hphi : DifferentialGeometry.Analysis.AdmissiblePinchingFunction phi)
    {Cg : ℝ} (hCg : 1 ≤ Cg) {η₃ Lc : ℝ}
    (hη₃ : 0 < η₃) (hLc : 0 < Lc)
    {K : ℕ → RetainedCoreHistory.{u}}
    (hfin : ∀ n, (K n).time (Fin.last (K n).eventCount) < (K n).horizon)
    {G : ∀ n, ((K n).stage (Fin.last (K n).eventCount)).IncomingSlab
      ((K n).time (Fin.last (K n).eventCount)) (K n).horizon}
    (hG : ∀ n, G n = ((K n).finalSlab (hfin n)).restrictIncoming le_rfl (hfin n) le_rfl)
    {Q T₀ : ℕ → ℝ} {p pF : ℕ → CutoffParameters}
    {recordsK : ∀ n (i : Fin (K n).eventCount), T₀ n ≤ (K n).time i.succ →
      GeometricCutoffRecord (K n).toHistory i (p n)}
    (recordsF : ∀ n i, GeometricCutoffRecord (K n).toHistory i (pF n))
    {a₀ : ℕ → ℝ}
    (hHI : ∀ n x, InFixedHamiltonIveyRegion ((K n).initialMetric 0) (a₀ n) x ∧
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
    (hpinchF : ∀ n, Perelman.PhiAlmostNonnegative (G n).flow
      (Ico ((K n).time (Fin.last (K n).eventCount)) (K n).horizon ∩ Ici (T₀ n)) phi)
    (hderF : ∀ n, (G n).DerivativeBoundBefore Ctime (Q n) (K n).horizon)
    (σ : ∀ n, Icc (0 : ℝ) (K n).toHistory.horizon) (y : ∀ n, ((K n).toHistory.stageAt
        (σ n)).Carrier)
    (R : ℕ → ℝ) (hRpos : ∀ n, 0 < R n)
    (hqR : ∀ n : ℕ, max ((n : ℝ) + 1) (Q n) ≤ R n)
    (hT₀ : ∀ B : ℝ, ∀ᶠ n in atTop, T₀ n ≤ (σ n : ℝ) - B / R n)
    (Tn aSeed : ∀ n, Icc (0 : ℝ) (K n).toHistory.horizon) (haT : ∀ n, aSeed n ≤ Tn n)
    (hsT : ∀ n, σ n ≤ Tn n) (has : ∀ n, aSeed n ≤ σ n)
    (pT : ∀ n, ((K n).toHistory.stageAt (Tn n)).Carrier)
    (seedTrace : ∀ n, BackwardPointTrace (K n).toHistory ((K n).toHistory.activeStage (aSeed n))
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
      ∀ tr : BackwardPointTrace (K n).toHistory ((K n).toHistory.activeStage v)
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
      (∀ᶠ n in l, PickedCenterNeighborhoodTerminal Dw (Dd + Rad) (-σ₁) θ₀ (R n) (Cg * R n)
        (ρV n) κ ε C1 C2 Cgrad (K n) (G n) (σ n) (y n)) →
      ∀ᶠ n in l,
      ∀ x₁ ∈ riemannianBallOf ((K n).toHistory.stageMetric ((K n).toHistory.activeStage (σ n))
          (σ n)) (y n)
          (Dw / Real.sqrt (R n)),
      ∀ (v : Icc (0 : ℝ) (K n).toHistory.horizon) (hvt : v ≤ σ n), (σ n : ℝ) + σ₁ / R n ≤ v →
        (v : ℝ) ≤ σ n + σ₂ / R n → (K n).toHistory.time ((K n).toHistory.activeStage v) < v →
      ∀ tr₁ : BackwardPointTrace (K n).toHistory ((K n).toHistory.activeStage v)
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
            ∃ (Ξ : standardCapWindow D₂ → ((K n).toHistory.stage
                ((K n).toHistory.activeStage v)).Carrier)
              (hΞ : IsLocalDiffeomorph ThreeModel ThreeModel ∞ Ξ) (z₀ : standardCapWindow D₂),
              Injective Ξ ∧ Ξ z₀ = w ∧ ‖z₀.val‖ < Dcap + 1 ∧
              ∃ (lam : ℝ) (hlam : 0 < lam) (Q : StandardSolution) (τw : ℝ),
                τw ∈ Icc (0 : ℝ) (1 / 2) ∧
                ∀ (u : standardCapWindow D₂) (m : ℕ), m ≤ 2 →
                  metricDerivNorm m (localPullMetric (scaleMetric lam hlam
                      ((K n).toHistory.stageMetric ((K n).toHistory.activeStage v) v)) Ξ hΞ)
                    ((Q.val.metric τw).restrictOpen (standardCapWindow D₂))
                    (Geometry.Neck.StandardCap.metric.restrictOpen (standardCapWindow D₂)) u < η₃) := by
  intro A Dd hA hDd
  have hθ : 0 < min θ₀ (1 / 2) := lt_min hθ₀ one_half_pos
  have hθle : min θ₀ (1 / 2) ≤ θ₀ := min_le_left _ _
  obtain ⟨QB, Dcap, D₂, Rad, hQB, hD₂, hcore⟩ :=
    Topology.ObservedHistory.slice_scalar_dichotomy_of_lateHamiltonIveyCore (C1 := C1) (C2 := C2) (Cgrad := Cgrad)
      hθ (min_le_right _ _) hεle hκ hphi hCg hη₃ hLc hfin hG recordsF hHI hcanK hδF hacc hrad
      hord hscaleK hbirthA hpinchK0 hslabK hpinchF hderF σ y R hRpos hqR hT₀ Tn aSeed haT hsT has
      pT seedTrace L hL hwin ρV hρV A Dd hA hDd
  refine ⟨QB, Dcap, D₂, Rad, hQB, hD₂, fun l hl σ₁ σ₂ h12 hσ₂ Dw hDw hdl hPC => ?_⟩
  refine hcore l hl σ₁ σ₂ h12 hσ₂ Dw hDw hdl ?_ ?_
  · filter_upwards [hPC] with n hn
    intro j' v hv1 hv2 hvσ1 hvσ2 x₁ hx₁ hjσ tr _ _ w _ hzw hRw
    have hσ2R : σ₂ / R n < 0 := div_neg_of_neg_of_pos hσ₂ (hRpos n)
    have hvT : (σ n : ℝ) - -σ₁ / R n ≤ v := by
      rw [neg_div, sub_neg_eq_add]
      exact hvσ1
    exact canonical_witness_and_scalar_differential_bound_and_volume_lower_bound_of_pickedCenter hθ.le (hRpos n)
      (has_picked_center_neighborhood_of_window_le hθle (hRpos n) hn.1) j' v hv1 hv2 hvT
      (by linarith) x₁ hx₁ hjσ tr w hzw hRw
  · filter_upwards [hPC] with n hn
    intro v hv1 hv2 hvσ1 hvσ2 x₁ hx₁ hjσ tr _ _ w _ hzw hRw
    have hσ2R : σ₂ / R n < 0 := div_neg_of_neg_of_pos hσ₂ (hRpos n)
    have hvT : (σ n : ℝ) - -σ₁ / R n ≤ v := by
      rw [neg_div, sub_neg_eq_add]
      exact hvσ1
    exact spatialCanonicalWitness_and_gradient_and_parabolicNoncollapsing_of_pickedCenterTerminal hθ.le (hRpos n)
      (pickedCenterNeighborhood_mono hθle (hRpos n) hn) v hv1 hv2 hvT
      (by linarith) x₁ hx₁ hjσ tr w hzw hRw

theorem ObservedHistory.shallow_slice_scalar_dichotomy_of_pickedCenterNeighborhood
    {θ₀ : ℝ} (hθ₀ : 0 < θ₀)
    {ε : ℝ} (hεle : ε ≤ coneAccuracy) {κ C1 C2 : ℝ} (hκ : 0 < κ) {Ctime Cgrad : ℝ≥0}
    {phi : ℝ → ℝ} (hphi : DifferentialGeometry.Analysis.AdmissiblePinchingFunction phi)
    {Cg : ℝ} (hCg : 1 ≤ Cg) {η₃ Lc : ℝ}
    (hη₃ : 0 < η₃) (hLc : 0 < Lc)
    {K : ℕ → RetainedCoreHistory.{u}}
    (hfin : ∀ n, (K n).time (Fin.last (K n).eventCount) < (K n).horizon)
    {G : ∀ n, ((K n).stage (Fin.last (K n).eventCount)).IncomingSlab
      ((K n).time (Fin.last (K n).eventCount)) (K n).horizon}
    (hG : ∀ n, G n = ((K n).finalSlab (hfin n)).restrictIncoming le_rfl (hfin n) le_rfl)
    {Q T₀ : ℕ → ℝ} {p pF : ℕ → CutoffParameters}
    {recordsK : ∀ n (i : Fin (K n).eventCount), T₀ n ≤ (K n).time i.succ →
      GeometricCutoffRecord (K n).toHistory i (p n)}
    (recordsF : ∀ n i, GeometricCutoffRecord (K n).toHistory i (pF n))
    {a₀ : ℕ → ℝ}
    (hHI : ∀ n x, InFixedHamiltonIveyRegion ((K n).initialMetric 0) (a₀ n) x ∧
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
    (hpinchF : ∀ n, Perelman.PhiAlmostNonnegative (G n).flow
      (Ico ((K n).time (Fin.last (K n).eventCount)) (K n).horizon ∩ Ici (T₀ n)) phi)
    (hderF : ∀ n, (G n).DerivativeBoundBefore Ctime (Q n) (K n).horizon)
    (σ : ∀ n, Icc (0 : ℝ) (K n).toHistory.horizon) (y : ∀ n, ((K n).toHistory.stageAt
        (σ n)).Carrier)
    (R : ℕ → ℝ) (hRpos : ∀ n, 0 < R n)
    (hqR : ∀ n : ℕ, max ((n : ℝ) + 1) (Q n) ≤ R n)
    (hT₀ : ∀ B : ℝ, ∀ᶠ n in atTop, T₀ n ≤ (σ n : ℝ) - B / R n)
    (Tn aSeed : ∀ n, Icc (0 : ℝ) (K n).toHistory.horizon) (haT : ∀ n, aSeed n ≤ Tn n)
    (hsT : ∀ n, σ n ≤ Tn n) (has : ∀ n, aSeed n ≤ σ n)
    (pT : ∀ n, ((K n).toHistory.stageAt (Tn n)).Carrier)
    (seedTrace : ∀ n, BackwardPointTrace (K n).toHistory ((K n).toHistory.activeStage (aSeed n))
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
      ∀ tr : BackwardPointTrace (K n).toHistory ((K n).toHistory.activeStage v)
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
    (hPCF : ∀ Rad σ₁ σ₂ : ℝ, σ₁ ≤ σ₂ → σ₂ < 0 → ∀ φ : ℕ → ℕ, StrictMono φ →
      ∀ Dw Dd T Kc : ℝ, 0 < Dw → 0 < Dd → -σ₁ < T → 0 ≤ Kc →
      (∀ᶠ n in map φ atTop, (K n).toHistory.isTracedRegion (σ n) (y n)
        (2 * Dw / Real.sqrt (R n)) (T / R n) (Kc * R n)) → ∀ᶠ n in map φ atTop,
      PickedCenterNeighborhoodTerminal Dw (Dd + Rad) (-σ₁) θ₀ (R n) (Cg * R n) (ρV n) κ ε C1
        C2 Cgrad (K n) (G n) (σ n) (y n)) :
    Topology.ObservedHistory.shallowSliceCurvatureDichotomy η₃ Lc (fun n => (K n).toHistory) σ y R := by
  intro A Dd hA hDd
  obtain ⟨QB, Dcap, D₂, Rad, hQB, hD₂, hcore⟩ :=
    Topology.ObservedHistory.slice_scalar_dichotomy_of_pickedCenterNeighborhood (C1 := C1) (C2 := C2)
      (Cgrad := Cgrad) hθ₀ hεle hκ hphi hCg hη₃ hLc hfin hG recordsF hHI hcanK hδF hacc hrad hord
      hscaleK hbirthA hpinchK0 hslabK hpinchF hderF σ y R hRpos hqR hT₀ Tn aSeed haT hsT has pT
      seedTrace L hL hwin ρV hρV A Dd hA hDd
  refine ⟨QB, Dcap, D₂, hQB, hD₂, fun φ hφ σ₁ σ₂ h12 hσ₂ Dw hDw T Kc hT hKc htr => ?_⟩
  refine hcore (map φ atTop) hφ.tendsto_atTop σ₁ σ₂ h12 hσ₂ Dw hDw ?_
    (hPCF Rad σ₁ σ₂ h12 hσ₂ φ hφ Dw Dd T Kc hDw hDd hT hKc htr)
  filter_upwards [hdistQC φ hφ Dw T Kc hDw (by linarith) hKc htr] with n hn
  intro x hx v hav hvs hv tr
  refine hn x hx v hav hvs ?_ tr
  have h1 : -T / R n ≤ σ₁ / R n := div_le_div_of_nonneg_right (by linarith) (hRpos n).le
  rw [sub_eq_add_neg, ← neg_div]
  linarith

end T1

end DifferentialGeometry.RicciFlow.Surgery.Topology
