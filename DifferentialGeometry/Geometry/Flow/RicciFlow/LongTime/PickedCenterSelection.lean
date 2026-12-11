module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Dist.SmoothDistortion
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.PickedBall
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.PickedBallKappaSeed.Defs
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.PickedCenterSeed
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.PickedCenterNeighborhoodBounds

public section


set_option autoImplicit false

noncomputable section

open Set Filter Function
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open scoped Manifold NNReal Topology ContDiff ENNReal

namespace DifferentialGeometry.RicciFlow.LongTime
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

open DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood (SpatialCanonicalWitness)

section Vacuous

theorem pickedCenterNeighborhood_of_nonpos {Dw Dc Tc θ Rn qthr ρ κ ε C1 C2 : ℝ}
    {Cgrad : ℝ≥0} (K : Surgery.Topology.RetainedCoreHistory.{u}) (σ' : Icc (0 : ℝ) K.toHistory.horizon)
    (y' : (K.toHistory.stageAt σ').Carrier) (hDc : Dc ≤ 0) :
    PickedCenterNeighborhood Dw Dc Tc θ Rn qthr ρ κ ε C1 C2 Cgrad K σ' y' := by
  intro j' v _ _ _ _ x₁ _ hjσ tr x hx
  exfalso
  have hx' : riemannianEDistOf ((K.toHistory.event j').incoming.flow.metric v)
      (tr.point j'.castSucc le_rfl hjσ) x < ENNReal.ofReal (Dc / Real.sqrt Rn) := hx
  rw [ENNReal.ofReal_of_nonpos (div_nonpos_of_nonpos_of_nonneg hDc (Real.sqrt_nonneg _))] at hx'
  exact ENNReal.not_lt_zero hx'

theorem scalar_le_of_heq (K : Surgery.Topology.RetainedCoreHistory.{u}) (j' : Fin K.eventCount)
    (τ : Icc (0 : ℝ) K.toHistory.horizon) (hτ1 : K.time j'.castSucc < τ)
    (hτ2 : (τ : ℝ) < K.time j'.succ) (z : (K.toHistory.stageAt τ).Carrier)
    (x : (K.stage j'.castSucc).Carrier) (hzx : HEq z x) {c : ℝ}
    (hc : c ≤ metricScalarAt (K.toHistory.stageMetric (K.toHistory.activeStage τ) τ) z) :
    c ≤ (K.toHistory.event j').incoming.flow.scalar τ x := by
  have hact := K.activeStage_eq_castSucc j' τ hτ1 hτ2
  have key : ∀ (k : Fin (K.toHistory.eventCount + 1)) (_hk : K.toHistory.activeStage τ = k)
      (x' : (K.toHistory.stage k).Carrier), HEq z x' →
      metricScalarAt (K.toHistory.stageMetric (K.toHistory.activeStage τ) τ) z =
        metricScalarAt (K.toHistory.stageMetric k τ) x' := by
    intro k hk
    subst hk
    intro x' h
    rw [eq_of_heq h]
  rw [key j'.castSucc hact x hzx, EventData.ObservedHistory.stageMetric_castSucc_apply] at hc
  exact hc

end Vacuous

section PerCenter

variable {K : ℕ → Surgery.Topology.RetainedCoreHistory.{u}}
  {Tn aSeed σ : ∀ n, Icc (0 : ℝ) (K n).toHistory.horizon}
  {haT : ∀ n, aSeed n ≤ Tn n} {hsT : ∀ n, σ n ≤ Tn n} {has : ∀ n, aSeed n ≤ σ n}
  {pT : ∀ n, ((K n).toHistory.stageAt (Tn n)).Carrier}
  {seedTrace : ∀ n, Surgery.Topology.BackwardPointTrace (K n).toHistory ((K n).toHistory.activeStage (aSeed n))
    ((K n).toHistory.activeStage (Tn n)) ((K n).toHistory.activeStage_mono (haT n)) (pT n)}
  {y : ∀ n, ((K n).toHistory.stageAt (σ n)).Carrier} {R L : ℕ → ℝ} {eps C1 C2 : ℝ}
  {Ctime : ℝ≥0} {Cg : ℝ}

theorem seed_dist_slice_le (n : ℕ) {Dw Dc Tc : ℝ} (hRn : 0 < R n) (hL0 : 0 ≤ L n)
    (hDc : 0 ≤ Dc)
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
    riemannianEDistOf (((K n).toHistory.event j').incoming.flow.metric v)
        ((seedTrace n).point j'.castSucc h1 h2) x ≤
      riemannianEDistOf ((K n).toHistory.stageMetric ((K n).toHistory.activeStage (σ n))
          (σ n))
        ((seedTrace n).point ((K n).toHistory.activeStage (σ n))
          ((K n).toHistory.activeStage_mono (has n))
          ((K n).toHistory.activeStage_mono (hsT n))) (y n) +
        ENNReal.ofReal ((L n / 4 + Dc) / Real.sqrt (R n)) := by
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
  have key : ∀ (k : Fin ((K n).toHistory.eventCount + 1))
      (_hk : (K n).toHistory.activeStage vI = k) (hkσ : k ≤ (K n).toHistory.activeStage (σ n))
      (tr' : Surgery.Topology.BackwardPointTrace (K n).toHistory k ((K n).toHistory.activeStage (σ n)) hkσ x₁)
      (h1' : (K n).toHistory.activeStage (aSeed n) ≤ k)
      (h2' : k ≤ (K n).toHistory.activeStage (Tn n)),
      riemannianEDistOf ((K n).toHistory.stageMetric k vI) ((seedTrace n).point k h1' h2')
          (tr'.point k le_rfl hkσ) ≤
        riemannianEDistOf ((K n).toHistory.stageMetric ((K n).toHistory.activeStage (σ n))
            (σ n))
          ((seedTrace n).point ((K n).toHistory.activeStage (σ n))
            ((K n).toHistory.activeStage_mono (has n))
            ((K n).toHistory.activeStage_mono (hsT n))) (y n) +
          ENNReal.ofReal (L n / 4 / Real.sqrt (R n)) := by
    intro k hk
    subst hk
    intro hkσ tr' h1' h2'
    exact hdl x₁ hx₁ vI hav hvs hvT tr'
  have htr := key j'.castSucc hact hjσ tr h1 h2
  rw [EventData.ObservedHistory.stageMetric_castSucc_apply] at htr
  have hs : 0 < Real.sqrt (R n) := Real.sqrt_pos.2 hRn
  have ha0 : 0 ≤ L n / 4 / Real.sqrt (R n) := div_nonneg (div_nonneg hL0 (by norm_num)) hs.le
  have hb0 : 0 ≤ Dc / Real.sqrt (R n) := div_nonneg hDc hs.le
  calc riemannianEDistOf (((K n).toHistory.event j').incoming.flow.metric v)
        ((seedTrace n).point j'.castSucc h1 h2) x
      ≤ riemannianEDistOf (((K n).toHistory.event j').incoming.flow.metric v)
          ((seedTrace n).point j'.castSucc h1 h2) (tr.point j'.castSucc le_rfl hjσ) +
        riemannianEDistOf (((K n).toHistory.event j').incoming.flow.metric v)
          (tr.point j'.castSucc le_rfl hjσ) x := riemannianEDistOf_triangle _ _ _ _
    _ ≤ (riemannianEDistOf ((K n).toHistory.stageMetric ((K n).toHistory.activeStage (σ n))
              (σ n))
            ((seedTrace n).point ((K n).toHistory.activeStage (σ n))
              ((K n).toHistory.activeStage_mono (has n))
              ((K n).toHistory.activeStage_mono (hsT n))) (y n) +
          ENNReal.ofReal (L n / 4 / Real.sqrt (R n))) +
        ENNReal.ofReal (Dc / Real.sqrt (R n)) := add_le_add htr hx.le
    _ = riemannianEDistOf ((K n).toHistory.stageMetric ((K n).toHistory.activeStage (σ n))
            (σ n))
          ((seedTrace n).point ((K n).toHistory.activeStage (σ n))
            ((K n).toHistory.activeStage_mono (has n))
            ((K n).toHistory.activeStage_mono (hsT n))) (y n) +
          ENNReal.ofReal ((L n / 4 + Dc) / Real.sqrt (R n)) := by
        rw [add_assoc, ← ENNReal.ofReal_add ha0 hb0, ← add_div]

theorem witness_of_seedDist
    (hgood : EventData.ObservedHistory.HgoodCg Cg (fun n => (K n).toHistory) Tn aSeed σ haT hsT has pT
      seedTrace y R L eps C1 C2 Ctime)
    (n : ℕ) (j' : Fin (K n).eventCount) (τ : Icc (0 : ℝ) (K n).toHistory.horizon)
    (hτ1 : (K n).time j'.castSucc < τ) (hτ2 : (τ : ℝ) < (K n).time j'.succ)
    (hav : aSeed n ≤ τ) (hvs : τ ≤ σ n) (hvL : (σ n : ℝ) - L n ^ 2 / R n ≤ (τ : ℝ))
    (h1 : (K n).toHistory.activeStage (aSeed n) ≤ j'.castSucc)
    (h2 : j'.castSucc ≤ (K n).toHistory.activeStage (Tn n)) (x : ((K n).stage j'.castSucc).Carrier)
    (hd : riemannianEDistOf (((K n).toHistory.event j').incoming.flow.metric τ)
        ((seedTrace n).point j'.castSucc h1 h2) x ≤
      riemannianEDistOf ((K n).toHistory.stageMetric ((K n).toHistory.activeStage (σ n))
          (σ n))
        ((seedTrace n).point ((K n).toHistory.activeStage (σ n))
          ((K n).toHistory.activeStage_mono (has n))
          ((K n).toHistory.activeStage_mono (hsT n))) (y n) +
        ENNReal.ofReal (L n / Real.sqrt (R n)))
    (hR : Cg * R n ≤ ((K n).toHistory.event j').incoming.flow.scalar τ x) :
    ∃ W : SpatialCanonicalWitness (((K n).toHistory.event j').incoming.flow.metric τ)
      eps C1 C2 x, W.capTubeHasNeckChart eps := by
  have hact := (K n).activeStage_eq_castSucc j' τ hτ1 hτ2
  have key : ∀ (k : Fin ((K n).toHistory.eventCount + 1))
      (_hk : (K n).toHistory.activeStage τ = k)
      (h1' : (K n).toHistory.activeStage (aSeed n) ≤ k)
      (h2' : k ≤ (K n).toHistory.activeStage (Tn n)) (x' : ((K n).toHistory.stage k).Carrier),
      riemannianEDistOf ((K n).toHistory.stageMetric k τ) ((seedTrace n).point k h1' h2') x' ≤
        riemannianEDistOf ((K n).toHistory.stageMetric ((K n).toHistory.activeStage (σ n))
            (σ n))
          ((seedTrace n).point ((K n).toHistory.activeStage (σ n))
            ((K n).toHistory.activeStage_mono (has n))
            ((K n).toHistory.activeStage_mono (hsT n))) (y n) +
          ENNReal.ofReal (L n / Real.sqrt (R n)) →
      Cg * R n ≤ metricScalarAt ((K n).toHistory.stageMetric k τ) x' →
      ∃ W : SpatialCanonicalWitness ((K n).toHistory.stageMetric k τ) eps C1 C2 x',
        W.capTubeHasNeckChart eps := by
    intro k hk
    subst hk
    intro h1' h2' x' hd' hR'
    exact (hgood n τ hav hvs hvL x' hd' hR').1
  have hd' : riemannianEDistOf ((K n).toHistory.stageMetric j'.castSucc τ)
      ((seedTrace n).point j'.castSucc h1 h2) x ≤
      riemannianEDistOf ((K n).toHistory.stageMetric ((K n).toHistory.activeStage (σ n))
          (σ n))
        ((seedTrace n).point ((K n).toHistory.activeStage (σ n))
          ((K n).toHistory.activeStage_mono (has n))
          ((K n).toHistory.activeStage_mono (hsT n))) (y n) +
        ENNReal.ofReal (L n / Real.sqrt (R n)) := by
    rw [EventData.ObservedHistory.stageMetric_castSucc_apply]
    exact hd
  have hR' : Cg * R n ≤ metricScalarAt ((K n).toHistory.stageMetric j'.castSucc τ) x := by
    rw [EventData.ObservedHistory.stageMetric_castSucc_apply]
    exact hR
  have hres := key j'.castSucc hact h1 h2 x hd' hR'
  rw [EventData.ObservedHistory.stageMetric_castSucc_apply] at hres
  exact hres

theorem hasSpatialCanonicalTimeControl_of_seedDistance
    (hgood : EventData.ObservedHistory.HgoodCg Cg (fun n => (K n).toHistory) Tn aSeed σ haT hsT has pT
      seedTrace y R L eps C1 C2 Ctime)
    (n : ℕ) (j' : Fin (K n).eventCount) (τ : Icc (0 : ℝ) (K n).toHistory.horizon)
    (hτ1 : (K n).time j'.castSucc < τ) (hτ2 : (τ : ℝ) < (K n).time j'.succ)
    (hav : aSeed n ≤ τ) (hvs : τ ≤ σ n) (hvL : (σ n : ℝ) - L n ^ 2 / R n ≤ (τ : ℝ))
    (h1 : (K n).toHistory.activeStage (aSeed n) ≤ j'.castSucc)
    (h2 : j'.castSucc ≤ (K n).toHistory.activeStage (Tn n)) (x : ((K n).stage j'.castSucc).Carrier)
    (hd : riemannianEDistOf (((K n).toHistory.event j').incoming.flow.metric τ)
        ((seedTrace n).point j'.castSucc h1 h2) x ≤
      riemannianEDistOf ((K n).toHistory.stageMetric ((K n).toHistory.activeStage (σ n))
          (σ n))
        ((seedTrace n).point ((K n).toHistory.activeStage (σ n))
          ((K n).toHistory.activeStage_mono (has n))
          ((K n).toHistory.activeStage_mono (hsT n))) (y n) +
        ENNReal.ofReal (L n / Real.sqrt (R n)))
    (z : ((K n).toHistory.stageAt τ).Carrier) (hzx : HEq z x)
    (hR : Cg * R n ≤
      metricScalarAt ((K n).toHistory.stageMetric ((K n).toHistory.activeStage τ) τ) z) :
    (K n).toHistory.HasSpatialCanonicalTimeControl eps C1 C2 Ctime τ z := by
  have hact := (K n).activeStage_eq_castSucc j' τ hτ1 hτ2
  have key : ∀ (k : Fin ((K n).toHistory.eventCount + 1))
      (_hk : (K n).toHistory.activeStage τ = k)
      (h1' : (K n).toHistory.activeStage (aSeed n) ≤ k)
      (h2' : k ≤ (K n).toHistory.activeStage (Tn n)) (x' : ((K n).toHistory.stage k).Carrier),
      HEq z x' →
      riemannianEDistOf ((K n).toHistory.stageMetric k τ) ((seedTrace n).point k h1' h2') x' ≤
        riemannianEDistOf ((K n).toHistory.stageMetric ((K n).toHistory.activeStage (σ n))
            (σ n))
          ((seedTrace n).point ((K n).toHistory.activeStage (σ n))
            ((K n).toHistory.activeStage_mono (has n))
            ((K n).toHistory.activeStage_mono (hsT n))) (y n) +
          ENNReal.ofReal (L n / Real.sqrt (R n)) →
      riemannianEDistOf ((K n).toHistory.stageMetric ((K n).toHistory.activeStage τ) τ)
          ((seedTrace n).point ((K n).toHistory.activeStage τ)
            ((K n).toHistory.activeStage_mono hav)
            ((K n).toHistory.activeStage_mono (hvs.trans (hsT n)))) z ≤
        riemannianEDistOf ((K n).toHistory.stageMetric ((K n).toHistory.activeStage (σ n))
            (σ n))
          ((seedTrace n).point ((K n).toHistory.activeStage (σ n))
            ((K n).toHistory.activeStage_mono (has n))
            ((K n).toHistory.activeStage_mono (hsT n))) (y n) +
          ENNReal.ofReal (L n / Real.sqrt (R n)) := by
    intro k hk
    subst hk
    intro h1' h2' x' hzx' hd'
    rw [eq_of_heq hzx']
    exact hd'
  have hd' : riemannianEDistOf ((K n).toHistory.stageMetric j'.castSucc τ)
      ((seedTrace n).point j'.castSucc h1 h2) x ≤
      riemannianEDistOf ((K n).toHistory.stageMetric ((K n).toHistory.activeStage (σ n))
          (σ n))
        ((seedTrace n).point ((K n).toHistory.activeStage (σ n))
          ((K n).toHistory.activeStage_mono (has n))
          ((K n).toHistory.activeStage_mono (hsT n))) (y n) +
        ENNReal.ofReal (L n / Real.sqrt (R n)) := by
    rw [EventData.ObservedHistory.stageMetric_castSucc_apply]
    exact hd
  exact hgood n τ hav hvs hvL z (key j'.castSucc hact h1 h2 x hzx hd') hR

theorem pickedCenterStepOne_of_hgood
    (hgood : EventData.ObservedHistory.HgoodCg Cg (fun n => (K n).toHistory) Tn aSeed σ haT hsT has pT
      seedTrace y R L eps C1 C2 Ctime)
    (n : ℕ) {Dw Dc Tc θ Λ qthr : ℝ} (hRn : 0 < R n) (hDc : 0 ≤ Dc) (hDcL : 4 * Dc ≤ 3 * L n)
    (hθ : 0 ≤ θ) (hTL : Tc + θ ≤ L n ^ 2) (haS : (aSeed n : ℝ) ≤ (σ n : ℝ) - (Tc + θ) / R n)
    (hΛ : Cg ≤ Λ) (hqΛ : qthr < Λ * R n)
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
    (hWS : PickedCenterWindowSeed Dw Dc Tc θ (R n) qthr (K n) (σ n) (y n) O
      (riemannianEDistOf ((K n).toHistory.stageMetric ((K n).toHistory.activeStage (σ n))
           (σ n))
         ((seedTrace n).point ((K n).toHistory.activeStage (σ n))
           ((K n).toHistory.activeStage_mono (has n))
           ((K n).toHistory.activeStage_mono (hsT n))) (y n) +
        ENNReal.ofReal (L n / Real.sqrt (R n)))) :
    PickedCenterStepOne Dw Dc Tc θ (R n) Λ eps C1 C2 Ctime (K n) (σ n) (y n) := by
  intro j' v hv1 hv2 hvT hvσ x₁ hx₁ hjσ tr x hx v' hv'θ hv'v hv'1 z hzx hRz
  have hL0 : 0 ≤ L n := by linarith
  have hs : 0 < Real.sqrt (R n) := Real.sqrt_pos.2 hRn
  have hTR : Tc / R n ≤ (Tc + θ) / R n := div_le_div_of_nonneg_right (by linarith) hRn.le
  have hθR : (Tc + θ) / R n = Tc / R n + θ / R n := add_div _ _ _
  have hLR : (Tc + θ) / R n ≤ L n ^ 2 / R n := div_le_div_of_nonneg_right hTL hRn.le
  have hv'2 : (v' : ℝ) < (K n).time j'.succ := lt_of_le_of_lt hv'v hv2
  have hact := (K n).activeStage_eq_castSucc j' v' hv'1 hv'2
  have hav' : aSeed n ≤ v' := by
    change (aSeed n : ℝ) ≤ v'
    linarith
  have hvs' : v' ≤ σ n := by
    change (v' : ℝ) ≤ σ n
    linarith
  have hvL' : (σ n : ℝ) - L n ^ 2 / R n ≤ (v' : ℝ) := by linarith
  have h1 : (K n).toHistory.activeStage (aSeed n) ≤ j'.castSucc := by
    rw [← hact]
    exact (K n).toHistory.activeStage_mono hav'
  have h2 : j'.castSucc ≤ (K n).toHistory.activeStage (Tn n) := by
    rw [← hact]
    exact (K n).toHistory.activeStage_mono (hvs'.trans (hsT n))
  have hRz' : Cg * R n ≤
      metricScalarAt ((K n).toHistory.stageMetric ((K n).toHistory.activeStage v') v') z :=
    (mul_le_mul_of_nonneg_right hΛ hRn.le).trans hRz
  have hd : riemannianEDistOf (((K n).toHistory.event j').incoming.flow.metric v')
      ((seedTrace n).point j'.castSucc h1 h2) x ≤
      riemannianEDistOf ((K n).toHistory.stageMetric ((K n).toHistory.activeStage (σ n))
          (σ n))
        ((seedTrace n).point ((K n).toHistory.activeStage (σ n))
          ((K n).toHistory.activeStage_mono (has n))
          ((K n).toHistory.activeStage_mono (hsT n))) (y n) +
        ENNReal.ofReal (L n / Real.sqrt (R n)) := by
    rcases eq_or_lt_of_le hv'v with heq | hlt
    · rw [heq]
      exact (seed_dist_slice_le (haT := haT) (hsT := hsT) (has := has) n hRn hL0 hDc hdl
        (by linarith) j' v hv1 hv2 hvT hvσ x₁ hx₁ hjσ tr x hx h1 h2).trans
          (add_le_add le_rfl (ENNReal.ofReal_le_ofReal
            (div_le_div_of_nonneg_right (by linarith) hs.le)))
    · have hq : qthr < ((K n).toHistory.event j').incoming.flow.scalar v' x :=
        hqΛ.trans_le (scalar_le_of_heq (K n) j' v' hv'1 hv'2 z x hzx hRz)
      have h := hWS j' v hv1 hv2 hvT hvσ x₁ hx₁ hjσ tr x hx v' ⟨hv'1, hlt⟩ hv'θ hq
      rwa [hO j' h1 h2] at h
  exact hasSpatialCanonicalTimeControl_of_seedDistance hgood n j' v' hv'1 hv'2 hav' hvs' hvL' h1 h2 x hd z hzx hRz'

theorem pickedCenterStepOne_slice_of_hgood
    (hgood : EventData.ObservedHistory.HgoodCg Cg (fun n => (K n).toHistory) Tn aSeed σ haT hsT has pT
      seedTrace y R L eps C1 C2 Ctime)
    (n : ℕ) {Dw Dc Tc Λ : ℝ} (hRn : 0 < R n) (hDc : 0 ≤ Dc) (hDcL : 4 * Dc ≤ 3 * L n)
    (hTL : Tc ≤ L n ^ 2) (haS : (aSeed n : ℝ) ≤ (σ n : ℝ) - Tc / R n) (hΛ : Cg ≤ Λ)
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
    (v' : Icc (0 : ℝ) (K n).toHistory.horizon) (hv'v : (v' : ℝ) = v)
    (z : ((K n).toHistory.stageAt v').Carrier) (hzx : HEq z x)
    (hRz : Λ * R n ≤
      metricScalarAt ((K n).toHistory.stageMetric ((K n).toHistory.activeStage v') v') z) :
    (K n).toHistory.HasSpatialCanonicalTimeControl eps C1 C2 Ctime v' z := by
  have hL0 : 0 ≤ L n := by linarith
  have hs : 0 < Real.sqrt (R n) := Real.sqrt_pos.2 hRn
  have hLR : Tc / R n ≤ L n ^ 2 / R n := div_le_div_of_nonneg_right hTL hRn.le
  have hv'1 : (K n).time j'.castSucc < v' := by rw [hv'v]; exact hv1
  have hv'2 : (v' : ℝ) < (K n).time j'.succ := by rw [hv'v]; exact hv2
  have hav' : aSeed n ≤ v' := by
    change (aSeed n : ℝ) ≤ v'
    linarith
  have hvs' : v' ≤ σ n := by
    change (v' : ℝ) ≤ σ n
    linarith
  have hvL' : (σ n : ℝ) - L n ^ 2 / R n ≤ (v' : ℝ) := by linarith
  have hd : riemannianEDistOf (((K n).toHistory.event j').incoming.flow.metric v')
      ((seedTrace n).point j'.castSucc h1 h2) x ≤
      riemannianEDistOf ((K n).toHistory.stageMetric ((K n).toHistory.activeStage (σ n))
          (σ n))
        ((seedTrace n).point ((K n).toHistory.activeStage (σ n))
          ((K n).toHistory.activeStage_mono (has n))
          ((K n).toHistory.activeStage_mono (hsT n))) (y n) +
        ENNReal.ofReal (L n / Real.sqrt (R n)) := by
    rw [hv'v]
    exact (seed_dist_slice_le (haT := haT) (hsT := hsT) (has := has) n hRn hL0 hDc hdl haS
      j' v hv1 hv2 hvT hvσ x₁ hx₁ hjσ tr x hx h1 h2).trans
        (add_le_add le_rfl (ENNReal.ofReal_le_ofReal
          (div_le_div_of_nonneg_right (by linarith) hs.le)))
  exact hasSpatialCanonicalTimeControl_of_seedDistance hgood n j' v' hv'1 hv'2 hav' hvs' hvL' h1 h2 x hd z hzx
    ((mul_le_mul_of_nonneg_right hΛ hRn.le).trans hRz)

theorem pickedCenterFootprint (n : ℕ) {Dw Dc Tc θ ℓ A r : ℝ} (hRn : 0 < R n)
    (hDc : 0 ≤ Dc) (hθ : 0 ≤ θ) (hℓ : 0 < ℓ)
    (hLR : 4 * (Dc + 8 * θ / (ℓ * Real.sqrt (R n))) ≤ 3 * L n)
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
    (hRic : ∀ t : ℝ, v - θ / R n < t → t < v → (K n).time j'.castSucc < t →
      ∀ (yy : ((K n).stage j'.castSucc).Carrier) (ξ : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel yy),
        (riemannianEDistOf (((K n).toHistory.event j').incoming.flow.metric t)
            ((seedTrace n).point j'.castSucc h1 h2) yy < ENNReal.ofReal ℓ ∨
          riemannianEDistOf (((K n).toHistory.event j').incoming.flow.metric t) x yy <
            ENNReal.ofReal ℓ) →
        ricciTensor (((K n).toHistory.event j').incoming.flow.metric t) yy ξ ξ ≤
          (3 / ℓ ^ 2) * (((K n).toHistory.event j').incoming.flow.metric t).inner yy ξ ξ)
    (τ : ℝ) (hτ1 : v - θ / R n ≤ τ) (hτ2 : τ ≤ v) (hτ3 : (K n).time j'.castSucc < τ) :
    riemannianEDistOf (((K n).toHistory.event j').incoming.flow.metric τ)
        ((seedTrace n).point j'.castSucc h1 h2) x < ENNReal.ofReal (A * r) := by
  have hs : 0 < Real.sqrt (R n) := Real.sqrt_pos.2 hRn
  have hX0 : 0 ≤ 8 * θ / (ℓ * Real.sqrt (R n)) :=
    div_nonneg (mul_nonneg (by norm_num) hθ) (mul_pos hℓ hs).le
  have hL0 : 0 ≤ L n := by linarith only [hLR, hDc, hX0]
  have hslice := seed_dist_slice_le (haT := haT) (hsT := hsT) (has := has) n hRn hL0 hDc hdl
    haS j' v hv1 hv2 hvT hvσ x₁ hx₁ hjσ tr x hx h1 h2
  have hnext : ∀ e : Fin (K n).toHistory.eventCount, j'.castSucc = e.castSucc →
      v < (K n).toHistory.time e.succ := by
    intro e he
    obtain rfl := Fin.castSucc_injective _ he
    exact hv2
  have hhor : v ≤ (K n).toHistory.horizon := hvσ.trans (σ n).2.2
  have hRic' : ∀ t ∈ Ioo τ v, ∀ yy : ((K n).toHistory.stage j'.castSucc).Carrier,
      ∀ ξ : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel yy,
      (riemannianEDistOf ((K n).toHistory.stageMetric j'.castSucc t)
          ((seedTrace n).point j'.castSucc h1 h2) yy < ENNReal.ofReal ℓ ∨
        riemannianEDistOf ((K n).toHistory.stageMetric j'.castSucc t) x yy <
          ENNReal.ofReal ℓ) →
      ricciTensor ((K n).toHistory.stageMetric j'.castSucc t) yy ξ ξ ≤
        (3 / ℓ ^ 2) * ((K n).toHistory.stageMetric j'.castSucc t).inner yy ξ ξ := by
    intro t ht yy ξ hyy
    rw [EventData.ObservedHistory.stageMetric_castSucc_apply] at hyy ⊢
    exact hRic t (lt_of_le_of_lt hτ1 ht.1) ht.2 (lt_trans hτ3 ht.1) yy ξ hyy
  have hdist := EventData.ObservedHistory.smooth_distance_distortion (K n).toHistory j'.castSucc hℓ
    hτ2 hτ3.le hnext hhor ((seedTrace n).point j'.castSucc h1 h2) x hRic'
  rw [EventData.ObservedHistory.stageMetric_castSucc_apply,
    EventData.ObservedHistory.stageMetric_castSucc_apply] at hdist
  have hlen : 8 / ℓ * (v - τ) ≤ 8 * θ / (ℓ * Real.sqrt (R n)) / Real.sqrt (R n) := by
    have hsR : Real.sqrt (R n) * Real.sqrt (R n) = R n := Real.mul_self_sqrt hRn.le
    have hvτ : v - τ ≤ θ / R n := by linarith only [hτ1]
    rw [div_div, mul_assoc, hsR]
    calc 8 / ℓ * (v - τ) ≤ 8 / ℓ * (θ / R n) :=
          mul_le_mul_of_nonneg_left hvτ (div_nonneg (by norm_num) hℓ.le)
      _ = 8 * θ / (ℓ * R n) := by ring
  have hfin : (riemannianEDistOf ((K n).toHistory.stageMetric ((K n).toHistory.activeStage (σ n))
                    (σ n))
                  ((seedTrace n).point ((K n).toHistory.activeStage (σ n))
                    ((K n).toHistory.activeStage_mono (has n))
                    ((K n).toHistory.activeStage_mono (hsT n))) (y n)) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (le_self_add.trans hdσ)
  have ha0 : 0 ≤ (L n / 4 + Dc) / Real.sqrt (R n) :=
    div_nonneg (add_nonneg (div_nonneg hL0 (by norm_num)) hDc) hs.le
  have hc0 : 0 ≤ 8 * θ / (ℓ * Real.sqrt (R n)) / Real.sqrt (R n) := div_nonneg hX0 hs.le
  have hsum : (L n / 4 + Dc) / Real.sqrt (R n) +
      8 * θ / (ℓ * Real.sqrt (R n)) / Real.sqrt (R n) < (L n + 1) / Real.sqrt (R n) := by
    rw [← add_div]
    exact div_lt_div_of_pos_right (by linarith only [hLR]) hs
  calc riemannianEDistOf (((K n).toHistory.event j').incoming.flow.metric τ)
        ((seedTrace n).point j'.castSucc h1 h2) x
      ≤ riemannianEDistOf (((K n).toHistory.event j').incoming.flow.metric v)
          ((seedTrace n).point j'.castSucc h1 h2) x + ENNReal.ofReal (8 / ℓ * (v - τ)) := hdist
    _ ≤ (riemannianEDistOf ((K n).toHistory.stageMetric ((K n).toHistory.activeStage (σ n))
              (σ n))
            ((seedTrace n).point ((K n).toHistory.activeStage (σ n))
              ((K n).toHistory.activeStage_mono (has n))
              ((K n).toHistory.activeStage_mono (hsT n))) (y n) +
          ENNReal.ofReal ((L n / 4 + Dc) / Real.sqrt (R n))) +
        ENNReal.ofReal (8 * θ / (ℓ * Real.sqrt (R n)) / Real.sqrt (R n)) :=
        add_le_add hslice (ENNReal.ofReal_le_ofReal hlen)
    _ = riemannianEDistOf ((K n).toHistory.stageMetric ((K n).toHistory.activeStage (σ n))
            (σ n))
          ((seedTrace n).point ((K n).toHistory.activeStage (σ n))
            ((K n).toHistory.activeStage_mono (has n))
            ((K n).toHistory.activeStage_mono (hsT n))) (y n) +
          ENNReal.ofReal ((L n / 4 + Dc) / Real.sqrt (R n) +
            8 * θ / (ℓ * Real.sqrt (R n)) / Real.sqrt (R n)) := by
        rw [add_assoc, ← ENNReal.ofReal_add ha0 hc0]
    _ < riemannianEDistOf ((K n).toHistory.stageMetric ((K n).toHistory.activeStage (σ n))
            (σ n))
          ((seedTrace n).point ((K n).toHistory.activeStage (σ n))
            ((K n).toHistory.activeStage_mono (has n))
            ((K n).toHistory.activeStage_mono (hsT n))) (y n) +
          ENNReal.ofReal ((L n + 1) / Real.sqrt (R n)) :=
        ENNReal.add_lt_add_left hfin
          ((ENNReal.ofReal_lt_ofReal_iff
            (div_pos (add_pos_of_nonneg_of_pos hL0 zero_lt_one) hs)).2 hsum)
    _ ≤ ENNReal.ofReal (A * r) := hdσ

theorem pickedCenterKappa_of_fresh (n : ℕ) {Dw Dc Tc θ ρ κ ℓ A r Tκ : ℝ}
    {nr : ℝ → ℝ} (hRn : 0 < R n) (hDc : 0 ≤ Dc) (hθ : 0 ≤ θ) (hℓ : 0 < ℓ)
    (hLR : 4 * (Dc + 8 * θ / (ℓ * Real.sqrt (R n))) ≤ 3 * L n)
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
    (h2 : j'.castSucc ≤ (K n).toHistory.activeStage (Tn n))
    (hRic : ∀ t : ℝ, v - θ / R n < t → t < v → (K n).time j'.castSucc < t →
      ∀ (yy : ((K n).stage j'.castSucc).Carrier) (ξ : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel yy),
        (riemannianEDistOf (((K n).toHistory.event j').incoming.flow.metric t)
            ((seedTrace n).point j'.castSucc h1 h2) yy < ENNReal.ofReal ℓ ∨
          riemannianEDistOf (((K n).toHistory.event j').incoming.flow.metric t) x yy <
            ENNReal.ofReal ℓ) →
        ricciTensor (((K n).toHistory.event j').incoming.flow.metric t) yy ξ ξ ≤
          (3 / ℓ ^ 2) * (((K n).toHistory.event j').incoming.flow.metric t).inner yy ξ ξ) :
    ∀ (τ : Icc (0 : ℝ) (K n).toHistory.horizon),
      v - θ / R n ≤ (τ : ℝ) → (τ : ℝ) ≤ v →
      (K n).time j'.castSucc < τ → (τ : ℝ) < (K n).time j'.succ →
      ∀ zz : ((K n).toHistory.stageAt τ).Carrier, HEq zz x →
      ∀ b : ℝ, 0 < b → b ≤ ρ → (K n).toHistory.isParabolicallyRmControlledBall τ zz b →
        ENNReal.ofReal κ * ENNReal.ofReal b ^ 3 ≤
          riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel ((K n).toHistory.stageAt τ).Carrier
            ((K n).toHistory.stageMetric ((K n).toHistory.activeStage τ) τ)
            (riemannianBallOf ((K n).toHistory.stageMetric ((K n).toHistory.activeStage τ) τ)
              zz b) := by
  intro τ hτ1 hτ2 hτ3 hτ4 zz hzz b hb hbρ hball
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
    exact pickedCenterFootprint (haT := haT) (hsT := hsT) (has := has) n hRn hDc hθ hℓ hLR
      hdσ hdl (by linarith) j' v hv1 hv2 hvT hvσ x₁ hx₁ hjσ tr x hx h1 h2 hRic τ hτ1 hτ2 hτ3
  have hx' := key j'.castSucc hact h1 h2 x hzz hd'
  have h := hW (Tn n) (pT n) r hTκ htime hsmall hvol hnr (aSeed n) (haT n) hclock (seedTrace n)
    τ hav hvt (by linarith) zz hx' b hb.le (by linarith) hball
  rw [ENNReal.ofReal_mul hκ, ENNReal.ofReal_pow hb.le] at h
  exact h

theorem pickedCenterNeighborhood_of_hgood_fresh
    (hgood : EventData.ObservedHistory.HgoodCg Cg (fun n => (K n).toHistory) Tn aSeed σ haT hsT has pT
      seedTrace y R L eps C1 C2 Ctime)
    (n : ℕ) {Dw Dc Tc θ qthr ρ κ ℓ A r Tκ : ℝ} {nr : ℝ → ℝ} {Cgrad : ℝ≥0}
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
    (hWS : PickedCenterWindowSeed Dw Dc Tc θ (R n) qthr (K n) (σ n) (y n) O
      (riemannianEDistOf ((K n).toHistory.stageMetric ((K n).toHistory.activeStage (σ n))
           (σ n))
         ((seedTrace n).point ((K n).toHistory.activeStage (σ n))
           ((K n).toHistory.activeStage_mono (has n))
           ((K n).toHistory.activeStage_mono (hsT n))) (y n) +
        ENNReal.ofReal (L n / Real.sqrt (R n))))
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
      ENNReal.ofReal ((L n + 1) / Real.sqrt (R n)) ≤ ENNReal.ofReal (A * r))
    (hRic : ∀ (j' : Fin (K n).eventCount) (v : ℝ), (K n).time j'.castSucc < v →
        v < (K n).time j'.succ → (σ n : ℝ) - Tc / R n ≤ v → v ≤ σ n →
      ∀ x₁ ∈ riemannianBallOf ((K n).toHistory.stageMetric ((K n).toHistory.activeStage (σ n))
          (σ n)) (y n) (Dw / Real.sqrt (R n)),
      ∀ (hjσ : j'.castSucc ≤ (K n).toHistory.activeStage (σ n))
        (tr : Surgery.Topology.BackwardPointTrace (K n).toHistory j'.castSucc
          ((K n).toHistory.activeStage (σ n)) hjσ x₁),
      ∀ x ∈ riemannianBallOf (((K n).toHistory.event j').incoming.flow.metric v)
          (tr.point j'.castSucc le_rfl hjσ) (Dc / Real.sqrt (R n)),
      ∀ (h1 : (K n).toHistory.activeStage (aSeed n) ≤ j'.castSucc)
        (h2 : j'.castSucc ≤ (K n).toHistory.activeStage (Tn n)),
      ∀ t : ℝ, v - θ / R n < t → t < v → (K n).time j'.castSucc < t →
      ∀ (yy : ((K n).stage j'.castSucc).Carrier) (ξ : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel yy),
        (riemannianEDistOf (((K n).toHistory.event j').incoming.flow.metric t)
            ((seedTrace n).point j'.castSucc h1 h2) yy < ENNReal.ofReal ℓ ∨
          riemannianEDistOf (((K n).toHistory.event j').incoming.flow.metric t) x yy <
            ENNReal.ofReal ℓ) →
        ricciTensor (((K n).toHistory.event j').incoming.flow.metric t) yy ξ ξ ≤
          (3 / ℓ ^ 2) * (((K n).toHistory.event j').incoming.flow.metric t).inner yy ξ ξ) :
    PickedCenterNeighborhood Dw Dc Tc θ (R n) qthr ρ κ eps C1 C2 Cgrad (K n) (σ n)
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
  refine ⟨fun hqx => ?_, fun v' hv' hv'θ hqx ξ => ?_, ?_⟩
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
    have hd := hWS j' v hv1 hv2 hvT hvσ x₁ hx₁ hjσ tr x hx v' hv' hv'θ hqx
    rw [hO j' h1 h2] at hd
    obtain ⟨W, -⟩ := witness_of_seedDist hgood n j' τ hv'.1 hv'2 hav' hvs' hvL' h1 h2 x hd
      (hq.trans hqx.le)
    have hR0 : 0 ≤ ((K n).toHistory.event j').incoming.flow.scalar v' x := W.Q_pos.le
    exact (W.gradient ξ).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hC2 hR0) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))
  · exact pickedCenterKappa_of_fresh (haT := haT) (hsT := hsT) (has := has) n hRn hDc hθ hℓ
      hLR hdσ hdl (by linarith) hW hTκ htime hsmall hvol hnr hclock hwinF hρ hκ j' v hv1 hv2 hvT
      hvσ x₁ hx₁ hjσ tr x hx h1 h2
      (hRic j' v hv1 hv2 hvT hvσ x₁ hx₁ hjσ tr x hx h1 h2)

end PerCenter

end DifferentialGeometry.RicciFlow.LongTime
