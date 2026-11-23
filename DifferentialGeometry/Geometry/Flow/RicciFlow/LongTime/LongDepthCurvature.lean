module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.Backward.Defs
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.HistoryRestriction
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Geometry.Euclidean.Inversion.Calculus
public import Mathlib.Geometry.Manifold.VectorBundle.Pullback
public import Mathlib.Order.Interval.Set.IsoIoo
public import DifferentialGeometry.Analysis.Asymptotics.LimsupDecay
public import DifferentialGeometry.Analysis.Calculus.Derivative.ProductTest
public import DifferentialGeometry.Analysis.Integration.ChangeOfVariables.Quadratic
public import DifferentialGeometry.Topology.Order.Interval
public import DifferentialGeometry.Topology.Sequences.DiagonalSubsequence
public import DifferentialGeometry.Topology.UniformSpace.Periodic

@[expose] public section

open DifferentialGeometry.CheegerGromovCompactness

set_option autoImplicit false

noncomputable section

open Set Function Filter
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Integral.Measure
open scoped Manifold NNReal Topology ContDiff ENNReal

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

def ObservedHistory.longDepthExitGuard (Kh : ℕ → ObservedHistory.{u})
    (Tn aSeed σ : ∀ n, Icc (0 : ℝ) (Kh n).horizon)
    (haT : ∀ n, aSeed n ≤ Tn n) (hsT : ∀ n, σ n ≤ Tn n) (has : ∀ n, aSeed n ≤ σ n)
    (pT : ∀ n, ((Kh n).stageAt (Tn n)).Carrier)
    (seedTrace : ∀ n, BackwardPointTrace (Kh n) ((Kh n).activeStage (aSeed n))
      ((Kh n).activeStage (Tn n)) ((Kh n).activeStage_mono (haT n)) (pT n))
    (y : ∀ n, ((Kh n).stageAt (σ n)).Carrier) (R L : ℕ → ℝ)
    (n : ℕ) (j' : Fin (Kh n).eventCount)
    (h1 : (Kh n).activeStage (aSeed n) ≤ j'.castSucc)
    (h2 : j'.castSucc ≤ (Kh n).activeStage (Tn n)) (s : ℝ)
    (x : ((Kh n).stage j'.castSucc).Carrier) : Prop :=
  riemannianEDistOf (((Kh n).event j').incoming.flow.base.metric s)
      ((seedTrace n).point j'.castSucc h1 h2) x ≤
    riemannianEDistOf ((Kh n).stageMetric ((Kh n).activeStage (σ n)) (σ n))
        ((seedTrace n).point ((Kh n).activeStage (σ n)) ((Kh n).activeStage_mono (has n))
          ((Kh n).activeStage_mono (hsT n))) (y n) +
      ENNReal.ofReal (L n / Real.sqrt (R n))

def ObservedHistory.longDepthCurvatureAdmission (Kh : ℕ → ObservedHistory.{u})
    (Tn aSeed σ : ∀ n, Icc (0 : ℝ) (Kh n).horizon)
    (haT : ∀ n, aSeed n ≤ Tn n) (hsT : ∀ n, σ n ≤ Tn n) (has : ∀ n, aSeed n ≤ σ n)
    (pT : ∀ n, ((Kh n).stageAt (Tn n)).Carrier)
    (seedTrace : ∀ n, BackwardPointTrace (Kh n) ((Kh n).activeStage (aSeed n))
      ((Kh n).activeStage (Tn n)) ((Kh n).activeStage_mono (haT n)) (pT n))
    (y : ∀ n, ((Kh n).stageAt (σ n)).Carrier) (R L : ℕ → ℝ) (B : ℝ) : Prop :=
  ∀ Rad σ₁ σ₂ : ℝ, σ₁ ≤ σ₂ → σ₂ < 0 → ∀ Dw Dd : ℝ, 0 < Dw → 0 < Dd →
    ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ n in atTop,
    ∀ (j' : Fin (Kh n).eventCount) (v : ℝ), (Kh n).time j'.castSucc < v →
      v < (Kh n).time j'.succ → (σ n : ℝ) + σ₁ / R n ≤ v → v ≤ σ n + σ₂ / R n →
    ∀ x₁ ∈ riemannianBallOf ((Kh n).stageMetric ((Kh n).activeStage (σ n)) (σ n)) (y n)
        (Dw / Real.sqrt (R n)),
    ∀ (hjσ : j'.castSucc ≤ (Kh n).activeStage (σ n))
      (tr : BackwardPointTrace (Kh n) j'.castSucc ((Kh n).activeStage (σ n)) hjσ x₁),
    ∀ (h1 : (Kh n).activeStage (aSeed n) ≤ j'.castSucc)
      (h2 : j'.castSucc ≤ (Kh n).activeStage (Tn n)) (w : ((Kh n).stage j'.castSucc).Carrier),
      riemannianEDistOf (((Kh n).event j').incoming.flow.base.metric v)
          ((seedTrace n).point j'.castSucc h1 h2) w ≤
        riemannianEDistOf ((Kh n).stageMetric ((Kh n).activeStage (σ n)) (σ n))
            ((seedTrace n).point ((Kh n).activeStage (σ n)) ((Kh n).activeStage_mono (has n))
              ((Kh n).activeStage_mono (hsT n))) (y n) +
          ENNReal.ofReal (L n / 2 / Real.sqrt (R n)) →
      riemannianEDistOf (((Kh n).event j').incoming.flow.base.metric v)
          (tr.point j'.castSucc le_rfl hjσ) w < ENNReal.ofReal (Dd / Real.sqrt (R n)) →
      R n ≤ ((Kh n).event j').incoming.flow.scalar v w →
      ∀ x ∈ riemannianBallOf (((Kh n).event j').incoming.flow.base.metric v) w
          (Rad / Real.sqrt (((Kh n).event j').incoming.flow.scalar v w)),
      ∀ s : ℝ, v - B / ((Kh n).event j').incoming.flow.scalar v w ≤ s → s ≤ v →
        (Kh n).time j'.castSucc < s →
        Topology.ObservedHistory.longDepthExitGuard Kh Tn aSeed σ haT hsT has pT seedTrace y R L n j' h1 h2 s x →
        ∀ z : ((Kh n).stage j'.castSucc).Carrier,
          riemannianEDistOf (((Kh n).event j').incoming.flow.base.metric s) x z <
              ENNReal.ofReal
                (1 / Real.sqrt (C * ((Kh n).event j').incoming.flow.scalar v w)) →
            ((Kh n).event j').incoming.flow.scalar s z ≤
              C * ((Kh n).event j').incoming.flow.scalar v w

theorem ObservedHistory.scalar_bound_first_exit_of_long_depth_admission (Kh : ℕ → ObservedHistory.{u})
    (Tn aSeed σ : ∀ n, Icc (0 : ℝ) (Kh n).horizon)
    (haT : ∀ n, aSeed n ≤ Tn n) (hsT : ∀ n, σ n ≤ Tn n) (has : ∀ n, aSeed n ≤ σ n)
    (pT : ∀ n, ((Kh n).stageAt (Tn n)).Carrier)
    (seedTrace : ∀ n, BackwardPointTrace (Kh n) ((Kh n).activeStage (aSeed n))
      ((Kh n).activeStage (Tn n)) ((Kh n).activeStage_mono (haT n)) (pT n))
    (y : ∀ n, ((Kh n).stageAt (σ n)).Carrier) (R L : ℕ → ℝ)
    (hU : ∀ B : ℝ, Topology.ObservedHistory.longDepthCurvatureAdmission Kh Tn aSeed σ haT hsT has pT seedTrace y R L B) :
    ∀ Rad B σ₁ σ₂ : ℝ, σ₁ ≤ σ₂ → σ₂ < 0 → ∀ Dw Dd : ℝ, 0 < Dw → 0 < Dd →
      ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ n in atTop,
      ∀ (j' : Fin (Kh n).eventCount) (v : ℝ), (Kh n).time j'.castSucc < v →
        v < (Kh n).time j'.succ → (σ n : ℝ) + σ₁ / R n ≤ v → v ≤ σ n + σ₂ / R n →
      ∀ x₁ ∈ riemannianBallOf ((Kh n).stageMetric ((Kh n).activeStage (σ n)) (σ n)) (y n)
          (Dw / Real.sqrt (R n)),
      ∀ (hjσ : j'.castSucc ≤ (Kh n).activeStage (σ n))
        (tr : BackwardPointTrace (Kh n) j'.castSucc ((Kh n).activeStage (σ n)) hjσ x₁),
      ∀ (h1 : (Kh n).activeStage (aSeed n) ≤ j'.castSucc)
        (h2 : j'.castSucc ≤ (Kh n).activeStage (Tn n)) (w : ((Kh n).stage j'.castSucc).Carrier),
        riemannianEDistOf (((Kh n).event j').incoming.flow.base.metric v)
            ((seedTrace n).point j'.castSucc h1 h2) w ≤
          riemannianEDistOf ((Kh n).stageMetric ((Kh n).activeStage (σ n)) (σ n))
              ((seedTrace n).point ((Kh n).activeStage (σ n)) ((Kh n).activeStage_mono (has n))
                ((Kh n).activeStage_mono (hsT n))) (y n) +
            ENNReal.ofReal (L n / 2 / Real.sqrt (R n)) →
        riemannianEDistOf (((Kh n).event j').incoming.flow.base.metric v)
            (tr.point j'.castSucc le_rfl hjσ) w < ENNReal.ofReal (Dd / Real.sqrt (R n)) →
        R n ≤ ((Kh n).event j').incoming.flow.scalar v w →
        ∀ x ∈ riemannianBallOf (((Kh n).event j').incoming.flow.base.metric v) w
            (Rad / Real.sqrt (((Kh n).event j').incoming.flow.scalar v w)),
        ∀ s : ℝ, v - B / ((Kh n).event j').incoming.flow.scalar v w ≤ s → s ≤ v →
          (Kh n).time j'.castSucc < s →
          riemannianEDistOf (((Kh n).event j').incoming.flow.base.metric s)
              ((seedTrace n).point j'.castSucc h1 h2) x ≤
            riemannianEDistOf ((Kh n).stageMetric ((Kh n).activeStage (σ n)) (σ n))
                ((seedTrace n).point ((Kh n).activeStage (σ n)) ((Kh n).activeStage_mono (has n))
                  ((Kh n).activeStage_mono (hsT n))) (y n) +
              ENNReal.ofReal (L n / Real.sqrt (R n)) →
          ∀ z : ((Kh n).stage j'.castSucc).Carrier,
            riemannianEDistOf (((Kh n).event j').incoming.flow.base.metric s) x z <
                ENNReal.ofReal
                  (1 / Real.sqrt (C * ((Kh n).event j').incoming.flow.scalar v w)) →
              ((Kh n).event j').incoming.flow.scalar s z ≤
                C * ((Kh n).event j').incoming.flow.scalar v w :=
  fun Rad B σ₁ σ₂ h12 hσ₂ Dw Dd hDw hDd => hU B Rad σ₁ σ₂ h12 hσ₂ Dw Dd hDw hDd

theorem ObservedHistory.longDepthCurvatureAdmission.mono (Kh : ℕ → ObservedHistory.{u})
    (Tn aSeed σ : ∀ n, Icc (0 : ℝ) (Kh n).horizon)
    (haT : ∀ n, aSeed n ≤ Tn n) (hsT : ∀ n, σ n ≤ Tn n) (has : ∀ n, aSeed n ≤ σ n)
    (pT : ∀ n, ((Kh n).stageAt (Tn n)).Carrier)
    (seedTrace : ∀ n, BackwardPointTrace (Kh n) ((Kh n).activeStage (aSeed n))
      ((Kh n).activeStage (Tn n)) ((Kh n).activeStage_mono (haT n)) (pT n))
    (y : ∀ n, ((Kh n).stageAt (σ n)).Carrier) (R L : ℕ → ℝ) (hR : ∀ n, 0 < R n)
    {B B' : ℝ} (hBB : B ≤ B')
    (h : Topology.ObservedHistory.longDepthCurvatureAdmission Kh Tn aSeed σ haT hsT has pT seedTrace y R L B') :
    Topology.ObservedHistory.longDepthCurvatureAdmission Kh Tn aSeed σ haT hsT has pT seedTrace y R L B := by
  intro Rad σ₁ σ₂ h12 hσ₂ Dw Dd hDw hDd
  obtain ⟨C, hC, hev⟩ := h Rad σ₁ σ₂ h12 hσ₂ Dw Dd hDw hDd
  refine ⟨C, hC, hev.mono ?_⟩
  intro n hn j' v hv1 hv2 hvσ1 hvσ2 x₁ hx₁ hjσ tr h1 h2 w hwseed hwnear hRw x hx s hs1 hsv hs3
    hg z hz
  have hQ : 0 < ((Kh n).event j').incoming.flow.scalar v w := (hR n).trans_le hRw
  have hle : v - B' / ((Kh n).event j').incoming.flow.scalar v w ≤
      v - B / ((Kh n).event j').incoming.flow.scalar v w :=
    sub_le_sub_left (div_le_div_of_nonneg_right hBB hQ.le) v
  exact hn j' v hv1 hv2 hvσ1 hvσ2 x₁ hx₁ hjσ tr h1 h2 w hwseed hwnear hRw x hx s
    (hle.trans hs1) hsv hs3 hg z hz

theorem ObservedHistory.longDepthCurvatureAdmission.scalar_le_at_top (Kh : ℕ → ObservedHistory.{u})
    (Tn aSeed σ : ∀ n, Icc (0 : ℝ) (Kh n).horizon)
    (haT : ∀ n, aSeed n ≤ Tn n) (hsT : ∀ n, σ n ≤ Tn n) (has : ∀ n, aSeed n ≤ σ n)
    (pT : ∀ n, ((Kh n).stageAt (Tn n)).Carrier)
    (seedTrace : ∀ n, BackwardPointTrace (Kh n) ((Kh n).activeStage (aSeed n))
      ((Kh n).activeStage (Tn n)) ((Kh n).activeStage_mono (haT n)) (pT n))
    (y : ∀ n, ((Kh n).stageAt (σ n)).Carrier) (R L : ℕ → ℝ) (hR : ∀ n, 0 < R n)
    (hL : Tendsto L atTop atTop) {B : ℝ} (hB : 0 ≤ B)
    (h : Topology.ObservedHistory.longDepthCurvatureAdmission Kh Tn aSeed σ haT hsT has pT seedTrace y R L B)
    (Rad σ₁ σ₂ : ℝ) (h12 : σ₁ ≤ σ₂) (hσ₂ : σ₂ < 0) (Dw Dd : ℝ) (hDw : 0 < Dw) (hDd : 0 < Dd) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ n in atTop,
      ∀ (j' : Fin (Kh n).eventCount) (v : ℝ), (Kh n).time j'.castSucc < v →
        v < (Kh n).time j'.succ → (σ n : ℝ) + σ₁ / R n ≤ v → v ≤ σ n + σ₂ / R n →
      ∀ x₁ ∈ riemannianBallOf ((Kh n).stageMetric ((Kh n).activeStage (σ n)) (σ n)) (y n)
          (Dw / Real.sqrt (R n)),
      ∀ (hjσ : j'.castSucc ≤ (Kh n).activeStage (σ n))
        (tr : BackwardPointTrace (Kh n) j'.castSucc ((Kh n).activeStage (σ n)) hjσ x₁),
      ∀ (h1 : (Kh n).activeStage (aSeed n) ≤ j'.castSucc)
        (h2 : j'.castSucc ≤ (Kh n).activeStage (Tn n)) (w : ((Kh n).stage j'.castSucc).Carrier),
        riemannianEDistOf (((Kh n).event j').incoming.flow.base.metric v)
            ((seedTrace n).point j'.castSucc h1 h2) w ≤
          riemannianEDistOf ((Kh n).stageMetric ((Kh n).activeStage (σ n)) (σ n))
              ((seedTrace n).point ((Kh n).activeStage (σ n)) ((Kh n).activeStage_mono (has n))
                ((Kh n).activeStage_mono (hsT n))) (y n) +
            ENNReal.ofReal (L n / 2 / Real.sqrt (R n)) →
        riemannianEDistOf (((Kh n).event j').incoming.flow.base.metric v)
            (tr.point j'.castSucc le_rfl hjσ) w < ENNReal.ofReal (Dd / Real.sqrt (R n)) →
        R n ≤ ((Kh n).event j').incoming.flow.scalar v w →
        ∀ x ∈ riemannianBallOf (((Kh n).event j').incoming.flow.base.metric v) w
            (Rad / Real.sqrt (((Kh n).event j').incoming.flow.scalar v w)),
          ((Kh n).event j').incoming.flow.scalar v x ≤
            C * ((Kh n).event j').incoming.flow.scalar v w := by
  obtain ⟨C, hC, hev⟩ := h Rad σ₁ σ₂ h12 hσ₂ Dw Dd hDw hDd
  refine ⟨C, hC, ?_⟩
  filter_upwards [hev, hL.eventually_ge_atTop (2 * max Rad 0)] with n hn hLn
  intro j' v hv1 hv2 hvσ1 hvσ2 x₁ hx₁ hjσ tr h1 h2 w hwseed hwnear hRw x hx
  have hRn := hR n
  have hQ : 0 < ((Kh n).event j').incoming.flow.scalar v w := hRn.trans_le hRw
  have hsqR : 0 < Real.sqrt (R n) := Real.sqrt_pos.mpr hRn
  have hsq : Real.sqrt (R n) ≤ Real.sqrt (((Kh n).event j').incoming.flow.scalar v w) :=
    Real.sqrt_le_sqrt hRw
  have hRad : Rad / Real.sqrt (((Kh n).event j').incoming.flow.scalar v w) ≤
      L n / 2 / Real.sqrt (R n) :=
    calc Rad / Real.sqrt (((Kh n).event j').incoming.flow.scalar v w)
        ≤ max Rad 0 / Real.sqrt (((Kh n).event j').incoming.flow.scalar v w) :=
          div_le_div_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _)
      _ ≤ max Rad 0 / Real.sqrt (R n) :=
          div_le_div_of_nonneg_left (le_max_right _ _) hsqR hsq
      _ ≤ L n / 2 / Real.sqrt (R n) :=
          div_le_div_of_nonneg_right (by linarith) hsqR.le
  have hL0 : 0 ≤ L n / 2 / Real.sqrt (R n) := by
    have := le_max_right Rad 0
    have : 0 ≤ L n := by linarith
    positivity
  have hguard : Topology.ObservedHistory.longDepthExitGuard Kh Tn aSeed σ haT hsT has pT seedTrace y R L n j'
      h1 h2 v x := by
    unfold Topology.ObservedHistory.longDepthExitGuard
    calc riemannianEDistOf (((Kh n).event j').incoming.flow.base.metric v)
          ((seedTrace n).point j'.castSucc h1 h2) x
        ≤ riemannianEDistOf (((Kh n).event j').incoming.flow.base.metric v)
            ((seedTrace n).point j'.castSucc h1 h2) w +
          riemannianEDistOf (((Kh n).event j').incoming.flow.base.metric v) w x :=
          riemannianEDistOf_triangle _ _ _ _
      _ ≤ (riemannianEDistOf ((Kh n).stageMetric ((Kh n).activeStage (σ n)) (σ n))
              ((seedTrace n).point ((Kh n).activeStage (σ n)) ((Kh n).activeStage_mono (has n))
                ((Kh n).activeStage_mono (hsT n))) (y n) +
            ENNReal.ofReal (L n / 2 / Real.sqrt (R n))) +
          ENNReal.ofReal (L n / 2 / Real.sqrt (R n)) :=
          add_le_add hwseed (hx.le.trans (ENNReal.ofReal_le_ofReal hRad))
      _ = riemannianEDistOf ((Kh n).stageMetric ((Kh n).activeStage (σ n)) (σ n))
              ((seedTrace n).point ((Kh n).activeStage (σ n)) ((Kh n).activeStage_mono (has n))
                ((Kh n).activeStage_mono (hsT n))) (y n) +
            ENNReal.ofReal (L n / Real.sqrt (R n)) := by
          rw [add_assoc, ← ENNReal.ofReal_add hL0 hL0]
          congr 2
          ring
  have hBQ : 0 ≤ B / ((Kh n).event j').incoming.flow.scalar v w := div_nonneg hB hQ.le
  have hCQ : 0 < C * ((Kh n).event j').incoming.flow.scalar v w :=
    mul_pos (lt_of_lt_of_le one_pos hC) hQ
  have hxx : riemannianEDistOf (((Kh n).event j').incoming.flow.base.metric v) x x <
      ENNReal.ofReal (1 / Real.sqrt (C * ((Kh n).event j').incoming.flow.scalar v w)) := by
    rw [riemannianEDistOf_self]
    exact ENNReal.ofReal_pos.mpr (one_div_pos.mpr (Real.sqrt_pos.mpr hCQ))
  exact hn j' v hv1 hv2 hvσ1 hvσ2 x₁ hx₁ hjσ tr h1 h2 w hwseed hwnear hRw x hx v
    (by linarith) le_rfl hv1 hguard x hxx

end DifferentialGeometry.RicciFlow.Surgery.Topology
