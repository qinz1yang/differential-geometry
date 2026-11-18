module

public import DifferentialGeometry.Analysis.Estimates.ElementaryBounds
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.LastSlabAnchorInputs
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.PointwiseGuardEventAnchor

@[expose] public section

open DifferentialGeometry.CheegerGromovCompactness

set_option autoImplicit false

noncomputable section

open Set Function Filter
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
open scoped Manifold NNReal Topology ContDiff ENNReal

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

open DifferentialGeometry.Geometry.Neck (SpatialCanonicalWitness)

section FinalGuarded

def PickedBallShortWindowGuarded (β Rad qthr ρ κ ε C1 C2 : ℝ) (Ct Cgrad : ℝ≥0)
    (K : RetainedCoreHistory.{u}) (h : K.time (Fin.last K.eventCount) < K.horizon) (v : ℝ)
    (w : (K.stage (Fin.last K.eventCount)).Carrier) : Prop :=
  (∀ x ∈ riemannianBallOf (((K.finalSlab h).restrictIncoming le_rfl h le_rfl).flow.base.metric v) w
      (Rad / Real.sqrt (((K.finalSlab h).restrictIncoming le_rfl h le_rfl).flow.scalar v w)),
    qthr < ((K.finalSlab h).restrictIncoming le_rfl h le_rfl).flow.scalar v x →
    ∃ W : SpatialCanonicalWitness
        (((K.finalSlab h).restrictIncoming le_rfl h le_rfl).flow.base.metric v) ε C1 C2 x,
      W.capTubeHasNeckChart ε) ∧
  (∀ x ∈ riemannianBallOf (((K.finalSlab h).restrictIncoming le_rfl h le_rfl).flow.base.metric v) w
      (Rad / Real.sqrt (((K.finalSlab h).restrictIncoming le_rfl h le_rfl).flow.scalar v w)),
    ∀ v' ∈ Ioo (K.time (Fin.last K.eventCount)) v,
    v - β / ((K.finalSlab h).restrictIncoming le_rfl h le_rfl).flow.scalar v w ≤ v' →
    qthr < ((K.finalSlab h).restrictIncoming le_rfl h le_rfl).flow.scalar v' x →
    ScalarBackwardTimeGuard (((K.finalSlab h).restrictIncoming le_rfl h le_rfl).flow.scalar v) qthr Ct v
      v' x →
    ∀ ξ : TangentSpace ThreeModel x,
      |scalarDifferential ((K.finalSlab h).restrictIncoming le_rfl h le_rfl).flow v' x ξ| ≤
        Cgrad * ((K.finalSlab h).restrictIncoming le_rfl h le_rfl).flow.scalar v' x *
          Real.sqrt (((K.finalSlab h).restrictIncoming le_rfl h le_rfl).flow.scalar v' x) *
          Real.sqrt
            ((((K.finalSlab h).restrictIncoming le_rfl h le_rfl).flow.base.metric v').inner x
              ξ ξ)) ∧
  (∀ (τ : Icc (0 : ℝ) K.toHistory.horizon),
    v - β / ((K.finalSlab h).restrictIncoming le_rfl h le_rfl).flow.scalar v w ≤ (τ : ℝ) →
    (τ : ℝ) ≤ v → K.time (Fin.last K.eventCount) < τ → (τ : ℝ) < K.horizon →
    ∀ z ∈ riemannianBallOf (((K.finalSlab h).restrictIncoming le_rfl h le_rfl).flow.base.metric v) w
        (Rad / Real.sqrt (((K.finalSlab h).restrictIncoming le_rfl h le_rfl).flow.scalar v w)),
    ∀ zz : (K.toHistory.stageAt τ).Carrier, HEq zz z →
    ∀ b : ℝ, 0 < b → b ≤ ρ → K.toHistory.isParabolicallyRmControlledBall τ zz b →
      ENNReal.ofReal κ * ENNReal.ofReal b ^ 3 ≤
        riemannianVolumeMeasure ThreeModel (K.toHistory.stageAt τ).Carrier
          (K.toHistory.stageMetric (K.toHistory.activeStage τ) τ)
          (riemannianBallOf (K.toHistory.stageMetric (K.toHistory.activeStage τ) τ) zz b))

theorem pickedBallShortWindow_terminal.guarded {β Rad qthr ρ κ ε C1 C2 : ℝ} (Ct : ℝ≥0)
    {Cgrad : ℝ≥0} {K : RetainedCoreHistory.{u}} {h : K.time (Fin.last K.eventCount) < K.horizon}
    {v : ℝ} {w : (K.stage (Fin.last K.eventCount)).Carrier}
    (hw : pickedBallShortWindow_terminal β Rad qthr ρ κ ε C1 C2 Cgrad K h v w) :
    PickedBallShortWindowGuarded β Rad qthr ρ κ ε C1 C2 Ct Cgrad K h v w :=
  ⟨hw.1, fun x hx v' hv' hwin hq _ ξ => hw.2.1 x hx v' hv' hwin hq ξ, hw.2.2⟩

theorem pickedBallShortWindowGuarded_of_hgood {Cg β Rad D T κ : ℝ} {Ct Cgrad : ℝ≥0}
    (K : ℕ → RetainedCoreHistory.{u})
    {Tn aSeed σ : ∀ n, Icc (0 : ℝ) (K n).toHistory.horizon}
    {haT : ∀ n, aSeed n ≤ Tn n} {hsT : ∀ n, σ n ≤ Tn n} {has : ∀ n, aSeed n ≤ σ n}
    {pT : ∀ n, ((K n).toHistory.stageAt (Tn n)).Carrier}
    {seedTrace : ∀ n, BackwardPointTrace (K n).toHistory ((K n).toHistory.activeStage (aSeed n))
      ((K n).toHistory.activeStage (Tn n)) ((K n).toHistory.activeStage_mono (haT n)) (pT n)}
    {y : ∀ n, ((K n).toHistory.stageAt (σ n)).Carrier} {R L : ℕ → ℝ} {eps C1 C2 : ℝ}
    {Ctg : ℝ≥0}
    (hgood : ObservedHistory.HgoodCg Cg (fun n => (K n).toHistory) Tn aSeed σ haT hsT has pT
      seedTrace y R L eps C1 C2 Ctg)
    (hC2 : C2 ≤ (Cgrad : ℝ)) {t : ℕ → ℝ}
    (htl : ∀ n, (K n).time (Fin.last (K n).eventCount) < t n) (htK : ∀ n, t n < (K n).horizon)
    {yG : ∀ n, ((K n).stage (Fin.last (K n).eventCount)).Carrier}
    (hσ : ∀ n, (σ n : ℝ) = t n) (hyG : ∀ n, HEq (y n) (yG n))
    (hRn : ∀ n, R n = (((K n).finalSlab ((htl n).trans (htK n))).restrictIncoming le_rfl
      ((htl n).trans (htK n)) le_rfl).flow.scalar (t n) (yG n))
    {ρnc : ℕ → ℝ} (n : ℕ) (hRpos : 0 < R n) (hL0 : 0 ≤ L n) (hRadL : Rad ≤ L n / 2)
    (hRadD : Rad ≤ D) (hβT : β ≤ T) (hκ : 0 ≤ κ)
    (hav : (aSeed n : ℝ) ≤ σ n - β / R n) (hvL : (σ n : ℝ) - L n ^ 2 / R n ≤ σ n - β / R n)
    (hW :
        ∀ x ∈ riemannianBallOf
            ((K n).toHistory.stageMetric ((K n).toHistory.activeStage (σ n)) (σ n)) (y n)
            (Rad / Real.sqrt (R n)),
        ∀ s : ℝ, (σ n : ℝ) - β / R n ≤ s → s < σ n →
          (K n).toHistory.time ((K n).toHistory.activeStage (σ n)) < s →
          Cg * R n < metricScalarAt
            ((K n).toHistory.stageMetric ((K n).toHistory.activeStage (σ n)) s) x →
          ScalarBackwardTimeGuard
            (metricScalarAt ((K n).toHistory.stageMetric ((K n).toHistory.activeStage (σ n)) (σ n)))
            (Cg * R n) Ct (σ n) s x →
          riemannianEDistOf ((K n).toHistory.stageMetric ((K n).toHistory.activeStage (σ n)) s)
              ((seedTrace n).point ((K n).toHistory.activeStage (σ n))
                ((K n).toHistory.activeStage_mono (has n))
                ((K n).toHistory.activeStage_mono (hsT n))) x ≤
            riemannianEDistOf
                ((K n).toHistory.stageMetric ((K n).toHistory.activeStage (σ n)) (σ n))
                ((seedTrace n).point ((K n).toHistory.activeStage (σ n))
                  ((K n).toHistory.activeStage_mono (has n))
                  ((K n).toHistory.activeStage_mono (hsT n))) (y n) +
              ENNReal.ofReal (L n / Real.sqrt (R n)))
    (hK :
      ∀ x ∈ riemannianBallOf
          ((K n).toHistory.stageMetric ((K n).toHistory.activeStage (σ n)) (σ n)) (y n)
          (D / Real.sqrt (R n)),
      ∀ (v : Icc (0 : ℝ) (K n).toHistory.horizon) (hvt : v ≤ σ n), (σ n : ℝ) - T / R n ≤ v →
      ∀ tr : BackwardPointTrace (K n).toHistory ((K n).toHistory.activeStage v)
        ((K n).toHistory.activeStage (σ n)) ((K n).toHistory.activeStage_mono hvt) x,
      ∀ r'' : ℝ, 0 < r'' → r'' ≤ ρnc n →
        (K n).toHistory.isParabolicallyRmControlledBall v
          (tr.point ((K n).toHistory.activeStage v) le_rfl
            ((K n).toHistory.activeStage_mono hvt)) r'' →
        ENNReal.ofReal (κ * r'' ^ 3) ≤
          Geometry.Collapse.ballVolume
            ((K n).toHistory.stageMetric ((K n).toHistory.activeStage v) v)
            (tr.point ((K n).toHistory.activeStage v) le_rfl
              ((K n).toHistory.activeStage_mono hvt)) r'') :
    PickedBallShortWindowGuarded β Rad (Cg * R n) (ρnc n) κ eps C1 C2 Ct Cgrad (K n)
      ((htl n).trans (htK n)) (t n) (yG n) := by
    have hfin : (K n).time (Fin.last (K n).eventCount) < (K n).horizon := (htl n).trans (htK n)
    have hv1 : (K n).time (Fin.last (K n).eventCount) < σ n := by
      rw [hσ n]
      exact htl n
    have hact : (K n).toHistory.activeStage (σ n) = Fin.last (K n).eventCount :=
      (K n).toHistory.activeStage_eq_last_of_time_last_le (σ n) hv1.le
    have hsm := ObservedHistory.stageMetric_last_of_lt (H := (K n).toHistory) (h := hfin)
    have hsq : 0 < Real.sqrt (R n) := Real.sqrt_pos.mpr hRpos
    have hRadL' : Rad ≤ L n :=
      hRadL.trans (div_le_self hL0 (by norm_num))
    refine ⟨?_, ?_, ?_⟩
    · intro x hx hRx
      have key : ∀ (k : Fin ((K n).eventCount + 1)) (hk : (K n).toHistory.activeStage (σ n) = k)
          (yk x' : ((K n).toHistory.stage k).Carrier), HEq (y n) yk →
          x' ∈ riemannianBallOf ((K n).toHistory.stageMetric k (σ n)) yk (Rad / Real.sqrt (R n)) →
          Cg * R n ≤ metricScalarAt ((K n).toHistory.stageMetric k (σ n)) x' →
          ∃ W : SpatialCanonicalWitness ((K n).toHistory.stageMetric k (σ n)) eps C1 C2 x',
            W.capTubeHasNeckChart eps := by
        intro k hk
        subst hk
        intro yk x' hy hx' hR'
        obtain rfl := eq_of_heq hy
        have hvL0 : (σ n : ℝ) - L n ^ 2 / R n ≤ σ n :=
          sub_le_self (σ n : ℝ) (div_nonneg (sq_nonneg (L n)) hRpos.le)
        have hd : riemannianEDistOf
              ((K n).toHistory.stageMetric ((K n).toHistory.activeStage (σ n)) (σ n))
              ((seedTrace n).point ((K n).toHistory.activeStage (σ n))
                ((K n).toHistory.activeStage_mono (has n))
                ((K n).toHistory.activeStage_mono (le_rfl.trans (hsT n)))) x' ≤
            riemannianEDistOf
                ((K n).toHistory.stageMetric ((K n).toHistory.activeStage (σ n)) (σ n))
                ((seedTrace n).point ((K n).toHistory.activeStage (σ n))
                  ((K n).toHistory.activeStage_mono (has n))
                  ((K n).toHistory.activeStage_mono (hsT n))) (y n) +
              ENNReal.ofReal (L n / Real.sqrt (R n)) :=
          (riemannianEDistOf_triangle _ _ _ _).trans (add_le_add le_rfl (hx'.le.trans
            (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right hRadL' hsq.le))))
        exact (hgood n (σ n) (has n) le_rfl hvL0 x' hd hR').1
      have hx' : x ∈ riemannianBallOf ((K n).toHistory.stageMetric (Fin.last (K n).eventCount)
          (σ n)) (yG n) (Rad / Real.sqrt (R n)) := by
        rw [hsm, hσ n, hRn n]
        exact hx
      have hR' : Cg * R n ≤ metricScalarAt ((K n).toHistory.stageMetric
          (Fin.last (K n).eventCount) (σ n)) x := by
        rw [hsm, hσ n]
        exact hRx.le
      have hres := key (Fin.last (K n).eventCount) hact (yG n) x (hyG n) hx' hR'
      rw [hsm, hσ n] at hres
      exact hres
    · intro x hx v' hv' hwin hRx hg ξ
      have hτ0 : 0 ≤ v' := ((K n).toHistory.time_nonneg _).trans hv'.1.le
      have hτh : v' ≤ (K n).toHistory.horizon := (hv'.2.trans (htK n)).le
      let τ : Icc (0 : ℝ) (K n).toHistory.horizon := ⟨v', hτ0, hτh⟩
      have hactτ : (K n).toHistory.activeStage τ = Fin.last (K n).eventCount :=
        (K n).toHistory.activeStage_eq_last_of_time_last_le τ hv'.1.le
      have hs1 : (σ n : ℝ) - β / R n ≤ v' := by
        rw [hσ n, hRn n]
        exact hwin
      have hs2 : v' < σ n := by
        rw [hσ n]
        exact hv'.2
      have hav' : aSeed n ≤ τ :=
        show (aSeed n : ℝ) ≤ v' from le_trans hav hs1
      have hvs' : τ ≤ σ n := hs2.le
      have hvL' : (σ n : ℝ) - L n ^ 2 / R n ≤ (τ : ℝ) :=
        show (σ n : ℝ) - L n ^ 2 / R n ≤ v' from le_trans hvL hs1
      have h1 : (K n).toHistory.activeStage (aSeed n) ≤ Fin.last (K n).eventCount :=
        Fin.le_last _
      have h2 : Fin.last (K n).eventCount ≤ (K n).toHistory.activeStage (Tn n) :=
        hact ▸ (K n).toHistory.activeStage_mono (hsT n)
      have key2 : ∀ (k : Fin ((K n).eventCount + 1)) (hk : (K n).toHistory.activeStage (σ n) = k)
          (h1' : (K n).toHistory.activeStage (aSeed n) ≤ k)
          (h2' : k ≤ (K n).toHistory.activeStage (Tn n)) (x'' yk : ((K n).toHistory.stage k).Carrier),
          HEq (y n) yk →
          x'' ∈ riemannianBallOf ((K n).toHistory.stageMetric k (σ n)) yk (Rad / Real.sqrt (R n)) →
          (K n).toHistory.time k < v' →
          Cg * R n < metricScalarAt ((K n).toHistory.stageMetric k v') x'' →
          ScalarBackwardTimeGuard (metricScalarAt ((K n).toHistory.stageMetric k (σ n))) (Cg * R n) Ct
            (σ n) v' x'' →
          riemannianEDistOf ((K n).toHistory.stageMetric k v') ((seedTrace n).point k h1' h2') x'' ≤
            riemannianEDistOf
                ((K n).toHistory.stageMetric ((K n).toHistory.activeStage (σ n)) (σ n))
                ((seedTrace n).point ((K n).toHistory.activeStage (σ n))
                  ((K n).toHistory.activeStage_mono (has n))
                  ((K n).toHistory.activeStage_mono (hsT n))) (y n) +
              ENNReal.ofReal (L n / Real.sqrt (R n)) := by
        intro k hk
        subst hk
        intro h1' h2' x'' yk hy hx'' htk hRk hgk
        obtain rfl := eq_of_heq hy
        exact hW x'' hx'' v' hs1 hs2 htk hRk hgk
      have hx' : x ∈ riemannianBallOf ((K n).toHistory.stageMetric (Fin.last (K n).eventCount)
          (σ n)) (yG n) (Rad / Real.sqrt (R n)) := by
        rw [hsm, hσ n, hRn n]
        exact hx
      have hRv : Cg * R n < metricScalarAt ((K n).toHistory.stageMetric
          (Fin.last (K n).eventCount) v') x := by
        rw [hsm]
        exact hRx
      have hg' : ScalarBackwardTimeGuard (metricScalarAt ((K n).toHistory.stageMetric
          (Fin.last (K n).eventCount) (σ n))) (Cg * R n) Ct (σ n) v' x := by
        rw [hsm, hσ n]
        exact hg
      have hd := key2 (Fin.last (K n).eventCount) hact h1 h2 x (yG n) (hyG n) hx' hv'.1 hRv
        hg'
      have key3 : ∀ (k : Fin ((K n).eventCount + 1)) (hk : (K n).toHistory.activeStage τ = k)
          (h1' : (K n).toHistory.activeStage (aSeed n) ≤ k)
          (h2' : k ≤ (K n).toHistory.activeStage (Tn n)) (x' : ((K n).toHistory.stage k).Carrier),
          riemannianEDistOf ((K n).toHistory.stageMetric k τ) ((seedTrace n).point k h1' h2') x' ≤
            riemannianEDistOf
                ((K n).toHistory.stageMetric ((K n).toHistory.activeStage (σ n)) (σ n))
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
        exact (hgood n τ hav' hvs' hvL' x' hd' hR').1
      have hres := key3 (Fin.last (K n).eventCount) hactτ h1 h2 x hd hRv.le
      rw [hsm] at hres
      obtain ⟨W, -⟩ := hres
      have hR0 : 0 ≤ (((K n).finalSlab hfin).restrictIncoming le_rfl hfin le_rfl).flow.scalar v' x :=
        W.Q_pos.le
      exact (W.gradient ξ).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hC2 hR0) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))
    · intro τ hτ1 hτ2 hτ3 hτ4 z hz zz hzz b hb hbρ hball
      have hactτ : (K n).toHistory.activeStage τ = Fin.last (K n).eventCount :=
        (K n).toHistory.activeStage_eq_last_of_time_last_le τ hτ3.le
      have hτσ : τ ≤ σ n := by
        change (τ : ℝ) ≤ σ n
        rw [hσ n]
        exact hτ2
      have key : ∀ (k : Fin ((K n).eventCount + 1)) (hk : (K n).toHistory.activeStage (σ n) = k)
          (y' z' : ((K n).toHistory.stage k).Carrier), HEq (y n) y' →
          z' ∈ riemannianBallOf ((K n).toHistory.stageMetric k (σ n)) y' (D / Real.sqrt (R n)) →
          ∃ x : ((K n).toHistory.stageAt (σ n)).Carrier, HEq x z' ∧
            x ∈ riemannianBallOf
              ((K n).toHistory.stageMetric ((K n).toHistory.activeStage (σ n)) (σ n)) (y n)
              (D / Real.sqrt (R n)) := by
        intro k hk
        subst hk
        intro y' z' hy hz'
        obtain rfl := eq_of_heq hy
        exact ⟨z', HEq.rfl, hz'⟩
      have hzD : z ∈ riemannianBallOf ((K n).toHistory.stageMetric (Fin.last (K n).eventCount)
          (σ n)) (yG n) (D / Real.sqrt (R n)) := by
        rw [hsm, hσ n, hRn n]
        exact riemannianBallOf_mono _ _ (div_le_div_of_nonneg_right hRadD (Real.sqrt_nonneg _)) hz
      obtain ⟨x, hxz, hxb⟩ := key (Fin.last (K n).eventCount) hact (yG n) z (hyG n) hzD
      have hwin' : (σ n : ℝ) - T / R n ≤ τ := by
        have hβwin : (σ n : ℝ) - β / R n ≤ (τ : ℝ) := by
          rw [hσ n, hRn n]
          exact hτ1
        exact le_trans
          (sub_le_sub_left (div_le_div_of_nonneg_right hβT hRpos.le) (σ n : ℝ)) hβwin
      exact kappa_sameStage_of_trace (K n).toHistory hτσ (hactτ.trans hact.symm) x zz
        (hzz.trans hxz.symm) hκ hb hbρ (hK x hxb τ hτσ hwin') hball

theorem pickedBallShortWindowGuarded_seq {Cg β κ : ℝ} {Ct Cgrad : ℝ≥0}
    (K : ℕ → RetainedCoreHistory.{u})
    {Tn aSeed σ : ∀ n, Icc (0 : ℝ) (K n).toHistory.horizon}
    {haT : ∀ n, aSeed n ≤ Tn n} {hsT : ∀ n, σ n ≤ Tn n} {has : ∀ n, aSeed n ≤ σ n}
    {pT : ∀ n, ((K n).toHistory.stageAt (Tn n)).Carrier}
    {seedTrace : ∀ n, BackwardPointTrace (K n).toHistory ((K n).toHistory.activeStage (aSeed n))
      ((K n).toHistory.activeStage (Tn n)) ((K n).toHistory.activeStage_mono (haT n)) (pT n)}
    {y : ∀ n, ((K n).toHistory.stageAt (σ n)).Carrier} {R L : ℕ → ℝ} {eps C1 C2 : ℝ}
    {Ctg : ℝ≥0}
    (hgood : ObservedHistory.HgoodCg Cg (fun n => (K n).toHistory) Tn aSeed σ haT hsT has pT
      seedTrace y R L eps C1 C2 Ctg)
    (hC2 : C2 ≤ (Cgrad : ℝ)) {t : ℕ → ℝ}
    (htl : ∀ n, (K n).time (Fin.last (K n).eventCount) < t n) (htK : ∀ n, t n < (K n).horizon)
    {yG : ∀ n, ((K n).stage (Fin.last (K n).eventCount)).Carrier}
    (hσ : ∀ n, (σ n : ℝ) = t n) (hyG : ∀ n, HEq (y n) (yG n))
    (hRn : ∀ n, R n = (((K n).finalSlab ((htl n).trans (htK n))).restrictIncoming le_rfl
      ((htl n).trans (htK n)) le_rfl).flow.scalar (t n) (yG n))
    (hRpos : ∀ n, 0 < R n) (hβ : 0 < β) (hκ : 0 ≤ κ) {ρnc : ℕ → ℝ}
    (hwin : ∀ T : ℝ, 0 < T → ∀ᶠ n in atTop, (aSeed n : ℝ) ≤ σ n - T / R n)
    (hL : Tendsto L atTop atTop)
    (hseedG : ∀ Rad : ℝ, ∀ᶠ n in atTop,
        ∀ x ∈ riemannianBallOf
            ((K n).toHistory.stageMetric ((K n).toHistory.activeStage (σ n)) (σ n)) (y n)
            (Rad / Real.sqrt (R n)),
        ∀ s : ℝ, (σ n : ℝ) - β / R n ≤ s → s < σ n →
          (K n).toHistory.time ((K n).toHistory.activeStage (σ n)) < s →
          Cg * R n < metricScalarAt
            ((K n).toHistory.stageMetric ((K n).toHistory.activeStage (σ n)) s) x →
          ScalarBackwardTimeGuard
            (metricScalarAt ((K n).toHistory.stageMetric ((K n).toHistory.activeStage (σ n)) (σ n)))
            (Cg * R n) Ct (σ n) s x →
          riemannianEDistOf ((K n).toHistory.stageMetric ((K n).toHistory.activeStage (σ n)) s)
              ((seedTrace n).point ((K n).toHistory.activeStage (σ n))
                ((K n).toHistory.activeStage_mono (has n))
                ((K n).toHistory.activeStage_mono (hsT n))) x ≤
            riemannianEDistOf
                ((K n).toHistory.stageMetric ((K n).toHistory.activeStage (σ n)) (σ n))
                ((seedTrace n).point ((K n).toHistory.activeStage (σ n))
                  ((K n).toHistory.activeStage_mono (has n))
                  ((K n).toHistory.activeStage_mono (hsT n))) (y n) +
              ENNReal.ofReal (L n / Real.sqrt (R n)))
    (hkappa : ∀ D T : ℝ, 0 < D → 0 < T → ∀ᶠ n in atTop,
      ∀ x ∈ riemannianBallOf
          ((K n).toHistory.stageMetric ((K n).toHistory.activeStage (σ n)) (σ n)) (y n)
          (D / Real.sqrt (R n)),
      ∀ (v : Icc (0 : ℝ) (K n).toHistory.horizon) (hvt : v ≤ σ n), (σ n : ℝ) - T / R n ≤ v →
      ∀ tr : BackwardPointTrace (K n).toHistory ((K n).toHistory.activeStage v)
        ((K n).toHistory.activeStage (σ n)) ((K n).toHistory.activeStage_mono hvt) x,
      ∀ r'' : ℝ, 0 < r'' → r'' ≤ ρnc n →
        (K n).toHistory.isParabolicallyRmControlledBall v
          (tr.point ((K n).toHistory.activeStage v) le_rfl
            ((K n).toHistory.activeStage_mono hvt)) r'' →
        ENNReal.ofReal (κ * r'' ^ 3) ≤
          Geometry.Collapse.ballVolume
            ((K n).toHistory.stageMetric ((K n).toHistory.activeStage v) v)
            (tr.point ((K n).toHistory.activeStage v) le_rfl
              ((K n).toHistory.activeStage_mono hvt)) r'') :
    ∀ Rad : ℝ, ∀ᶠ n in atTop,
      PickedBallShortWindowGuarded β Rad (Cg * R n) (ρnc n) κ eps C1 C2 Ct Cgrad
        (K n)
        ((htl n).trans (htK n)) (t n) (yG n) := by
  intro Rad
  filter_upwards [hseedG Rad, hkappa (max Rad 1) (max β 1) (lt_max_of_lt_right one_pos)
    (lt_max_of_lt_right one_pos), hwin β hβ,
    hL.eventually_ge_atTop (max (2 * Rad) (max β 1))] with n hW hK ha hLn
  have hL1 : 1 ≤ L n := (le_max_right β 1).trans ((le_max_right _ _).trans hLn)
  have hβL : β ≤ L n ^ 2 := by
    nlinarith [le_max_left β 1, (le_max_right (2 * Rad) (max β 1)).trans hLn]
  have hdiv : β / R n ≤ L n ^ 2 / R n := div_le_div_of_nonneg_right hβL (hRpos n).le
  have hRadL : Rad ≤ L n / 2 := by linarith [(le_max_left (2 * Rad) (max β 1)).trans hLn]
  exact pickedBallShortWindowGuarded_of_hgood K hgood hC2 htl htK hσ hyG hRn n (hRpos n)
    (by linarith) hRadL (le_max_left Rad 1) (le_max_left β 1) hκ ha (by linarith) hW hK

theorem hlocalGuarded {β : ℝ} {s t : ℕ → ℝ}
    {H : ℕ → RetainedCoreHistory.{u}}
    {G : ∀ n, ((H n).stage (Fin.last (H n).eventCount)).IncomingSlab
      ((H n).time (Fin.last (H n).eventCount)) (s n)}
    {y : ∀ n, ((H n).stage (Fin.last (H n).eventCount)).Carrier}
    (hend : ∀ n, (H n).time (Fin.last (H n).eventCount) = (H n).horizon)
    (hGi : ∀ n, (G n).flow.base.metric ((H n).time (Fin.last (H n).eventCount)) =
      (H n).initialMetric (Fin.last (H n).eventCount))
    {ε : ℝ} (hε : ε ≤ coneAccuracy) {κ C1 C2 Cq : ℝ} (hκ : 0 < κ) {Ctime Cgrad : ℝ≥0}
    {phi : ℝ → ℝ} (hphi : DifferentialGeometry.Analysis.AdmissiblePinchingFunction phi) {qthr ρnc : ℕ → ℝ}
    (hpin : ∀ᶠ n in atTop,
      (∀ j : Fin (H n).eventCount,
        Perelman.PhiAlmostNonnegative ((H n).toHistory.event j).incoming.flow
          (Ico ((H n).time j.castSucc) ((H n).time j.succ) ∩
            Ici (t n - β / (G n).flow.scalar (t n) (y n))) phi) ∧
      Perelman.PhiAlmostNonnegative (G n).flow
        (Ico ((H n).time (Fin.last (H n).eventCount)) (s n) ∩
          Ici (t n - β / (G n).flow.scalar (t n) (y n))) phi)
    (hqthr : ∀ n, 0 < qthr n ∧ qthr n ≤ Cq * (G n).flow.scalar (t n) (y n))
    (hradii : Tendsto (fun n => ρnc n * Real.sqrt ((G n).flow.scalar (t n) (y n))) atTop atTop)
    (hwg : ∀ Rad : ℝ, ∀ᶠ n in atTop,
      (∀ x ∈ riemannianBallOf ((G n).flow.base.metric (t n)) (y n)
          (Rad / Real.sqrt ((G n).flow.scalar (t n) (y n))),
        qthr n < (G n).flow.scalar (t n) x →
        ∃ W : SpatialCanonicalWitness ((G n).flow.base.metric (t n)) ε C1 C2 x,
          W.capTubeHasNeckChart ε) ∧
      (∀ x ∈ riemannianBallOf ((G n).flow.base.metric (t n)) (y n)
          (Rad / Real.sqrt ((G n).flow.scalar (t n) (y n))),
        ∀ v ∈ Ioo ((H n).time (Fin.last (H n).eventCount)) (t n),
        t n - β / (G n).flow.scalar (t n) (y n) ≤ v →
        qthr n < (G n).flow.scalar v x →
        ScalarBackwardTimeGuard ((G n).flow.scalar (t n)) (qthr n) Ctime (t n) v x →
        ∀ w : TangentSpace ThreeModel x,
          |scalarDifferential (G n).flow v x w| ≤
            Cgrad * (G n).flow.scalar v x * Real.sqrt ((G n).flow.scalar v x) *
              Real.sqrt (((G n).flow.base.metric v).inner x w w)))
    (hkap : ∀ Rad : ℝ, ∀ᶠ n in atTop,
      ∀ (T : ℝ) (hT : (H n).time (Fin.last (H n).eventCount) < T) (hTs : T < s n), T ≤ t n →
        t n - β / (G n).flow.scalar (t n) (y n) ≤ T →
        let B := (H n).extendHorizon T ((hend n) ▸ hT.le) ((G n).closedPrefix T hT hTs) (hGi n)
        let tm : Icc (0 : ℝ) B.horizon :=
          ⟨T, (H n).horizon_nonneg.trans ((hend n) ▸ hT.le), le_rfl⟩
        ∀ z ∈ riemannianBallOf ((G n).flow.base.metric (t n)) (y n)
            (Rad / Real.sqrt ((G n).flow.scalar (t n) (y n))),
        ∀ (yy : (B.toHistory.stageAt tm).Carrier), HEq yy z →
        ∀ (b : ℝ), 0 < b → b ≤ ρnc n →
          B.toHistory.isParabolicallyRmControlledBall tm yy b →
            ENNReal.ofReal κ * ENNReal.ofReal b ^ 3 ≤
              riemannianVolumeMeasure ThreeModel (B.toHistory.stageAt tm).Carrier
                (B.toHistory.stageMetric (B.toHistory.activeStage tm) tm)
                (riemannianBallOf (B.toHistory.stageMetric (B.toHistory.activeStage tm) tm)
                  yy b))
    (hderE : ∀ Rad : ℝ, ∀ᶠ n in atTop,
      ∀ j : Fin (H n).eventCount,
        ∀ (first : Fin ((H n).eventCount + 1)) (hf : first ≤ j.castSucc),
        ∀ z ∈ riemannianBallOf ((G n).flow.base.metric (t n)) (y n)
            (Rad / Real.sqrt ((G n).flow.scalar (t n) (y n))),
        ∀ B : BackwardPointTrace (H n).toHistory first (Fin.last (H n).eventCount)
          (Fin.le_last first) z,
        ∀ v ∈ Ioo ((H n).time j.castSucc) ((H n).time j.succ),
        t n - β / (G n).flow.scalar (t n) (y n) ≤ v →
        qthr n < ((H n).toHistory.event j).incoming.flow.scalar v
          (B.point j.castSucc hf (Fin.le_last _)) →
        |derivWithin (fun w => ((H n).toHistory.event j).incoming.flow.scalar w
          (B.point j.castSucc hf (Fin.le_last _))) (Iic v) v| ≤
          Ctime * ((H n).toHistory.event j).incoming.flow.scalar v
            (B.point j.castSucc hf (Fin.le_last _)) ^ 2)
    (hderT : ∀ Rad : ℝ, ∀ᶠ n in atTop,
      ∀ x ∈ riemannianBallOf ((G n).flow.base.metric (t n)) (y n)
          (Rad / Real.sqrt ((G n).flow.scalar (t n) (y n))),
        ∀ v ∈ Ioo ((H n).time (Fin.last (H n).eventCount)) (t n),
        t n - β / (G n).flow.scalar (t n) (y n) ≤ v →
        qthr n < (G n).flow.scalar v x →
        ScalarBackwardTimeGuard ((G n).flow.scalar (t n)) (qthr n) Ctime (t n) v x →
        |derivWithin (fun w => (G n).flow.scalar w x) (Iic v) v| ≤
          Ctime * (G n).flow.scalar v x ^ 2) :
    ∃ ε : ℝ, ε ≤ coneAccuracy ∧ ∃ κ C1 C2 : ℝ, 0 < κ ∧
      ∃ (Ctime Cgrad : ℝ≥0) (phi : ℝ → ℝ), DifferentialGeometry.Analysis.AdmissiblePinchingFunction phi ∧ ∃ Cq : ℝ,
      ∀ Λ Rad : ℝ, 1 ≤ Λ → ∀ᶠ n in atTop,
      ∃ q ρ : ℝ, 0 < q ∧ q ≤ Cq * (G n).flow.scalar (t n) (y n) ∧
      ∃ U : Set ((H n).stage (Fin.last (H n).eventCount)).Carrier,
        (∀ w ∈ riemannianBallOf ((G n).flow.base.metric (t n)) (y n)
            (Rad / Real.sqrt ((G n).flow.scalar (t n) (y n))),
          w ∈ U) ∧
        (∀ x ∈ U, q < (G n).flow.scalar (t n) x →
          ∃ W : SpatialCanonicalWitness ((G n).flow.base.metric (t n)) ε C1 C2 x,
            W.capTubeHasNeckChart ε) ∧
        (∀ j : Fin (H n).eventCount,
          ∀ (first : Fin ((H n).eventCount + 1)) (hf : first ≤ j.castSucc),
          ∀ z ∈ U, ∀ B : BackwardPointTrace (H n).toHistory first (Fin.last (H n).eventCount)
            (Fin.le_last first) z,
          ∀ v ∈ Ioo ((H n).time j.castSucc) ((H n).time j.succ),
          t n - β / (G n).flow.scalar (t n) (y n) ≤ v →
          q < ((H n).toHistory.event j).incoming.flow.scalar v
            (B.point j.castSucc hf (Fin.le_last _)) →
          ScalarBackwardTimeGuard ((G n).flow.scalar (t n)) q Ctime (t n) v z →
          |derivWithin (fun w => ((H n).toHistory.event j).incoming.flow.scalar w
            (B.point j.castSucc hf (Fin.le_last _))) (Iic v) v| ≤
            Ctime * ((H n).toHistory.event j).incoming.flow.scalar v
              (B.point j.castSucc hf (Fin.le_last _)) ^ 2) ∧
        (∀ x ∈ U, ∀ v ∈ Ioo ((H n).time (Fin.last (H n).eventCount)) (t n),
          t n - β / (G n).flow.scalar (t n) (y n) ≤ v →
          q < (G n).flow.scalar v x → ScalarBackwardTimeGuard ((G n).flow.scalar (t n)) q Ctime (t n) v x →
          |derivWithin (fun w => (G n).flow.scalar w x) (Iic v) v| ≤
            Ctime * (G n).flow.scalar v x ^ 2) ∧
        (∀ x ∈ U, ∀ v ∈ Ioo ((H n).time (Fin.last (H n).eventCount)) (t n),
          t n - β / (G n).flow.scalar (t n) (y n) ≤ v →
          q < (G n).flow.scalar v x → ScalarBackwardTimeGuard ((G n).flow.scalar (t n)) q Ctime (t n) v x →
          ∀ w : TangentSpace ThreeModel x,
            |scalarDifferential (G n).flow v x w| ≤
              Cgrad * (G n).flow.scalar v x * Real.sqrt ((G n).flow.scalar v x) *
                Real.sqrt (((G n).flow.base.metric v).inner x w w)) ∧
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
          ∀ z ∈ U, ScalarBackwardTimeGuard ((G n).flow.scalar (t n)) q Ctime (t n) T z →
          ∀ (yy : (B.toHistory.stageAt tm).Carrier), HEq yy z →
          ∀ (b : ℝ), 0 < b → b ≤ ρ →
            B.toHistory.isParabolicallyRmControlledBall tm yy b →
              ENNReal.ofReal κ * ENNReal.ofReal b ^ 3 ≤
                riemannianVolumeMeasure ThreeModel (B.toHistory.stageAt tm).Carrier
                  (B.toHistory.stageMetric (B.toHistory.activeStage tm) tm)
                  (riemannianBallOf (B.toHistory.stageMetric (B.toHistory.activeStage tm) tm)
                    yy b)) ∧
        Λ ≤ ρ * Real.sqrt ((G n).flow.scalar (t n) (y n)) := by
  refine ⟨ε, hε, κ, C1, C2, hκ, Ctime, Cgrad, phi, hphi, Cq, fun Λ Rad _ => ?_⟩
  filter_upwards [hwg Rad, hkap Rad, hpin, hradii.eventually_ge_atTop Λ, hderE Rad, hderT Rad]
    with n hwgn hkn hpn hρn hEn hTn
  obtain ⟨hwit, hgrad⟩ := hwgn
  refine ⟨qthr n, ρnc n, (hqthr n).1, (hqthr n).2,
    riemannianBallOf ((G n).flow.base.metric (t n)) (y n)
      (Rad / Real.sqrt ((G n).flow.scalar (t n) (y n))),
    fun w hw => hw, fun x hx hqx => hwit x hx hqx,
    fun i first hf z hz B v hv hvw hRv _ => hEn i first hf z hz B v hv hvw hRv,
    fun x hx v hv hvw hRv hg => hTn x hx v hv hvw hRv hg,
    fun x hx v hv hvw hRv hg ξ => hgrad x hx v hv hvw hRv hg ξ,
    hpn.1, hpn.2, ?_, hρn⟩
  intro T hT hTs hTt hTa _ _ z hz _
  exact hkn T hT hTs hTt hTa z hz

theorem scalar_derivWithin_bound_on_terminal_slab_of_hgood_witness {Cg β Rad : ℝ} {Ct : ℝ≥0}
    (K : ℕ → RetainedCoreHistory.{u})
    {Tn aSeed σ : ∀ n, Icc (0 : ℝ) (K n).toHistory.horizon}
    {haT : ∀ n, aSeed n ≤ Tn n} {hsT : ∀ n, σ n ≤ Tn n} {has : ∀ n, aSeed n ≤ σ n}
    {pT : ∀ n, ((K n).toHistory.stageAt (Tn n)).Carrier}
    {seedTrace : ∀ n, BackwardPointTrace (K n).toHistory ((K n).toHistory.activeStage (aSeed n))
      ((K n).toHistory.activeStage (Tn n)) ((K n).toHistory.activeStage_mono (haT n)) (pT n)}
    {y : ∀ n, ((K n).toHistory.stageAt (σ n)).Carrier} {R L : ℕ → ℝ} {eps C1 C2 : ℝ}
    {Ctg : ℝ≥0}
    (hgood : ObservedHistory.HgoodCg Cg (fun n => (K n).toHistory) Tn aSeed σ haT hsT has pT
      seedTrace y R L eps C1 C2 Ctg) {t : ℕ → ℝ}
    (htl : ∀ n, (K n).time (Fin.last (K n).eventCount) < t n) (htK : ∀ n, t n < (K n).horizon)
    {yG : ∀ n, ((K n).stage (Fin.last (K n).eventCount)).Carrier}
    (hσ : ∀ n, (σ n : ℝ) = t n) (hyG : ∀ n, HEq (y n) (yG n))
    (hRn : ∀ n, R n = (((K n).finalSlab ((htl n).trans (htK n))).restrictIncoming le_rfl
      ((htl n).trans (htK n)) le_rfl).flow.scalar (t n) (yG n))
    (n : ℕ) (hav : (aSeed n : ℝ) ≤ σ n - β / R n) (hvL : (σ n : ℝ) - L n ^ 2 / R n ≤ σ n - β / R n)
    (hW :
        ∀ x ∈ riemannianBallOf
            ((K n).toHistory.stageMetric ((K n).toHistory.activeStage (σ n)) (σ n)) (y n)
            (Rad / Real.sqrt (R n)),
        ∀ s : ℝ, (σ n : ℝ) - β / R n ≤ s → s < σ n →
          (K n).toHistory.time ((K n).toHistory.activeStage (σ n)) < s →
          Cg * R n < metricScalarAt
            ((K n).toHistory.stageMetric ((K n).toHistory.activeStage (σ n)) s) x →
          ScalarBackwardTimeGuard
            (metricScalarAt ((K n).toHistory.stageMetric ((K n).toHistory.activeStage (σ n)) (σ n)))
            (Cg * R n) Ct (σ n) s x →
          riemannianEDistOf ((K n).toHistory.stageMetric ((K n).toHistory.activeStage (σ n)) s)
              ((seedTrace n).point ((K n).toHistory.activeStage (σ n))
                ((K n).toHistory.activeStage_mono (has n))
                ((K n).toHistory.activeStage_mono (hsT n))) x ≤
            riemannianEDistOf
                ((K n).toHistory.stageMetric ((K n).toHistory.activeStage (σ n)) (σ n))
                ((seedTrace n).point ((K n).toHistory.activeStage (σ n))
                  ((K n).toHistory.activeStage_mono (has n))
                  ((K n).toHistory.activeStage_mono (hsT n))) (y n) +
              ENNReal.ofReal (L n / Real.sqrt (R n))) :
    ∀ x ∈ riemannianBallOf ((((K n).finalSlab ((htl n).trans (htK n))).restrictIncoming le_rfl
    ((htl n).trans (htK n)) le_rfl).flow.base.metric (t n)) (yG n)
        (Rad / Real.sqrt ((((K n).finalSlab ((htl n).trans (htK n))).restrictIncoming le_rfl
            ((htl n).trans (htK n)) le_rfl).flow.scalar (t n) (yG n))),
      ∀ v ∈ Ioo ((K n).time (Fin.last (K n).eventCount)) (t n),
      t n - β / (((K n).finalSlab ((htl n).trans (htK n))).restrictIncoming le_rfl
          ((htl n).trans (htK n)) le_rfl).flow.scalar (t n) (yG n) ≤ v →
      Cg * R n < (((K n).finalSlab ((htl n).trans (htK n))).restrictIncoming le_rfl
          ((htl n).trans (htK n)) le_rfl).flow.scalar v x →
      ScalarBackwardTimeGuard ((((K n).finalSlab ((htl n).trans (htK n))).restrictIncoming le_rfl
          ((htl n).trans (htK n)) le_rfl).flow.scalar (t n)) (Cg * R n) Ct (t n) v x →
      |derivWithin (fun w => (((K n).finalSlab ((htl n).trans (htK n))).restrictIncoming le_rfl
          ((htl n).trans (htK n)) le_rfl).flow.scalar w x) (Iic v) v| ≤
        Ctg * (((K n).finalSlab ((htl n).trans (htK n))).restrictIncoming le_rfl
            ((htl n).trans (htK n)) le_rfl).flow.scalar v x ^ 2 := by
  have hfin : (K n).time (Fin.last (K n).eventCount) < (K n).horizon := (htl n).trans (htK n)
  have hv1 : (K n).time (Fin.last (K n).eventCount) < σ n := by
    rw [hσ n]
    exact htl n
  have hact : (K n).toHistory.activeStage (σ n) = Fin.last (K n).eventCount :=
    (K n).toHistory.activeStage_eq_last_of_time_last_le (σ n) hv1.le
  have hsm := ObservedHistory.stageMetric_last_of_lt (H := (K n).toHistory) (h := hfin)
  intro x hx v' hv' hwin hRx hg
  have hτ0 : 0 ≤ v' := ((K n).toHistory.time_nonneg _).trans hv'.1.le
  have hτh : v' < (K n).toHistory.horizon := hv'.2.trans (htK n)
  let τ : Icc (0 : ℝ) (K n).toHistory.horizon := ⟨v', hτ0, hτh.le⟩
  have hactτ : (K n).toHistory.activeStage τ = Fin.last (K n).eventCount :=
    (K n).toHistory.activeStage_eq_last_of_time_last_le τ hv'.1.le
  have hs1 : (σ n : ℝ) - β / R n ≤ v' := by
    rw [hσ n, hRn n]
    exact hwin
  have hs2 : v' < σ n := by
    rw [hσ n]
    exact hv'.2
  have hav' : aSeed n ≤ τ := by
    change (aSeed n : ℝ) ≤ v'
    linarith
  have hvs' : τ ≤ σ n := hs2.le
  have hvL' : (σ n : ℝ) - L n ^ 2 / R n ≤ (τ : ℝ) := by
    change (σ n : ℝ) - L n ^ 2 / R n ≤ v'
    linarith
  have h1 : (K n).toHistory.activeStage (aSeed n) ≤ Fin.last (K n).eventCount :=
    Fin.le_last _
  have h2 : Fin.last (K n).eventCount ≤ (K n).toHistory.activeStage (Tn n) :=
    hact ▸ (K n).toHistory.activeStage_mono (hsT n)
  have key2 : ∀ (k : Fin ((K n).eventCount + 1)) (hk : (K n).toHistory.activeStage (σ n) = k)
      (h1' : (K n).toHistory.activeStage (aSeed n) ≤ k)
      (h2' : k ≤ (K n).toHistory.activeStage (Tn n)) (x'' yk : ((K n).toHistory.stage k).Carrier),
      HEq (y n) yk →
      x'' ∈ riemannianBallOf ((K n).toHistory.stageMetric k (σ n)) yk (Rad / Real.sqrt (R n)) →
      (K n).toHistory.time k < v' →
      Cg * R n < metricScalarAt ((K n).toHistory.stageMetric k v') x'' →
      ScalarBackwardTimeGuard (metricScalarAt ((K n).toHistory.stageMetric k (σ n))) (Cg * R n) Ct
        (σ n) v' x'' →
      riemannianEDistOf ((K n).toHistory.stageMetric k v') ((seedTrace n).point k h1' h2') x'' ≤
        riemannianEDistOf
            ((K n).toHistory.stageMetric ((K n).toHistory.activeStage (σ n)) (σ n))
            ((seedTrace n).point ((K n).toHistory.activeStage (σ n))
              ((K n).toHistory.activeStage_mono (has n))
              ((K n).toHistory.activeStage_mono (hsT n))) (y n) +
          ENNReal.ofReal (L n / Real.sqrt (R n)) := by
    intro k hk
    subst hk
    intro h1' h2' x'' yk hy hx'' htk hRk hgk
    obtain rfl := eq_of_heq hy
    exact hW x'' hx'' v' hs1 hs2 htk hRk hgk
  have hx' : x ∈ riemannianBallOf ((K n).toHistory.stageMetric (Fin.last (K n).eventCount)
      (σ n)) (yG n) (Rad / Real.sqrt (R n)) := by
    rw [hsm, hσ n, hRn n]
    exact hx
  have hRv : Cg * R n < metricScalarAt ((K n).toHistory.stageMetric
      (Fin.last (K n).eventCount) v') x := by
    rw [hsm]
    exact hRx
  have hg' : ScalarBackwardTimeGuard (metricScalarAt ((K n).toHistory.stageMetric
      (Fin.last (K n).eventCount) (σ n))) (Cg * R n) Ct (σ n) v' x := by
    rw [hsm, hσ n]
    exact hg
  have hd := key2 (Fin.last (K n).eventCount) hact h1 h2 x (yG n) (hyG n) hx' hv'.1 hRv
    hg'
  have key3 : ∀ (k : Fin ((K n).eventCount + 1)) (hk : (K n).toHistory.activeStage τ = k)
      (h1' : (K n).toHistory.activeStage (aSeed n) ≤ k)
      (h2' : k ≤ (K n).toHistory.activeStage (Tn n)) (x' : ((K n).toHistory.stage k).Carrier),
      riemannianEDistOf ((K n).toHistory.stageMetric k τ) ((seedTrace n).point k h1' h2') x' ≤
        riemannianEDistOf
            ((K n).toHistory.stageMetric ((K n).toHistory.activeStage (σ n)) (σ n))
            ((seedTrace n).point ((K n).toHistory.activeStage (σ n))
              ((K n).toHistory.activeStage_mono (has n))
              ((K n).toHistory.activeStage_mono (hsT n))) (y n) +
          ENNReal.ofReal (L n / Real.sqrt (R n)) →
      Cg * R n ≤ metricScalarAt ((K n).toHistory.stageMetric k τ) x' →
      (K n).toHistory.time k < (τ : ℝ) → (τ : ℝ) < (K n).toHistory.horizon →
      |derivWithin (fun s => metricScalarAt ((K n).toHistory.stageMetric k s) x')
          (Iic (τ : ℝ)) τ| ≤
        Ctg * metricScalarAt ((K n).toHistory.stageMetric k τ) x' ^ 2 := by
    intro k hk
    subst hk
    intro h1' h2' x' hd' hR'
    exact (hgood n τ hav' hvs' hvL' x' hd' hR').2
  have hres := key3 (Fin.last (K n).eventCount) hactτ h1 h2 x hd hRv.le hv'.1 hτh
  simp only [hsm] at hres
  exact hres

theorem eventually_scalar_derivWithin_bound_on_terminal_slab {Cg β : ℝ} {Ct : ℝ≥0} (K : ℕ → RetainedCoreHistory.{u})
    {Tn aSeed σ : ∀ n, Icc (0 : ℝ) (K n).toHistory.horizon}
    {haT : ∀ n, aSeed n ≤ Tn n} {hsT : ∀ n, σ n ≤ Tn n} {has : ∀ n, aSeed n ≤ σ n}
    {pT : ∀ n, ((K n).toHistory.stageAt (Tn n)).Carrier}
    {seedTrace : ∀ n, BackwardPointTrace (K n).toHistory ((K n).toHistory.activeStage (aSeed n))
      ((K n).toHistory.activeStage (Tn n)) ((K n).toHistory.activeStage_mono (haT n)) (pT n)}
    {y : ∀ n, ((K n).toHistory.stageAt (σ n)).Carrier} {R L : ℕ → ℝ} {eps C1 C2 : ℝ}
    {Ctg : ℝ≥0}
    (hgood : ObservedHistory.HgoodCg Cg (fun n => (K n).toHistory) Tn aSeed σ haT hsT has pT
      seedTrace y R L eps C1 C2 Ctg) {t : ℕ → ℝ}
    (htl : ∀ n, (K n).time (Fin.last (K n).eventCount) < t n) (htK : ∀ n, t n < (K n).horizon)
    {yG : ∀ n, ((K n).stage (Fin.last (K n).eventCount)).Carrier}
    (hσ : ∀ n, (σ n : ℝ) = t n) (hyG : ∀ n, HEq (y n) (yG n))
    (hRn : ∀ n, R n = (((K n).finalSlab ((htl n).trans (htK n))).restrictIncoming le_rfl
      ((htl n).trans (htK n)) le_rfl).flow.scalar (t n) (yG n))
    (hRpos : ∀ n, 0 < R n) (hβ : 0 < β)
    (hwin : ∀ T : ℝ, 0 < T → ∀ᶠ n in atTop, (aSeed n : ℝ) ≤ σ n - T / R n)
    (hL : Tendsto L atTop atTop)
    (hseedG : ∀ Rad : ℝ, ∀ᶠ n in atTop,
        ∀ x ∈ riemannianBallOf
            ((K n).toHistory.stageMetric ((K n).toHistory.activeStage (σ n)) (σ n)) (y n)
            (Rad / Real.sqrt (R n)),
        ∀ s : ℝ, (σ n : ℝ) - β / R n ≤ s → s < σ n →
          (K n).toHistory.time ((K n).toHistory.activeStage (σ n)) < s →
          Cg * R n < metricScalarAt
            ((K n).toHistory.stageMetric ((K n).toHistory.activeStage (σ n)) s) x →
          ScalarBackwardTimeGuard
            (metricScalarAt ((K n).toHistory.stageMetric ((K n).toHistory.activeStage (σ n)) (σ n)))
            (Cg * R n) Ct (σ n) s x →
          riemannianEDistOf ((K n).toHistory.stageMetric ((K n).toHistory.activeStage (σ n)) s)
              ((seedTrace n).point ((K n).toHistory.activeStage (σ n))
                ((K n).toHistory.activeStage_mono (has n))
                ((K n).toHistory.activeStage_mono (hsT n))) x ≤
            riemannianEDistOf
                ((K n).toHistory.stageMetric ((K n).toHistory.activeStage (σ n)) (σ n))
                ((seedTrace n).point ((K n).toHistory.activeStage (σ n))
                  ((K n).toHistory.activeStage_mono (has n))
                  ((K n).toHistory.activeStage_mono (hsT n))) (y n) +
              ENNReal.ofReal (L n / Real.sqrt (R n))) :
    ∀ Rad : ℝ, ∀ᶠ n in atTop,
      ∀ x ∈ riemannianBallOf ((((K n).finalSlab ((htl n).trans (htK n))).restrictIncoming le_rfl
    ((htl n).trans (htK n)) le_rfl).flow.base.metric (t n)) (yG n)
          (Rad / Real.sqrt ((((K n).finalSlab ((htl n).trans (htK n))).restrictIncoming le_rfl
              ((htl n).trans (htK n)) le_rfl).flow.scalar (t n) (yG n))),
        ∀ v ∈ Ioo ((K n).time (Fin.last (K n).eventCount)) (t n),
        t n - β / (((K n).finalSlab ((htl n).trans (htK n))).restrictIncoming le_rfl
            ((htl n).trans (htK n)) le_rfl).flow.scalar (t n) (yG n) ≤ v →
        Cg * R n < (((K n).finalSlab ((htl n).trans (htK n))).restrictIncoming le_rfl
            ((htl n).trans (htK n)) le_rfl).flow.scalar v x →
        ScalarBackwardTimeGuard ((((K n).finalSlab ((htl n).trans (htK n))).restrictIncoming le_rfl
            ((htl n).trans (htK n)) le_rfl).flow.scalar (t n)) (Cg * R n) Ct (t n) v x →
        |derivWithin (fun w => (((K n).finalSlab ((htl n).trans (htK n))).restrictIncoming le_rfl
            ((htl n).trans (htK n)) le_rfl).flow.scalar w x) (Iic v) v| ≤
          Ctg * (((K n).finalSlab ((htl n).trans (htK n))).restrictIncoming le_rfl
              ((htl n).trans (htK n)) le_rfl).flow.scalar v x ^ 2 := by
  intro Rad
  filter_upwards [hseedG Rad, hwin β hβ, hL.eventually_ge_atTop (max β 1)] with n hW ha hLn
  have hL1 : 1 ≤ L n := (le_max_right β 1).trans hLn
  have hβL : β ≤ L n ^ 2 := by nlinarith [le_max_left β 1]
  have hdiv : β / R n ≤ L n ^ 2 / R n := div_le_div_of_nonneg_right hβL (hRpos n).le
  exact scalar_derivWithin_bound_on_terminal_slab_of_hgood_witness K hgood htl htK hσ hyG hRn n ha (by linarith) hW

theorem topAnchorInputsGuarded_of_pickedBall {β : ℝ} (hβ : β ≤ 1 / 2)
    {K : ℕ → RetainedCoreHistory.{u}} {t : ℕ → ℝ}
    (htl : ∀ n, (K n).time (Fin.last (K n).eventCount) < t n) (htK : ∀ n, t n < (K n).horizon)
    {G : ∀ n, ((K n).stage (Fin.last (K n).eventCount)).IncomingSlab
      ((K n).time (Fin.last (K n).eventCount)) (K n).horizon}
    (hG : ∀ n, G n = ((K n).finalSlab ((htl n).trans (htK n))).restrictIncoming le_rfl
      ((htl n).trans (htK n)) le_rfl)
    {yG : ∀ n, ((K n).stage (Fin.last (K n).eventCount)).Carrier}
    {D θcap qcan T₀ : ℕ → ℝ} {p : ℕ → CutoffParameters} {δb : ℕ → ℝ}
    {records : ∀ n (i : Fin ((K n).prefixAt (Fin.last (K n).eventCount)).eventCount),
      T₀ n ≤ ((K n).prefixAt (Fin.last (K n).eventCount)).time i.succ →
      GeometricCutoffRecord ((K n).prefixAt (Fin.last (K n).eventCount)).toHistory i (p n)}
    (hcan : ∀ n i hi b, ((records n i hi).static b).hasCanonicalWindow)
    (hqcan : ∀ n : ℕ, (n : ℝ) + 1 ≤ qcan n)
    (hpar : ∀ n : ℕ, (p n).modelAccuracy ≤ 1 / ((n : ℝ) + 1) ∧ (n : ℝ) + 1 ≤ D n ∧
      D n ≤ (p n).modelRadius ∧ n + 2 ≤ (p n).modelOrder ∧ δb n ≤ 1 / ((n : ℝ) + 1))
    (hscale : ∀ (n : ℕ) i hi b,
      ((n : ℝ) + 1) * qcan n ≤ ((records n i hi).static b).neck.scale)
    (hθcap : ∀ n : ℕ, 1 - 1 / ((n : ℝ) + 2) ≤ θcap n)
    {Ctime : ℝ≥0} {phi : ℝ → ℝ} (hphi : DifferentialGeometry.Analysis.AdmissiblePinchingFunction phi)
    (hpinch : ∀ n, (∀ i : Fin ((K n).prefixAt (Fin.last (K n).eventCount)).eventCount,
        Perelman.PhiAlmostNonnegative
          (((K n).prefixAt (Fin.last (K n).eventCount)).toHistory.event i).incoming.flow
          (Ico (((K n).prefixAt (Fin.last (K n).eventCount)).time i.castSucc)
            (((K n).prefixAt (Fin.last (K n).eventCount)).time i.succ) ∩ Ici (T₀ n)) phi) ∧
      Perelman.PhiAlmostNonnegative (G n).flow
        (Ico ((K n).time (Fin.last (K n).eventCount)) (K n).horizon ∩ Ici (T₀ n)) phi)
    (hnot : ∀ n, ¬ ∃ (i : Fin ((K n).prefixAt (Fin.last (K n).eventCount)).eventCount)
      (hi : T₀ n ≤ ((K n).prefixAt (Fin.last (K n).eventCount)).time i.succ)
      (hl : i.succ ≤ Fin.last ((K n).prefixAt (Fin.last (K n).eventCount)).eventCount)
      (A : BackwardPointTrace ((K n).prefixAt (Fin.last (K n).eventCount)).toHistory i.succ
        (Fin.last ((K n).prefixAt (Fin.last (K n).eventCount)).eventCount) hl (yG n))
      (b : (((K n).prefixAt (Fin.last (K n).eventCount)).toHistory.event i).RetainedBoundaryIndex)
      (x : standardCapWindow (p n).modelRadius),
      A.point i.succ le_rfl hl = ((records n i hi).static b).window x ∧ ‖x.val‖ < D n + 1 ∧
        t n - ((K n).prefixAt (Fin.last (K n).eventCount)).time i.succ ≤
          θcap n * (((records n i hi).static b).neck.scale)⁻¹)
    (hT₀ : ∀ B : ℝ, ∀ᶠ n in atTop, T₀ n ≤ t n - B / (G n).flow.scalar (t n) (yG n))
    (hRt : Tendsto (fun n => (G n).flow.scalar (t n) (yG n) * t n) atTop atTop)
    (hRlim : Tendsto (fun n => (G n).flow.scalar (t n) (yG n)) atTop atTop)
    {ε : ℝ} (hε : ε ≤ coneAccuracy) {κ C1 C2 Cq : ℝ} (hκ : 0 < κ) {Cgrad : ℝ≥0}
    {qthr ρnc : ℕ → ℝ}
    (hqthr : ∀ n, 0 < qthr n ∧ qthr n ≤ Cq * (G n).flow.scalar (t n) (yG n))
    (hradii : Tendsto (fun n => ρnc n * Real.sqrt ((G n).flow.scalar (t n) (yG n))) atTop atTop)
    (hpb : ∀ Rad : ℝ, ∀ᶠ n in atTop,
      PickedBallShortWindowGuarded β Rad (qthr n) (ρnc n) κ ε C1 C2 Ctime Cgrad (K n)
        ((htl n).trans (htK n)) (t n) (yG n))
    (hderE : ∀ Rad : ℝ, ∀ᶠ n in atTop,
      ∀ j : Fin ((K n).prefixAt (Fin.last (K n).eventCount)).eventCount,
        ∀ (first : Fin (((K n).prefixAt (Fin.last (K n).eventCount)).eventCount + 1))
          (hf : first ≤ j.castSucc),
        ∀ z ∈ riemannianBallOf ((G n).flow.base.metric (t n)) (yG n)
            (Rad / Real.sqrt ((G n).flow.scalar (t n) (yG n))),
        ∀ B : BackwardPointTrace ((K n).prefixAt (Fin.last (K n).eventCount)).toHistory first
          (Fin.last ((K n).prefixAt (Fin.last (K n).eventCount)).eventCount) (Fin.le_last first) z,
        ∀ v ∈ Ioo (((K n).prefixAt (Fin.last (K n).eventCount)).time j.castSucc)
          (((K n).prefixAt (Fin.last (K n).eventCount)).time j.succ),
        t n - β / (G n).flow.scalar (t n) (yG n) ≤ v →
        qthr n <
          (((K n).prefixAt (Fin.last (K n).eventCount)).toHistory.event j).incoming.flow.scalar v
            (B.point j.castSucc hf (Fin.le_last _)) →
        |derivWithin (fun w =>
            (((K n).prefixAt (Fin.last (K n).eventCount)).toHistory.event j).incoming.flow.scalar w
              (B.point j.castSucc hf (Fin.le_last _))) (Iic v) v| ≤
          Ctime *
            (((K n).prefixAt (Fin.last (K n).eventCount)).toHistory.event j).incoming.flow.scalar v
              (B.point j.castSucc hf (Fin.le_last _)) ^ 2)
    (hderT : ∀ Rad : ℝ, ∀ᶠ n in atTop,
      ∀ x ∈ riemannianBallOf ((G n).flow.base.metric (t n)) (yG n)
          (Rad / Real.sqrt ((G n).flow.scalar (t n) (yG n))),
        ∀ v ∈ Ioo ((K n).time (Fin.last (K n).eventCount)) (t n),
        t n - β / (G n).flow.scalar (t n) (yG n) ≤ v →
        qthr n < (G n).flow.scalar v x →
        ScalarBackwardTimeGuard ((G n).flow.scalar (t n)) (qthr n) Ctime (t n) v x →
        |derivWithin (fun w => (G n).flow.scalar w x) (Iic v) v| ≤
          Ctime * (G n).flow.scalar v x ^ 2) :
    TopAnchorInputsGuarded β (fun n => (K n).prefixAt (Fin.last (K n).eventCount))
      (fun n => (K n).prefixAt_time_last _) (fun n => (K n).horizon)
      (fun n => ((K n).finalSlab ((htl n).trans (htK n))).restrictIncoming le_rfl
        ((htl n).trans (htK n)) le_rfl)
      (fun n => (K n).horizon_slab_initial_metric ((htl n).trans (htK n))) t yG := by
  obtain rfl : G = fun n => ((K n).finalSlab ((htl n).trans (htK n))).restrictIncoming le_rfl
      ((htl n).trans (htK n)) le_rfl := funext hG
  obtain ⟨hDlim, hDrad, hord, hacc, hθ⟩ := selectionSchedule_no hβ hpar hθcap
  have hscale0 : ∀ n i hi b, 0 < ((records n i hi).static b).neck.scale := fun n i hi b =>
    lt_of_lt_of_le (mul_pos (by positivity) (lt_of_lt_of_le (by positivity) (hqcan n)))
      (hscale n i hi b)
  have hpin : ∀ᶠ n in atTop,
      (∀ i : Fin ((K n).prefixAt (Fin.last (K n).eventCount)).eventCount,
        Perelman.PhiAlmostNonnegative
          (((K n).prefixAt (Fin.last (K n).eventCount)).toHistory.event i).incoming.flow
          (Ico (((K n).prefixAt (Fin.last (K n).eventCount)).time i.castSucc)
              (((K n).prefixAt (Fin.last (K n).eventCount)).time i.succ) ∩
            Ici (t n - β / (((K n).finalSlab ((htl n).trans (htK n))).restrictIncoming le_rfl
              ((htl n).trans (htK n)) le_rfl).flow.scalar (t n) (yG n))) phi) ∧
      Perelman.PhiAlmostNonnegative (((K n).finalSlab ((htl n).trans (htK n))).restrictIncoming
          le_rfl ((htl n).trans (htK n)) le_rfl).flow
        (Ico ((K n).time (Fin.last (K n).eventCount)) (K n).horizon ∩
          Ici (t n - β / (((K n).finalSlab ((htl n).trans (htK n))).restrictIncoming le_rfl
            ((htl n).trans (htK n)) le_rfl).flow.scalar (t n) (yG n))) phi := by
    filter_upwards [hT₀ β] with n hT
    exact ⟨fun i v hv => (hpinch n).1 i v ⟨hv.1, hT.trans hv.2⟩,
      fun v hv => (hpinch n).2 v ⟨hv.1, hT.trans hv.2⟩⟩
  refine topAnchorInputsGuarded_of_local
    (H := fun n => (K n).prefixAt (Fin.last (K n).eventCount))
    (G := fun n => ((K n).finalSlab ((htl n).trans (htK n))).restrictIncoming le_rfl
      ((htl n).trans (htK n)) le_rfl) (s := fun n => (K n).horizon) (y := yG)
    (fun n => (K n).prefixAt_time_last _) (fun n => (K n).horizon_slab_initial_metric ((htl n).trans (htK n)))
    records hcan hscale0 hRlim hRt (hT₀ β) hDlim hDrad hord hacc hθ hnot ?_
  refine hlocalGuarded (fun n => (K n).prefixAt_time_last _)
    (fun n => (K n).horizon_slab_initial_metric ((htl n).trans (htK n))) hε hκ hphi hpin
    hqthr hradii (fun Rad => (hpb Rad).mono fun n h => ⟨h.1, h.2.1⟩)
    (fun Rad => (hpb Rad).mono fun n h => ?_) hderE hderT
  exact (K n).tested_noncollapse ((htl n).trans (htK n))
    (a := t n - β / (((K n).finalSlab ((htl n).trans (htK n))).restrictIncoming le_rfl
      ((htl n).trans (htK n)) le_rfl).flow.scalar (t n) (yG n)) (t := t n) _ h.2.2
    ((K n).prefixAt_time_last _)

theorem topAnchorInputsGuarded_of_hgood {β : ℝ} (hβ0 : 0 < β) (hβ : β ≤ 1 / 2)
    {K : ℕ → RetainedCoreHistory.{u}} {t : ℕ → ℝ}
    (htl : ∀ n, (K n).time (Fin.last (K n).eventCount) < t n) (htK : ∀ n, t n < (K n).horizon)
    {G : ∀ n, ((K n).stage (Fin.last (K n).eventCount)).IncomingSlab
      ((K n).time (Fin.last (K n).eventCount)) (K n).horizon}
    (hG : ∀ n, G n = ((K n).finalSlab ((htl n).trans (htK n))).restrictIncoming le_rfl
      ((htl n).trans (htK n)) le_rfl)
    {yG : ∀ n, ((K n).stage (Fin.last (K n).eventCount)).Carrier}
    {D θcap qcan T₀ : ℕ → ℝ} {p : ℕ → CutoffParameters} {δb : ℕ → ℝ}
    {records : ∀ n (i : Fin ((K n).prefixAt (Fin.last (K n).eventCount)).eventCount),
      T₀ n ≤ ((K n).prefixAt (Fin.last (K n).eventCount)).time i.succ →
      GeometricCutoffRecord ((K n).prefixAt (Fin.last (K n).eventCount)).toHistory i (p n)}
    (hcan : ∀ n i hi b, ((records n i hi).static b).hasCanonicalWindow)
    (hqcan : ∀ n : ℕ, (n : ℝ) + 1 ≤ qcan n)
    (hpar : ∀ n : ℕ, (p n).modelAccuracy ≤ 1 / ((n : ℝ) + 1) ∧ (n : ℝ) + 1 ≤ D n ∧
      D n ≤ (p n).modelRadius ∧ n + 2 ≤ (p n).modelOrder ∧ δb n ≤ 1 / ((n : ℝ) + 1))
    (hscale : ∀ (n : ℕ) i hi b,
      ((n : ℝ) + 1) * qcan n ≤ ((records n i hi).static b).neck.scale)
    (hθcap : ∀ n : ℕ, 1 - 1 / ((n : ℝ) + 2) ≤ θcap n)
    {Ctime : ℝ≥0} {phi : ℝ → ℝ} (hphi : DifferentialGeometry.Analysis.AdmissiblePinchingFunction phi)
    (hpinch : ∀ n, (∀ i : Fin ((K n).prefixAt (Fin.last (K n).eventCount)).eventCount,
        Perelman.PhiAlmostNonnegative
          (((K n).prefixAt (Fin.last (K n).eventCount)).toHistory.event i).incoming.flow
          (Ico (((K n).prefixAt (Fin.last (K n).eventCount)).time i.castSucc)
            (((K n).prefixAt (Fin.last (K n).eventCount)).time i.succ) ∩ Ici (T₀ n)) phi) ∧
      Perelman.PhiAlmostNonnegative (G n).flow
        (Ico ((K n).time (Fin.last (K n).eventCount)) (K n).horizon ∩ Ici (T₀ n)) phi)
    (hnot : ∀ n, ¬ ∃ (i : Fin ((K n).prefixAt (Fin.last (K n).eventCount)).eventCount)
      (hi : T₀ n ≤ ((K n).prefixAt (Fin.last (K n).eventCount)).time i.succ)
      (hl : i.succ ≤ Fin.last ((K n).prefixAt (Fin.last (K n).eventCount)).eventCount)
      (A : BackwardPointTrace ((K n).prefixAt (Fin.last (K n).eventCount)).toHistory i.succ
        (Fin.last ((K n).prefixAt (Fin.last (K n).eventCount)).eventCount) hl (yG n))
      (b : (((K n).prefixAt (Fin.last (K n).eventCount)).toHistory.event i).RetainedBoundaryIndex)
      (x : standardCapWindow (p n).modelRadius),
      A.point i.succ le_rfl hl = ((records n i hi).static b).window x ∧ ‖x.val‖ < D n + 1 ∧
        t n - ((K n).prefixAt (Fin.last (K n).eventCount)).time i.succ ≤
          θcap n * (((records n i hi).static b).neck.scale)⁻¹)
    (hT₀ : ∀ B : ℝ, ∀ᶠ n in atTop, T₀ n ≤ t n - B / (G n).flow.scalar (t n) (yG n))
    (hRt : Tendsto (fun n => (G n).flow.scalar (t n) (yG n) * t n) atTop atTop)
    {Cg : ℝ} (hCg : 0 < Cg)
    {Tn aSeed σ : ∀ n, Icc (0 : ℝ) (K n).toHistory.horizon}
    {haT : ∀ n, aSeed n ≤ Tn n} {hsT : ∀ n, σ n ≤ Tn n} {has : ∀ n, aSeed n ≤ σ n}
    {pT : ∀ n, ((K n).toHistory.stageAt (Tn n)).Carrier}
    {seedTrace : ∀ n, BackwardPointTrace (K n).toHistory ((K n).toHistory.activeStage (aSeed n))
      ((K n).toHistory.activeStage (Tn n)) ((K n).toHistory.activeStage_mono (haT n)) (pT n)}
    {y : ∀ n, ((K n).toHistory.stageAt (σ n)).Carrier} {R L : ℕ → ℝ} {ε C1 C2 : ℝ}
    {Ctg : ℝ≥0}
    (hgood : ObservedHistory.HgoodCg Cg (fun n => (K n).toHistory) Tn aSeed σ haT hsT has pT
      seedTrace y R L ε C1 C2 Ctg)
    (hσ : ∀ n, (σ n : ℝ) = t n) (hyG : ∀ n, HEq (y n) (yG n))
    (hRn : ∀ n, R n = (G n).flow.scalar (t n) (yG n))
    (hR : ∀ n, 0 < R n) (hRlim : Tendsto R atTop atTop)
    (hslabSel : ∀ n, ((K n).prefixAt (Fin.last (K n).eventCount)).EventSlabsDerivative Ctime
      (Cg * R n) (Fin.last ((K n).prefixAt (Fin.last (K n).eventCount)).eventCount))
    (hL : Tendsto L atTop atTop) (hε : ε ≤ coneAccuracy) {κ : ℝ} (hκ : 0 < κ) {Cgrad : ℝ≥0}
    {ρnc : ℕ → ℝ} (hradii : Tendsto (fun n => ρnc n * Real.sqrt (R n)) atTop atTop)
    (hC2 : C2 ≤ (Cgrad : ℝ))
    (hwin : ∀ T : ℝ, 0 < T → ∀ᶠ n in atTop, (aSeed n : ℝ) ≤ σ n - T / R n)
    (hseedG : ∀ Rad : ℝ, ∀ᶠ n in atTop,
        ∀ x ∈ riemannianBallOf
            ((K n).toHistory.stageMetric ((K n).toHistory.activeStage (σ n)) (σ n)) (y n)
            (Rad / Real.sqrt (R n)),
        ∀ s : ℝ, (σ n : ℝ) - β / R n ≤ s → s < σ n →
          (K n).toHistory.time ((K n).toHistory.activeStage (σ n)) < s →
          Cg * R n < metricScalarAt
            ((K n).toHistory.stageMetric ((K n).toHistory.activeStage (σ n)) s) x →
          ScalarBackwardTimeGuard
            (metricScalarAt ((K n).toHistory.stageMetric ((K n).toHistory.activeStage (σ n)) (σ n)))
            (Cg * R n) ((Ctime + Ctg + 1 : ℝ≥0) : ℝ) (σ n) s x →
          riemannianEDistOf ((K n).toHistory.stageMetric ((K n).toHistory.activeStage (σ n)) s)
              ((seedTrace n).point ((K n).toHistory.activeStage (σ n))
                ((K n).toHistory.activeStage_mono (has n))
                ((K n).toHistory.activeStage_mono (hsT n))) x ≤
            riemannianEDistOf
                ((K n).toHistory.stageMetric ((K n).toHistory.activeStage (σ n)) (σ n))
                ((seedTrace n).point ((K n).toHistory.activeStage (σ n))
                  ((K n).toHistory.activeStage_mono (has n))
                  ((K n).toHistory.activeStage_mono (hsT n))) (y n) +
              ENNReal.ofReal (L n / Real.sqrt (R n)))
    (hkappa : ∀ D T : ℝ, 0 < D → 0 < T → ∀ᶠ n in atTop,
      ∀ x ∈ riemannianBallOf
          ((K n).toHistory.stageMetric ((K n).toHistory.activeStage (σ n)) (σ n)) (y n)
          (D / Real.sqrt (R n)),
      ∀ (v : Icc (0 : ℝ) (K n).toHistory.horizon) (hvt : v ≤ σ n), (σ n : ℝ) - T / R n ≤ v →
      ∀ tr : BackwardPointTrace (K n).toHistory ((K n).toHistory.activeStage v)
        ((K n).toHistory.activeStage (σ n)) ((K n).toHistory.activeStage_mono hvt) x,
      ∀ r'' : ℝ, 0 < r'' → r'' ≤ ρnc n →
        (K n).toHistory.isParabolicallyRmControlledBall v
          (tr.point ((K n).toHistory.activeStage v) le_rfl
            ((K n).toHistory.activeStage_mono hvt)) r'' →
        ENNReal.ofReal (κ * r'' ^ 3) ≤
          Geometry.Collapse.ballVolume
            ((K n).toHistory.stageMetric ((K n).toHistory.activeStage v) v)
            (tr.point ((K n).toHistory.activeStage v) le_rfl
              ((K n).toHistory.activeStage_mono hvt)) r'') :
    TopAnchorInputsGuarded β (fun n => (K n).prefixAt (Fin.last (K n).eventCount))
      (fun n => (K n).prefixAt_time_last _) (fun n => (K n).horizon)
      (fun n => ((K n).finalSlab ((htl n).trans (htK n))).restrictIncoming le_rfl
        ((htl n).trans (htK n)) le_rfl)
      (fun n => (K n).horizon_slab_initial_metric ((htl n).trans (htK n))) t yG := by
  obtain rfl : G = fun n => ((K n).finalSlab ((htl n).trans (htK n))).restrictIncoming le_rfl
      ((htl n).trans (htK n)) le_rfl := funext hG
  have hRlim' : Tendsto (fun n => (((K n).finalSlab ((htl n).trans (htK n))).restrictIncoming le_rfl
      ((htl n).trans (htK n)) le_rfl).flow.scalar (t n) (yG n)) atTop atTop :=
    hRlim.congr fun n => hRn n
  refine topAnchorInputsGuarded_of_pickedBall hβ htl htK (fun _ => rfl) hcan hqcan hpar
    hscale hθcap hphi hpinch hnot hT₀ hRt hRlim' hε hκ (Cq := Cg) (qthr := fun n => Cg * R n)
    (ρnc := ρnc) (Ctime := Ctime + Ctg + 1)
    (fun n => ⟨mul_pos hCg (hR n), le_of_eq (by rw [hRn n])⟩) ?_
    (pickedBallShortWindowGuarded_seq K hgood hC2 htl htK hσ hyG hRn hR hβ0 hκ.le
      hwin hL hseedG hkappa)
    (fun Rad => (hderE_of_slabSel_gen (β := β) (s := fun n => (K n).horizon)
      (H := fun n => (K n).prefixAt (Fin.last (K n).eventCount))
      (G := fun n => ((K n).finalSlab ((htl n).trans (htK n))).restrictIncoming le_rfl
        ((htl n).trans (htK n)) le_rfl) (y := yG) hslabSel Rad).mono
      fun _ h j first hf z hz B v hv hvw hRv =>
        DifferentialGeometry.Analysis.Estimates.le_add_coe_mul_sq (DifferentialGeometry.Analysis.Estimates.le_add_coe_mul_sq (h j first hf z hz B v hv hvw hRv)))
    (fun Rad => (eventually_scalar_derivWithin_bound_on_terminal_slab K hgood htl htK hσ hyG hRn hR hβ0 hwin hL hseedG
      Rad).mono fun _ h x hx v hv hvw hRv hg =>
        DifferentialGeometry.Analysis.Estimates.le_add_coe_mul_sq (DifferentialGeometry.Analysis.Estimates.le_add_coe_mul_sq' (h x hx v hv hvw hRv hg)))
  refine hradii.congr fun n => ?_
  rw [hRn n]

end FinalGuarded

section FinalChain

theorem hdistW_finalSlab_guarded :
      ∀ {Ctime : ℝ≥0} {phi : ℝ → ℝ},
      (hphi : DifferentialGeometry.Analysis.AdmissiblePinchingFunction phi) →
      {K : ℕ → RetainedCoreHistory.{u}} → {t : ℕ → ℝ} →
      (htl : ∀ n, (K n).time (Fin.last (K n).eventCount) < t n) →
      (htK : ∀ n, t n < (K n).horizon) →
      {G : ∀ n, ((K n).stage (Fin.last (K n).eventCount)).IncomingSlab
        ((K n).time (Fin.last (K n).eventCount)) (K n).horizon} →
      (hG : ∀ n, G n = ((K n).finalSlab ((htl n).trans (htK n))).restrictIncoming le_rfl
        ((htl n).trans (htK n)) le_rfl) →
      {D θcap qcan T₀ : ℕ → ℝ} → {p : ℕ → CutoffParameters} → {δb : ℕ → ℝ} →
      {records : ∀ n (i : Fin ((K n).prefixAt (Fin.last (K n).eventCount)).eventCount),
        T₀ n ≤ ((K n).prefixAt (Fin.last (K n).eventCount)).time i.succ →
        GeometricCutoffRecord ((K n).prefixAt (Fin.last (K n).eventCount)).toHistory i (p n)} →
      {yG : ∀ n, ((K n).stage (Fin.last (K n).eventCount)).Carrier} →
      (hcan : ∀ n i hi b, ((records n i hi).static b).hasCanonicalWindow) →
      (hqcan : ∀ n : ℕ, (n : ℝ) + 1 ≤ qcan n) →
      (hpar : ∀ n : ℕ, (p n).modelAccuracy ≤ 1 / ((n : ℝ) + 1) ∧ (n : ℝ) + 1 ≤ D n ∧
        D n ≤ (p n).modelRadius ∧ n + 2 ≤ (p n).modelOrder ∧ δb n ≤ 1 / ((n : ℝ) + 1)) →
      (hscale : ∀ (n : ℕ) i hi b,
        ((n : ℝ) + 1) * qcan n ≤ ((records n i hi).static b).neck.scale) →
      (hθcap : ∀ n : ℕ, 1 - 1 / ((n : ℝ) + 2) ≤ θcap n) →
      (hpinch : ∀ n, (∀ i : Fin ((K n).prefixAt (Fin.last (K n).eventCount)).eventCount,
          Perelman.PhiAlmostNonnegative
            (((K n).prefixAt (Fin.last (K n).eventCount)).toHistory.event i).incoming.flow
            (Ico (((K n).prefixAt (Fin.last (K n).eventCount)).time i.castSucc)
              (((K n).prefixAt (Fin.last (K n).eventCount)).time i.succ) ∩ Ici (T₀ n)) phi) ∧
        Perelman.PhiAlmostNonnegative (G n).flow
          (Ico ((K n).time (Fin.last (K n).eventCount)) (K n).horizon ∩ Ici (T₀ n)) phi) →
      (hnot : ∀ n, ¬ ∃ (i : Fin ((K n).prefixAt (Fin.last (K n).eventCount)).eventCount)
        (hi : T₀ n ≤ ((K n).prefixAt (Fin.last (K n).eventCount)).time i.succ)
        (hl : i.succ ≤ Fin.last ((K n).prefixAt (Fin.last (K n).eventCount)).eventCount)
        (A : BackwardPointTrace ((K n).prefixAt (Fin.last (K n).eventCount)).toHistory i.succ
          (Fin.last ((K n).prefixAt (Fin.last (K n).eventCount)).eventCount) hl (yG n))
        (b : (((K n).prefixAt (Fin.last (K n).eventCount)).toHistory.event i).RetainedBoundaryIndex)
        (x : standardCapWindow (p n).modelRadius),
        A.point i.succ le_rfl hl = ((records n i hi).static b).window x ∧ ‖x.val‖ < D n + 1 ∧
          t n - ((K n).prefixAt (Fin.last (K n).eventCount)).time i.succ ≤
            θcap n * (((records n i hi).static b).neck.scale)⁻¹) →
      (hT₀ : ∀ B : ℝ, ∀ᶠ n in atTop, T₀ n ≤
        t n - B / (G n).flow.scalar (t n) (yG n)) →
      (hRt : Tendsto (fun n => (G n).flow.scalar (t n) (yG n) *
        t n) atTop atTop) →
      {β : ℝ} → (hβ : 0 < β) →
      (hβ2 : β ≤ 1 / 2) →
      (Kh : ℕ → ObservedHistory.{u}) → (hKh : Kh = fun n => (K n).toHistory) →
      (σ : ∀ n, Icc (0 : ℝ) (Kh n).horizon) → (y : ∀ n, ((Kh n).stageAt (σ n)).Carrier) →
      (R : ℕ → ℝ) → (hσ : ∀ n, (σ n : ℝ) = t n) → (hyG : ∀ n, HEq (y n) (yG n)) →
      (hRn : ∀ n, R n = (G n).flow.scalar (t n) (yG n)) →
      (hR : ∀ n, 0 < R n) → (hRlim : Tendsto R atTop atTop) →
      {κ : ℝ} → (hκ : 0 < κ) → (ρnc : ℕ → ℝ) →
      (hradii : Tendsto (fun n => ρnc n * Real.sqrt (R n)) atTop atTop) →
      (hkappa : ∀ D T : ℝ, 0 < D → 0 < T → ∀ᶠ n in atTop,
        ∀ x ∈ riemannianBallOf ((Kh n).stageMetric ((Kh n).activeStage (σ n)) (σ n)) (y n)
            (D / Real.sqrt (R n)),
        ∀ (v : Icc (0 : ℝ) (Kh n).horizon) (hvt : v ≤ σ n), (σ n : ℝ) - T / R n ≤ v →
        ∀ tr : BackwardPointTrace (Kh n) ((Kh n).activeStage v) ((Kh n).activeStage (σ n))
          ((Kh n).activeStage_mono hvt) x,
        ∀ r'' : ℝ, 0 < r'' → r'' ≤ ρnc n →
          (Kh n).isParabolicallyRmControlledBall v
            (tr.point ((Kh n).activeStage v) le_rfl ((Kh n).activeStage_mono hvt)) r'' →
          ENNReal.ofReal (κ * r'' ^ 3) ≤
            Geometry.Collapse.ballVolume ((Kh n).stageMetric ((Kh n).activeStage v) v)
              (tr.point ((Kh n).activeStage v) le_rfl ((Kh n).activeStage_mono hvt)) r'') →
      (hdepthAF : (∀ A : ℝ, 0 < A → ∃ Q : ℝ, 2 ≤ Q ∧ ∀ᶠ n in atTop,
          ∀ z ∈ riemannianBallOf ((G n).flow.base.metric (t n)) (yG n)
              (A / Real.sqrt ((G n).flow.scalar (t n) (yG n))),
            (G n).flow.scalar (t n) z ≤ Q * (G n).flow.scalar (t n) (yG n)) →
        ∀ φ : ℕ → ℕ, StrictMono φ → ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
          ∀ T : ℝ, 0 < T → ObservedHistory.DepthExtendable Kh σ y R (φ ∘ ψ) T) →
      ∀ (Tn aSeed : ∀ n, Icc (0 : ℝ) (Kh n).horizon) (haT : ∀ n, aSeed n ≤ Tn n)
        (hsT : ∀ n, σ n ≤ Tn n) (has : ∀ n, aSeed n ≤ σ n)
        (pT : ∀ n, ((Kh n).stageAt (Tn n)).Carrier)
        (seedTrace : ∀ n, BackwardPointTrace (Kh n) ((Kh n).activeStage (aSeed n))
          ((Kh n).activeStage (Tn n)) ((Kh n).activeStage_mono (haT n)) (pT n))
      (L : ℕ → ℝ) (r : ℕ → ℝ),
      ∀ {Cg εg C1g C2g : ℝ} {Ctg : ℝ≥0}, 0 < Cg → εg ≤ coneAccuracy →
      ObservedHistory.HgoodCg Cg Kh Tn aSeed σ haT hsT has pT seedTrace y R L εg C1g C2g
        Ctg →
      (∀ n, ((K n).prefixAt (Fin.last (K n).eventCount)).EventSlabsDerivative Ctime (Cg * R n)
        (Fin.last ((K n).prefixAt (Fin.last (K n).eventCount)).eventCount)) →
      ∀ {Cgrad : ℝ≥0}, C2g ≤ (Cgrad : ℝ) →
      (∀ Rad : ℝ, ∀ᶠ n in atTop,
        ∀ x ∈ riemannianBallOf
            ((Kh n).stageMetric ((Kh n).activeStage (σ n)) (σ n)) (y n)
            (Rad / Real.sqrt (R n)),
        ∀ s : ℝ, (σ n : ℝ) - β / R n ≤ s → s < σ n →
          (Kh n).time ((Kh n).activeStage (σ n)) < s →
          Cg * R n < metricScalarAt
            ((Kh n).stageMetric ((Kh n).activeStage (σ n)) s) x →
          ScalarBackwardTimeGuard
            (metricScalarAt ((Kh n).stageMetric ((Kh n).activeStage (σ n)) (σ n)))
            (Cg * R n) ((Ctime + Ctg + 1 : ℝ≥0) : ℝ) (σ n) s x →
          riemannianEDistOf ((Kh n).stageMetric ((Kh n).activeStage (σ n)) s)
              ((seedTrace n).point ((Kh n).activeStage (σ n))
                ((Kh n).activeStage_mono (has n))
                ((Kh n).activeStage_mono (hsT n))) x ≤
            riemannianEDistOf
                ((Kh n).stageMetric ((Kh n).activeStage (σ n)) (σ n))
                ((seedTrace n).point ((Kh n).activeStage (σ n))
                  ((Kh n).activeStage_mono (has n))
                  ((Kh n).activeStage_mono (hsT n))) (y n) +
              ENNReal.ofReal (L n / Real.sqrt (R n))) →
      Tendsto L atTop atTop →
      (∀ n, DifferentialGeometry.RicciFlow.LongTime.hasSmallParabolicCurvature (Kh n) (Tn n) (pT n) (r n)) →
      (∀ n, (aSeed n : ℝ) = (Tn n : ℝ) - r n ^ 2) →
      Tendsto (fun n => R n * r n ^ 2) atTop atTop →
      (∀ T : ℝ, 0 < T → ∀ᶠ n in atTop, (aSeed n : ℝ) ≤ σ n - T / R n) →
      ∀ {a₁ : ℝ}, 0 ≤ a₁ →
      (∀ n (τ' : Icc (0 : ℝ) (Kh n).horizon) (x : ((Kh n).stageAt τ').Carrier),
        InFixedHamiltonIveyRegion ((Kh n).stageMetric ((Kh n).activeStage τ') τ') (a₁ + τ') x) →
      ∀ D T : ℝ, 0 < D → 0 < T → ∀ᶠ n in atTop,
      ∀ x ∈ riemannianBallOf ((Kh n).stageMetric ((Kh n).activeStage (σ n)) (σ n)) (y n)
          (D / Real.sqrt (R n)),
      ∀ (v : Icc (0 : ℝ) (Kh n).horizon) (hav : aSeed n ≤ v) (hvs : v ≤ σ n),
        (σ n : ℝ) - T / R n ≤ v →
        (Kh n).activeStage v = (Kh n).activeStage (σ n) →
      ∀ tr : BackwardPointTrace (Kh n) ((Kh n).activeStage v) ((Kh n).activeStage (σ n))
          ((Kh n).activeStage_mono hvs) x,
        riemannianEDistOf ((Kh n).stageMetric ((Kh n).activeStage v) v)
            ((seedTrace n).point ((Kh n).activeStage v) ((Kh n).activeStage_mono hav)
              ((Kh n).activeStage_mono (hvs.trans (hsT n))))
            (tr.point ((Kh n).activeStage v) le_rfl ((Kh n).activeStage_mono hvs)) ≤
          riemannianEDistOf ((Kh n).stageMetric ((Kh n).activeStage (σ n)) (σ n))
              ((seedTrace n).point ((Kh n).activeStage (σ n)) ((Kh n).activeStage_mono (has n))
                ((Kh n).activeStage_mono (hsT n))) (y n) +
            ENNReal.ofReal (L n / Real.sqrt (R n)) := by
  intro Ctime phi hphi K t htl htK G hG
  obtain rfl : G = fun n => ((K n).finalSlab ((htl n).trans (htK n))).restrictIncoming le_rfl
      ((htl n).trans (htK n)) le_rfl := funext hG
  intro D θcap qcan T₀ p δb records yG hcan hqcan hpar hscale hθcap hpinch hnot hT₀ hRt β hβ hβ2
    Kh hKh
  subst hKh
  intro σ y R hσ hyG hRn hR hRlim κ hκ ρnc hradii hkappa hdepthAF Tn aSeed haT hsT has pT
    seedTrace L r Cg εg C1g C2g Ctg hCg hεg hgood hslabSel Cgrad hC2 hseedG hL hsmall hclock hRr
    hwin a₁ ha₁ hpin
  have hin := topAnchorInputsGuarded_of_hgood hβ hβ2 htl htK (fun _ => rfl) hcan hqcan
    hpar hscale hθcap hphi hpinch hnot hT₀ hRt hCg hgood hσ hyG hRn hR hRlim hslabSel hL hεg hκ
    hradii hC2 hwin hseedG hkappa
  have hanc := hanchor0_of_topInputsGuarded hβ htl htK hin
  have hslabσ := DifferentialGeometry.RicciFlow.Surgery.Topology.hfinalBranch_slab htl htK (fun n => (K n).toHistory) rfl σ hσ
  exact ObservedHistory.uniform_seed_trace_distance_of_first_exit_on_stage (fun n => (K n).toHistory) Tn aSeed σ haT
    hsT has pT seedTrace y R L hR r hL hsmall hclock hRr hwin ha₁ hpin hslabσ.1 hslabσ.2
    (ObservedHistory.eventually_scalar_bound_at_last_stage_of_subseq_driver (fun n => (K n).toHistory) Tn
      aSeed σ haT hsT has pT seedTrace y R L hR (fun φ hφ _ => hdepthAF hanc φ hφ))

end FinalChain

end DifferentialGeometry.RicciFlow.Surgery.Topology
