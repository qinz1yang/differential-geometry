module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.SlabSeedFirstExit
public import DifferentialGeometry.Analysis.Estimates.ElementaryBounds
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.EventSlabAnchorInputs
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.LastSlabPickedBallWindowFromCanonicalControl
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.TerminalSlabCanonicalScalarControlWithVariableThreshold
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.TraceScalarReciprocal
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Local.LocalPropagation
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.PickedBallSeedFirstExit
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.PointwiseGuardEventAnchor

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

section LastSlabAnchorInputs

open DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood (SpatialCanonicalWitness)

section FinalLocal

theorem hlocal_no {β : ℝ} {s t : ℕ → ℝ}
    {H : ℕ → Surgery.Topology.RetainedCoreHistory.{u}}
    {G : ∀ n, ((H n).stage (Fin.last (H n).eventCount)).IncomingSlab
      ((H n).time (Fin.last (H n).eventCount)) (s n)}
    {y : ∀ n, ((H n).stage (Fin.last (H n).eventCount)).Carrier}
    (hend : ∀ n, (H n).time (Fin.last (H n).eventCount) = (H n).horizon)
    (hGi : ∀ n, (G n).flow.metric ((H n).time (Fin.last (H n).eventCount)) =
      (H n).initialMetric (Fin.last (H n).eventCount))
    {ε : ℝ} (hε : ε ≤ Surgery.Topology.coneAccuracy) {κ C1 C2 Cq : ℝ} (hκ : 0 < κ) {Ctime Cgrad : ℝ≥0}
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
      (∀ x ∈ riemannianBallOf ((G n).flow.metric (t n)) (y n)
          (Rad / Real.sqrt ((G n).flow.scalar (t n) (y n))),
        qthr n < (G n).flow.scalar (t n) x →
        ∃ W : SpatialCanonicalWitness ((G n).flow.metric (t n)) ε C1 C2 x,
          W.capTubeHasNeckChart ε) ∧
      (∀ x ∈ riemannianBallOf ((G n).flow.metric (t n)) (y n)
          (Rad / Real.sqrt ((G n).flow.scalar (t n) (y n))),
        ∀ v ∈ Ioo ((H n).time (Fin.last (H n).eventCount)) (t n),
        t n - β / (G n).flow.scalar (t n) (y n) ≤ v →
        qthr n < (G n).flow.scalar v x →
        ∀ w : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel x,
          |Evolution.Curvature.scalarDifferential (G n).flow v x w| ≤
            Cgrad * (G n).flow.scalar v x * Real.sqrt ((G n).flow.scalar v x) *
              Real.sqrt (((G n).flow.metric v).inner x w w)))
    (hkap : ∀ Rad : ℝ, ∀ᶠ n in atTop,
      ∀ (T : ℝ) (hT : (H n).time (Fin.last (H n).eventCount) < T) (hTs : T < s n), T ≤ t n →
        t n - β / (G n).flow.scalar (t n) (y n) ≤ T →
        let B := (H n).extendHorizon T ((hend n) ▸ hT.le) ((G n).closedPrefix T hT hTs) (hGi n)
        let tm : Icc (0 : ℝ) B.horizon :=
          ⟨T, (H n).horizon_nonneg.trans ((hend n) ▸ hT.le), le_rfl⟩
        ∀ z ∈ riemannianBallOf ((G n).flow.metric (t n)) (y n)
            (Rad / Real.sqrt ((G n).flow.scalar (t n) (y n))),
        ∀ (yy : (B.toHistory.stageAt tm).Carrier), HEq yy z →
        ∀ (b : ℝ), 0 < b → b ≤ ρnc n →
          B.toHistory.isParabolicallyRmControlledBall tm yy b →
            ENNReal.ofReal κ * ENNReal.ofReal b ^ 3 ≤
              riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel (B.toHistory.stageAt tm).Carrier
                (B.toHistory.stageMetric (B.toHistory.activeStage tm) tm)
                (riemannianBallOf (B.toHistory.stageMetric (B.toHistory.activeStage tm) tm)
                  yy b))
    (hderE : ∀ Rad : ℝ, ∀ᶠ n in atTop,
      ∀ j : Fin (H n).eventCount,
        ∀ (first : Fin ((H n).eventCount + 1)) (hf : first ≤ j.castSucc),
        ∀ z ∈ riemannianBallOf ((G n).flow.metric (t n)) (y n)
            (Rad / Real.sqrt ((G n).flow.scalar (t n) (y n))),
        ∀ B : Surgery.Topology.BackwardPointTrace (H n).toHistory first (Fin.last (H n).eventCount)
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
      ∀ x ∈ riemannianBallOf ((G n).flow.metric (t n)) (y n)
          (Rad / Real.sqrt ((G n).flow.scalar (t n) (y n))),
        ∀ v ∈ Ioo ((H n).time (Fin.last (H n).eventCount)) (t n),
        t n - β / (G n).flow.scalar (t n) (y n) ≤ v →
        qthr n < (G n).flow.scalar v x →
        |derivWithin (fun w => (G n).flow.scalar w x) (Iic v) v| ≤
          Ctime * (G n).flow.scalar v x ^ 2) :
    ∃ ε : ℝ, ε ≤ Surgery.Topology.coneAccuracy ∧ ∃ κ C1 C2 : ℝ, 0 < κ ∧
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
          |derivWithin (fun w => ((H n).toHistory.event j).incoming.flow.scalar w
            (B.point j.castSucc hf (Fin.le_last _))) (Iic v) v| ≤
            Ctime * ((H n).toHistory.event j).incoming.flow.scalar v
              (B.point j.castSucc hf (Fin.le_last _)) ^ 2) ∧
        (∀ x ∈ U, ∀ v ∈ Ioo ((H n).time (Fin.last (H n).eventCount)) (t n),
          t n - β / (G n).flow.scalar (t n) (y n) ≤ v →
          q < (G n).flow.scalar v x →
          |derivWithin (fun w => (G n).flow.scalar w x) (Iic v) v| ≤
            Ctime * (G n).flow.scalar v x ^ 2) ∧
        (∀ x ∈ U, ∀ v ∈ Ioo ((H n).time (Fin.last (H n).eventCount)) (t n),
          t n - β / (G n).flow.scalar (t n) (y n) ≤ v →
          q < (G n).flow.scalar v x →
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
          ∀ z ∈ U, ∀ (yy : (B.toHistory.stageAt tm).Carrier), HEq yy z →
          ∀ (b : ℝ), 0 < b → b ≤ ρ →
            B.toHistory.isParabolicallyRmControlledBall tm yy b →
              ENNReal.ofReal κ * ENNReal.ofReal b ^ 3 ≤
                riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel (B.toHistory.stageAt tm).Carrier
                  (B.toHistory.stageMetric (B.toHistory.activeStage tm) tm)
                  (riemannianBallOf (B.toHistory.stageMetric (B.toHistory.activeStage tm) tm)
                    yy b)) ∧
        Λ ≤ ρ * Real.sqrt ((G n).flow.scalar (t n) (y n)) := by
  refine ⟨ε, hε, κ, C1, C2, hκ, Ctime, Cgrad, phi, hphi, Cq, fun Λ Rad _ => ?_⟩
  filter_upwards [hwg Rad, hkap Rad, hpin, hradii.eventually_ge_atTop Λ, hderE Rad, hderT Rad]
    with n hwgn hkn hpn hρn hEn hTn
  obtain ⟨hwit, hgrad⟩ := hwgn
  exact ⟨qthr n, ρnc n, (hqthr n).1, (hqthr n).2,
    riemannianBallOf ((G n).flow.metric (t n)) (y n)
      (Rad / Real.sqrt ((G n).flow.scalar (t n) (y n))),
    fun w hw => hw, fun x hx hqx => hwit x hx hqx,
    fun i first hf z hz B v hv hvw hRv => hEn i first hf z hz B v hv hvw hRv,
    fun x hx v hv hvw hRv => hTn x hx v hv hvw hRv,
    fun x hx v hv hvw hRv ξ => hgrad x hx v hv hvw hRv ξ,
    hpn.1, hpn.2, hkn, hρn⟩

theorem hderE_of_slabSel_gen {β : ℝ} {s t : ℕ → ℝ} {H : ℕ → Surgery.Topology.RetainedCoreHistory.{u}}
    {G : ∀ n, ((H n).stage (Fin.last (H n).eventCount)).IncomingSlab
      ((H n).time (Fin.last (H n).eventCount)) (s n)}
    {y : ∀ n, ((H n).stage (Fin.last (H n).eventCount)).Carrier} {Ctime : ℝ≥0} {qthr : ℕ → ℝ}
    (hslabSel : ∀ n, (H n).EventSlabsDerivative Ctime (qthr n) (Fin.last (H n).eventCount)) :
    ∀ Rad : ℝ, ∀ᶠ n in atTop,
      ∀ j : Fin (H n).eventCount,
        ∀ (first : Fin ((H n).eventCount + 1)) (hf : first ≤ j.castSucc),
        ∀ z ∈ riemannianBallOf ((G n).flow.metric (t n)) (y n)
            (Rad / Real.sqrt ((G n).flow.scalar (t n) (y n))),
        ∀ B : Surgery.Topology.BackwardPointTrace (H n).toHistory first (Fin.last (H n).eventCount)
          (Fin.le_last first) z,
        ∀ v ∈ Ioo ((H n).time j.castSucc) ((H n).time j.succ),
        t n - β / (G n).flow.scalar (t n) (y n) ≤ v →
        qthr n < ((H n).toHistory.event j).incoming.flow.scalar v
          (B.point j.castSucc hf (Fin.le_last _)) →
        |derivWithin (fun w => ((H n).toHistory.event j).incoming.flow.scalar w
          (B.point j.castSucc hf (Fin.le_last _))) (Iic v) v| ≤
          Ctime * ((H n).toHistory.event j).incoming.flow.scalar v
            (B.point j.castSucc hf (Fin.le_last _)) ^ 2 :=
  fun _ => Eventually.of_forall fun n j _ _ _ _ _ v hv _ hRv =>
    hslabSel n j (Fin.castSucc_lt_last j) _ v hv hRv

theorem hderT_of_hgood_witness {Cg β Rad : ℝ} (K : ℕ → Surgery.Topology.RetainedCoreHistory.{u})
    {Tn aSeed σ : ∀ n, Icc (0 : ℝ) (K n).toHistory.horizon}
    {haT : ∀ n, aSeed n ≤ Tn n} {hsT : ∀ n, σ n ≤ Tn n} {has : ∀ n, aSeed n ≤ σ n}
    {pT : ∀ n, ((K n).toHistory.stageAt (Tn n)).Carrier}
    {seedTrace : ∀ n, Surgery.Topology.BackwardPointTrace (K n).toHistory ((K n).toHistory.activeStage (aSeed n))
      ((K n).toHistory.activeStage (Tn n)) ((K n).toHistory.activeStage_mono (haT n)) (pT n)}
    {y : ∀ n, ((K n).toHistory.stageAt (σ n)).Carrier} {R L : ℕ → ℝ} {eps C1 C2 : ℝ}
    {Ctg : ℝ≥0}
    (hgood : EventData.ObservedHistory.HgoodCg Cg (fun n => (K n).toHistory) Tn aSeed σ haT hsT has pT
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
    ((htl n).trans (htK n)) le_rfl).flow.metric (t n)) (yG n)
        (Rad / Real.sqrt ((((K n).finalSlab ((htl n).trans (htK n))).restrictIncoming le_rfl
            ((htl n).trans (htK n)) le_rfl).flow.scalar (t n) (yG n))),
      ∀ v ∈ Ioo ((K n).time (Fin.last (K n).eventCount)) (t n),
      t n - β / (((K n).finalSlab ((htl n).trans (htK n))).restrictIncoming le_rfl
          ((htl n).trans (htK n)) le_rfl).flow.scalar (t n) (yG n) ≤ v →
      Cg * R n < (((K n).finalSlab ((htl n).trans (htK n))).restrictIncoming le_rfl
          ((htl n).trans (htK n)) le_rfl).flow.scalar v x →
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
  intro x hx v' hv' hwin hRx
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
      riemannianEDistOf ((K n).toHistory.stageMetric k v') ((seedTrace n).point k h1' h2') x'' ≤
        riemannianEDistOf
            ((K n).toHistory.stageMetric ((K n).toHistory.activeStage (σ n)) (σ n))
            ((seedTrace n).point ((K n).toHistory.activeStage (σ n))
              ((K n).toHistory.activeStage_mono (has n))
              ((K n).toHistory.activeStage_mono (hsT n))) (y n) +
          ENNReal.ofReal (L n / Real.sqrt (R n)) := by
    intro k hk
    subst hk
    intro h1' h2' x'' yk hy hx'' htk hRk
    obtain rfl := eq_of_heq hy
    exact hW x'' hx'' v' hs1 hs2 htk hRk
  have hx' : x ∈ riemannianBallOf ((K n).toHistory.stageMetric (Fin.last (K n).eventCount)
      (σ n)) (yG n) (Rad / Real.sqrt (R n)) := by
    rw [EventData.ObservedHistory.stageMetric_last_of_lt (h := hfin), hσ n, hRn n]
    exact hx
  have hRv : Cg * R n < metricScalarAt ((K n).toHistory.stageMetric
      (Fin.last (K n).eventCount) v') x := by
    rw [EventData.ObservedHistory.stageMetric_last_of_lt (h := hfin)]
    exact hRx
  have hd := key2 (Fin.last (K n).eventCount) hact h1 h2 x (yG n) (hyG n) hx' hv'.1 hRv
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
  simp only [EventData.ObservedHistory.stageMetric_last_of_lt (H := (K n).toHistory) (h := hfin)] at hres
  exact hres

theorem hderT_seq_of_hgood {Cg β : ℝ} (K : ℕ → Surgery.Topology.RetainedCoreHistory.{u})
    {Tn aSeed σ : ∀ n, Icc (0 : ℝ) (K n).toHistory.horizon}
    {haT : ∀ n, aSeed n ≤ Tn n} {hsT : ∀ n, σ n ≤ Tn n} {has : ∀ n, aSeed n ≤ σ n}
    {pT : ∀ n, ((K n).toHistory.stageAt (Tn n)).Carrier}
    {seedTrace : ∀ n, Surgery.Topology.BackwardPointTrace (K n).toHistory ((K n).toHistory.activeStage (aSeed n))
      ((K n).toHistory.activeStage (Tn n)) ((K n).toHistory.activeStage_mono (haT n)) (pT n)}
    {y : ∀ n, ((K n).toHistory.stageAt (σ n)).Carrier} {R L : ℕ → ℝ} {eps C1 C2 : ℝ}
    {Ctg : ℝ≥0}
    (hgood : EventData.ObservedHistory.HgoodCg Cg (fun n => (K n).toHistory) Tn aSeed σ haT hsT has pT
      seedTrace y R L eps C1 C2 Ctg) {t : ℕ → ℝ}
    (htl : ∀ n, (K n).time (Fin.last (K n).eventCount) < t n) (htK : ∀ n, t n < (K n).horizon)
    {yG : ∀ n, ((K n).stage (Fin.last (K n).eventCount)).Carrier}
    (hσ : ∀ n, (σ n : ℝ) = t n) (hyG : ∀ n, HEq (y n) (yG n))
    (hRn : ∀ n, R n = (((K n).finalSlab ((htl n).trans (htK n))).restrictIncoming le_rfl
      ((htl n).trans (htK n)) le_rfl).flow.scalar (t n) (yG n))
    (hRpos : ∀ n, 0 < R n) (hβ : 0 < β)
    (hwin : ∀ T : ℝ, 0 < T → ∀ᶠ n in atTop, (aSeed n : ℝ) ≤ σ n - T / R n)
    (hL : Tendsto L atTop atTop)
    (hseedTop : ∀ Rad : ℝ, ∀ᶠ n in atTop,
        ∀ x ∈ riemannianBallOf
            ((K n).toHistory.stageMetric ((K n).toHistory.activeStage (σ n)) (σ n)) (y n)
            (Rad / Real.sqrt (R n)),
        ∀ s : ℝ, (σ n : ℝ) - β / R n ≤ s → s < σ n →
          (K n).toHistory.time ((K n).toHistory.activeStage (σ n)) < s →
          Cg * R n < metricScalarAt
            ((K n).toHistory.stageMetric ((K n).toHistory.activeStage (σ n)) s) x →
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
    ((htl n).trans (htK n)) le_rfl).flow.metric (t n)) (yG n)
          (Rad / Real.sqrt ((((K n).finalSlab ((htl n).trans (htK n))).restrictIncoming le_rfl
              ((htl n).trans (htK n)) le_rfl).flow.scalar (t n) (yG n))),
        ∀ v ∈ Ioo ((K n).time (Fin.last (K n).eventCount)) (t n),
        t n - β / (((K n).finalSlab ((htl n).trans (htK n))).restrictIncoming le_rfl
            ((htl n).trans (htK n)) le_rfl).flow.scalar (t n) (yG n) ≤ v →
        Cg * R n < (((K n).finalSlab ((htl n).trans (htK n))).restrictIncoming le_rfl
            ((htl n).trans (htK n)) le_rfl).flow.scalar v x →
        |derivWithin (fun w => (((K n).finalSlab ((htl n).trans (htK n))).restrictIncoming le_rfl
            ((htl n).trans (htK n)) le_rfl).flow.scalar w x) (Iic v) v| ≤
          Ctg * (((K n).finalSlab ((htl n).trans (htK n))).restrictIncoming le_rfl
              ((htl n).trans (htK n)) le_rfl).flow.scalar v x ^ 2 := by
  intro Rad
  filter_upwards [hseedTop Rad, hwin β hβ, hL.eventually_ge_atTop (max β 1)] with n hW ha hLn
  have hL1 : 1 ≤ L n := (le_max_right β 1).trans hLn
  have hβL : β ≤ L n ^ 2 := by nlinarith [le_max_left β 1]
  have hdiv : β / R n ≤ L n ^ 2 / R n := div_le_div_of_nonneg_right hβL (hRpos n).le
  exact hderT_of_hgood_witness K hgood htl htK hσ hyG hRn n ha (by linarith) hW

end FinalLocal

section FinalTop

theorem topAnchorInputs_of_pickedBall_no {β : ℝ} (hβ : β ≤ 1 / 2)
    {K : ℕ → Surgery.Topology.RetainedCoreHistory.{u}} {t : ℕ → ℝ}
    (htl : ∀ n, (K n).time (Fin.last (K n).eventCount) < t n) (htK : ∀ n, t n < (K n).horizon)
    {G : ∀ n, ((K n).stage (Fin.last (K n).eventCount)).IncomingSlab
      ((K n).time (Fin.last (K n).eventCount)) (K n).horizon}
    (hG : ∀ n, G n = ((K n).finalSlab ((htl n).trans (htK n))).restrictIncoming le_rfl
      ((htl n).trans (htK n)) le_rfl)
    {yG : ∀ n, ((K n).stage (Fin.last (K n).eventCount)).Carrier}
    {D θcap qcan T₀ : ℕ → ℝ} {p : ℕ → Surgery.Topology.CutoffParameters} {δb : ℕ → ℝ}
    {records : ∀ n (i : Fin ((K n).prefixAt (Fin.last (K n).eventCount)).eventCount),
      T₀ n ≤ ((K n).prefixAt (Fin.last (K n).eventCount)).time i.succ →
      Surgery.Topology.GeometricCutoffRecord ((K n).prefixAt (Fin.last (K n).eventCount)).toHistory i (p n)}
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
      (A : Surgery.Topology.BackwardPointTrace ((K n).prefixAt (Fin.last (K n).eventCount)).toHistory i.succ
        (Fin.last ((K n).prefixAt (Fin.last (K n).eventCount)).eventCount) hl (yG n))
      (b : (((K n).prefixAt (Fin.last (K n).eventCount)).toHistory.event i).RetainedBoundaryIndex)
      (x : DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow (p n).modelRadius),
      A.point i.succ le_rfl hl = ((records n i hi).static b).window x ∧ ‖x.val‖ < D n + 1 ∧
        t n - ((K n).prefixAt (Fin.last (K n).eventCount)).time i.succ ≤
          θcap n * (((records n i hi).static b).neck.scale)⁻¹)
    (hT₀ : ∀ B : ℝ, ∀ᶠ n in atTop, T₀ n ≤ t n - B / (G n).flow.scalar (t n) (yG n))
    (hRt : Tendsto (fun n => (G n).flow.scalar (t n) (yG n) * t n) atTop atTop)
    (hRlim : Tendsto (fun n => (G n).flow.scalar (t n) (yG n)) atTop atTop)
    {ε : ℝ} (hε : ε ≤ Surgery.Topology.coneAccuracy) {κ C1 C2 Cq : ℝ} (hκ : 0 < κ) {Cgrad : ℝ≥0}
    {qthr ρnc : ℕ → ℝ}
    (hqthr : ∀ n, 0 < qthr n ∧ qthr n ≤ Cq * (G n).flow.scalar (t n) (yG n))
    (hradii : Tendsto (fun n => ρnc n * Real.sqrt ((G n).flow.scalar (t n) (yG n))) atTop atTop)
    (hpb : ∀ Rad : ℝ, ∀ᶠ n in atTop,
      TerminalPickedBallShortWindow β Rad (qthr n) (ρnc n) κ ε C1 C2 Cgrad (K n)
        ((htl n).trans (htK n)) (t n) (yG n))
    (hderE : ∀ Rad : ℝ, ∀ᶠ n in atTop,
      ∀ j : Fin ((K n).prefixAt (Fin.last (K n).eventCount)).eventCount,
        ∀ (first : Fin (((K n).prefixAt (Fin.last (K n).eventCount)).eventCount + 1))
          (hf : first ≤ j.castSucc),
        ∀ z ∈ riemannianBallOf ((G n).flow.metric (t n)) (yG n)
            (Rad / Real.sqrt ((G n).flow.scalar (t n) (yG n))),
        ∀ B : Surgery.Topology.BackwardPointTrace ((K n).prefixAt (Fin.last (K n).eventCount)).toHistory first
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
      ∀ x ∈ riemannianBallOf ((G n).flow.metric (t n)) (yG n)
          (Rad / Real.sqrt ((G n).flow.scalar (t n) (yG n))),
        ∀ v ∈ Ioo ((K n).time (Fin.last (K n).eventCount)) (t n),
        t n - β / (G n).flow.scalar (t n) (yG n) ≤ v →
        qthr n < (G n).flow.scalar v x →
        |derivWithin (fun w => (G n).flow.scalar w x) (Iic v) v| ≤
          Ctime * (G n).flow.scalar v x ^ 2) :
    TopAnchorInputs β (fun n => (K n).prefixAt (Fin.last (K n).eventCount))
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
  refine topAnchorInputs_of_local
    (H := fun n => (K n).prefixAt (Fin.last (K n).eventCount))
    (G := fun n => ((K n).finalSlab ((htl n).trans (htK n))).restrictIncoming le_rfl
      ((htl n).trans (htK n)) le_rfl) (s := fun n => (K n).horizon) (y := yG)
    (fun n => (K n).prefixAt_time_last _) (fun n => (K n).horizon_slab_initial_metric ((htl n).trans (htK n)))
    records hcan hscale0 hRlim hRt (hT₀ β) hDlim hDrad hord hacc hθ hnot ?_
  refine hlocal_no (fun n => (K n).prefixAt_time_last _)
    (fun n => (K n).horizon_slab_initial_metric ((htl n).trans (htK n))) hε hκ hphi hpin
    hqthr hradii (fun Rad => (hpb Rad).mono fun n h => ⟨h.1, h.2.1⟩)
    (fun Rad => (hpb Rad).mono fun n h => ?_) hderE hderT
  exact (K n).tested_noncollapse ((htl n).trans (htK n))
    (a := t n - β / (((K n).finalSlab ((htl n).trans (htK n))).restrictIncoming le_rfl
      ((htl n).trans (htK n)) le_rfl).flow.scalar (t n) (yG n)) (t := t n) _ h.2.2
    ((K n).prefixAt_time_last _)

theorem topAnchorInputs_of_hgood_no {β : ℝ} (hβ0 : 0 < β) (hβ : β ≤ 1 / 2)
    {K : ℕ → Surgery.Topology.RetainedCoreHistory.{u}} {t : ℕ → ℝ}
    (htl : ∀ n, (K n).time (Fin.last (K n).eventCount) < t n) (htK : ∀ n, t n < (K n).horizon)
    {G : ∀ n, ((K n).stage (Fin.last (K n).eventCount)).IncomingSlab
      ((K n).time (Fin.last (K n).eventCount)) (K n).horizon}
    (hG : ∀ n, G n = ((K n).finalSlab ((htl n).trans (htK n))).restrictIncoming le_rfl
      ((htl n).trans (htK n)) le_rfl)
    {yG : ∀ n, ((K n).stage (Fin.last (K n).eventCount)).Carrier}
    {D θcap qcan T₀ : ℕ → ℝ} {p : ℕ → Surgery.Topology.CutoffParameters} {δb : ℕ → ℝ}
    {records : ∀ n (i : Fin ((K n).prefixAt (Fin.last (K n).eventCount)).eventCount),
      T₀ n ≤ ((K n).prefixAt (Fin.last (K n).eventCount)).time i.succ →
      Surgery.Topology.GeometricCutoffRecord ((K n).prefixAt (Fin.last (K n).eventCount)).toHistory i (p n)}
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
      (A : Surgery.Topology.BackwardPointTrace ((K n).prefixAt (Fin.last (K n).eventCount)).toHistory i.succ
        (Fin.last ((K n).prefixAt (Fin.last (K n).eventCount)).eventCount) hl (yG n))
      (b : (((K n).prefixAt (Fin.last (K n).eventCount)).toHistory.event i).RetainedBoundaryIndex)
      (x : DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow (p n).modelRadius),
      A.point i.succ le_rfl hl = ((records n i hi).static b).window x ∧ ‖x.val‖ < D n + 1 ∧
        t n - ((K n).prefixAt (Fin.last (K n).eventCount)).time i.succ ≤
          θcap n * (((records n i hi).static b).neck.scale)⁻¹)
    (hT₀ : ∀ B : ℝ, ∀ᶠ n in atTop, T₀ n ≤ t n - B / (G n).flow.scalar (t n) (yG n))
    (hRt : Tendsto (fun n => (G n).flow.scalar (t n) (yG n) * t n) atTop atTop)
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
    (hRn : ∀ n, R n = (G n).flow.scalar (t n) (yG n))
    (hR : ∀ n, 0 < R n) (hRlim : Tendsto R atTop atTop)
    (hslabSel : ∀ n, ((K n).prefixAt (Fin.last (K n).eventCount)).EventSlabsDerivative Ctime
      (Cg * R n) (Fin.last ((K n).prefixAt (Fin.last (K n).eventCount)).eventCount))
    (hL : Tendsto L atTop atTop) (hε : ε ≤ Surgery.Topology.coneAccuracy) {κ : ℝ} (hκ : 0 < κ) {Cgrad : ℝ≥0}
    {ρnc : ℕ → ℝ} (hradii : Tendsto (fun n => ρnc n * Real.sqrt (R n)) atTop atTop)
    (hC2 : C2 ≤ (Cgrad : ℝ))
    (hwin : ∀ T : ℝ, 0 < T → ∀ᶠ n in atTop, (aSeed n : ℝ) ≤ σ n - T / R n)
    (hseedTop : ∀ Rad : ℝ, ∀ᶠ n in atTop,
        ∀ x ∈ riemannianBallOf
            ((K n).toHistory.stageMetric ((K n).toHistory.activeStage (σ n)) (σ n)) (y n)
            (Rad / Real.sqrt (R n)),
        ∀ s : ℝ, (σ n : ℝ) - β / R n ≤ s → s < σ n →
          (K n).toHistory.time ((K n).toHistory.activeStage (σ n)) < s →
          Cg * R n < metricScalarAt
            ((K n).toHistory.stageMetric ((K n).toHistory.activeStage (σ n)) s) x →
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
    TopAnchorInputs β (fun n => (K n).prefixAt (Fin.last (K n).eventCount))
      (fun n => (K n).prefixAt_time_last _) (fun n => (K n).horizon)
      (fun n => ((K n).finalSlab ((htl n).trans (htK n))).restrictIncoming le_rfl
        ((htl n).trans (htK n)) le_rfl)
      (fun n => (K n).horizon_slab_initial_metric ((htl n).trans (htK n))) t yG := by
  obtain rfl : G = fun n => ((K n).finalSlab ((htl n).trans (htK n))).restrictIncoming le_rfl
      ((htl n).trans (htK n)) le_rfl := funext hG
  have hRlim' : Tendsto (fun n => (((K n).finalSlab ((htl n).trans (htK n))).restrictIncoming le_rfl
      ((htl n).trans (htK n)) le_rfl).flow.scalar (t n) (yG n)) atTop atTop :=
    hRlim.congr fun n => hRn n
  refine topAnchorInputs_of_pickedBall_no hβ htl htK (fun _ => rfl) hcan hqcan hpar
    hscale hθcap hphi hpinch hnot hT₀ hRt hRlim' hε hκ (Cq := Cg) (qthr := fun n => Cg * R n)
    (ρnc := ρnc) (Ctime := Ctime + Ctg) (fun n => ⟨mul_pos hCg (hR n), le_of_eq (by rw [hRn n])⟩) ?_
    (pickedBallShortWindow_seq_of_hgood K hgood hC2 htl htK hσ hyG hRn hR hβ0 hκ.le
      hwin hL hseedTop hkappa)
    (fun Rad => (hderE_of_slabSel_gen (β := β) (s := fun n => (K n).horizon)
      (H := fun n => (K n).prefixAt (Fin.last (K n).eventCount))
      (G := fun n => ((K n).finalSlab ((htl n).trans (htK n))).restrictIncoming le_rfl
        ((htl n).trans (htK n)) le_rfl) (y := yG) hslabSel Rad).mono
      fun _ h j first hf z hz B v hv hvw hRv =>
        DifferentialGeometry.Analysis.Estimates.le_add_coe_mul_sq (h j first hf z hz B v hv hvw hRv))
    (fun Rad => (hderT_seq_of_hgood K hgood htl htK hσ hyG hRn hR hβ0 hwin hL hseedTop
      Rad).mono fun _ h x hx v hv hvw hRv => DifferentialGeometry.Analysis.Estimates.le_add_coe_mul_sq' (h x hx v hv hvw hRv))
  refine hradii.congr fun n => ?_
  rw [hRn n]

end FinalTop

section FinalChain

theorem hdistW_finalSlab_of_hgood_local_no :
      ∀ {Ctime : ℝ≥0} {phi : ℝ → ℝ},
      (hphi : DifferentialGeometry.Analysis.AdmissiblePinchingFunction phi) →
      {K : ℕ → Surgery.Topology.RetainedCoreHistory.{u}} → {t : ℕ → ℝ} →
      (htl : ∀ n, (K n).time (Fin.last (K n).eventCount) < t n) →
      (htK : ∀ n, t n < (K n).horizon) →
      {G : ∀ n, ((K n).stage (Fin.last (K n).eventCount)).IncomingSlab
        ((K n).time (Fin.last (K n).eventCount)) (K n).horizon} →
      (hG : ∀ n, G n = ((K n).finalSlab ((htl n).trans (htK n))).restrictIncoming le_rfl
        ((htl n).trans (htK n)) le_rfl) →
      {D θcap qcan T₀ : ℕ → ℝ} → {p : ℕ → Surgery.Topology.CutoffParameters} → {δb : ℕ → ℝ} →
      {records : ∀ n (i : Fin ((K n).prefixAt (Fin.last (K n).eventCount)).eventCount),
        T₀ n ≤ ((K n).prefixAt (Fin.last (K n).eventCount)).time i.succ →
        Surgery.Topology.GeometricCutoffRecord ((K n).prefixAt (Fin.last (K n).eventCount)).toHistory i (p n)} →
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
        (A : Surgery.Topology.BackwardPointTrace ((K n).prefixAt (Fin.last (K n).eventCount)).toHistory i.succ
          (Fin.last ((K n).prefixAt (Fin.last (K n).eventCount)).eventCount) hl (yG n))
        (b : (((K n).prefixAt (Fin.last (K n).eventCount)).toHistory.event i).RetainedBoundaryIndex)
        (x : DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow (p n).modelRadius),
        A.point i.succ le_rfl hl = ((records n i hi).static b).window x ∧ ‖x.val‖ < D n + 1 ∧
          t n - ((K n).prefixAt (Fin.last (K n).eventCount)).time i.succ ≤
            θcap n * (((records n i hi).static b).neck.scale)⁻¹) →
      (hT₀ : ∀ B : ℝ, ∀ᶠ n in atTop, T₀ n ≤
        t n - B / (G n).flow.scalar (t n) (yG n)) →
      (hRt : Tendsto (fun n => (G n).flow.scalar (t n) (yG n) *
        t n) atTop atTop) →
      {β : ℝ} → (hβ : 0 < β) →
      (hβ2 : β ≤ 1 / 2) →
      (Kh : ℕ → EventData.ObservedHistory.{u}) → (hKh : Kh = fun n => (K n).toHistory) →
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
        ∀ tr : Surgery.Topology.BackwardPointTrace (Kh n) ((Kh n).activeStage v) ((Kh n).activeStage (σ n))
          ((Kh n).activeStage_mono hvt) x,
        ∀ r'' : ℝ, 0 < r'' → r'' ≤ ρnc n →
          (Kh n).isParabolicallyRmControlledBall v
            (tr.point ((Kh n).activeStage v) le_rfl ((Kh n).activeStage_mono hvt)) r'' →
          ENNReal.ofReal (κ * r'' ^ 3) ≤
            DifferentialGeometry.Geometry.Measure.ballVolume ((Kh n).stageMetric ((Kh n).activeStage v) v)
              (tr.point ((Kh n).activeStage v) le_rfl ((Kh n).activeStage_mono hvt)) r'') →
      (hdepthAF : (∀ A : ℝ, 0 < A → ∃ Q : ℝ, 2 ≤ Q ∧ ∀ᶠ n in atTop,
          ∀ z ∈ riemannianBallOf ((G n).flow.metric (t n)) (yG n)
              (A / Real.sqrt ((G n).flow.scalar (t n) (yG n))),
            (G n).flow.scalar (t n) z ≤ Q * (G n).flow.scalar (t n) (yG n)) →
        ∀ φ : ℕ → ℕ, StrictMono φ → ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
          ∀ T : ℝ, 0 < T → EventData.ObservedHistory.DepthExtendable Kh σ y R (φ ∘ ψ) T) →
      ∀ (Tn aSeed : ∀ n, Icc (0 : ℝ) (Kh n).horizon) (haT : ∀ n, aSeed n ≤ Tn n)
        (hsT : ∀ n, σ n ≤ Tn n) (has : ∀ n, aSeed n ≤ σ n)
        (pT : ∀ n, ((Kh n).stageAt (Tn n)).Carrier)
        (seedTrace : ∀ n, Surgery.Topology.BackwardPointTrace (Kh n) ((Kh n).activeStage (aSeed n))
          ((Kh n).activeStage (Tn n)) ((Kh n).activeStage_mono (haT n)) (pT n))
      (L : ℕ → ℝ) (r : ℕ → ℝ),
      ∀ {Cg εg C1g C2g : ℝ} {Ctg : ℝ≥0}, 0 < Cg → εg ≤ Surgery.Topology.coneAccuracy →
      EventData.ObservedHistory.HgoodCg Cg Kh Tn aSeed σ haT hsT has pT seedTrace y R L εg C1g C2g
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
        Surgery.Topology.InFixedHamiltonIveyRegion ((Kh n).stageMetric ((Kh n).activeStage τ') τ') (a₁ + τ') x) →
      ∀ D T : ℝ, 0 < D → 0 < T → ∀ᶠ n in atTop,
      ∀ x ∈ riemannianBallOf ((Kh n).stageMetric ((Kh n).activeStage (σ n)) (σ n)) (y n)
          (D / Real.sqrt (R n)),
      ∀ (v : Icc (0 : ℝ) (Kh n).horizon) (hav : aSeed n ≤ v) (hvs : v ≤ σ n),
        (σ n : ℝ) - T / R n ≤ v →
        (Kh n).activeStage v = (Kh n).activeStage (σ n) →
      ∀ tr : Surgery.Topology.BackwardPointTrace (Kh n) ((Kh n).activeStage v) ((Kh n).activeStage (σ n))
          ((Kh n).activeStage_mono hvs) x,
        riemannianEDistOf ((Kh n).stageMetric ((Kh n).activeStage v) v)
            ((seedTrace n).point ((Kh n).activeStage v) ((Kh n).activeStage_mono hav)
              ((Kh n).activeStage_mono (hvs.trans (hsT n))))
            (tr.point ((Kh n).activeStage v) le_rfl ((Kh n).activeStage_mono hvs)) ≤
          riemannianEDistOf ((Kh n).stageMetric ((Kh n).activeStage (σ n)) (σ n))
              ((seedTrace n).point ((Kh n).activeStage (σ n)) ((Kh n).activeStage_mono (has n))
                ((Kh n).activeStage_mono (hsT n))) (y n) +
            ENNReal.ofReal (L n / Real.sqrt (R n)) := by
  intro Ctime phi hphi K t htl htK G hG D θcap qcan T₀ p δb records yG hcan hqcan hpar hscale hθcap
    hpinch hnot hT₀ hRt β hβ hβ2 Kh hKh σ y R hσ hyG hRn hR hRlim κ hκ ρnc hradii hkappa hdepthAF
    Tn aSeed haT hsT has pT seedTrace L r Cg εg C1g C2g Ctg hCg hεg hgood hslabSel Cgrad hC2
    hseedTop hL hsmall hclock hRr hwin a₁ ha₁ hpin
  subst hKh
  obtain rfl : G = fun n => ((K n).finalSlab ((htl n).trans (htK n))).restrictIncoming le_rfl
      ((htl n).trans (htK n)) le_rfl := funext hG
  have hin := topAnchorInputs_of_hgood_no hβ hβ2 htl htK (fun _ => rfl) hcan hqcan
    hpar hscale hθcap hphi hpinch hnot hT₀ hRt hCg hgood hσ hyG hRn hR hRlim hslabSel hL hεg hκ
    hradii hC2 hwin hseedTop hkappa
  have hanc := hanchor0_of_topInputs hβ htl htK hin
  have hslabσ := DifferentialGeometry.RicciFlow.LongTime.hfinalBranch_slab htl htK (fun n => (K n).toHistory) rfl σ hσ
  exact EventData.ObservedHistory.uniform_seed_trace_distance_of_first_exit_on_stage (fun n => (K n).toHistory) Tn aSeed σ haT
    hsT has pT seedTrace y R L hR r hL hsmall hclock hRr hwin ha₁ hpin hslabσ.1 hslabσ.2
    (EventData.ObservedHistory.eventually_scalar_bound_at_last_stage_of_subseq_driver (fun n => (K n).toHistory) Tn
      aSeed σ haT hsT has pT seedTrace y R L hR (fun φ hφ _ => hdepthAF hanc φ hφ))

end FinalChain

end LastSlabAnchorInputs

section SlabScalarWindow

open Set Filter Function
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
open scoped _root_.Manifold NNReal _root_.Topology ContDiff ENNReal

namespace RetainedCoreHistory
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

theorem _root_.DifferentialGeometry.RicciFlow.Surgery.Topology.RetainedCoreHistory.scalar_le_two_mul_of_localDeriv (K : Surgery.Topology.RetainedCoreHistory.{u})
    (h : K.time (Fin.last K.eventCount) < K.horizon) {Ctime : ℝ≥0} {s v M : ℝ} (hM : 0 < M)
    (hs0 : K.time (Fin.last K.eventCount) ≤ s) (hsv : s ≤ v) (hv2 : v < K.horizon)
    (y : (K.stage (Fin.last K.eventCount)).Carrier)
    (hloc : ∀ r ∈ Ioo s v, M < ((K.finalSlab h).restrictIncoming le_rfl h le_rfl).flow.scalar r y →
      |derivWithin (fun w => ((K.finalSlab h).restrictIncoming le_rfl h le_rfl).flow.scalar w y)
          (Iic r) r| ≤
        Ctime * ((K.finalSlab h).restrictIncoming le_rfl h le_rfl).flow.scalar r y ^ 2)
    (hy : ((K.finalSlab h).restrictIncoming le_rfl h le_rfl).flow.scalar v y ≤ M)
    (hbud : (Ctime : ℝ) * M * (v - s) ≤ 1 / 2) :
    ∀ r ∈ Icc s v, ((K.finalSlab h).restrictIncoming le_rfl h le_rfl).flow.scalar r y ≤ 2 * M := by
  have hL :=
    ((K.finalSlab h).restrictIncoming le_rfl h le_rfl).equation.lipschitzOnWith_inv_max_scalar_Icc hM
    (fun r hr => ⟨hs0.trans hr.1, hr.2.trans_lt hv2⟩) y hloc
  intro r hr
  have hd := hL.dist_le_mul r hr v ⟨hsv, le_rfl⟩
  have hrv : |r - v| = v - r := by
    rw [abs_sub_comm]
    exact abs_of_nonneg (by linarith [hr.2])
  rw [Real.dist_eq, Real.dist_eq, hrv] at hd
  refine DifferentialGeometry.Analysis.Estimates.le_two_mul_of_abs_inv_max_sub_le hM hy hd ?_
  have hCM : (0 : ℝ) ≤ Ctime * M := mul_nonneg Ctime.coe_nonneg hM.le
  calc (Ctime : ℝ) * M * (v - r) ≤ Ctime * M * (v - s) :=
        mul_le_mul_of_nonneg_left (by linarith [hr.1]) hCM
    _ ≤ 1 / 2 := hbud

theorem _root_.DifferentialGeometry.RicciFlow.Surgery.Topology.RetainedCoreHistory.deriv_of_stage_last (K : Surgery.Topology.RetainedCoreHistory.{u})
    (h : K.time (Fin.last K.eventCount) < K.horizon) {m : Fin (K.eventCount + 1)}
    (hm : m = Fin.last K.eventCount) (v : ℝ) (Ctime : ℝ≥0)
    (x : (K.stage (Fin.last K.eventCount)).Carrier) (z : (K.stage m).Carrier) (hz : HEq z x)
    (hd : |derivWithin (fun t => metricScalarAt (K.toHistory.stageMetric m t) z) (Iic v) v| ≤
      Ctime * metricScalarAt (K.toHistory.stageMetric m v) z ^ 2) :
    |derivWithin (fun w => ((K.finalSlab h).restrictIncoming le_rfl h le_rfl).flow.scalar w x)
        (Iic v) v| ≤
      Ctime * ((K.finalSlab h).restrictIncoming le_rfl h le_rfl).flow.scalar v x ^ 2 := by
  subst hm
  obtain rfl := eq_of_heq hz
  simp only [K.stageMetric_last_restrict h] at hd
  exact hd

end RetainedCoreHistory

section WindowScalLocalFinal

theorem scalar_le_on_ball_of_anchor {eps C1' C2' : ℝ} {Ctime' : ℝ≥0} {Cg : ℝ}
    (hC2 : 0 ≤ C2') (K : Surgery.Topology.RetainedCoreHistory.{u})
    (h : K.time (Fin.last K.eventCount) < K.horizon)
    {Tn aSeed σ : Icc (0 : ℝ) K.toHistory.horizon}
    (haT : aSeed ≤ Tn) (hsT : σ ≤ Tn) (has : aSeed ≤ σ) {pT : (K.toHistory.stageAt Tn).Carrier}
    (seedTrace : Surgery.Topology.BackwardPointTrace K.toHistory (K.toHistory.activeStage aSeed)
      (K.toHistory.activeStage Tn) (K.toHistory.activeStage_mono haT) pT)
    (y : (K.toHistory.stageAt σ).Carrier) {R L Lc : ℝ} (hR : 0 < R)
    (hgood : ∀ (v : Icc (0 : ℝ) K.toHistory.horizon) (hav : aSeed ≤ v) (hvs : v ≤ σ),
      (σ : ℝ) - L ^ 2 / R ≤ (v : ℝ) →
      ∀ z : (K.toHistory.stageAt v).Carrier,
        riemannianEDistOf (K.toHistory.stageMetric (K.toHistory.activeStage v) v)
            (seedTrace.point (K.toHistory.activeStage v) (K.toHistory.activeStage_mono hav)
              (K.toHistory.activeStage_mono (hvs.trans hsT))) z ≤
          riemannianEDistOf (K.toHistory.stageMetric (K.toHistory.activeStage σ) σ)
              (seedTrace.point (K.toHistory.activeStage σ) (K.toHistory.activeStage_mono has)
                (K.toHistory.activeStage_mono hsT)) y +
            ENNReal.ofReal (L / Real.sqrt R) →
        Cg * R ≤ metricScalarAt (K.toHistory.stageMetric (K.toHistory.activeStage v) v) z →
        K.toHistory.HasSpatialCanonicalTimeControl eps C1' C2' Ctime' v z)
    (h1 : K.toHistory.activeStage aSeed ≤ Fin.last K.eventCount)
    (h2 : Fin.last K.eventCount ≤ K.toHistory.activeStage Tn)
    {v q Λ β C : ℝ} (hv2 : v < K.horizon) (hq : 0 < q) (hRq : R ≤ q) (hΛ : 0 < Λ)
    (hCgΛ : Cg * R ≤ Λ * q) (hbud : (Ctime' : ℝ) * Λ * β ≤ 1 / 2) (hΛC : 6 * Λ ≤ C)
    (hρC : 2 * Λ ≤ localPropagationRadius C2' ^ 2 * C)
    (hρL : Lc + 2 * (localPropagationRadius C2' / Real.sqrt (2 * Λ)) ≤ L) (hLc0 : 0 ≤ Lc)
    (hvσ : v ≤ σ) (x : (K.stage (Fin.last K.eventCount)).Carrier)
    (hxv : ((K.finalSlab h).restrictIncoming le_rfl h le_rfl).flow.scalar v x ≤ Λ * q)
    (s : ℝ) (hs1 : v - β / q ≤ s) (hsv : s ≤ v) (hs0 : K.time (Fin.last K.eventCount) < s)
    (haS : (aSeed : ℝ) ≤ s) (hσL : (σ : ℝ) - L ^ 2 / R ≤ s)
    (hGx : ∀ r ∈ Icc s v,
      riemannianEDistOf (((K.finalSlab h).restrictIncoming le_rfl h le_rfl).flow.metric r)
          (seedTrace.point (Fin.last K.eventCount) h1 h2) x ≤
        riemannianEDistOf (K.toHistory.stageMetric (K.toHistory.activeStage σ) σ)
            (seedTrace.point (K.toHistory.activeStage σ) (K.toHistory.activeStage_mono has)
              (K.toHistory.activeStage_mono hsT)) y + ENNReal.ofReal (Lc / Real.sqrt R))
    (z : (K.stage (Fin.last K.eventCount)).Carrier)
    (hz : riemannianEDistOf (((K.finalSlab h).restrictIncoming le_rfl h le_rfl).flow.metric s)
        x z < ENNReal.ofReal (1 / Real.sqrt (C * q))) :
    ((K.finalSlab h).restrictIncoming le_rfl h le_rfl).flow.scalar s z ≤ C * q := by
  set dσ := riemannianEDistOf (K.toHistory.stageMetric (K.toHistory.activeStage σ) σ)
    (seedTrace.point (K.toHistory.activeStage σ) (K.toHistory.activeStage_mono has)
      (K.toHistory.activeStage_mono hsT)) y
    with hdσ
  set ρ := localPropagationRadius C2' with hρdef
  have hρ0 : 0 < ρ := localPropagationRadius_pos hC2
  have hsR : 0 < Real.sqrt R := Real.sqrt_pos.2 hR
  have hΛq : 0 < Λ * q := mul_pos hΛ hq
  have hQ0 : 0 < 2 * (Λ * q) := mul_pos (by norm_num) hΛq
  have hs2Λ : 0 < Real.sqrt (2 * Λ) := Real.sqrt_pos.2 (mul_pos (by norm_num) hΛ)
  have hsplit : Real.sqrt (2 * (Λ * q)) = Real.sqrt (2 * Λ) * Real.sqrt q := by
    rw [← mul_assoc, Real.sqrt_mul (mul_nonneg (by norm_num) hΛ.le)]
  have hradR : 2 * (ρ / Real.sqrt (2 * (Λ * q))) ≤
      2 * (ρ / Real.sqrt (2 * Λ)) / Real.sqrt R := by
    rw [hsplit]
    have h' := div_le_div_of_nonneg_left hρ0.le (mul_pos hs2Λ hsR)
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hRq) hs2Λ.le)
    have he : 2 * (ρ / (Real.sqrt (2 * Λ) * Real.sqrt R)) =
        2 * (ρ / Real.sqrt (2 * Λ)) / Real.sqrt R := by
      simp only [div_mul_eq_div_div, mul_div_assoc]
    exact (mul_le_mul_of_nonneg_left h' (by norm_num)).trans_eq he
  have hLcL' : Lc / Real.sqrt R + 2 * (ρ / Real.sqrt (2 * (Λ * q))) ≤ L / Real.sqrt R := by
    have h' := div_le_div_of_nonneg_right hρL hsR.le
    rw [add_div] at h'
    exact (add_le_add (le_refl (Lc / Real.sqrt R)) hradR).trans h'
  have hLcL : Lc / Real.sqrt R ≤ L / Real.sqrt R := by
    have : 0 ≤ 2 * (ρ / Real.sqrt (2 * (Λ * q))) := by positivity
    exact (le_add_of_nonneg_right this).trans hLcL'
  have hqvs : q * (v - s) ≤ β := by
    have hvs : v - s ≤ β / q := by linarith only [hs1]
    have h' := mul_le_mul_of_nonneg_left hvs hq.le
    rwa [mul_div_cancel₀ _ hq.ne'] at h'
  have hwl : ∀ r ∈ Icc s v,
      ((K.finalSlab h).restrictIncoming le_rfl h le_rfl).flow.scalar r x ≤ 2 * (Λ * q) :=
    K.scalar_le_two_mul_of_localDeriv h hΛq hs0.le hsv hv2 x (fun r hr hMr =>
      K.abs_deriv_within_scalar_le_of_good_terminal_slab h haT hsT has seedTrace y R L hgood r
        (hs0.trans hr.1) (hr.2.trans hv2) (haS.trans hr.1.le) (hr.2.le.trans hvσ)
        (hσL.trans hr.1.le) h1 h2 x
        ((hGx r ⟨hr.1.le, hr.2.le⟩).trans (add_le_add le_rfl (ENNReal.ofReal_le_ofReal hLcL)))
        (hCgΛ.trans hMr.le)) hxv (by
      calc (Ctime' : ℝ) * (Λ * q) * (v - s) = Ctime' * Λ * (q * (v - s)) := by ring
        _ ≤ Ctime' * Λ * β := mul_le_mul_of_nonneg_left hqvs (by positivity)
        _ ≤ 1 / 2 := hbud)
  have hxs : ((K.finalSlab h).restrictIncoming le_rfl h le_rfl).flow.scalar s x ≤ 2 * (Λ * q) :=
    hwl s ⟨le_rfl, hsv⟩
  let U : Set (K.stage (Fin.last K.eventCount)).Carrier := {w | riemannianEDistOf
    (((K.finalSlab h).restrictIncoming le_rfl h le_rfl).flow.metric s)
      (seedTrace.point (Fin.last K.eventCount) h1 h2) w ≤
      dσ + ENNReal.ofReal (L / Real.sqrt R)}
  have hU : riemannianBallOf
      (((K.finalSlab h).restrictIncoming le_rfl h le_rfl).flow.metric s) x
      (2 * (ρ / Real.sqrt (2 * (Λ * q)))) ⊆ U := by
    intro w hwb
    change riemannianEDistOf _ _ w ≤ _
    calc _ ≤ riemannianEDistOf
          (((K.finalSlab h).restrictIncoming le_rfl h le_rfl).flow.metric s)
          (seedTrace.point (Fin.last K.eventCount) h1 h2) x +
          riemannianEDistOf
            (((K.finalSlab h).restrictIncoming le_rfl h le_rfl).flow.metric s) x w :=
          riemannianEDistOf_triangle _ _ _ _
      _ ≤ (dσ + ENNReal.ofReal (Lc / Real.sqrt R)) +
          ENNReal.ofReal (2 * (ρ / Real.sqrt (2 * (Λ * q)))) :=
          add_le_add (hGx s ⟨le_rfl, hsv⟩) hwb.le
      _ = dσ + ENNReal.ofReal (Lc / Real.sqrt R + 2 * (ρ / Real.sqrt (2 * (Λ * q)))) := by
          rw [add_assoc, ← ENNReal.ofReal_add (by positivity) (by positivity)]
      _ ≤ dσ + ENNReal.ofReal (L / Real.sqrt R) :=
          add_le_add le_rfl (ENNReal.ofReal_le_ofReal hLcL')
  have hball : ∀ w : (K.stage (Fin.last K.eventCount)).Carrier, w ∈ riemannianClosedBallOf
      (((K.finalSlab h).restrictIncoming le_rfl h le_rfl).flow.metric s) x
        (ρ / Real.sqrt (2 * (Λ * q))) →
      ((K.finalSlab h).restrictIncoming le_rfl h le_rfl).flow.scalar s w ≤ 3 * (2 * (Λ * q)) :=
    fun w0 hw0 =>
    Local.scalar_le_on_ball_of_gradient_bound_on_region
      ((K.finalSlab h).restrictIncoming le_rfl h le_rfl).flow hC2 hQ0 U hU
    (fun w hwU hw ξ => by
      have hRw : Cg * R ≤ ((K.finalSlab h).restrictIncoming le_rfl h le_rfl).flow.scalar s w := by
        linarith only [hCgΛ, hw, hΛq]
      have hg := Surgery.Topology.RetainedCoreHistory.gradient_of_hgood (Ctime' := Ctime') hC2 K h haT
        hsT has seedTrace y R L hgood s hs0 haS (hsv.trans hvσ) hσL h1 h2 w hwU hRw ξ
      rw [Real.coe_toNNReal _ hC2] at hg
      have hpos : 0 ≤ ((K.finalSlab h).restrictIncoming le_rfl h le_rfl).flow.scalar s w := by
        linarith only [hw, hQ0]
      have hterm : 0 ≤ C2' * ((K.finalSlab h).restrictIncoming le_rfl h le_rfl).flow.scalar s w *
          Real.sqrt (((K.finalSlab h).restrictIncoming le_rfl h le_rfl).flow.scalar s w) *
          Real.sqrt ((((K.finalSlab h).restrictIncoming le_rfl h le_rfl).flow.metric
            s).inner w ξ ξ) := by positivity
      have hring : 2 * C2' *
          (((K.finalSlab h).restrictIncoming le_rfl h le_rfl).flow.scalar s w *
          Real.sqrt (((K.finalSlab h).restrictIncoming le_rfl h le_rfl).flow.scalar s w)) *
          Real.sqrt ((((K.finalSlab h).restrictIncoming le_rfl h le_rfl).flow.metric
            s).inner w ξ ξ) =
          2 * (C2' * ((K.finalSlab h).restrictIncoming le_rfl h le_rfl).flow.scalar s w *
          Real.sqrt (((K.finalSlab h).restrictIncoming le_rfl h le_rfl).flow.scalar s w) *
          Real.sqrt ((((K.finalSlab h).restrictIncoming le_rfl h le_rfl).flow.metric
            s).inner w ξ ξ)) := by simp only [mul_assoc]
      rw [hring]
      linarith only [hg, hterm]) hxs hw0
  have hC0 : 0 < C := by linarith only [hΛ, hΛC]
  have hCq : 0 < C * q := mul_pos hC0 hq
  have hℓ : 1 / Real.sqrt (C * q) ≤ ρ / Real.sqrt (2 * (Λ * q)) := by
    have hkey : Real.sqrt (2 * (Λ * q)) ≤ Real.sqrt (C * q) * ρ := by
      have hle : 2 * (Λ * q) ≤ ρ ^ 2 * (C * q) := by
        have h' := mul_le_mul_of_nonneg_right hρC hq.le
        calc 2 * (Λ * q) = 2 * Λ * q := by ring
          _ ≤ ρ ^ 2 * C * q := h'
          _ = ρ ^ 2 * (C * q) := by ring
      have h1' : Real.sqrt (2 * (Λ * q)) ≤ Real.sqrt (ρ ^ 2 * (C * q)) := Real.sqrt_le_sqrt hle
      rw [Real.sqrt_mul (sq_nonneg ρ), Real.sqrt_sq hρ0.le] at h1'
      exact h1'.trans_eq (mul_comm _ _)
    have h2' : Real.sqrt (2 * (Λ * q)) / ρ ≤ Real.sqrt (C * q) := (div_le_iff₀ hρ0).2 hkey
    have h3 := one_div_le_one_div_of_le (div_pos (Real.sqrt_pos.2 hQ0) hρ0) h2'
    rwa [one_div_div] at h3
  have hzb := hball z (hz.le.trans (ENNReal.ofReal_le_ofReal hℓ))
  have h6 := mul_le_mul_of_nonneg_right hΛC hq.le
  linarith only [hzb, h6]

end WindowScalLocalFinal

end SlabScalarWindow

section PointwiseGuardSlabAnchor

open DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood (SpatialCanonicalWitness)

section FinalGuarded

def PickedBallShortWindowGuarded (β Rad qthr ρ κ ε C1 C2 : ℝ) (Ct Cgrad : ℝ≥0)
    (K : Surgery.Topology.RetainedCoreHistory.{u}) (h : K.time (Fin.last K.eventCount) < K.horizon) (v : ℝ)
    (w : (K.stage (Fin.last K.eventCount)).Carrier) : Prop :=
  (∀ x ∈ riemannianBallOf (((K.finalSlab h).restrictIncoming le_rfl h le_rfl).flow.metric v) w
      (Rad / Real.sqrt (((K.finalSlab h).restrictIncoming le_rfl h le_rfl).flow.scalar v w)),
    qthr < ((K.finalSlab h).restrictIncoming le_rfl h le_rfl).flow.scalar v x →
    ∃ W : SpatialCanonicalWitness
        (((K.finalSlab h).restrictIncoming le_rfl h le_rfl).flow.metric v) ε C1 C2 x,
      W.capTubeHasNeckChart ε) ∧
  (∀ x ∈ riemannianBallOf (((K.finalSlab h).restrictIncoming le_rfl h le_rfl).flow.metric v) w
      (Rad / Real.sqrt (((K.finalSlab h).restrictIncoming le_rfl h le_rfl).flow.scalar v w)),
    ∀ v' ∈ Ioo (K.time (Fin.last K.eventCount)) v,
    v - β / ((K.finalSlab h).restrictIncoming le_rfl h le_rfl).flow.scalar v w ≤ v' →
    qthr < ((K.finalSlab h).restrictIncoming le_rfl h le_rfl).flow.scalar v' x →
    DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.ScalarBackwardTimeGuard (((K.finalSlab h).restrictIncoming le_rfl h le_rfl).flow.scalar v) qthr Ct v
      v' x →
    ∀ ξ : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel x,
      |Evolution.Curvature.scalarDifferential ((K.finalSlab h).restrictIncoming le_rfl h le_rfl).flow v' x ξ| ≤
        Cgrad * ((K.finalSlab h).restrictIncoming le_rfl h le_rfl).flow.scalar v' x *
          Real.sqrt (((K.finalSlab h).restrictIncoming le_rfl h le_rfl).flow.scalar v' x) *
          Real.sqrt
            ((((K.finalSlab h).restrictIncoming le_rfl h le_rfl).flow.metric v').inner x
              ξ ξ)) ∧
  (∀ (τ : Icc (0 : ℝ) K.toHistory.horizon),
    v - β / ((K.finalSlab h).restrictIncoming le_rfl h le_rfl).flow.scalar v w ≤ (τ : ℝ) →
    (τ : ℝ) ≤ v → K.time (Fin.last K.eventCount) < τ → (τ : ℝ) < K.horizon →
    ∀ z ∈ riemannianBallOf (((K.finalSlab h).restrictIncoming le_rfl h le_rfl).flow.metric v) w
        (Rad / Real.sqrt (((K.finalSlab h).restrictIncoming le_rfl h le_rfl).flow.scalar v w)),
    ∀ zz : (K.toHistory.stageAt τ).Carrier, HEq zz z →
    ∀ b : ℝ, 0 < b → b ≤ ρ → K.toHistory.isParabolicallyRmControlledBall τ zz b →
      ENNReal.ofReal κ * ENNReal.ofReal b ^ 3 ≤
        riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel (K.toHistory.stageAt τ).Carrier
          (K.toHistory.stageMetric (K.toHistory.activeStage τ) τ)
          (riemannianBallOf (K.toHistory.stageMetric (K.toHistory.activeStage τ) τ) zz b))

theorem TerminalPickedBallShortWindow.guarded {β Rad qthr ρ κ ε C1 C2 : ℝ} (Ct : ℝ≥0)
    {Cgrad : ℝ≥0} {K : Surgery.Topology.RetainedCoreHistory.{u}} {h : K.time (Fin.last K.eventCount) < K.horizon}
    {v : ℝ} {w : (K.stage (Fin.last K.eventCount)).Carrier}
    (hw : TerminalPickedBallShortWindow β Rad qthr ρ κ ε C1 C2 Cgrad K h v w) :
    PickedBallShortWindowGuarded β Rad qthr ρ κ ε C1 C2 Ct Cgrad K h v w :=
  ⟨hw.1, fun x hx v' hv' hwin hq _ ξ => hw.2.1 x hx v' hv' hwin hq ξ, hw.2.2⟩

theorem pickedBallShortWindowGuarded_of_hgood {Cg β Rad D T κ : ℝ} {Ct Cgrad : ℝ≥0}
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
          DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.ScalarBackwardTimeGuard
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
    PickedBallShortWindowGuarded β Rad (Cg * R n) (ρnc n) κ eps C1 C2 Ct Cgrad (K n)
      ((htl n).trans (htK n)) (t n) (yG n) := by
    have hfin : (K n).time (Fin.last (K n).eventCount) < (K n).horizon := (htl n).trans (htK n)
    have hv1 : (K n).time (Fin.last (K n).eventCount) < σ n := by
      rw [hσ n]
      exact htl n
    have hact : (K n).toHistory.activeStage (σ n) = Fin.last (K n).eventCount :=
      (K n).toHistory.activeStage_eq_last_of_time_last_le (σ n) hv1.le
    have hsm := EventData.ObservedHistory.stageMetric_last_of_lt (H := (K n).toHistory) (h := hfin)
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
          DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.ScalarBackwardTimeGuard (metricScalarAt ((K n).toHistory.stageMetric k (σ n))) (Cg * R n) Ct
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
      have hg' : DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.ScalarBackwardTimeGuard (metricScalarAt ((K n).toHistory.stageMetric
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
          DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.ScalarBackwardTimeGuard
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
    {H : ℕ → Surgery.Topology.RetainedCoreHistory.{u}}
    {G : ∀ n, ((H n).stage (Fin.last (H n).eventCount)).IncomingSlab
      ((H n).time (Fin.last (H n).eventCount)) (s n)}
    {y : ∀ n, ((H n).stage (Fin.last (H n).eventCount)).Carrier}
    (hend : ∀ n, (H n).time (Fin.last (H n).eventCount) = (H n).horizon)
    (hGi : ∀ n, (G n).flow.metric ((H n).time (Fin.last (H n).eventCount)) =
      (H n).initialMetric (Fin.last (H n).eventCount))
    {ε : ℝ} (hε : ε ≤ Surgery.Topology.coneAccuracy) {κ C1 C2 Cq : ℝ} (hκ : 0 < κ) {Ctime Cgrad : ℝ≥0}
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
      (∀ x ∈ riemannianBallOf ((G n).flow.metric (t n)) (y n)
          (Rad / Real.sqrt ((G n).flow.scalar (t n) (y n))),
        qthr n < (G n).flow.scalar (t n) x →
        ∃ W : SpatialCanonicalWitness ((G n).flow.metric (t n)) ε C1 C2 x,
          W.capTubeHasNeckChart ε) ∧
      (∀ x ∈ riemannianBallOf ((G n).flow.metric (t n)) (y n)
          (Rad / Real.sqrt ((G n).flow.scalar (t n) (y n))),
        ∀ v ∈ Ioo ((H n).time (Fin.last (H n).eventCount)) (t n),
        t n - β / (G n).flow.scalar (t n) (y n) ≤ v →
        qthr n < (G n).flow.scalar v x →
        DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.ScalarBackwardTimeGuard ((G n).flow.scalar (t n)) (qthr n) Ctime (t n) v x →
        ∀ w : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel x,
          |Evolution.Curvature.scalarDifferential (G n).flow v x w| ≤
            Cgrad * (G n).flow.scalar v x * Real.sqrt ((G n).flow.scalar v x) *
              Real.sqrt (((G n).flow.metric v).inner x w w)))
    (hkap : ∀ Rad : ℝ, ∀ᶠ n in atTop,
      ∀ (T : ℝ) (hT : (H n).time (Fin.last (H n).eventCount) < T) (hTs : T < s n), T ≤ t n →
        t n - β / (G n).flow.scalar (t n) (y n) ≤ T →
        let B := (H n).extendHorizon T ((hend n) ▸ hT.le) ((G n).closedPrefix T hT hTs) (hGi n)
        let tm : Icc (0 : ℝ) B.horizon :=
          ⟨T, (H n).horizon_nonneg.trans ((hend n) ▸ hT.le), le_rfl⟩
        ∀ z ∈ riemannianBallOf ((G n).flow.metric (t n)) (y n)
            (Rad / Real.sqrt ((G n).flow.scalar (t n) (y n))),
        ∀ (yy : (B.toHistory.stageAt tm).Carrier), HEq yy z →
        ∀ (b : ℝ), 0 < b → b ≤ ρnc n →
          B.toHistory.isParabolicallyRmControlledBall tm yy b →
            ENNReal.ofReal κ * ENNReal.ofReal b ^ 3 ≤
              riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel (B.toHistory.stageAt tm).Carrier
                (B.toHistory.stageMetric (B.toHistory.activeStage tm) tm)
                (riemannianBallOf (B.toHistory.stageMetric (B.toHistory.activeStage tm) tm)
                  yy b))
    (hderE : ∀ Rad : ℝ, ∀ᶠ n in atTop,
      ∀ j : Fin (H n).eventCount,
        ∀ (first : Fin ((H n).eventCount + 1)) (hf : first ≤ j.castSucc),
        ∀ z ∈ riemannianBallOf ((G n).flow.metric (t n)) (y n)
            (Rad / Real.sqrt ((G n).flow.scalar (t n) (y n))),
        ∀ B : Surgery.Topology.BackwardPointTrace (H n).toHistory first (Fin.last (H n).eventCount)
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
      ∀ x ∈ riemannianBallOf ((G n).flow.metric (t n)) (y n)
          (Rad / Real.sqrt ((G n).flow.scalar (t n) (y n))),
        ∀ v ∈ Ioo ((H n).time (Fin.last (H n).eventCount)) (t n),
        t n - β / (G n).flow.scalar (t n) (y n) ≤ v →
        qthr n < (G n).flow.scalar v x →
        DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.ScalarBackwardTimeGuard ((G n).flow.scalar (t n)) (qthr n) Ctime (t n) v x →
        |derivWithin (fun w => (G n).flow.scalar w x) (Iic v) v| ≤
          Ctime * (G n).flow.scalar v x ^ 2) :
    ∃ ε : ℝ, ε ≤ Surgery.Topology.coneAccuracy ∧ ∃ κ C1 C2 : ℝ, 0 < κ ∧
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
        Λ ≤ ρ * Real.sqrt ((G n).flow.scalar (t n) (y n)) := by
  refine ⟨ε, hε, κ, C1, C2, hκ, Ctime, Cgrad, phi, hphi, Cq, fun Λ Rad _ => ?_⟩
  filter_upwards [hwg Rad, hkap Rad, hpin, hradii.eventually_ge_atTop Λ, hderE Rad, hderT Rad]
    with n hwgn hkn hpn hρn hEn hTn
  obtain ⟨hwit, hgrad⟩ := hwgn
  refine ⟨qthr n, ρnc n, (hqthr n).1, (hqthr n).2,
    riemannianBallOf ((G n).flow.metric (t n)) (y n)
      (Rad / Real.sqrt ((G n).flow.scalar (t n) (y n))),
    fun w hw => hw, fun x hx hqx => hwit x hx hqx,
    fun i first hf z hz B v hv hvw hRv _ => hEn i first hf z hz B v hv hvw hRv,
    fun x hx v hv hvw hRv hg => hTn x hx v hv hvw hRv hg,
    fun x hx v hv hvw hRv hg ξ => hgrad x hx v hv hvw hRv hg ξ,
    hpn.1, hpn.2, ?_, hρn⟩
  intro T hT hTs hTt hTa _ _ z hz _
  exact hkn T hT hTs hTt hTa z hz

theorem scalar_derivWithin_bound_on_terminal_slab_of_hgood_witness {Cg β Rad : ℝ} {Ct : ℝ≥0}
    (K : ℕ → Surgery.Topology.RetainedCoreHistory.{u})
    {Tn aSeed σ : ∀ n, Icc (0 : ℝ) (K n).toHistory.horizon}
    {haT : ∀ n, aSeed n ≤ Tn n} {hsT : ∀ n, σ n ≤ Tn n} {has : ∀ n, aSeed n ≤ σ n}
    {pT : ∀ n, ((K n).toHistory.stageAt (Tn n)).Carrier}
    {seedTrace : ∀ n, Surgery.Topology.BackwardPointTrace (K n).toHistory ((K n).toHistory.activeStage (aSeed n))
      ((K n).toHistory.activeStage (Tn n)) ((K n).toHistory.activeStage_mono (haT n)) (pT n)}
    {y : ∀ n, ((K n).toHistory.stageAt (σ n)).Carrier} {R L : ℕ → ℝ} {eps C1 C2 : ℝ}
    {Ctg : ℝ≥0}
    (hgood : EventData.ObservedHistory.HgoodCg Cg (fun n => (K n).toHistory) Tn aSeed σ haT hsT has pT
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
          DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.ScalarBackwardTimeGuard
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
    ((htl n).trans (htK n)) le_rfl).flow.metric (t n)) (yG n)
        (Rad / Real.sqrt ((((K n).finalSlab ((htl n).trans (htK n))).restrictIncoming le_rfl
            ((htl n).trans (htK n)) le_rfl).flow.scalar (t n) (yG n))),
      ∀ v ∈ Ioo ((K n).time (Fin.last (K n).eventCount)) (t n),
      t n - β / (((K n).finalSlab ((htl n).trans (htK n))).restrictIncoming le_rfl
          ((htl n).trans (htK n)) le_rfl).flow.scalar (t n) (yG n) ≤ v →
      Cg * R n < (((K n).finalSlab ((htl n).trans (htK n))).restrictIncoming le_rfl
          ((htl n).trans (htK n)) le_rfl).flow.scalar v x →
      DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.ScalarBackwardTimeGuard ((((K n).finalSlab ((htl n).trans (htK n))).restrictIncoming le_rfl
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
  have hsm := EventData.ObservedHistory.stageMetric_last_of_lt (H := (K n).toHistory) (h := hfin)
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
      DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.ScalarBackwardTimeGuard (metricScalarAt ((K n).toHistory.stageMetric k (σ n))) (Cg * R n) Ct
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
  have hg' : DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.ScalarBackwardTimeGuard (metricScalarAt ((K n).toHistory.stageMetric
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

theorem eventually_scalar_derivWithin_bound_on_terminal_slab {Cg β : ℝ} {Ct : ℝ≥0} (K : ℕ → Surgery.Topology.RetainedCoreHistory.{u})
    {Tn aSeed σ : ∀ n, Icc (0 : ℝ) (K n).toHistory.horizon}
    {haT : ∀ n, aSeed n ≤ Tn n} {hsT : ∀ n, σ n ≤ Tn n} {has : ∀ n, aSeed n ≤ σ n}
    {pT : ∀ n, ((K n).toHistory.stageAt (Tn n)).Carrier}
    {seedTrace : ∀ n, Surgery.Topology.BackwardPointTrace (K n).toHistory ((K n).toHistory.activeStage (aSeed n))
      ((K n).toHistory.activeStage (Tn n)) ((K n).toHistory.activeStage_mono (haT n)) (pT n)}
    {y : ∀ n, ((K n).toHistory.stageAt (σ n)).Carrier} {R L : ℕ → ℝ} {eps C1 C2 : ℝ}
    {Ctg : ℝ≥0}
    (hgood : EventData.ObservedHistory.HgoodCg Cg (fun n => (K n).toHistory) Tn aSeed σ haT hsT has pT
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
          DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.ScalarBackwardTimeGuard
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
    ((htl n).trans (htK n)) le_rfl).flow.metric (t n)) (yG n)
          (Rad / Real.sqrt ((((K n).finalSlab ((htl n).trans (htK n))).restrictIncoming le_rfl
              ((htl n).trans (htK n)) le_rfl).flow.scalar (t n) (yG n))),
        ∀ v ∈ Ioo ((K n).time (Fin.last (K n).eventCount)) (t n),
        t n - β / (((K n).finalSlab ((htl n).trans (htK n))).restrictIncoming le_rfl
            ((htl n).trans (htK n)) le_rfl).flow.scalar (t n) (yG n) ≤ v →
        Cg * R n < (((K n).finalSlab ((htl n).trans (htK n))).restrictIncoming le_rfl
            ((htl n).trans (htK n)) le_rfl).flow.scalar v x →
        DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.ScalarBackwardTimeGuard ((((K n).finalSlab ((htl n).trans (htK n))).restrictIncoming le_rfl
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
    {K : ℕ → Surgery.Topology.RetainedCoreHistory.{u}} {t : ℕ → ℝ}
    (htl : ∀ n, (K n).time (Fin.last (K n).eventCount) < t n) (htK : ∀ n, t n < (K n).horizon)
    {G : ∀ n, ((K n).stage (Fin.last (K n).eventCount)).IncomingSlab
      ((K n).time (Fin.last (K n).eventCount)) (K n).horizon}
    (hG : ∀ n, G n = ((K n).finalSlab ((htl n).trans (htK n))).restrictIncoming le_rfl
      ((htl n).trans (htK n)) le_rfl)
    {yG : ∀ n, ((K n).stage (Fin.last (K n).eventCount)).Carrier}
    {D θcap qcan T₀ : ℕ → ℝ} {p : ℕ → Surgery.Topology.CutoffParameters} {δb : ℕ → ℝ}
    {records : ∀ n (i : Fin ((K n).prefixAt (Fin.last (K n).eventCount)).eventCount),
      T₀ n ≤ ((K n).prefixAt (Fin.last (K n).eventCount)).time i.succ →
      Surgery.Topology.GeometricCutoffRecord ((K n).prefixAt (Fin.last (K n).eventCount)).toHistory i (p n)}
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
      (A : Surgery.Topology.BackwardPointTrace ((K n).prefixAt (Fin.last (K n).eventCount)).toHistory i.succ
        (Fin.last ((K n).prefixAt (Fin.last (K n).eventCount)).eventCount) hl (yG n))
      (b : (((K n).prefixAt (Fin.last (K n).eventCount)).toHistory.event i).RetainedBoundaryIndex)
      (x : DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow (p n).modelRadius),
      A.point i.succ le_rfl hl = ((records n i hi).static b).window x ∧ ‖x.val‖ < D n + 1 ∧
        t n - ((K n).prefixAt (Fin.last (K n).eventCount)).time i.succ ≤
          θcap n * (((records n i hi).static b).neck.scale)⁻¹)
    (hT₀ : ∀ B : ℝ, ∀ᶠ n in atTop, T₀ n ≤ t n - B / (G n).flow.scalar (t n) (yG n))
    (hRt : Tendsto (fun n => (G n).flow.scalar (t n) (yG n) * t n) atTop atTop)
    (hRlim : Tendsto (fun n => (G n).flow.scalar (t n) (yG n)) atTop atTop)
    {ε : ℝ} (hε : ε ≤ Surgery.Topology.coneAccuracy) {κ C1 C2 Cq : ℝ} (hκ : 0 < κ) {Cgrad : ℝ≥0}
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
        ∀ z ∈ riemannianBallOf ((G n).flow.metric (t n)) (yG n)
            (Rad / Real.sqrt ((G n).flow.scalar (t n) (yG n))),
        ∀ B : Surgery.Topology.BackwardPointTrace ((K n).prefixAt (Fin.last (K n).eventCount)).toHistory first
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
      ∀ x ∈ riemannianBallOf ((G n).flow.metric (t n)) (yG n)
          (Rad / Real.sqrt ((G n).flow.scalar (t n) (yG n))),
        ∀ v ∈ Ioo ((K n).time (Fin.last (K n).eventCount)) (t n),
        t n - β / (G n).flow.scalar (t n) (yG n) ≤ v →
        qthr n < (G n).flow.scalar v x →
        DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.ScalarBackwardTimeGuard ((G n).flow.scalar (t n)) (qthr n) Ctime (t n) v x →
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
    {K : ℕ → Surgery.Topology.RetainedCoreHistory.{u}} {t : ℕ → ℝ}
    (htl : ∀ n, (K n).time (Fin.last (K n).eventCount) < t n) (htK : ∀ n, t n < (K n).horizon)
    {G : ∀ n, ((K n).stage (Fin.last (K n).eventCount)).IncomingSlab
      ((K n).time (Fin.last (K n).eventCount)) (K n).horizon}
    (hG : ∀ n, G n = ((K n).finalSlab ((htl n).trans (htK n))).restrictIncoming le_rfl
      ((htl n).trans (htK n)) le_rfl)
    {yG : ∀ n, ((K n).stage (Fin.last (K n).eventCount)).Carrier}
    {D θcap qcan T₀ : ℕ → ℝ} {p : ℕ → Surgery.Topology.CutoffParameters} {δb : ℕ → ℝ}
    {records : ∀ n (i : Fin ((K n).prefixAt (Fin.last (K n).eventCount)).eventCount),
      T₀ n ≤ ((K n).prefixAt (Fin.last (K n).eventCount)).time i.succ →
      Surgery.Topology.GeometricCutoffRecord ((K n).prefixAt (Fin.last (K n).eventCount)).toHistory i (p n)}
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
      (A : Surgery.Topology.BackwardPointTrace ((K n).prefixAt (Fin.last (K n).eventCount)).toHistory i.succ
        (Fin.last ((K n).prefixAt (Fin.last (K n).eventCount)).eventCount) hl (yG n))
      (b : (((K n).prefixAt (Fin.last (K n).eventCount)).toHistory.event i).RetainedBoundaryIndex)
      (x : DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow (p n).modelRadius),
      A.point i.succ le_rfl hl = ((records n i hi).static b).window x ∧ ‖x.val‖ < D n + 1 ∧
        t n - ((K n).prefixAt (Fin.last (K n).eventCount)).time i.succ ≤
          θcap n * (((records n i hi).static b).neck.scale)⁻¹)
    (hT₀ : ∀ B : ℝ, ∀ᶠ n in atTop, T₀ n ≤ t n - B / (G n).flow.scalar (t n) (yG n))
    (hRt : Tendsto (fun n => (G n).flow.scalar (t n) (yG n) * t n) atTop atTop)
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
    (hRn : ∀ n, R n = (G n).flow.scalar (t n) (yG n))
    (hR : ∀ n, 0 < R n) (hRlim : Tendsto R atTop atTop)
    (hslabSel : ∀ n, ((K n).prefixAt (Fin.last (K n).eventCount)).EventSlabsDerivative Ctime
      (Cg * R n) (Fin.last ((K n).prefixAt (Fin.last (K n).eventCount)).eventCount))
    (hL : Tendsto L atTop atTop) (hε : ε ≤ Surgery.Topology.coneAccuracy) {κ : ℝ} (hκ : 0 < κ) {Cgrad : ℝ≥0}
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
          DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.ScalarBackwardTimeGuard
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
      {K : ℕ → Surgery.Topology.RetainedCoreHistory.{u}} → {t : ℕ → ℝ} →
      (htl : ∀ n, (K n).time (Fin.last (K n).eventCount) < t n) →
      (htK : ∀ n, t n < (K n).horizon) →
      {G : ∀ n, ((K n).stage (Fin.last (K n).eventCount)).IncomingSlab
        ((K n).time (Fin.last (K n).eventCount)) (K n).horizon} →
      (hG : ∀ n, G n = ((K n).finalSlab ((htl n).trans (htK n))).restrictIncoming le_rfl
        ((htl n).trans (htK n)) le_rfl) →
      {D θcap qcan T₀ : ℕ → ℝ} → {p : ℕ → Surgery.Topology.CutoffParameters} → {δb : ℕ → ℝ} →
      {records : ∀ n (i : Fin ((K n).prefixAt (Fin.last (K n).eventCount)).eventCount),
        T₀ n ≤ ((K n).prefixAt (Fin.last (K n).eventCount)).time i.succ →
        Surgery.Topology.GeometricCutoffRecord ((K n).prefixAt (Fin.last (K n).eventCount)).toHistory i (p n)} →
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
        (A : Surgery.Topology.BackwardPointTrace ((K n).prefixAt (Fin.last (K n).eventCount)).toHistory i.succ
          (Fin.last ((K n).prefixAt (Fin.last (K n).eventCount)).eventCount) hl (yG n))
        (b : (((K n).prefixAt (Fin.last (K n).eventCount)).toHistory.event i).RetainedBoundaryIndex)
        (x : DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow (p n).modelRadius),
        A.point i.succ le_rfl hl = ((records n i hi).static b).window x ∧ ‖x.val‖ < D n + 1 ∧
          t n - ((K n).prefixAt (Fin.last (K n).eventCount)).time i.succ ≤
            θcap n * (((records n i hi).static b).neck.scale)⁻¹) →
      (hT₀ : ∀ B : ℝ, ∀ᶠ n in atTop, T₀ n ≤
        t n - B / (G n).flow.scalar (t n) (yG n)) →
      (hRt : Tendsto (fun n => (G n).flow.scalar (t n) (yG n) *
        t n) atTop atTop) →
      {β : ℝ} → (hβ : 0 < β) →
      (hβ2 : β ≤ 1 / 2) →
      (Kh : ℕ → EventData.ObservedHistory.{u}) → (hKh : Kh = fun n => (K n).toHistory) →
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
        ∀ tr : Surgery.Topology.BackwardPointTrace (Kh n) ((Kh n).activeStage v) ((Kh n).activeStage (σ n))
          ((Kh n).activeStage_mono hvt) x,
        ∀ r'' : ℝ, 0 < r'' → r'' ≤ ρnc n →
          (Kh n).isParabolicallyRmControlledBall v
            (tr.point ((Kh n).activeStage v) le_rfl ((Kh n).activeStage_mono hvt)) r'' →
          ENNReal.ofReal (κ * r'' ^ 3) ≤
            DifferentialGeometry.Geometry.Measure.ballVolume ((Kh n).stageMetric ((Kh n).activeStage v) v)
              (tr.point ((Kh n).activeStage v) le_rfl ((Kh n).activeStage_mono hvt)) r'') →
      (hdepthAF : (∀ A : ℝ, 0 < A → ∃ Q : ℝ, 2 ≤ Q ∧ ∀ᶠ n in atTop,
          ∀ z ∈ riemannianBallOf ((G n).flow.metric (t n)) (yG n)
              (A / Real.sqrt ((G n).flow.scalar (t n) (yG n))),
            (G n).flow.scalar (t n) z ≤ Q * (G n).flow.scalar (t n) (yG n)) →
        ∀ φ : ℕ → ℕ, StrictMono φ → ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
          ∀ T : ℝ, 0 < T → EventData.ObservedHistory.DepthExtendable Kh σ y R (φ ∘ ψ) T) →
      ∀ (Tn aSeed : ∀ n, Icc (0 : ℝ) (Kh n).horizon) (haT : ∀ n, aSeed n ≤ Tn n)
        (hsT : ∀ n, σ n ≤ Tn n) (has : ∀ n, aSeed n ≤ σ n)
        (pT : ∀ n, ((Kh n).stageAt (Tn n)).Carrier)
        (seedTrace : ∀ n, Surgery.Topology.BackwardPointTrace (Kh n) ((Kh n).activeStage (aSeed n))
          ((Kh n).activeStage (Tn n)) ((Kh n).activeStage_mono (haT n)) (pT n))
      (L : ℕ → ℝ) (r : ℕ → ℝ),
      ∀ {Cg εg C1g C2g : ℝ} {Ctg : ℝ≥0}, 0 < Cg → εg ≤ Surgery.Topology.coneAccuracy →
      EventData.ObservedHistory.HgoodCg Cg Kh Tn aSeed σ haT hsT has pT seedTrace y R L εg C1g C2g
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
          DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.ScalarBackwardTimeGuard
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
        Surgery.Topology.InFixedHamiltonIveyRegion ((Kh n).stageMetric ((Kh n).activeStage τ') τ') (a₁ + τ') x) →
      ∀ D T : ℝ, 0 < D → 0 < T → ∀ᶠ n in atTop,
      ∀ x ∈ riemannianBallOf ((Kh n).stageMetric ((Kh n).activeStage (σ n)) (σ n)) (y n)
          (D / Real.sqrt (R n)),
      ∀ (v : Icc (0 : ℝ) (Kh n).horizon) (hav : aSeed n ≤ v) (hvs : v ≤ σ n),
        (σ n : ℝ) - T / R n ≤ v →
        (Kh n).activeStage v = (Kh n).activeStage (σ n) →
      ∀ tr : Surgery.Topology.BackwardPointTrace (Kh n) ((Kh n).activeStage v) ((Kh n).activeStage (σ n))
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
  have hslabσ := DifferentialGeometry.RicciFlow.LongTime.hfinalBranch_slab htl htK (fun n => (K n).toHistory) rfl σ hσ
  exact EventData.ObservedHistory.uniform_seed_trace_distance_of_first_exit_on_stage (fun n => (K n).toHistory) Tn aSeed σ haT
    hsT has pT seedTrace y R L hR r hL hsmall hclock hRr hwin ha₁ hpin hslabσ.1 hslabσ.2
    (EventData.ObservedHistory.eventually_scalar_bound_at_last_stage_of_subseq_driver (fun n => (K n).toHistory) Tn
      aSeed σ haT hsT has pT seedTrace y R L hR (fun φ hφ _ => hdepthAF hanc φ hφ))

end FinalChain

end PointwiseGuardSlabAnchor

section PointAnchorFinal

theorem _root_.DifferentialGeometry.RicciFlow.Surgery.Topology.RetainedCoreHistory.windowSeed_pointAnchor {eps C1' C2' : ℝ} {Ctime' : ℝ≥0}
    {Cg : ℝ} (hC2 : 0 ≤ C2') (K : Surgery.Topology.RetainedCoreHistory.{u})
    (h : K.time (Fin.last K.eventCount) < K.horizon) {Tn aSeed σ : Icc (0 : ℝ) K.toHistory.horizon}
    (haT : aSeed ≤ Tn) (hsT : σ ≤ Tn) (has : aSeed ≤ σ) {pT : (K.toHistory.stageAt Tn).Carrier}
    {r : ℝ} (hsmall : DifferentialGeometry.RicciFlow.LongTime.hasSmallParabolicCurvature K.toHistory Tn pT r)
    (hclock : (aSeed : ℝ) = (Tn : ℝ) - r ^ 2)
    (seedTrace : Surgery.Topology.BackwardPointTrace K.toHistory (K.toHistory.activeStage aSeed)
      (K.toHistory.activeStage Tn) (K.toHistory.activeStage_mono haT) pT)
    {a₀ : ℝ} (ha₀ : 0 ≤ a₀)
    (hpin : ∀ (t : Icc (0 : ℝ) K.toHistory.horizon) (x : (K.toHistory.stageAt t).Carrier),
      Surgery.Topology.InFixedHamiltonIveyRegion (K.toHistory.stageMetric (K.toHistory.activeStage t) t) (a₀ + t) x)
    (y : (K.toHistory.stageAt σ).Carrier) {R L Lc : ℝ} (hR : 0 < R)
    (hgood : ∀ (v : Icc (0 : ℝ) K.toHistory.horizon) (hav : aSeed ≤ v) (hvs : v ≤ σ),
      (σ : ℝ) - L ^ 2 / R ≤ (v : ℝ) →
      ∀ z : (K.toHistory.stageAt v).Carrier,
        riemannianEDistOf (K.toHistory.stageMetric (K.toHistory.activeStage v) v)
            (seedTrace.point (K.toHistory.activeStage v) (K.toHistory.activeStage_mono hav)
              (K.toHistory.activeStage_mono (hvs.trans hsT))) z ≤
          riemannianEDistOf (K.toHistory.stageMetric (K.toHistory.activeStage σ) σ)
              (seedTrace.point (K.toHistory.activeStage σ) (K.toHistory.activeStage_mono has)
                (K.toHistory.activeStage_mono hsT)) y +
            ENNReal.ofReal (L / Real.sqrt R) →
        Cg * R ≤ metricScalarAt (K.toHistory.stageMetric (K.toHistory.activeStage v) v) z →
        K.toHistory.HasSpatialCanonicalTimeControl eps C1' C2' Ctime' v z)
    (h1 : K.toHistory.activeStage aSeed ≤ Fin.last K.eventCount)
    (h2 : Fin.last K.eventCount ≤ K.toHistory.activeStage Tn)
    {v q Λ β C : ℝ} (hv2 : v < K.horizon) (hRq : R ≤ q) (hΛ : 0 < Λ)
    (hCgΛ : Cg * R ≤ Λ * q) (hbud : (Ctime' : ℝ) * Λ * β ≤ 1 / 2) (hC1 : 1 ≤ C)
    (hΛC : 6 * Λ ≤ C) (hρC : 2 * Λ ≤ localPropagationRadius C2' ^ 2 * C)
    (hRr : 2500 * max 1 (2 * Real.sqrt 3 * (C / 2 + max C (2 * Real.exp 4))) ≤ R * r ^ 2)
    (hL : 2 + 16 * Real.sqrt (max 1 (2 * Real.sqrt 3 * (C / 2 + max C (2 * Real.exp 4)))) *
      max β 0 ≤ Lc)
    (hρL : Lc + 2 * (localPropagationRadius C2' / Real.sqrt (2 * Λ)) ≤ L)
    (hav : (aSeed : ℝ) ≤ v - β / q) (hvσ : v ≤ σ) (hσL : (σ : ℝ) - L ^ 2 / R ≤ v - β / q)
    (hlate : 1 ≤ R * (v - β / q)) (x : (K.stage (Fin.last K.eventCount)).Carrier)
    (hxG : riemannianEDistOf
      (((K.finalSlab h).restrictIncoming le_rfl h le_rfl).flow.metric v)
      (seedTrace.point (Fin.last K.eventCount) h1 h2) x ≤
        riemannianEDistOf (K.toHistory.stageMetric (K.toHistory.activeStage σ) σ)
            (seedTrace.point (K.toHistory.activeStage σ) (K.toHistory.activeStage_mono has)
              (K.toHistory.activeStage_mono hsT)) y +
          ENNReal.ofReal (Lc / 2 / Real.sqrt R))
    (hxv : ((K.finalSlab h).restrictIncoming le_rfl h le_rfl).flow.scalar v x ≤ Λ * q)
    (v' : ℝ) (hwin : v - β / q ≤ v') (hv'v : v' ≤ v)
    (hv'1 : K.time (Fin.last K.eventCount) < v') :
    riemannianEDistOf (((K.finalSlab h).restrictIncoming le_rfl h le_rfl).flow.metric v')
        (seedTrace.point (Fin.last K.eventCount) h1 h2) x ≤
      riemannianEDistOf (K.toHistory.stageMetric (K.toHistory.activeStage σ) σ)
          (seedTrace.point (K.toHistory.activeStage σ) (K.toHistory.activeStage_mono has)
            (K.toHistory.activeStage_mono hsT)) y +
        ENNReal.ofReal (L / Real.sqrt R) := by
  have hq : 0 < q := hR.trans_le hRq
  have hsR : 0 < Real.sqrt R := Real.sqrt_pos.2 hR
  have hLc0 : 0 ≤ Lc := by
    have h0 : 0 ≤ 16 * Real.sqrt (max 1 (2 * Real.sqrt 3 * (C / 2 + max C (2 * Real.exp 4)))) *
        max β 0 := mul_nonneg (by positivity) (le_max_right _ _)
    linarith
  have hLcL : Lc / Real.sqrt R ≤ L / Real.sqrt R := by
    have : 0 ≤ 2 * (localPropagationRadius C2' / Real.sqrt (2 * Λ)) := by
      have := localPropagationRadius_pos hC2
      positivity
    exact div_le_div_of_nonneg_right (by linarith) hsR.le
  have hL' : 2 * max 1 0 +
      16 * Real.sqrt (max 1 (2 * Real.sqrt 3 * (C / 2 + max C (2 * Real.exp 4)))) * max β 0 ≤
        Lc := by
    rw [max_eq_left zero_le_one]
    linarith
  have hxx : x ∈ riemannianBallOf
      (((K.finalSlab h).restrictIncoming le_rfl h le_rfl).flow.metric v) x
      (1 / Real.sqrt q) := by
    change riemannianEDistOf _ x x < ENNReal.ofReal _
    rw [riemannianEDistOf_self]
    exact ENNReal.ofReal_pos.mpr (by positivity)
  set dσ := riemannianEDistOf (K.toHistory.stageMetric (K.toHistory.activeStage σ) σ)
    (seedTrace.point (K.toHistory.activeStage σ) (K.toHistory.activeStage_mono has)
      (K.toHistory.activeStage_mono hsT)) y
    with hdσdef
  rcases eq_or_ne dσ ⊤ with hT | hT
  · rw [hT, top_add]
    exact le_top
  have hdσ : dσ = ENNReal.ofReal dσ.toReal := (ENNReal.ofReal_toReal hT).symm
  have hlate' : ∀ s : ℝ, v - β / q ≤ s → 1 ≤ q * s := by
    intro s hs
    have hpos : 0 < v - β / q := by
      by_contra hneg
      have hle := not_lt.mp hneg
      nlinarith
    have hRs : R * (v - β / q) ≤ R * s := mul_le_mul_of_nonneg_left hs hR.le
    have hqs : R * s ≤ q * s := mul_le_mul_of_nonneg_right hRq (hpos.le.trans hs)
    linarith
  have hcl := K.seed_closure_firstExit_stopped h haT hsmall hclock seedTrace ha₀
    hpin h1 h2 x x hdσ ENNReal.toReal_nonneg hR hRq hC1 hRr hL' hxG hxx hwin hv'v hv'1 hv2
    (hav.trans hwin) (hvσ.trans hsT) (hlate' v' hwin)
    (fun s hs1 hsv hs0 hG z hz => scalar_le_on_ball_of_anchor hC2 K h haT hsT
      has seedTrace y hR hgood h1 h2 hv2 hq hRq hΛ hCgΛ hbud hΛC hρC hρL hLc0 hvσ x
      hxv s hs1 hsv hs0 (hav.trans hs1) (hσL.trans hs1) (fun r hr => (hG r hr).le) z hz)
  exact hcl.trans (add_le_add le_rfl (ENNReal.ofReal_le_ofReal hLcL))

end PointAnchorFinal

section SeedGFinal

theorem hseedG_top {Cg β Rad : ℝ} {Ct : ℝ≥0}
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
    (hC2 : 0 ≤ C2) (n : ℕ) (hR : 0 < R n)
    (hv1 : (K n).time (Fin.last (K n).eventCount) < σ n) (hv2 : (σ n : ℝ) < (K n).horizon)
    {r : ℝ} (hsmall : DifferentialGeometry.RicciFlow.LongTime.hasSmallParabolicCurvature (K n).toHistory (Tn n) (pT n) r)
    (hclock : (aSeed n : ℝ) = (Tn n : ℝ) - r ^ 2)
    {a₀ : ℝ} (ha₀ : 0 ≤ a₀)
    (hpin : ∀ (τ' : Icc (0 : ℝ) (K n).toHistory.horizon)
      (x : ((K n).toHistory.stageAt τ').Carrier),
      Surgery.Topology.InFixedHamiltonIveyRegion ((K n).toHistory.stageMetric ((K n).toHistory.activeStage τ') τ')
        (a₀ + τ') x)
    {θ C Lc : ℝ} (hCg : 0 < Cg) (hCt : 0 < (Ct : ℝ)) (hθ : 0 ≤ θ)
    (hθ2 : 1 ≤ 2 * (Ct : ℝ) * Cg * θ) (hbud : (Ctg : ℝ) * Cg * θ ≤ 1 / 2) (hC1 : 1 ≤ C)
    (hΛC : 6 * Cg ≤ C) (hρC : 2 * Cg ≤ localPropagationRadius C2 ^ 2 * C)
    (hRr : 2500 * max 1 (2 * Real.sqrt 3 * (C / 2 + max C (2 * Real.exp 4))) ≤ R n * r ^ 2)
    (hL : 2 + 16 * Real.sqrt (max 1 (2 * Real.sqrt 3 * (C / 2 + max C (2 * Real.exp 4)))) *
      max θ 0 ≤ Lc)
    (hρL : Lc + 2 * (localPropagationRadius C2 / Real.sqrt (2 * Cg)) ≤ L n)
    (hRadLc : 2 * Rad ≤ Lc)
    (hav : (aSeed n : ℝ) ≤ σ n - θ / R n) (hθL : θ ≤ L n ^ 2)
    (hlate : 1 ≤ R n * ((σ n : ℝ) - θ / R n)) :
    ∀ x ∈ riemannianBallOf
        ((K n).toHistory.stageMetric ((K n).toHistory.activeStage (σ n)) (σ n)) (y n)
        (Rad / Real.sqrt (R n)),
    ∀ s : ℝ, (σ n : ℝ) - β / R n ≤ s → s < σ n →
      (K n).toHistory.time ((K n).toHistory.activeStage (σ n)) < s →
      Cg * R n < metricScalarAt
        ((K n).toHistory.stageMetric ((K n).toHistory.activeStage (σ n)) s) x →
      DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.ScalarBackwardTimeGuard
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
          ENNReal.ofReal (L n / Real.sqrt (R n)) := by
  intro x hx s _ hs2 hts hRx hg
  have hfin : (K n).time (Fin.last (K n).eventCount) < (K n).horizon := hv1.trans hv2
  have hact : (K n).toHistory.activeStage (σ n) = Fin.last (K n).eventCount :=
    (K n).toHistory.activeStage_eq_last_of_time_last_le (σ n) hv1.le
  have hsq : 0 < Real.sqrt (R n) := Real.sqrt_pos.2 hR
  set D0 := riemannianEDistOf
    ((K n).toHistory.stageMetric ((K n).toHistory.activeStage (σ n)) (σ n))
    ((seedTrace n).point ((K n).toHistory.activeStage (σ n))
      ((K n).toHistory.activeStage_mono (has n))
      ((K n).toHistory.activeStage_mono (hsT n))) (y n) with hD0
  have ktri : ∀ (k : Fin ((K n).eventCount + 1)) (hk : (K n).toHistory.activeStage (σ n) = k)
      (h1' : (K n).toHistory.activeStage (aSeed n) ≤ k)
      (h2' : k ≤ (K n).toHistory.activeStage (Tn n)) (x' yk : ((K n).toHistory.stage k).Carrier),
      HEq (y n) yk →
      x' ∈ riemannianBallOf ((K n).toHistory.stageMetric k (σ n)) yk (Rad / Real.sqrt (R n)) →
      riemannianEDistOf ((K n).toHistory.stageMetric k (σ n)) ((seedTrace n).point k h1' h2') x' ≤
        D0 + ENNReal.ofReal (Rad / Real.sqrt (R n)) := by
    intro k hk
    subst hk
    intro h1' h2' x' yk hy hx'
    obtain rfl := eq_of_heq hy
    exact (riemannianEDistOf_triangle _ _ _ _).trans (add_le_add le_rfl hx'.le)
  have key : ∀ (k : Fin ((K n).eventCount + 1)) (hk : k = Fin.last (K n).eventCount)
      (h1' : (K n).toHistory.activeStage (aSeed n) ≤ k)
      (h2' : k ≤ (K n).toHistory.activeStage (Tn n)) (x' yk : ((K n).toHistory.stage k).Carrier),
      HEq (y n) yk →
      x' ∈ riemannianBallOf ((K n).toHistory.stageMetric k (σ n)) yk (Rad / Real.sqrt (R n)) →
      (K n).toHistory.time k < s →
      Cg * R n < metricScalarAt ((K n).toHistory.stageMetric k s) x' →
      DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.ScalarBackwardTimeGuard (metricScalarAt ((K n).toHistory.stageMetric k (σ n))) (Cg * R n) Ct
        (σ n) s x' →
      riemannianEDistOf ((K n).toHistory.stageMetric k s) ((seedTrace n).point k h1' h2') x' ≤
        D0 + ENNReal.ofReal (L n / Real.sqrt (R n)) := by
    intro k hk
    subst hk
    intro h1' h2' x' yk hy hx' hts' _ hg'
    have hxG0 := ktri (Fin.last (K n).eventCount) hact h1' h2' x' yk hy hx'
    simp only [(K n).stageMetric_last_restrict hfin] at hxG0 hg' ⊢
    unfold DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.ScalarBackwardTimeGuard at hg'
    have hqM : Cg * R n ≤ max (metricScalarAt ((((K n).finalSlab hfin).restrictIncoming le_rfl
        hfin le_rfl).flow.metric (σ n)) x') (Cg * R n) :=
      le_max_right _ _
    have hxM : metricScalarAt ((((K n).finalSlab hfin).restrictIncoming le_rfl hfin
        le_rfl).flow.metric (σ n)) x' ≤ max (metricScalarAt ((((K n).finalSlab
        hfin).restrictIncoming le_rfl hfin le_rfl).flow.metric (σ n)) x') (Cg * R n) :=
      le_max_left _ _
    set M := max (metricScalarAt ((((K n).finalSlab hfin).restrictIncoming le_rfl hfin
      le_rfl).flow.metric (σ n)) x') (Cg * R n) with hMdef
    have hM : 0 < M := (mul_pos hCg hR).trans_le hqM
    have hCM : Cg * (M / Cg) = M := by field_simp
    have hRq : R n ≤ M / Cg := by
      rw [le_div_iff₀ hCg]
      linarith
    have hθq : θ / (M / Cg) ≤ θ / R n := div_le_div_of_nonneg_left hθ hR hRq
    have hθR : θ / R n ≤ L n ^ 2 / R n := div_le_div_of_nonneg_right hθL hR.le
    have hm : max (R n) (metricScalarAt ((((K n).finalSlab hfin).restrictIncoming le_rfl
        hfin le_rfl).flow.metric (σ n)) x' / Cg) = M / Cg := by
      rw [hMdef, max_comm, ← max_div_div_right hCg.le]
      congr 1
      field_simp
    have hmax : Cg * max (R n) (metricScalarAt ((((K n).finalSlab hfin).restrictIncoming le_rfl
        hfin le_rfl).flow.metric (σ n)) x' / Cg) = M := by
      rw [hm]
      exact mul_div_cancel₀ M hCg.ne'
    have hguard : 2 * (Ct : ℝ) * Cg * max (R n)
        (metricScalarAt ((((K n).finalSlab hfin).restrictIncoming le_rfl hfin le_rfl).flow.metric
          (σ n)) x' / Cg) * ((σ n : ℝ) - s) ≤ 1 := by
      calc
        2 * (Ct : ℝ) * Cg * max (R n)
            (metricScalarAt ((((K n).finalSlab hfin).restrictIncoming le_rfl hfin le_rfl).flow.metric
              (σ n)) x' / Cg) * ((σ n : ℝ) - s) =
            2 * (Ct : ℝ) * (Cg * max (R n) (metricScalarAt
              ((((K n).finalSlab hfin).restrictIncoming le_rfl hfin le_rfl).flow.metric
                (σ n)) x' / Cg)) * ((σ n : ℝ) - s) := by ring
        _ = 2 * (Ct : ℝ) * M * ((σ n : ℝ) - s) := by rw [hmax]
        _ ≤ 1 := hg'
    have hwin : (σ n : ℝ) - θ / (M / Cg) ≤ s := by
      have h := DifferentialGeometry.Analysis.Calculus.sub_div_max_le_of_two_mul_mul_max_mul_sub_le_one
        (a := R n) (b := metricScalarAt ((((K n).finalSlab hfin).restrictIncoming le_rfl hfin
          le_rfl).flow.metric (σ n)) x') (Λ := Cg) (C := (Ct : ℝ)) (θ := θ)
        (t := (σ n : ℝ)) (τ := s) hR hCg hCt hguard hθ2
      rwa [hm] at h
    have hlate' : 1 ≤ R n * ((σ n : ℝ) - θ / (M / Cg)) := by
      have := mul_le_mul_of_nonneg_left (sub_le_sub_left hθq (σ n : ℝ)) hR.le
      linarith
    have hxG : riemannianEDistOf ((((K n).finalSlab hfin).restrictIncoming le_rfl hfin
        le_rfl).flow.metric (σ n))
        ((seedTrace n).point (Fin.last (K n).eventCount) h1' h2') x' ≤
          D0 + ENNReal.ofReal (Lc / 2 / Real.sqrt (R n)) :=
      hxG0.trans (add_le_add le_rfl (ENNReal.ofReal_le_ofReal
        (div_le_div_of_nonneg_right (by linarith) hsq.le)))
    have hxv : (((K n).finalSlab hfin).restrictIncoming le_rfl hfin le_rfl).flow.scalar (σ n) x' ≤
        Cg * (M / Cg) := by
      rw [hCM]
      exact hxM
    have hav' : (aSeed n : ℝ) ≤ (σ n : ℝ) - θ / (M / Cg) := by linarith
    have hσL : (σ n : ℝ) - L n ^ 2 / R n ≤ (σ n : ℝ) - θ / (M / Cg) := by linarith
    exact Surgery.Topology.RetainedCoreHistory.windowSeed_pointAnchor hC2 (K n) hfin (haT n) (hsT n)
      (has n) hsmall hclock (seedTrace n) ha₀ hpin (y n) hR (hgood n) h1' h2'
      (v := (σ n : ℝ)) (q := M / Cg) (Λ := Cg) (β := θ) (C := C) hv2 hRq hCg
      (by rw [hCM]; exact hqM) hbud hC1 hΛC hρC hRr hL hρL hav' le_rfl hσL hlate' x' hxG hxv s
      hwin hs2.le hts'
  exact key ((K n).toHistory.activeStage (σ n)) hact _ _ x (y n) HEq.rfl hx hts hRx hg

theorem hseedG_seq {Cg β : ℝ} {Ct : ℝ≥0}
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
    (hC2 : 0 ≤ C2) {t : ℕ → ℝ}
    (htl : ∀ n, (K n).time (Fin.last (K n).eventCount) < t n) (htK : ∀ n, t n < (K n).horizon)
    (hσ : ∀ n, (σ n : ℝ) = t n)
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
      ∀ x ∈ riemannianBallOf
          ((K n).toHistory.stageMetric ((K n).toHistory.activeStage (σ n)) (σ n)) (y n)
          (Rad / Real.sqrt (R n)),
      ∀ s : ℝ, (σ n : ℝ) - β / R n ≤ s → s < σ n →
        (K n).toHistory.time ((K n).toHistory.activeStage (σ n)) < s →
        Cg * R n < metricScalarAt
          ((K n).toHistory.stageMetric ((K n).toHistory.activeStage (σ n)) s) x →
        DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.ScalarBackwardTimeGuard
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
            ENNReal.ofReal (L n / Real.sqrt (R n)) := by
  intro Rad
  have hlpr := localPropagationRadius_pos hC2
  set θ : ℝ := 1 / (2 * (Ct : ℝ) * Cg) with hθdef
  have hθ0 : 0 < θ := by positivity
  have hθ1 : 2 * (Ct : ℝ) * Cg * θ = 1 := mul_one_div_cancel (by positivity)
  have hbud : (Ctg : ℝ) * Cg * θ ≤ 1 / 2 := by
    have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCtg hCg.le) hθ0.le
    linarith
  set C : ℝ := max (max 1 (6 * Cg)) (2 * Cg / localPropagationRadius C2 ^ 2) with hCdef
  have hC1 : 1 ≤ C := (le_max_left _ _).trans (le_max_left _ _)
  have hΛC : 6 * Cg ≤ C := (le_max_right _ _).trans (le_max_left _ _)
  have hρC : 2 * Cg ≤ localPropagationRadius C2 ^ 2 * C := by
    have hl2 : 0 < localPropagationRadius C2 ^ 2 := by positivity
    have h := (le_max_right (max 1 (6 * Cg)) (2 * Cg / localPropagationRadius C2 ^ 2))
    rw [← hCdef, div_le_iff₀ hl2] at h
    linarith
  set Lc : ℝ := max (2 * Rad)
    (2 + 16 * Real.sqrt (max 1 (2 * Real.sqrt 3 * (C / 2 + max C (2 * Real.exp 4)))) * max θ 0)
    with hLcdef
  filter_upwards [hwin θ hθ0, hL.eventually_ge_atTop (max θ 1),
    hL.eventually_ge_atTop (Lc + 2 * (localPropagationRadius C2 / Real.sqrt (2 * Cg))),
    hRr.eventually_ge_atTop (2500 * max 1 (2 * Real.sqrt 3 * (C / 2 + max C (2 * Real.exp 4)))),
    hRt.eventually_ge_atTop (1 + θ)] with n ha hLθ hLc hRrn hRtn
  have hL1 : 1 ≤ L n := (le_max_right θ 1).trans hLθ
  have hθL : θ ≤ L n ^ 2 := by nlinarith [le_max_left θ 1]
  have hRθ : R n * (θ / R n) = θ := by field_simp [(hRpos n).ne']
  have hlate : 1 ≤ R n * ((σ n : ℝ) - θ / R n) := by
    rw [mul_sub, hRθ, hσ n]
    linarith
  have hv1 : (K n).time (Fin.last (K n).eventCount) < σ n := by
    rw [hσ n]
    exact htl n
  have hv2 : ((σ n : ℝ)) < (K n).horizon := by
    rw [hσ n]
    exact htK n
  exact hseedG_top K hgood hC2 n (hRpos n) hv1 hv2 (hsmall n) (hclock n) ha₀
    (hpin n) hCg hCt hθ0.le (le_of_eq hθ1.symm) hbud hC1 hΛC hρC hRrn (le_max_right _ _) hLc
    (le_max_left _ _) ha hθL hlate

end SeedGFinal

section FinalChainPointAnchor

theorem hdistW_finalSlab_pointAnchor :
      ∀ {Ctime : ℝ≥0} {phi : ℝ → ℝ},
      (hphi : DifferentialGeometry.Analysis.AdmissiblePinchingFunction phi) →
      {K : ℕ → Surgery.Topology.RetainedCoreHistory.{u}} → {t : ℕ → ℝ} →
      (htl : ∀ n, (K n).time (Fin.last (K n).eventCount) < t n) →
      (htK : ∀ n, t n < (K n).horizon) →
      {G : ∀ n, ((K n).stage (Fin.last (K n).eventCount)).IncomingSlab
        ((K n).time (Fin.last (K n).eventCount)) (K n).horizon} →
      (hG : ∀ n, G n = ((K n).finalSlab ((htl n).trans (htK n))).restrictIncoming le_rfl
        ((htl n).trans (htK n)) le_rfl) →
      {D θcap qcan T₀ : ℕ → ℝ} → {p : ℕ → Surgery.Topology.CutoffParameters} → {δb : ℕ → ℝ} →
      {records : ∀ n (i : Fin ((K n).prefixAt (Fin.last (K n).eventCount)).eventCount),
        T₀ n ≤ ((K n).prefixAt (Fin.last (K n).eventCount)).time i.succ →
        Surgery.Topology.GeometricCutoffRecord ((K n).prefixAt (Fin.last (K n).eventCount)).toHistory i (p n)} →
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
        (A : Surgery.Topology.BackwardPointTrace ((K n).prefixAt (Fin.last (K n).eventCount)).toHistory i.succ
          (Fin.last ((K n).prefixAt (Fin.last (K n).eventCount)).eventCount) hl (yG n))
        (b : (((K n).prefixAt (Fin.last (K n).eventCount)).toHistory.event i).RetainedBoundaryIndex)
        (x : DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow (p n).modelRadius),
        A.point i.succ le_rfl hl = ((records n i hi).static b).window x ∧ ‖x.val‖ < D n + 1 ∧
          t n - ((K n).prefixAt (Fin.last (K n).eventCount)).time i.succ ≤
            θcap n * (((records n i hi).static b).neck.scale)⁻¹) →
      (hT₀ : ∀ B : ℝ, ∀ᶠ n in atTop, T₀ n ≤
        t n - B / (G n).flow.scalar (t n) (yG n)) →
      (hRt : Tendsto (fun n => (G n).flow.scalar (t n) (yG n) *
        t n) atTop atTop) →
      {β : ℝ} → (hβ : 0 < β) →
      (hβ2 : β ≤ 1 / 2) →
      (Kh : ℕ → EventData.ObservedHistory.{u}) → (hKh : Kh = fun n => (K n).toHistory) →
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
        ∀ tr : Surgery.Topology.BackwardPointTrace (Kh n) ((Kh n).activeStage v) ((Kh n).activeStage (σ n))
          ((Kh n).activeStage_mono hvt) x,
        ∀ r'' : ℝ, 0 < r'' → r'' ≤ ρnc n →
          (Kh n).isParabolicallyRmControlledBall v
            (tr.point ((Kh n).activeStage v) le_rfl ((Kh n).activeStage_mono hvt)) r'' →
          ENNReal.ofReal (κ * r'' ^ 3) ≤
            DifferentialGeometry.Geometry.Measure.ballVolume ((Kh n).stageMetric ((Kh n).activeStage v) v)
              (tr.point ((Kh n).activeStage v) le_rfl ((Kh n).activeStage_mono hvt)) r'') →
      (hdepthAF : (∀ A : ℝ, 0 < A → ∃ Q : ℝ, 2 ≤ Q ∧ ∀ᶠ n in atTop,
          ∀ z ∈ riemannianBallOf ((G n).flow.metric (t n)) (yG n)
              (A / Real.sqrt ((G n).flow.scalar (t n) (yG n))),
            (G n).flow.scalar (t n) z ≤ Q * (G n).flow.scalar (t n) (yG n)) →
        ∀ φ : ℕ → ℕ, StrictMono φ → ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
          ∀ T : ℝ, 0 < T → EventData.ObservedHistory.DepthExtendable Kh σ y R (φ ∘ ψ) T) →
      ∀ (Tn aSeed : ∀ n, Icc (0 : ℝ) (Kh n).horizon) (haT : ∀ n, aSeed n ≤ Tn n)
        (hsT : ∀ n, σ n ≤ Tn n) (has : ∀ n, aSeed n ≤ σ n)
        (pT : ∀ n, ((Kh n).stageAt (Tn n)).Carrier)
        (seedTrace : ∀ n, Surgery.Topology.BackwardPointTrace (Kh n) ((Kh n).activeStage (aSeed n))
          ((Kh n).activeStage (Tn n)) ((Kh n).activeStage_mono (haT n)) (pT n))
      (L : ℕ → ℝ) (r : ℕ → ℝ),
      ∀ {Cg εg C1g C2g : ℝ} {Ctg : ℝ≥0}, 0 < Cg → εg ≤ Surgery.Topology.coneAccuracy →
      EventData.ObservedHistory.HgoodCg Cg Kh Tn aSeed σ haT hsT has pT seedTrace y R L εg C1g C2g
        Ctg →
      (∀ n, ((K n).prefixAt (Fin.last (K n).eventCount)).EventSlabsDerivative Ctime (Cg * R n)
        (Fin.last ((K n).prefixAt (Fin.last (K n).eventCount)).eventCount)) →
      ∀ {Cgrad : ℝ≥0}, C2g ≤ (Cgrad : ℝ) →
      0 ≤ C2g →
      Tendsto L atTop atTop →
      (∀ n, DifferentialGeometry.RicciFlow.LongTime.hasSmallParabolicCurvature (Kh n) (Tn n) (pT n) (r n)) →
      (∀ n, (aSeed n : ℝ) = (Tn n : ℝ) - r n ^ 2) →
      Tendsto (fun n => R n * r n ^ 2) atTop atTop →
      (∀ T : ℝ, 0 < T → ∀ᶠ n in atTop, (aSeed n : ℝ) ≤ σ n - T / R n) →
      ∀ {a₁ : ℝ}, 0 ≤ a₁ →
      (∀ n (τ' : Icc (0 : ℝ) (Kh n).horizon) (x : ((Kh n).stageAt τ').Carrier),
        Surgery.Topology.InFixedHamiltonIveyRegion ((Kh n).stageMetric ((Kh n).activeStage τ') τ') (a₁ + τ') x) →
      ∀ D T : ℝ, 0 < D → 0 < T → ∀ᶠ n in atTop,
      ∀ x ∈ riemannianBallOf ((Kh n).stageMetric ((Kh n).activeStage (σ n)) (σ n)) (y n)
          (D / Real.sqrt (R n)),
      ∀ (v : Icc (0 : ℝ) (Kh n).horizon) (hav : aSeed n ≤ v) (hvs : v ≤ σ n),
        (σ n : ℝ) - T / R n ≤ v →
        (Kh n).activeStage v = (Kh n).activeStage (σ n) →
      ∀ tr : Surgery.Topology.BackwardPointTrace (Kh n) ((Kh n).activeStage v) ((Kh n).activeStage (σ n))
          ((Kh n).activeStage_mono hvs) x,
        riemannianEDistOf ((Kh n).stageMetric ((Kh n).activeStage v) v)
            ((seedTrace n).point ((Kh n).activeStage v) ((Kh n).activeStage_mono hav)
              ((Kh n).activeStage_mono (hvs.trans (hsT n))))
            (tr.point ((Kh n).activeStage v) le_rfl ((Kh n).activeStage_mono hvs)) ≤
          riemannianEDistOf ((Kh n).stageMetric ((Kh n).activeStage (σ n)) (σ n))
              ((seedTrace n).point ((Kh n).activeStage (σ n)) ((Kh n).activeStage_mono (has n))
                ((Kh n).activeStage_mono (hsT n))) (y n) +
            ENNReal.ofReal (L n / Real.sqrt (R n)) := by
  intro Ctime phi hphi K t htl htK G hG D θcap qcan T₀ p δb records yG hcan hqcan hpar hscale hθcap
    hpinch hnot hT₀ hRt β hβ hβ2 Kh hKh σ y R hσ hyG hRn hR hRlim κ hκ ρnc hradii hkappa hdepthAF
    Tn aSeed haT hsT has pT seedTrace L r Cg εg C1g C2g Ctg hCg hεg hgood hslabSel Cgrad hC2
    hC20 hL hsmall hclock hRr hwin a₁ ha₁ hpin
  subst hKh
  have hRt' : Tendsto (fun n => R n * t n) atTop atTop := hRt.congr fun n => by rw [hRn n]
  have hCt : (0 : ℝ) < ((Ctime + Ctg + 1 : ℝ≥0) : ℝ) := by positivity
  have hCtg : (Ctg : ℝ) ≤ ((Ctime + Ctg + 1 : ℝ≥0) : ℝ) := by
    push_cast
    linarith [Ctime.coe_nonneg]
  exact hdistW_finalSlab_guarded hphi htl htK hG hcan hqcan hpar hscale hθcap hpinch hnot hT₀
    hRt hβ hβ2 (fun n => (K n).toHistory) rfl σ y R hσ hyG hRn hR hRlim hκ ρnc hradii hkappa
    hdepthAF Tn aSeed haT hsT has pT seedTrace L r hCg hεg hgood hslabSel hC2
    (hseedG_seq (β := β) K hgood hC20 htl htK hσ hR hRt' hwin hL hsmall hclock hRr ha₁
      hpin hCg hCt hCtg) hL hsmall hclock hRr hwin ha₁ hpin

end FinalChainPointAnchor

end DifferentialGeometry.RicciFlow.LongTime
