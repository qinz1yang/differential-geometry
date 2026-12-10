module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.PickedBallAnchorInputs

public section


set_option autoImplicit false

noncomputable section

open Set Function Filter
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open scoped Manifold NNReal Topology ContDiff ENNReal

namespace DifferentialGeometry.RicciFlow.LongTime
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

open DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood (SpatialCanonicalWitness)

section KappaTop

theorem exists_trace_of_eq (H : EventData.ObservedHistory.{u}) {a s : Fin (H.eventCount + 1)}
    (h : a ≤ s) (has : a = s) (x : (H.stage s).Carrier) :
    ∃ tr : Surgery.Topology.BackwardPointTrace H a s h x, HEq (tr.point a le_rfl h) x := by
  subst has
  exact ⟨Surgery.Topology.BackwardPointTrace.singleton H a x,
    heq_of_eq (Surgery.Topology.BackwardPointTrace.singleton H a x).endpoint_eq⟩

theorem kappa_sameStage_of_trace (H : EventData.ObservedHistory.{u}) {σ τ : Icc (0 : ℝ) H.horizon}
    (hτσ : τ ≤ σ) (hidx : H.activeStage τ = H.activeStage σ) (x : (H.stageAt σ).Carrier)
    (zz : (H.stageAt τ).Carrier) (hzz : HEq zz x) {κ ρnc b : ℝ} (hκ : 0 ≤ κ) (hb : 0 < b)
    (hbρ : b ≤ ρnc)
    (hK : ∀ tr : Surgery.Topology.BackwardPointTrace H (H.activeStage τ) (H.activeStage σ)
        (H.activeStage_mono hτσ) x,
      ∀ r'' : ℝ, 0 < r'' → r'' ≤ ρnc →
        H.isParabolicallyRmControlledBall τ
          (tr.point (H.activeStage τ) le_rfl (H.activeStage_mono hτσ)) r'' →
        ENNReal.ofReal (κ * r'' ^ 3) ≤
          DifferentialGeometry.Geometry.Measure.ballVolume (H.stageMetric (H.activeStage τ) τ)
            (tr.point (H.activeStage τ) le_rfl (H.activeStage_mono hτσ)) r'')
    (hball : H.isParabolicallyRmControlledBall τ zz b) :
    ENNReal.ofReal κ * ENNReal.ofReal b ^ 3 ≤
      riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel (H.stageAt τ).Carrier (H.stageMetric (H.activeStage τ) τ)
        (riemannianBallOf (H.stageMetric (H.activeStage τ) τ) zz b) := by
  obtain ⟨tr, htr⟩ := exists_trace_of_eq H (H.activeStage_mono hτσ) hidx x
  have he : zz = tr.point (H.activeStage τ) le_rfl (H.activeStage_mono hτσ) :=
    eq_of_heq (hzz.trans htr.symm)
  subst he
  have h := hK tr b hb hbρ hball
  rw [ENNReal.ofReal_mul hκ, ENNReal.ofReal_pow hb.le] at h
  exact h

theorem pickedBallKappa_top_of_hkappa (K : Surgery.Topology.RetainedCoreHistory.{u}) (j : Fin K.eventCount)
    (σ : Icc (0 : ℝ) K.toHistory.horizon) (hσ1 : K.time j.castSucc < σ)
    (hσ2 : (σ : ℝ) < K.time j.succ) (y : (K.toHistory.stageAt σ).Carrier)
    (yG : (K.stage j.castSucc).Carrier) (hyG : HEq y yG) {R κ ρnc D T β Rad : ℝ}
    (hR : R = (K.toHistory.event j).incoming.flow.scalar σ yG) (hRpos : 0 < R) (hκ : 0 ≤ κ)
    (hβT : β ≤ T) (hRadD : Rad ≤ D)
    (hK : ∀ x ∈ riemannianBallOf (K.toHistory.stageMetric (K.toHistory.activeStage σ) σ) y
          (D / Real.sqrt R),
      ∀ (v : Icc (0 : ℝ) K.toHistory.horizon) (hvt : v ≤ σ), (σ : ℝ) - T / R ≤ v →
      ∀ tr : Surgery.Topology.BackwardPointTrace K.toHistory (K.toHistory.activeStage v)
        (K.toHistory.activeStage σ) (K.toHistory.activeStage_mono hvt) x,
      ∀ r'' : ℝ, 0 < r'' → r'' ≤ ρnc →
        K.toHistory.isParabolicallyRmControlledBall v
          (tr.point (K.toHistory.activeStage v) le_rfl (K.toHistory.activeStage_mono hvt)) r'' →
        ENNReal.ofReal (κ * r'' ^ 3) ≤
          DifferentialGeometry.Geometry.Measure.ballVolume (K.toHistory.stageMetric (K.toHistory.activeStage v) v)
            (tr.point (K.toHistory.activeStage v) le_rfl (K.toHistory.activeStage_mono hvt)) r'') :
    PickedBallKappa β Rad ρnc κ K j σ yG := by
  subst hR
  intro τ hτ1 hτ2 hτ3 hτ4 z hz zz hzz b hb hbρ hball
  have hactσ := K.activeStage_eq_castSucc j σ hσ1 hσ2
  have hactτ := K.activeStage_eq_castSucc j τ hτ3 hτ4
  have hτσ : τ ≤ σ := hτ2
  have key : ∀ (k : Fin (K.eventCount + 1)) (hk : K.toHistory.activeStage σ = k)
      (y' z' : (K.toHistory.stage k).Carrier), HEq y y' →
      z' ∈ riemannianBallOf (K.toHistory.stageMetric k σ) y'
        (D / Real.sqrt ((K.toHistory.event j).incoming.flow.scalar σ yG)) →
      ∃ x : (K.toHistory.stageAt σ).Carrier, HEq x z' ∧
        x ∈ riemannianBallOf (K.toHistory.stageMetric (K.toHistory.activeStage σ) σ) y
          (D / Real.sqrt ((K.toHistory.event j).incoming.flow.scalar σ yG)) := by
    intro k hk
    subst hk
    intro y' z' hy hz'
    obtain rfl := eq_of_heq hy
    exact ⟨z', HEq.rfl, hz'⟩
  have hzD : z ∈ riemannianBallOf (K.toHistory.stageMetric j.castSucc σ) yG
      (D / Real.sqrt ((K.toHistory.event j).incoming.flow.scalar σ yG)) := by
    rw [EventData.ObservedHistory.stageMetric_castSucc_apply]
    exact riemannianBallOf_mono _ _ (div_le_div_of_nonneg_right hRadD (Real.sqrt_nonneg _)) hz
  obtain ⟨x, hxz, hxb⟩ := key j.castSucc hactσ yG z hyG hzD
  have hwin : (σ : ℝ) - T / (K.toHistory.event j).incoming.flow.scalar σ yG ≤ τ := by
    have := div_le_div_of_nonneg_right hβT hRpos.le
    linarith
  exact kappa_sameStage_of_trace K.toHistory hτσ (hactτ.trans hactσ.symm) x zz
    (hzz.trans hxz.symm) hκ hb hbρ (hK x hxb τ hτσ hwin) hball

theorem pickedBallKappa_top_seq_of_hkappa {K : ℕ → Surgery.Topology.RetainedCoreHistory.{u}}
    {j : ∀ n, Fin (K n).eventCount} {t : ℕ → ℝ}
    (hjt : ∀ n, (K n).time (j n).castSucc < t n) (htj : ∀ n, t n < (K n).time (j n).succ)
    {yG : ∀ n, ((K n).stage (j n).castSucc).Carrier}
    {σ : ∀ n, Icc (0 : ℝ) (K n).toHistory.horizon}
    {y : ∀ n, ((K n).toHistory.stageAt (σ n)).Carrier}
    {R : ℕ → ℝ} (hσ : ∀ n, (σ n : ℝ) = t n) (hyG : ∀ n, HEq (y n) (yG n))
    (hRn : ∀ n, R n = ((K n).toHistory.event (j n)).incoming.flow.scalar (t n) (yG n))
    (hRpos : ∀ n, 0 < R n) {κ β : ℝ} (hκ : 0 ≤ κ) {ρnc : ℕ → ℝ}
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
      PickedBallKappa β Rad (ρnc n) κ (K n) (j n) (t n) (yG n) := by
  intro Rad
  filter_upwards [hkappa (max Rad 1) (max β 1) (lt_max_of_lt_right one_pos)
    (lt_max_of_lt_right one_pos)] with n hn
  have h1 : (K n).time (j n).castSucc < σ n := by
    rw [hσ n]
    exact hjt n
  have h2 : ((σ n : ℝ)) < (K n).time (j n).succ := by
    rw [hσ n]
    exact htj n
  have hR' : R n = ((K n).toHistory.event (j n)).incoming.flow.scalar (σ n) (yG n) := by
    rw [hσ n]
    exact hRn n
  have h := pickedBallKappa_top_of_hkappa (K n) (j n) (σ n) h1 h2 (y n) (yG n) (hyG n) hR'
    (hRpos n) hκ (le_max_left β 1) (le_max_left Rad 1) hn
  rw [hσ n] at h
  exact h

theorem pickedBallGrad_of_gradientBound (K : Surgery.Topology.RetainedCoreHistory.{u}) (j : Fin K.eventCount)
    (v : ℝ) (w : (K.stage j.castSucc).Carrier) {β Rad qthr qg : ℝ} {Cgrad : ℝ≥0}
    (hqg : qg ≤ qthr) (hG : (K.toHistory.event j).incoming.GradientBoundBefore Cgrad qg v) :
    PickedBallGrad β Rad qthr Cgrad K j v w :=
  fun x _ v' hv' _ hq ξ => hG x v' hv' (lt_of_le_of_lt hqg hq) ξ

theorem topAnchorInputs_of_hgood_hkappa {β : ℝ} (hβ : β ≤ 1 / 2)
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
    (hslab : ∀ n, ((K n).prefixAt (j n).castSucc).EventSlabsDerivative Ctime (qcan n)
      (Fin.last ((K n).prefixAt (j n).castSucc).eventCount))
    (hderG : ∀ n, ((K n).toHistory.event (j n)).incoming.DerivativeBoundBefore (2 * Ctime)
      (2 * qcan n) (t n))
    (hqR : ∀ n, qcan n < ((K n).toHistory.event (j n)).incoming.flow.scalar (t n) (yG n))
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
    (hL : Tendsto L atTop atTop) (hε : ε ≤ Surgery.Topology.coneAccuracy) {κ : ℝ} (hκ : 0 < κ) {Cgrad : ℝ≥0}
    {ρnc : ℕ → ℝ} (hradii : Tendsto (fun n => ρnc n * Real.sqrt (R n)) atTop atTop)
    {qg : ℕ → ℝ} (hqg : ∀ n, qg n ≤ Cg * R n)
    (hgradG : ∀ n,
      ((K n).toHistory.event (j n)).incoming.GradientBoundBefore Cgrad (qg n) (t n))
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
    TopAnchorInputs β (fun n => (K n).prefixAt (j n).castSucc)
      (fun n => (K n).prefixAt_time_last _) (fun n => (K n).time (j n).succ)
      (fun n => ((K n).toHistory.event (j n)).incoming) (fun n => (K n).event_initial (j n)) t
      yG := by
  have hRpos : ∀ n, 0 < R n := fun n => by
    rw [hRn n]
    exact (lt_of_lt_of_le (by positivity) (hqcan n)).trans (hqR n)
  exact topAnchorInputs_of_pickedBallData hβ hjt htj hcan hqcan hpar hscale hθcap hphi hpinch hslab
    hderG hqR hnot hT₀ hRt hCg hgood hσ hyG hRn hL hε hκ hradii
    (fun _ => Eventually.of_forall fun n =>
      pickedBallGrad_of_gradientBound (K n) (j n) (t n) (yG n) (hqg n) (hgradG n))
    (pickedBallKappa_top_seq_of_hkappa hjt htj hσ hyG hRn hRpos hκ.le hkappa)

theorem hdistW_eventSlab_of_hgood :
      ∀ {Ctime : ℝ≥0} {phi : ℝ → ℝ},
      {ε : ℝ} → (hε : 0 < ε) → (hεX : ε ≤ Surgery.Topology.crossingWindowNeckAccuracy.{u}) →
      (hεN : ε ≤ Surgery.Topology.crossingNeckAccuracy.{u}) →
      (hphi : DifferentialGeometry.Analysis.AdmissiblePinchingFunction phi) →
      {K : ℕ → Surgery.Topology.RetainedCoreHistory.{u}} → {j : ∀ n, Fin (K n).eventCount} → {t : ℕ → ℝ} →
      (hjt : ∀ n, (K n).time (j n).castSucc < t n) → (htj : ∀ n, t n < (K n).time (j n).succ) →
      {D θcap qcan T₀ : ℕ → ℝ} → {p pF : ℕ → Surgery.Topology.CutoffParameters} → {δb : ℕ → ℝ} →
      {records : ∀ n (i : Fin ((K n).prefixAt (j n).castSucc).eventCount),
        T₀ n ≤ ((K n).prefixAt (j n).castSucc).time i.succ →
        Surgery.Topology.GeometricCutoffRecord ((K n).prefixAt (j n).castSucc).toHistory i (p n)} →
      (recordsF : ∀ n i, Surgery.Topology.GeometricCutoffRecord ((K n).prefixAt (j n).castSucc).toHistory i (pF n)) →
      {yG : ∀ n, ((K n).stage (j n).castSucc).Carrier} →
      {a₀ : ℝ} → (ha₀ : 0 < a₀) →
      (hHI : ∀ n x,
        Surgery.Topology.InFixedHamiltonIveyRegion (((K n).prefixAt (j n).castSucc).initialMetric 0) a₀ x ∧
        -3 / a₀ ≤ metricScalarAt (((K n).prefixAt (j n).castSucc).initialMetric 0) x) →
      (hcan : ∀ n i hi b, ((records n i hi).static b).hasCanonicalWindow) →
      (hδF : ∀ n (i : Fin ((K n).prefixAt (j n).castSucc).eventCount),
        T₀ n ≤ ((K n).prefixAt (j n).castSucc).time i.succ →
        (pF n).delta (((K n).prefixAt (j n).castSucc).time i.succ) ≤ δb n) →
      (hqcan : ∀ n : ℕ, (n : ℝ) + 1 ≤ qcan n) →
      (hpar : ∀ n : ℕ, (p n).modelAccuracy ≤ 1 / ((n : ℝ) + 1) ∧ (n : ℝ) + 1 ≤ D n ∧
        D n ≤ (p n).modelRadius ∧ n + 2 ≤ (p n).modelOrder ∧ δb n ≤ 1 / ((n : ℝ) + 1)) →
      (hscale : ∀ (n : ℕ) i hi b,
        ((n : ℝ) + 1) * qcan n ≤ ((records n i hi).static b).neck.scale) →
      (hθcap : ∀ n : ℕ, 1 - 1 / ((n : ℝ) + 2) ≤ θcap n) →
      (hpinch : ∀ n, ((K n).prefixAt (j n).castSucc).EventSlabsPinched phi ∧
        Perelman.PhiAlmostNonnegative ((K n).toHistory.event (j n)).incoming.flow
          (Ico ((K n).time (j n).castSucc) ((K n).time (j n).succ)) phi) →
      (hslab : ∀ n, ((K n).prefixAt (j n).castSucc).EventSlabsDerivative Ctime (qcan n)
        (Fin.last ((K n).prefixAt (j n).castSucc).eventCount)) →
      (hderG : ∀ n, ((K n).toHistory.event (j n)).incoming.DerivativeBoundBefore (2 * Ctime)
        (2 * qcan n) (t n)) →
      (hqR : ∀ n, qcan n < ((K n).toHistory.event (j n)).incoming.flow.scalar (t n) (yG n)) →
      (hnot : ∀ n, ¬ ∃ (i : Fin ((K n).prefixAt (j n).castSucc).eventCount)
        (hi : T₀ n ≤ ((K n).prefixAt (j n).castSucc).time i.succ)
        (hl : i.succ ≤ Fin.last ((K n).prefixAt (j n).castSucc).eventCount)
        (A : Surgery.Topology.BackwardPointTrace ((K n).prefixAt (j n).castSucc).toHistory i.succ
          (Fin.last ((K n).prefixAt (j n).castSucc).eventCount) hl (yG n))
        (b : (((K n).prefixAt (j n).castSucc).toHistory.event i).RetainedBoundaryIndex)
        (x : DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow (p n).modelRadius),
        A.point i.succ le_rfl hl = ((records n i hi).static b).window x ∧ ‖x.val‖ < D n + 1 ∧
          t n - ((K n).prefixAt (j n).castSucc).time i.succ ≤
            θcap n * (((records n i hi).static b).neck.scale)⁻¹) →
      (hT₀ : ∀ B : ℝ, ∀ᶠ n in atTop, T₀ n ≤
        t n - B / ((K n).toHistory.event (j n)).incoming.flow.scalar (t n) (yG n)) →
      (hRt : Tendsto (fun n => ((K n).toHistory.event (j n)).incoming.flow.scalar (t n) (yG n) *
        t n) atTop atTop) →
      {β : ℝ} → (hβ : 0 < β) →
      (hβ2 : β ≤ 1 / 2) →
      (Kh : ℕ → EventData.ObservedHistory.{u}) → (hKh : Kh = fun n => (K n).toHistory) →
      (σ : ∀ n, Icc (0 : ℝ) (Kh n).horizon) → (y : ∀ n, ((Kh n).stageAt (σ n)).Carrier) →
      (R : ℕ → ℝ) → (hσ : ∀ n, (σ n : ℝ) = t n) → (hyG : ∀ n, HEq (y n) (yG n)) →
      (hRn : ∀ n, R n = ((K n).toHistory.event (j n)).incoming.flow.scalar (t n) (yG n)) →
      {r₀ w : ℝ} → (hr₀ : 0 < r₀) → (hw : 0 < w) →
      (hseed : ∀ᶠ n in atTop,
        ENNReal.ofReal (w * (r₀ / Real.sqrt (R n)) ^ 3) ≤
          Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel ((Kh n).stageAt (σ n)).Carrier
            ((Kh n).stageMetric ((Kh n).activeStage (σ n)) (σ n))
            (riemannianBallOf ((Kh n).stageMetric ((Kh n).activeStage (σ n)) (σ n)) (y n)
              (r₀ / Real.sqrt (R n)))) →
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
      {C1s C2s Cs : ℝ} → {qs : ℕ → ℝ} → (hqs : ∀ n, qs n ≤ Cs * R n) →
      (hwitC : ∀ φ : ℕ → ℕ, StrictMono φ → ∀ D T Kc : ℝ, 0 < D → 0 < T → 0 ≤ Kc →
        (∀ᶠ n in map φ atTop, (Kh n).isTracedRegion (σ n) (y n) (2 * D / Real.sqrt (R n))
          (T / R n) (Kc * R n)) → ∀ᶠ n in map φ atTop,
        ∀ x ∈ riemannianBallOf ((Kh n).stageMetric ((Kh n).activeStage (σ n)) (σ n)) (y n)
            (D / Real.sqrt (R n)),
        ∀ (v : Icc (0 : ℝ) (Kh n).horizon) (hvt : v ≤ σ n), (σ n : ℝ) - T / R n ≤ v →
        (v : ℝ) < σ n → (Kh n).time ((Kh n).activeStage v) < v →
        ∀ tr : Surgery.Topology.BackwardPointTrace (Kh n) ((Kh n).activeStage v) ((Kh n).activeStage (σ n))
          ((Kh n).activeStage_mono hvt) x,
          qs n < metricScalarAt ((Kh n).stageMetric ((Kh n).activeStage v) v)
            (tr.point ((Kh n).activeStage v) le_rfl ((Kh n).activeStage_mono hvt)) →
          ∃ Wt : SpatialCanonicalWitness ((Kh n).stageMetric ((Kh n).activeStage v) v) ε C1s C2s
              (tr.point ((Kh n).activeStage v) le_rfl ((Kh n).activeStage_mono hvt)),
            Wt.capTubeHasNeckChart ε) →
      (hbcadC : ∀ A Dd : ℝ, 0 < A → 0 < Dd → ∃ C : ℝ, ∀ φ : ℕ → ℕ, StrictMono φ →
        ∀ σ' : ℝ, σ' < 0 → ∀ Dw : ℝ, 0 < Dw → ∀ T Kc : ℝ, -σ' < T → 0 ≤ Kc →
        (∀ᶠ n in map φ atTop, (Kh n).isTracedRegion (σ n) (y n) (2 * Dw / Real.sqrt (R n))
          (T / R n) (Kc * R n)) →
        ∀ᶠ n in map φ atTop,
        ∀ x₁ ∈ riemannianBallOf ((Kh n).stageMetric ((Kh n).activeStage (σ n)) (σ n)) (y n)
            (Dw / Real.sqrt (R n)),
        ∀ x₂ ∈ riemannianBallOf ((Kh n).stageMetric ((Kh n).activeStage (σ n)) (σ n)) (y n)
            (Dw / Real.sqrt (R n)),
        ∀ (v : Icc (0 : ℝ) (Kh n).horizon) (hvt : v ≤ σ n), (v : ℝ) = σ n + σ' / R n →
        ∀ (tr₁ : Surgery.Topology.BackwardPointTrace (Kh n) ((Kh n).activeStage v) ((Kh n).activeStage (σ n))
            ((Kh n).activeStage_mono hvt) x₁)
          (tr₂ : Surgery.Topology.BackwardPointTrace (Kh n) ((Kh n).activeStage v) ((Kh n).activeStage (σ n))
            ((Kh n).activeStage_mono hvt) x₂),
          metricScalarAt ((Kh n).stageMetric ((Kh n).activeStage v) v)
              (tr₁.point ((Kh n).activeStage v) le_rfl ((Kh n).activeStage_mono hvt)) ≤ A * R n →
          riemannianEDistOf ((Kh n).stageMetric ((Kh n).activeStage v) v)
              (tr₁.point ((Kh n).activeStage v) le_rfl ((Kh n).activeStage_mono hvt))
              (tr₂.point ((Kh n).activeStage v) le_rfl ((Kh n).activeStage_mono hvt)) <
            ENNReal.ofReal (Dd / Real.sqrt (R n)) →
          metricScalarAt ((Kh n).stageMetric ((Kh n).activeStage v) v)
              (tr₂.point ((Kh n).activeStage v) le_rfl ((Kh n).activeStage_mono hvt)) ≤ C * R n) →
      ∀ (Tn aSeed : ∀ n, Icc (0 : ℝ) (Kh n).horizon) (haT : ∀ n, aSeed n ≤ Tn n)
        (hsT : ∀ n, σ n ≤ Tn n) (has : ∀ n, aSeed n ≤ σ n)
        (pT : ∀ n, ((Kh n).stageAt (Tn n)).Carrier)
        (seedTrace : ∀ n, Surgery.Topology.BackwardPointTrace (Kh n) ((Kh n).activeStage (aSeed n))
          ((Kh n).activeStage (Tn n)) ((Kh n).activeStage_mono (haT n)) (pT n))
      (L : ℕ → ℝ) (r : ℕ → ℝ),
      ∀ {Cg εg C1g C2g : ℝ} {Ctg : ℝ≥0}, 0 < Cg → εg ≤ Surgery.Topology.coneAccuracy →
      EventData.ObservedHistory.HgoodCg Cg Kh Tn aSeed σ haT hsT has pT seedTrace y R L εg C1g C2g
        Ctg →
      ∀ {qg : ℕ → ℝ} {Cgrad : ℝ≥0}, (∀ n, qg n ≤ Cg * R n) →
      (∀ n, ((K n).toHistory.event (j n)).incoming.GradientBoundBefore Cgrad (qg n) (t n)) →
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
  intro Ctime phi ε hε hεX hεN hphi K j t hjt htj D θcap qcan T₀ p pF δb records recordsF yG a₀ ha₀
    hHI hcan hδF hqcan hpar hscale hθcap hpinch hslab hderG hqR hnot hT₀ hRt β hβ hβ2 Kh hKh σ y R
    hσ hyG hRn r₀ w hr₀ hw hseed κ hκ ρnc hradii hkappa C1s C2s Cs qs hqs hwitC hbcadC Tn aSeed haT
    hsT has pT seedTrace L r Cg εg C1g C2g Ctg hCg hεg hgood qg Cgrad hqg hgradG hL hsmall hclock
    hRr hwin a₁ ha₁ hpin
  subst hKh
  have hin := topAnchorInputs_of_hgood_hkappa hβ2 hjt htj hcan hqcan hpar hscale hθcap hphi
    hpinch hslab hderG hqR hnot hT₀ hRt hCg hgood hσ hyG hRn hL hεg hκ hradii hqg hgradG hkappa
  exact hscalW_eventSlab_to_hdistW hε hεX hεN hphi hjt htj recordsF ha₀ hHI hcan hδF hqcan
    hpar hscale hθcap hpinch hslab hderG hqR hnot hT₀ hRt hβ hin (fun n => (K n).toHistory) rfl σ y
    R hσ hyG hRn hr₀ hw hseed hκ ρnc hradii hkappa hqs hwitC hbcadC Tn aSeed haT hsT has pT
    seedTrace L r hL hsmall hclock hRr hwin ha₁ hpin

end KappaTop

end DifferentialGeometry.RicciFlow.LongTime
