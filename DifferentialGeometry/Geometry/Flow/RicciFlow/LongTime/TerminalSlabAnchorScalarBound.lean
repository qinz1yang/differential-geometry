module

public import DifferentialGeometry.Analysis.Estimates.ScaleArithmetic
public import DifferentialGeometry.Analysis.Estimates.FilterBounds
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.AnchorScalarBound
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.CutoffDataRescaling
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.LocalizedCapWindowAbsence
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.TerminalRadiusSeparatedIncomingSlabScalarComparison

public section
section

set_option autoImplicit false

noncomputable section

open Set Filter Function
open scoped NNReal Topology

namespace DifferentialGeometry.RicciFlow.LongTime
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

theorem prefixDt {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {q : Surgery.Topology.CutoffParameters} {C : ℝ≥0}
    (hTD : DifferentialGeometry.RicciFlow.LongTime.TimeDerivativeSupply F q.neckRadius C)
    (hanti : AntitoneOn q.neckRadius (Ici 0)) (m : ℕ)
    (h0 : (F.tower.history m).time (Fin.last (F.tower.history m).eventCount) <
      (F.tower.history m).horizon) {t : ℝ}
    (htl : (F.tower.history m).time (Fin.last (F.tower.history m).eventCount) < t)
    (htK : t < (F.tower.history m).horizon) :
    (F.tower.history m).EventSlabsDerivative C ((q.neckRadius t ^ 2)⁻¹)
        (Fin.last (F.tower.history m).eventCount) ∧
      (((F.tower.history m).finalSlab h0).restrictIncoming le_rfl h0 le_rfl).DerivativeBoundBefore
        C ((q.neckRadius t ^ 2)⁻¹) t := by
  constructor
  · intro j' hj' y v hv hR
    have hle : j'.succ ≤ Fin.last (F.tower.history m).eventCount :=
      Fin.castSucc_lt_iff_succ_le.mp hj'
    have hv0 : 0 ≤ v :=
      ((F.tower.history m).toHistory.time_nonneg j'.castSucc).trans hv.1.le
    have hvt : v ≤ t :=
      (hv.2.le.trans ((F.tower.history m).time_strictMono.monotone hle)).trans htl.le
    exact hTD.1 m j' y v hv ((inv_sq_neckRadius_le hanti hv0 hvt).trans_lt hR)
  · intro y v hv hR
    have hv0 : 0 ≤ v :=
      ((F.tower.history m).toHistory.time_nonneg (Fin.last _)).trans hv.1.le
    exact hTD.2 m h0 y v ⟨hv.1, hv.2.trans htK⟩
      ((inv_sq_neckRadius_le hanti hv0 hv.2.le).trans_lt hR)

theorem rescaled_eventSlabsDerivative_and_terminalSlab_derivativeBound {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {q : Surgery.Topology.CutoffParameters} {Ctime : ℝ≥0}
    (hTD : DifferentialGeometry.RicciFlow.LongTime.TimeDerivativeSupply F q.neckRadius Ctime)
    (hanti : AntitoneOn q.neckRadius (Ici 0)) (ind : ℕ → ℕ) {c : ℕ → ℝ} (hc : ∀ n, 0 < c n)
    {t : ℕ → ℝ}
    (hfin : ∀ n, ((F.tower.history (ind n)).rescale (c n) (hc n)).time
      (Fin.last ((F.tower.history (ind n)).rescale (c n) (hc n)).eventCount) <
      ((F.tower.history (ind n)).rescale (c n) (hc n)).horizon)
    (htl : ∀ n, ((F.tower.history (ind n)).rescale (c n) (hc n)).time
      (Fin.last ((F.tower.history (ind n)).rescale (c n) (hc n)).eventCount) < t n)
    (htK : ∀ n, t n < ((F.tower.history (ind n)).rescale (c n) (hc n)).horizon)
    (Tn : ℕ → ℝ) (htT : ∀ n, t n ≤ Tn n) :
    (∀ n, ((F.tower.history (ind n)).rescale (c n) (hc n)).EventSlabsDerivative Ctime
        (max ((n : ℝ) + 1) ((q.rescale (c n) (hc n)).neckRadius (Tn n) ^ 2)⁻¹)
        (Fin.last ((F.tower.history (ind n)).rescale (c n) (hc n)).eventCount)) ∧
    (∀ n, ((((F.tower.history (ind n)).rescale (c n) (hc n)).finalSlab
        (hfin n)).restrictIncoming le_rfl (hfin n) le_rfl).DerivativeBoundBefore Ctime
        (max ((n : ℝ) + 1) ((q.rescale (c n) (hc n)).neckRadius (Tn n) ^ 2)⁻¹) (t n)) := by
  have hctl : ∀ n, (F.tower.history (ind n)).time (Fin.last (F.tower.history (ind n)).eventCount) <
      c n * t n := fun n => by
    have h := htl n
    change (F.tower.history (ind n)).time (Fin.last (F.tower.history (ind n)).eventCount) / c n <
      t n at h
    rwa [div_lt_iff₀ (hc n), mul_comm] at h
  have hctK : ∀ n, c n * t n < (F.tower.history (ind n)).horizon := fun n => by
    have h := htK n
    change t n < (F.tower.history (ind n)).horizon / c n at h
    rwa [lt_div_iff₀ (hc n), mul_comm] at h
  have h0 : ∀ n, (F.tower.history (ind n)).time (Fin.last (F.tower.history (ind n)).eventCount) <
      (F.tower.history (ind n)).horizon := fun n => (hctl n).trans (hctK n)
  have hle : ∀ n, c n * (q.neckRadius (c n * t n) ^ 2)⁻¹ ≤
      max ((n : ℝ) + 1) ((q.rescale (c n) (hc n)).neckRadius (Tn n) ^ 2)⁻¹ := fun n => by
    have ht0 : 0 ≤ t n := by
      have := (hctl n).trans_le' ((F.tower.history (ind n)).toHistory.time_nonneg
        (Fin.last _))
      by_contra hneg
      push Not at hneg
      nlinarith [hc n, this]
    have heq : ((q.rescale (c n) (hc n)).neckRadius (Tn n) ^ 2)⁻¹ =
        c n * (q.neckRadius (c n * Tn n) ^ 2)⁻¹ := by
      change ((q.neckRadius (c n * Tn n) / Real.sqrt (c n)) ^ 2)⁻¹ = _
      rw [div_pow, Real.sq_sqrt (hc n).le, inv_div, div_eq_mul_inv]
    rw [heq]
    refine le_trans ?_ (le_max_right _ _)
    exact mul_le_mul_of_nonneg_left (inv_sq_neckRadius_le hanti
      (mul_nonneg (hc n).le ht0) (mul_le_mul_of_nonneg_left (htT n) (hc n).le)) (hc n).le
  refine ⟨fun n e he => ?_, fun n => ?_⟩
  · obtain ⟨h1, -⟩ := prefixDt hTD hanti (ind n) (h0 n) (hctl n) (hctK n)
    exact DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.IncomingSlab.derivativeBoundBefore_of_threshold_le _ (hle n)
      (((F.tower.history (ind n)).eventSlabsDerivative_rescale (hc n) h1) e he)
  · obtain ⟨-, h2⟩ := prefixDt hTD hanti (ind n) (h0 n) (hctl n) (hctK n)
    have h := (((F.tower.history (ind n)).finalSlab (h0 n)).restrictIncoming le_rfl (h0 n)
      le_rfl).derivativeBoundBefore_rescale (hc n) h2
    rw [mul_div_cancel_left₀ _ (hc n).ne'] at h
    exact DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.IncomingSlab.derivativeBoundBefore_of_threshold_le _ (hle n) h

end DifferentialGeometry.RicciFlow.LongTime
end
end


set_option autoImplicit false

noncomputable section

open Set Filter Function
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open scoped Manifold NNReal Topology ContDiff ENNReal

namespace DifferentialGeometry.RicciFlow.LongTime
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

theorem _root_.DifferentialGeometry.RicciFlow.Surgery.Topology.RetainedCoreHistory.mem_ball_rev (K : Surgery.Topology.RetainedCoreHistory.{u})
    (hfin : K.time (Fin.last K.eventCount) < K.horizon)
    (G : (K.stage (Fin.last K.eventCount)).IncomingSlab (K.time (Fin.last K.eventCount)) K.horizon)
    (hG : G = (K.finalSlab hfin).restrictIncoming le_rfl hfin le_rfl)
    {m : Fin (K.eventCount + 1)} (hm : Fin.last K.eventCount = m) (v r : ℝ)
    (z yG : (K.stage (Fin.last K.eventCount)).Carrier) (x y : (K.stage m).Carrier) (hx : HEq x z)
    (hy : HEq y yG) (h : x ∈ riemannianBallOf (K.toHistory.stageMetric m v) y r) :
    z ∈ riemannianBallOf (G.flow.metric v) yG r := by
  subst hG
  subst hm
  obtain rfl := eq_of_heq hx
  obtain rfl := eq_of_heq hy
  rw [EventData.ObservedHistory.stageMetric_last_of_lt (H := K.toHistory) (h := hfin)] at h
  exact h

theorem _root_.DifferentialGeometry.RicciFlow.EventData.ObservedHistory.eventual_scalar_bound_of_terminal_slab_bound {K : ℕ → Surgery.Topology.RetainedCoreHistory.{u}}
    {t : ℕ → ℝ} (htl : ∀ n, (K n).time (Fin.last (K n).eventCount) < t n)
    (htK : ∀ n, t n < (K n).horizon)
    (G : ∀ n, ((K n).stage (Fin.last (K n).eventCount)).IncomingSlab
      ((K n).time (Fin.last (K n).eventCount)) (K n).horizon)
    (hG : ∀ n, G n = ((K n).finalSlab ((htl n).trans (htK n))).restrictIncoming le_rfl
      ((htl n).trans (htK n)) le_rfl)
    (σ : ∀ n, Icc (0 : ℝ) (K n).toHistory.horizon) (hσ : ∀ n, (σ n : ℝ) = t n)
    (y : ∀ n, ((K n).toHistory.stageAt (σ n)).Carrier)
    (yG : ∀ n, ((K n).stage (Fin.last (K n).eventCount)).Carrier) (hyG : ∀ n, HEq (y n) (yG n))
    (R : ℕ → ℝ) (hRn : ∀ n, R n = (G n).flow.scalar (t n) (yG n))
    (hK : ∀ A : ℝ, 0 < A → ∃ Q : ℝ, 2 ≤ Q ∧ ∀ᶠ n in atTop,
      ∀ z ∈ riemannianBallOf ((G n).flow.metric (t n)) (yG n)
          (A / Real.sqrt ((G n).flow.scalar (t n) (yG n))),
        (G n).flow.scalar (t n) z ≤ Q * (G n).flow.scalar (t n) (yG n)) :
    ∀ A : ℝ, 0 < A → ∃ Q : ℝ, 2 ≤ Q ∧ ∀ᶠ n in atTop,
      ∀ z ∈ riemannianBallOf ((K n).toHistory.stageMetric ((K n).toHistory.activeStage (σ n))
          (σ n)) (y n) (A / Real.sqrt (R n)),
        metricScalarAt ((K n).toHistory.stageMetric ((K n).toHistory.activeStage (σ n)) (σ n)) z ≤
          Q * R n := by
  intro A hA
  obtain ⟨Q, hQ, hev⟩ := hK A hA
  refine ⟨Q, hQ, hev.mono fun n hn z hz => ?_⟩
  have hfin : (K n).time (Fin.last (K n).eventCount) < (K n).horizon := (htl n).trans (htK n)
  have hact : (K n).toHistory.activeStage (σ n) = Fin.last (K n).eventCount :=
    (K n).toHistory.activeStage_eq_last_of_time_last_le (σ n) (by rw [hσ n]; exact (htl n).le)
  let z' : ((K n).stage (Fin.last (K n).eventCount)).Carrier :=
    cast (congrArg (fun m => ((K n).stage m).Carrier) hact) z
  have hzz : HEq z z' := (cast_heq _ _).symm
  have hmem := (K n).mem_ball_rev hfin (G n) (hG n) hact.symm (σ n) _ z' (yG n) z (y n)
    hzz (hyG n) hz
  rw [hσ n] at hmem
  have h1 := hn z' (by rw [← hRn n]; exact hmem)
  have h2 := (K n).scalar hfin (G n) (hG n) hact.symm (σ n) z' z hzz
  rw [h2, hσ n, hRn n]
  exact h1

theorem eventual_scalar_bound_of_canonical_cutoff_records_at_last_event {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {q : Surgery.Topology.CutoffParameters} {ε C1 C2 : ℝ} {Ctime : ℝ≥0}
    (hεcone : ε ≤ Surgery.Topology.coneAccuracy) (hC2 : 0 ≤ C2)
    (hanti : AntitoneOn q.neckRadius (Ici 0))
    (hder : DifferentialGeometry.RicciFlow.LongTime.TimeDerivativeSupply F q.neckRadius Ctime)
    (T₀o : ℕ → ℝ)
    (hsupA : ∀ Aseed : ℝ, 1 < Aseed → ∃ κ : ℝ, 0 < κ ∧ ∃ Tf : ℝ,
      ∀ (ind : ℕ → ℕ) (c : ℕ → ℝ) (hc : ∀ k, 0 < c k) (k : ℕ),
        PickedBallKappaSeed.KappaSeedWindowFwd
          (fun w => q.neckRadius (4 * (c k * w) / 3) / Real.sqrt (c k)) (Aseed + 7) κ
          (Tf / c k) ((F.tower.history (ind k)).rescale (c k) (hc k)).toHistory)
    {phi : ℝ → ℝ} (hphi : DifferentialGeometry.Analysis.AdmissiblePinchingFunction phi) {θ₀ : ℝ} (hθ₀ : 0 < θ₀)
    {pF : Surgery.Topology.CutoffParameters}
    (records : ∀ n (e : Fin (F.tower.history n).eventCount),
      Surgery.Topology.GeometricCutoffRecord (F.tower.history n).toHistory e pF)
    {A : ℝ} (hA : 1 < A) (ind : ℕ → ℕ) :
    let Ho : ℕ → Surgery.Topology.RetainedCoreHistory.{u} := fun k => F.tower.history (ind k)
    ∀ (Tno : ∀ k, Icc (0 : ℝ) (Ho k).toHistory.horizon)
      (pTo : ∀ k, ((Ho k).toHistory.stageAt (Tno k)).Carrier) (r : ℕ → ℝ)
      (hr : ∀ k, 0 < r k), (∀ k : ℕ, (k : ℝ) + 1 ≤ (Tno k : ℝ)) →
      (∀ k, 2 * r k ^ (2 : ℕ) < (Tno k : ℝ)) →
      (∀ k, DifferentialGeometry.RicciFlow.LongTime.hasSmallParabolicCurvature (Ho k).toHistory (Tno k) (pTo k) (r k)) →
      (∀ k, ENNReal.ofReal (A⁻¹ * r k ^ 3) ≤ DifferentialGeometry.Geometry.Measure.ballVolume ((Ho k).toHistory.stageMetric
        ((Ho k).toHistory.activeStage (Tno k)) (Tno k)) (pTo k) (r k)) →
    let c : ℕ → ℝ := fun k => r k ^ (2 : ℕ)
    let K : ℕ → Surgery.Topology.RetainedCoreHistory.{u} := fun k => (Ho k).rescale (c k) (pow_pos (hr k) 2)
    let Kh : ℕ → EventData.ObservedHistory.{u} := fun k => (K k).toHistory
    let Tn : ∀ k, Icc (0 : ℝ) (Kh k).horizon := fun k =>
      (Ho k).rescaleTime (pow_pos (hr k) 2) (Tno k)
    let pT : ∀ k, ((Kh k).stageAt (Tn k)).Carrier := fun k =>
      (Ho k).castRescale (pow_pos (hr k) 2) (Tno k) (pTo k)
    ∀ (aSeed : ∀ k, Icc (0 : ℝ) (Kh k).horizon) (haT : ∀ k, aSeed k ≤ Tn k),
      (∀ k, (aSeed k : ℝ) = (Tn k : ℝ) - (1 : ℝ) ^ (2 : ℕ)) → (∀ k, 1 ≤ (aSeed k : ℝ)) →
      (∀ k, DifferentialGeometry.RicciFlow.LongTime.hasSmallParabolicCurvature (Kh k) (Tn k) (pT k) 1) →
      (∀ k, T₀o k ≤ c k * (aSeed k : ℝ)) →
    ∀ (seedTrace : ∀ k, Surgery.Topology.BackwardPointTrace (Kh k) ((Kh k).activeStage (aSeed k))
        ((Kh k).activeStage (Tn k)) ((Kh k).activeStage_mono (haT k)) (pT k))
      (σ : ∀ k, Icc (0 : ℝ) (Kh k).horizon) (y : ∀ k, ((Kh k).stageAt (σ k)).Carrier)
      (R : ℕ → ℝ) (hsT : ∀ k, σ k ≤ Tn k) (has : ∀ k, aSeed k ≤ σ k) (L : ℕ → ℝ),
      (∀ k, R k =
        metricScalarAt ((Kh k).stageMetric ((Kh k).activeStage (σ k)) (σ k)) (y k)) →
      (∀ k, 0 < R k) → (∀ k : ℕ, (k : ℝ) + 1 ≤ R k) →
      Tendsto L atTop atTop →
      (∀ k, ∀ (v : Icc (0 : ℝ) (Kh k).horizon) (hav : aSeed k ≤ v) (hvs : v ≤ σ k),
        (σ k : ℝ) - L k ^ (2 : ℕ) / R k ≤ (v : ℝ) →
        ∀ z : ((Kh k).stageAt v).Carrier,
          riemannianEDistOf ((Kh k).stageMetric ((Kh k).activeStage v) v)
              ((seedTrace k).point ((Kh k).activeStage v) ((Kh k).activeStage_mono hav)
                ((Kh k).activeStage_mono (hvs.trans (hsT k)))) z ≤
            riemannianEDistOf ((Kh k).stageMetric ((Kh k).activeStage (σ k)) (σ k))
                ((seedTrace k).point ((Kh k).activeStage (σ k))
                  ((Kh k).activeStage_mono (has k)) ((Kh k).activeStage_mono (hsT k))) (y k) +
              ENNReal.ofReal (L k / Real.sqrt (R k)) →
          4 * R k ≤ metricScalarAt ((Kh k).stageMetric ((Kh k).activeStage v) v) z →
          (Kh k).HasSpatialCanonicalTimeControl ε C1 C2 Ctime v z) →
      (∀ T : ℝ, 0 < T → ∀ᶠ k in atTop, (aSeed k : ℝ) ≤ σ k - T / R k) →
      (∀ T : ℝ, 0 < T → ∀ᶠ k in atTop, (Tn k : ℝ) - (1 : ℝ) ^ (2 : ℕ) / 2 ≤ (σ k : ℝ) - T / R k) →
      (∀ k, R k ≤ ((q.rescale (c k) (pow_pos (hr k) 2)).neckRadius (Tn k) ^ (2 : ℕ))⁻¹) →
      (∀ k, y k ∈ riemannianBallOf ((Kh k).stageMetric ((Kh k).activeStage (σ k)) (σ k))
        ((seedTrace k).point ((Kh k).activeStage (σ k)) ((Kh k).activeStage_mono (has k))
          ((Kh k).activeStage_mono (hsT k))) ((A + 1) * 1)) →
      (∀ᶠ k in atTop,
        riemannianEDistOf ((Kh k).stageMetric ((Kh k).activeStage (σ k)) (σ k))
            ((seedTrace k).point ((Kh k).activeStage (σ k)) ((Kh k).activeStage_mono (has k))
              ((Kh k).activeStage_mono (hsT k))) (y k) +
          ENNReal.ofReal ((L k + 1) / Real.sqrt (R k)) ≤ ENNReal.ofReal ((A + 3) * 1)) →
    ∀ (p : ℕ → Surgery.Topology.CutoffParameters)
      (recordsK : ∀ k (i : Fin (K k).eventCount),
        (Tn k : ℝ) - (1 : ℝ) ^ (2 : ℕ) / 2 ≤ (K k).time i.succ →
        Surgery.Topology.GeometricCutoffRecord (K k).toHistory i (p k))
      (_hcanK : ∀ k i hi b, ((recordsK k i hi).static b).hasCanonicalWindow)
      (_hacc : ∀ᶠ k : ℕ in atTop, (p k).modelAccuracy ≤ 1 / ((k : ℝ) + 1))
      (_hrad : ∀ᶠ k : ℕ in atTop, (k : ℝ) + 1 ≤ (p k).modelRadius)
      (_hord : ∀ᶠ k : ℕ in atTop, k + 2 ≤ (p k).modelOrder)
    (_hpinchK0 : ∀ n (i : Fin (K n).eventCount), Perelman.PhiAlmostNonnegative
      ((K n).toHistory.event i).incoming.flow
      (Ico ((K n).time i.castSucc) ((K n).time i.succ) ∩
        Ici ((Tn n : ℝ) - (1 : ℝ) ^ (2 : ℕ) / 2)) phi)
      (htl : ∀ k, (K k).time (Fin.last (K k).eventCount) < (σ k : ℝ))
      (htK : ∀ k, (σ k : ℝ) < (K k).horizon)
      (_hpinchF : ∀ k, Perelman.PhiAlmostNonnegative
        (((K k).finalSlab ((htl k).trans (htK k))).restrictIncoming le_rfl
          ((htl k).trans (htK k)) le_rfl).flow
        (Ico ((K k).time (Fin.last (K k).eventCount)) (K k).horizon ∩
          Ici ((Tn k : ℝ) - (1 : ℝ) ^ (2 : ℕ) / 2)) phi)
      (_hsepρ : ∀ B : ℝ, 0 < B → ∀ᶠ n in atTop,
        ∀ (i : Fin (K n).eventCount) (hi : (Tn n : ℝ) - (1 : ℝ) ^ (2 : ℕ) / 2 ≤ (K n).time i.succ)
          (b : ((K n).toHistory.event i).RetainedBoundaryIndex), i.succ ≤ (Fin.last (K
              n).eventCount) →
          ((σ n : ℝ) - B / R n ≤ (K n).time i.succ ∨
            (σ n : ℝ) - (K n).time i.succ ≤ θ₀ * (((recordsK n i hi).static b).neck.scale)⁻¹) →
          ((n : ℝ) + 1) * max ((n : ℝ) + 1)
              ((q.rescale (c n) (pow_pos (hr n) 2)).neckRadius (Tn n) ^ (2 : ℕ))⁻¹ ≤
            ((recordsK n i hi).static b).neck.scale),
      ∀ A' : ℝ, 0 < A' → ∃ Q : ℝ, 2 ≤ Q ∧ ∀ᶠ n in atTop,
        ∀ z ∈ riemannianBallOf ((Kh n).stageMetric ((Kh n).activeStage (σ n)) (σ n)) (y n)
            (A' / Real.sqrt (R n)),
          metricScalarAt ((Kh n).stageMetric ((Kh n).activeStage (σ n)) (σ n)) z ≤ Q * R n := by
  intro Ho Tno pTo r hr hNT htime hsmallo hvolo c K Kh Tn pT aSeed haT hclock ha1 hsmallK hT₀o
    seedTrace σ y R hsT has L hRdef hRpos hRle hL hgood hwin hwinF hceil hyball hgate
    p recordsK hcanK hacc hrad hord hpinchK0 htl htK hpinchF hsepρ
  have hc : ∀ k, 0 < c k := fun k => pow_pos (hr k) 2
  have hR1 : ∀ n, 1 ≤ R n := fun n => by
    have h1 := hRle n
    have h0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  have hTn : ∀ n, c n * (Tn n : ℝ) = (Tno n : ℝ) := fun n =>
    (Ho n).mul_rescaleTime (hc n) (Tno n)
  have hc2 : ∀ n, c n = r n ^ 2 := fun _ => rfl
  have hTn2 : ∀ n, 2 < (Tn n : ℝ) := fun n => by
    by_contra hle0
    have hle := not_lt.mp hle0
    have hrp : 0 < r n ^ 2 := pow_pos (hr n) 2
    have h3 := mul_le_mul_of_nonneg_left hle hrp.le
    have h4 := hTn n
    have h5 := htime n
    rw [hc2 n] at h4
    linarith
  have hfin : ∀ n, (K n).time (Fin.last (K n).eventCount) < (K n).horizon := fun n =>
    (htl n).trans (htK n)
  have hact : ∀ n, (Kh n).activeStage (σ n) = Fin.last (K n).eventCount := fun n =>
    (K n).toHistory.activeStage_eq_last_of_time_last_le (σ n) (htl n).le
  obtain ⟨yG, hyG⟩ : ∃ yG : ∀ n, ((K n).stage (Fin.last (K n).eventCount)).Carrier,
      ∀ n, HEq (y n) (yG n) :=
    ⟨fun n => cast (congrArg (fun m => ((K n).stage m).Carrier) (hact n)) (y n),
      fun n => (cast_heq _ _).symm⟩
  obtain ⟨G, hG⟩ : ∃ G : ∀ n, ((K n).stage (Fin.last (K n).eventCount)).IncomingSlab
      ((K n).time (Fin.last (K n).eventCount)) (K n).horizon,
      ∀ n, G n = ((K n).finalSlab (hfin n)).restrictIncoming le_rfl (hfin n) le_rfl :=
    ⟨fun n => ((K n).finalSlab (hfin n)).restrictIncoming le_rfl (hfin n) le_rfl, fun n => rfl⟩
  have hRn : ∀ n, R n = (G n).flow.scalar (σ n) (yG n) := fun n => by
    rw [hRdef n]
    exact (K n).scalar (hfin n) (G n) (hG n) (hact n).symm (σ n) (yG n) (y n) (hyG n)
  obtain ⟨hpre1, hpre2⟩ := rescaled_eventSlabsDerivative_and_terminalSlab_derivativeBound hder hanti ind hc (t := fun n => (σ n : ℝ))
    hfin htl htK (fun n => (Tn n : ℝ)) (fun n => Subtype.coe_le_coe.mpr (hsT n))
  obtain ⟨κ, hκ, Tf, hsup⟩ := hsupA A hA
  have hTκ : ∀ᶠ n in atTop, Tf / c n ≤ (Tn n : ℝ) := by
    obtain ⟨N, hN⟩ := exists_nat_gt Tf
    filter_upwards [eventually_ge_atTop N] with n hn
    rw [div_le_iff₀ (hc n)]
    have h1 := hNT n
    have h2 : (N : ℝ) ≤ n := by exact_mod_cast hn
    have h3 := hTn n
    calc Tf ≤ c n * (Tn n : ℝ) := by linarith
      _ = (Tn n : ℝ) * c n := mul_comm _ _
  have hvolS : ∀ n, ENNReal.ofReal ((A + 7)⁻¹ * 1 ^ 3) ≤ DifferentialGeometry.Geometry.Measure.ballVolume
      ((Kh n).stageMetric ((Kh n).activeStage (Tn n)) (Tn n)) (pT n) 1 := by
    intro n
    have hrs : r n / Real.sqrt (c n) = 1 := by
      rw [hc2 n, Real.sqrt_sq (hr n).le]
      exact div_self (hr n).ne'
    have h := ((Ho n).le_ballVolume_castRescale_iff (hc n) (v := Tno n) (p := pTo n)
      (κ := A⁻¹) (r := r n)).mpr (hvolo n)
    rw [hrs] at h
    refine le_trans (ENNReal.ofReal_le_ofReal ?_) h
    have hA0 : 0 < A := by linarith
    have h7 : (A + 7)⁻¹ ≤ A⁻¹ := inv_anti₀ hA0 (by linarith)
    exact mul_le_mul_of_nonneg_right h7 (by positivity)
  have hS := EventData.ObservedHistory.incomingBall_scalarComparison_of_freshSeed_noCapWindow_and_separation_terminalSlab_eventually
    (K := K)
    (t := fun n => (σ n : ℝ)) (T₀ := fun n => (Tn n : ℝ) - 1 ^ 2 / 2) (p := p)
    (recordsK := recordsK) (yG := yG) (hεcone := hεcone) (hC20 := hC2) (hphi := hphi)
    (hθ₀ := hθ₀) (htl := htl) (htK := htK) (G := G) (hG := hG) (hcanK := hcanK) (hacc := hacc) (hrad
        := hrad)
    (hord := hord) (hpinchK0 := hpinchK0) (hpinchF := fun n => by rw [hG n]; exact hpinchF n) (Kh :=
        Kh) (hKh := rfl) (σ := σ)
    (hσ := fun _ => rfl) (y := y) (hyG := hyG) (R := R) (hRpos := hRpos) (hRn := hRn)
    (hRle := hRle)
    (hT₀ := DifferentialGeometry.Analysis.eventually_sub_div_le_of_pos (Tn := fun n => (Tn n : ℝ)) (σ := fun n => (σ n : ℝ)) hRpos hwinF)
    (Tn := Tn) (aSeed := aSeed) (haT := haT) (hsT := hsT) (has := has) (pT := pT)
    (seedTrace := seedTrace) (L := L) (hL := hL) (hCg := (by norm_num : (2 : ℝ) ≤ 4))
    (hgood := hgood) (hwin := hwin) (hr := one_pos)
    (hsmall := hsmallK) (hclock := hclock) (a₀ := fun _ => 0) (ha₀ := fun _ => le_rfl)
    (hpin := fun n s x =>
      EventData.ObservedHistory.hpin_rescaled_of_records F records ind c hc n s x)
    (hRa := DifferentialGeometry.Analysis.Estimates.one_le_mul_of_natCast_add_one_le_of_one_le R (fun n => (aSeed n : ℝ)) hRle ha1)
    (T₀X := fun n => T₀o n / c n)
    (hT₀X := DifferentialGeometry.Analysis.div_le_of_le_mul_of_pos T₀o c (fun n => (aSeed n : ℝ)) hc hT₀o)
    (hOldX := fun _ _ _ => rfl) (hdσ := fun n => ne_top_of_lt (hyball n)) (hκ := hκ)
    (nr := fun n w => q.neckRadius (4 * (c n * w) / 3) / Real.sqrt (c n))
    (Tκ := fun n => Tf / c n) (Aκ := A + 7) (hWK := fun n => hsup ind c hc n) (hTκ := hTκ)
    (htimeS := fun n => by have := hTn2 n; linarith) (hvolS := hvolS)
    (hnrS := fun n w h1 _ => nr_le_one hanti (hc n) (hTn2 n) h1 (hR1 n) (hceil n))
    (hwinF := hwinF)
    (hgate := hgate.mono fun n h => h.trans (ENNReal.ofReal_le_ofReal (by linarith)))
    (ρs := fun n _ => (q.rescale (c n) (hc n)).neckRadius (Tn n)) (hceil := hceil)
    (hsepρ := hsepρ) (hpre1 := hpre1) (hpre2 := fun n => by rw [hG n]; exact hpre2 n)
  exact EventData.ObservedHistory.eventual_scalar_bound_of_terminal_slab_bound htl htK G hG σ (fun _ => rfl) y yG hyG R
    hRn hS

end DifferentialGeometry.RicciFlow.LongTime
