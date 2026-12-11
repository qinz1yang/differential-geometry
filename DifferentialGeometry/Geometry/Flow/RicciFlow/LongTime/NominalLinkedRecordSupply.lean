module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.LinkedRecordRewindow
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.History.PreparedSpatial.LargerBallAccuracyPort
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.History.PreparedSpatial.StepRetention

public section

set_option autoImplicit false

noncomputable section

open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.RicciFlow
open DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Neck
open Set
open scoped Manifold ContDiff
open scoped EuclideanSpace

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

theorem exists_rewindowed_linked_record_nominal {H K : RetainedCoreHistory.{u}}
    {j : Fin H.eventCount} {i : Fin K.eventCount} {c : ℝ} {q fp : CutoffParameters}
    (R : GeometricCutoffRecord H.toHistory j q) (FR : GeometricCutoffRecord K.toHistory i fp)
    (hsame : EventData.MetricCutCapEvent.SamePresentation
      (DifferentialGeometry.RicciFlow.Surgery.translateRetainedCoreEvent (K.coreEvent i) c).toMetricCutCapEvent
      (H.toHistory.event j))
    (hδ : HEq R.delta FR.delta) (ho : HEq R.order FR.order) (hN : HEq R.neck FR.neck)
    (hfixed : fp.fixed = q.fixed) (hrc : fp.recenterConstant = q.recenterConstant)
    (hraw : ∀ b' : (H.toHistory.event j).RetainedBoundaryIndex,
      ∃ (b : (K.toHistory.event i).RetainedBoundaryIndex)
        (raw : (H.toHistory.event j).PresentedStaticCap q.fixed fp.modelRadius fp.modelOrder
          fp.modelAccuracy b'),
        HEq b b' ∧ raw.hasCanonicalWindow ∧ raw.delta = (FR.static b).delta ∧
        raw.order = (FR.static b).order ∧ HEq raw.neck (FR.static b).neck ∧
        raw.witness.windowMetric = (FR.static b).witness.windowMetric ∧
        raw.neck.scale = (R.static b').neck.scale ∧
        (∀ z : Manifold.ThreeBall, raw.inclusion (raw.witness.cap z) =
          (R.static b').inclusion ((R.static b').witness.cap z)))
    (hlink : ∀ b, linkedCanonicalWindow (FR.static b))
    {D ζ : ℝ} {m : ℕ} (hD : 0 < D) (hcap : DifferentialGeometry.Geometry.Neck.transitionEnd < D + 1)
    (hDfp : D ≤ fp.modelRadius) (hm : m ≤ fp.modelOrder) (hζ : fp.modelAccuracy ≤ ζ) :
    ∃ R' : GeometricCutoffRecord H.toHistory j
        (q.withModelWindow D m ζ hD (fp.modelAccuracy_pos.trans_le hζ)),
      (∀ b', linkedCanonicalWindow (R'.static b')) ∧
        R'.nominalRadius =
          R.nominalRadius ∧
        R'.delta =
          R.delta ∧
        R'.order =
          R.order ∧
        (∀ α, HEq (R'.neck α) (R.neck α)) ∧
        (∀ b, (R'.static b).neck.scale =
          (R.static b).neck.scale) ∧
        ∀ (b) (z : Manifold.ThreeBall),
          (R'.static b).inclusion
              ((R'.static b).witness.cap z) =
            (R.static b).inclusion
              ((R.static b).witness.cap z) := by
  obtain ⟨hP, hQ, hD₀, hN₀, hX, hU, hh⟩ := native_tower_components hsame
  choose bf raw hb hcan hrd hro hrn hrw hrs hri using hraw
  have ht := fun b' => normalizedNeck_recenter_transport hP hQ hD₀ hN₀ hX hU hh hδ ho hN (bf b') b'
    (hb b') (hrd b') (hro b') (hrn b') q.recenterConstant
  have horder : ∀ α, m + 6 ≤ R.order α :=
    normalizedNeck_order_transport hP hQ hD₀ hN₀ hX ho (m + 6) fun α =>
      (Nat.add_le_add_right hm 6).trans ((le_max_left _ _).trans (FR.order_lower α))
  let S' : ∀ b', (H.toHistory.event j).PresentedStaticCap q.fixed D m ζ b' := fun b' =>
    (raw b').restrictCanonicalWindow (hcan b') hD hDfp hm hζ
  refine ⟨{ R with
      order_lower := fun α => max_le (horder α) ((le_max_right _ _).trans (R.order_lower α))
      static := S'
      recenter_scale := fun b' => (S' b').neck.scale_scalar
      recenter_mark := fun b' => (ht b').2.1 (FR.recenter_mark (bf b'))
      recenter_delta := fun b' => (ht b').2.2.1 (by
        rw [← hrc]
        exact FR.recenter_delta (bf b'))
      recenter_scale_comparison := fun b' => (ht b').2.2.2.1 (by
        rw [← hrc]
        exact FR.recenter_scale_comparison (bf b'))
      recenter_chart := fun b' => (ht b').2.2.2.2.1 (FR.recenter_chart (bf b'))
      recenter_in_buffer := fun b' => (ht b').2.2.2.2.2 (FR.recenter_in_buffer (bf b')) }, ?_,
    rfl, rfl, rfl, fun _ => HEq.rfl, fun b' => hrs b', fun b' z => hri b' z⟩
  intro b'
  exact linkedCanonicalWindow_restrictCanonicalWindow (raw b') (hcan b') hD hDfp hm hζ hcap
    (linkedCanonicalWindow_of_terminal_heq hP hU hh hfixed (FR.static (bf b')) (raw b')
      (hcan b') (hrd b') (ht b').1 (hrw b') (hlink (bf b')))

theorem lateLinkedRecordsSupplyNom_of_astra {pBase : CutoffParameters}
    {C : DifferentialGeometry.RicciFlow.Surgery.ClosedBirthConstants} {P : ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    (S : DifferentialGeometry.RicciFlow.LongTime.History.PreparedSpatialChain pBase C P g) {εcut Dcut : ℕ → ℝ} {mcut : ℕ → ℕ}
    (W : ∀ n, DifferentialGeometry.RicciFlow.LongTime.History.PreparedSpatial.PreparedSpatialStepRetention (S.state n) (S.state (n + 1))
      (S.accuracy n) (1 / ((n : ℝ) + 2)) (εcut n) (Dcut n) (mcut n))
    (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (q : CutoffParameters)
    (records : ∀ n, ∀ i : Fin (F.tower.history n).eventCount,
      GeometricCutoffRecord (F.tower.history n).toHistory i q)
    (hfixed : q.fixed = pBase.fixed) (hrc : q.recenterConstant = pBase.recenterConstant)
    (hmi : ∀ (m : ℕ) (i : Fin (S.state (m + 1)).native.eventCount) (n : ℕ),
      (S.state (m + 1)).native.time i.succ + (S.state (m + 1)).shift ≤ (n : ℝ) →
      ∃ j : Fin (F.tower.history n).eventCount,
        j.val = ((S.state (m + 1)).affine.eventIndex i).val ∧
        HEq (records n j).delta ((W m).fineRecords i).delta ∧
        HEq (records n j).order ((W m).fineRecords i).order ∧
        HEq (records n j).neck ((W m).fineRecords i).neck)
    (hblock : ∀ (n : ℕ) (j : Fin (F.tower.history n).eventCount),
      ∃ m : ℕ, ∃ i : Fin (S.state (m + 1)).native.eventCount,
        j.val = ((S.state (m + 1)).affine.eventIndex i).val ∧
        (F.tower.history n).time j.succ =
          (S.state (m + 1)).native.time i.succ + (S.state (m + 1)).shift ∧
        (F.tower.history n).time j.succ ≤ (3 : ℝ) ^ m ∧
        EventData.MetricCutCapEvent.SamePresentation
          (DifferentialGeometry.RicciFlow.Surgery.translateRetainedCoreEvent ((S.state (m + 1)).native.coreEvent i)
            (S.state (m + 1)).shift).toMetricCutCapEvent
          ((F.tower.history n).toHistory.event j) ∧
        ∀ b' : ((F.tower.history n).toHistory.event j).RetainedBoundaryIndex,
          ∃ (b : ((S.state (m + 1)).native.toHistory.event i).RetainedBoundaryIndex)
            (raw : ((F.tower.history n).toHistory.event j).PresentedStaticCap q.fixed
              (W m).fineParameters.modelRadius (W m).fineParameters.modelOrder
              (W m).fineParameters.modelAccuracy b'),
            HEq b b' ∧ raw.hasCanonicalWindow ∧
            raw.delta = (((W m).fineRecords i).static b).delta ∧
            raw.order = (((W m).fineRecords i).static b).order ∧
            HEq raw.neck (((W m).fineRecords i).static b).neck ∧
            raw.witness.windowMetric = (((W m).fineRecords i).static b).witness.windowMetric ∧
            raw.neck.scale = ((records n j).static b').neck.scale ∧
            (∀ z : Manifold.ThreeBall, raw.inclusion (raw.witness.cap z) =
              ((records n j).static b').inclusion (((records n j).static b').witness.cap z)))
    (hcof : ∀ (D ζ : ℝ) (m : ℕ), 0 < ζ → ∃ k₀ : ℕ, ∀ k, k₀ ≤ k →
      D ≤ (W k).fineParameters.modelRadius ∧ (W k).fineParameters.modelAccuracy ≤ ζ ∧
        m ≤ (W k).fineParameters.modelOrder)
    (hlink : ∃ k₁ : ℕ, ∀ k, k₁ ≤ k → ∀ (i : Fin (S.state (k + 1)).native.eventCount) b,
      linkedCanonicalWindow (((W k).fineRecords i).static b)) :
    ∀ (D ζ : ℝ) (m : ℕ), 0 < ζ → ∃ T : ℝ, ∀ n, ∃ p : CutoffParameters,
    p.delta = q.delta ∧ p.neckRadius = q.neckRadius ∧
    p.fixed = q.fixed ∧ p.recenterConstant = q.recenterConstant ∧
    D ≤ p.modelRadius ∧ p.modelAccuracy ≤ ζ ∧ m ≤ p.modelOrder ∧
    ∃ records' : ∀ i : Fin (F.tower.history n).eventCount,
        T ≤ (F.tower.history n).time i.succ →
        GeometricCutoffRecord (F.tower.history n).toHistory i p,
      (∀ i hi b, linkedCanonicalWindow ((records' i hi).static b)) ∧
      ∀ i hi, (records' i hi).nominalRadius =
          (records n i).nominalRadius ∧
        (records' i hi).delta =
          (records n i).delta ∧
        (records' i hi).order =
          (records n i).order ∧
        (∀ α, HEq ((records' i hi).neck α) ((records n i).neck α)) ∧
        (∀ b, ((records' i hi).static b).neck.scale =
          ((records n i).static b).neck.scale) ∧
        ∀ (b) (z : Manifold.ThreeBall),
          ((records' i hi).static b).inclusion
              (((records' i hi).static b).witness.cap z) =
            ((records n i).static b).inclusion
              (((records n i).static b).witness.cap z) := by
  intro D ζ m hζ
  obtain ⟨k₁, hk₁⟩ := hlink
  have hD'pos : 0 < max D (DifferentialGeometry.Geometry.Neck.transitionEnd + 1) :=
    lt_max_of_lt_right (by linarith [DifferentialGeometry.Geometry.Neck.transitionEnd_pos])
  have hcap : DifferentialGeometry.Geometry.Neck.transitionEnd < max D (DifferentialGeometry.Geometry.Neck.transitionEnd + 1) + 1 := by
    linarith [le_max_right D (DifferentialGeometry.Geometry.Neck.transitionEnd + 1)]
  obtain ⟨k₀, hk₀⟩ := hcof (max D (DifferentialGeometry.Geometry.Neck.transitionEnd + 1)) ζ m hζ
  refine ⟨(3 : ℝ) ^ max k₀ k₁, fun n => ⟨q.withModelWindow
    (max D (DifferentialGeometry.Geometry.Neck.transitionEnd + 1)) m ζ hD'pos hζ, rfl, rfl, rfl, rfl,
    le_max_left _ _, le_rfl, le_rfl, ?_⟩⟩
  have hev : ∀ j : Fin (F.tower.history n).eventCount,
      (3 : ℝ) ^ max k₀ k₁ ≤ (F.tower.history n).time j.succ →
      ∃ R' : GeometricCutoffRecord (F.tower.history n).toHistory j
          (q.withModelWindow (max D (DifferentialGeometry.Geometry.Neck.transitionEnd + 1)) m ζ hD'pos hζ),
        (∀ b, linkedCanonicalWindow (R'.static b)) ∧
        R'.nominalRadius =
          (records n j).nominalRadius ∧
        R'.delta =
          (records n j).delta ∧
        R'.order =
          (records n j).order ∧
        (∀ α, HEq (R'.neck α) ((records n j).neck α)) ∧
        (∀ b, (R'.static b).neck.scale =
          ((records n j).static b).neck.scale) ∧
        ∀ (b) (z : Manifold.ThreeBall),
          (R'.static b).inclusion
              ((R'.static b).witness.cap z) =
            ((records n j).static b).inclusion
              (((records n j).static b).witness.cap z) := by
    intro j hj
    obtain ⟨mb, ib, hidx, htime, hle, hsame, hraw⟩ := hblock n j
    have hmb : max k₀ k₁ ≤ mb :=
      (pow_le_pow_iff_right₀ (by norm_num : (1 : ℝ) < 3)).mp (hj.trans hle)
    have hs : (S.state (mb + 1)).native.time ib.succ + (S.state (mb + 1)).shift ≤ (n : ℝ) := by
      rw [← htime]
      exact ((F.tower.history n).toHistory.time_le_horizon_at j.succ).trans_eq
        (F.tower.horizon_eq n)
    obtain ⟨j', hj', hδ, ho, hN⟩ := hmi mb ib n hs
    obtain rfl : j' = j := Fin.ext (hj'.trans hidx.symm)
    obtain ⟨hR, hA, hO⟩ := hk₀ mb (le_of_max_le_left hmb)
    exact exists_rewindowed_linked_record_nominal (records n j') ((W mb).fineRecords ib) hsame
      hδ ho hN ((W mb).fine_fixed.trans hfixed.symm) ((W mb).fine_recenter.trans hrc.symm) hraw
      (hk₁ mb (le_of_max_le_right hmb) ib) hD'pos hcap hR hO hA
  choose R' hR' hrp using hev
  exact ⟨R', hR', hrp⟩

section Outer

open DifferentialGeometry.RicciFlow.Surgery
open scoped _root_.Manifold

theorem lateLinkedRecordsSupplyNom_of_outer {pBase : CutoffParameters}
    {C : ClosedBirthConstants} {P : ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    (S : History.PreparedSpatialChain pBase C P g) {εcut Dcut : ℕ → ℝ} {mcut : ℕ → ℕ}
    (W : ∀ n, History.PreparedSpatial.PreparedSpatialStepRetention (S.state n) (S.state (n + 1))
      (S.accuracy n) (1 / ((n : ℝ) + 2)) (εcut n) (Dcut n) (mcut n))
    (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (q : CutoffParameters)
    (records : ∀ n, ∀ i : Fin (F.tower.history n).eventCount,
      GeometricCutoffRecord (F.tower.history n).toHistory i q)
    (hfixed : q.fixed = pBase.fixed) (hrc : q.recenterConstant = pBase.recenterConstant)
    (hmiOuter :
      (∀ m : ℕ, ∀ i : Fin (S.state (m + 1)).native.eventCount,
        let s := (S.state (m + 1)).native.time i.succ + (S.state (m + 1)).shift;
        s ∈ Ioc (preparedSpatialHorizon m) ((3 : ℝ) ^ m) ∧
        q.delta s = S.accuracy m ∧
        (∀ u : ℝ, s ≤ u → q.delta u ≤ S.accuracy m) ∧
        (∀ T : ℝ, T ∈ Icc s (2 * s) →
          (S.state (m + 1)).radius ≤ q.neckRadius T) ∧
        (∀ A : ℝ, 0 < A → q.delta s < S.diagonalLargerBallAccuracy A →
          A < 12 * (3 : ℝ) ^ m) ∧
        ∀ n : ℕ, s ≤ (n : ℝ) →
        ∃ j : Fin (F.tower.history n).eventCount,
          j.val = ((S.state (m + 1)).affine.eventIndex i).val ∧
          (F.tower.history n).time j.succ = s ∧
          HEq (records n j).nominalRadius ((W m).fineRecords i).nominalRadius ∧
          HEq (records n j).delta ((W m).fineRecords i).delta ∧
          HEq (records n j).order ((W m).fineRecords i).order ∧
          HEq (records n j).neck ((W m).fineRecords i).neck ∧
          HEq (records n j).static
            (fun z => translatePresentedStaticCap
              ((S.state (m + 1)).native.coreEvent i) (S.state (m + 1)).shift
              ((((W m).fineRecords i).restrictModelWindow ((W m).fineWindows i)
                (S.state m).parameters.modelRadius_pos
                (W m).full_radius (W m).full_order (W m).full_accuracy).static z))))
    (hblockOuter :
      (∀ (n : ℕ) (j : Fin (F.tower.history n).eventCount),
        ∃ m : ℕ, m ≤ n ∧ ∃ i : Fin (S.state (m + 1)).native.eventCount,
          (S.state m).history.eventCount ≤ j.val ∧
          j.val < (S.state (m + 1)).history.eventCount ∧
          j.val = ((S.state (m + 1)).affine.eventIndex i).val ∧
          (F.tower.history n).time j.succ =
            (S.state (m + 1)).native.time i.succ + (S.state (m + 1)).shift ∧
          (F.tower.history n).time j.succ ∈
            Ioc (preparedSpatialHorizon m) ((3 : ℝ) ^ m) ∧
          ((translateRetainedCoreEvent ((S.state (m + 1)).native.coreEvent i)
            (S.state (m + 1)).shift).toMetricCutCapEvent).SamePresentation
              ((F.tower.history n).toHistory.event j) ∧
          q.delta ((F.tower.history n).time j.succ) = S.accuracy m ∧
          Dcut m ≤ (W m).fineParameters.modelRadius ∧
          mcut m ≤ (W m).fineParameters.modelOrder ∧
          (W m).fineParameters.modelAccuracy ≤ εcut m ∧
          ∀ b' : ((F.tower.history n).toHistory.event j).RetainedBoundaryIndex,
            ∃ (b : ((S.state (m + 1)).native.toHistory.event i).RetainedBoundaryIndex)
              (raw : ((F.tower.history n).toHistory.event j).PresentedStaticCap q.fixed
                (W m).fineParameters.modelRadius (W m).fineParameters.modelOrder
                  (W m).fineParameters.modelAccuracy b'),
              HEq b b' ∧ raw.hasCanonicalWindow ∧
              raw.delta = (((W m).fineRecords i).static b).delta ∧ raw.order =
                (((W m).fineRecords i).static b).order ∧
              HEq raw.neck (((W m).fineRecords i).static b).neck ∧
              HEq raw.witness (((W m).fineRecords i).static b).witness ∧
              raw.witness.Output = (((W m).fineRecords i).static b).witness.Output ∧
              HEq raw.witness.metric (((W m).fineRecords i).static b).witness.metric ∧
              HEq raw.inclusion (((W m).fineRecords i).static b).inclusion ∧
              HEq raw.witness.cap (((W m).fineRecords i).static b).witness.cap ∧
              HEq raw.witness.retained (((W m).fineRecords i).static b).witness.retained ∧
              HEq raw.witness.collapse (((W m).fineRecords i).static b).witness.collapse ∧
              raw.witness.windowMetric = (((W m).fineRecords i).static b).witness.windowMetric ∧
              (∀ x : StaticCap.standardCapWindow (W m).fineParameters.modelRadius,
                HEq (raw.window x) ((((W m).fineRecords i).static b).window x)) ∧
              raw.neck.scale = ((records n j).static b').neck.scale ∧
              (∀ z : Manifold.ThreeBall,
                raw.inclusion (raw.witness.cap z) =
                  ((records n j).static b').inclusion (((records n j).static b').witness.cap z)) ∧
              (∀ (z : Manifold.ThreeBall) (y : ((F.tower.history n).stage j.succ).Carrier),
                ((F.tower.history n).toHistory.event j).transition.trace.presentation
                  (((F.tower.history n).toHistory.event j).transition.trace.capping.cap b'.val z) =
                    Sum.inl y →
                raw.inclusion (raw.witness.cap z) = y) ∧
              (∀ x (v z : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel x), raw.witness.metric.inner x v z =
                ((F.tower.history n).initialMetric j.succ).inner (raw.inclusion x)
                  (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel raw.inclusion x v)
                  (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel raw.inclusion x z)) ∧
              ∃ (x₀ : ((S.state (m + 1)).native.toHistory.event i).incoming.terminalRegularOpen)
                (δ : ℝ) (k : ℕ)
                (d : normalizedDatum ((S.state (m + 1)).native.toHistory.event i).terminal.metric
                  x₀ δ k)
                (w : StandardCap.CanonicalStaticInsertionWitness d
                  (W m).fineParameters.fixed.collarLength (W m).fineParameters.fixed.collar_pos
                  (W m).fineParameters.modelRadius (W m).fineParameters.modelOrder
                    (W m).fineParameters.modelAccuracy),
                metricScalarAt ((S.state (m + 1)).native.toHistory.event i).terminal.metric x₀ =
                  raw.neck.scale ∧
                (∀ x (v z : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel x), w.windowMetric.inner x v z =
                  raw.neck.scale * ((S.state (m + 1)).native.toHistory.event i).outputMetric.inner
                    ((((W m).fineRecords i).static b).window x)
                    (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel (((W m).fineRecords i).static b).window x v)
                    (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel (((W m).fineRecords i).static b).window x z)) ∧
                (∀ x (v z : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel x), w.windowMetric.inner x v z =
                  raw.neck.scale * ((F.tower.history n).initialMetric j.succ).inner (raw.window x)
                    (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel raw.window x v)
                    (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel raw.window x z)) ∧
                ∀ z : Manifold.ThreeBall, ∃ x : StaticCap.standardCapWindow (W m).fineParameters.modelRadius,
                  ‖x.val‖ ≤ DifferentialGeometry.Geometry.Neck.transitionEnd ∧
                  raw.window x = raw.inclusion (raw.witness.cap z)))
    (hcof : ∀ (D ζ : ℝ) (m : ℕ), 0 < ζ → ∃ k₀ : ℕ, ∀ k, k₀ ≤ k →
      D ≤ (W k).fineParameters.modelRadius ∧ (W k).fineParameters.modelAccuracy ≤ ζ ∧
        m ≤ (W k).fineParameters.modelOrder)
    (hlink : ∃ k₁ : ℕ, ∀ k, k₁ ≤ k → ∀ (i : Fin (S.state (k + 1)).native.eventCount) b,
      linkedCanonicalWindow (((W k).fineRecords i).static b)) :
    ∀ (D ζ : ℝ) (m : ℕ), 0 < ζ → ∃ T : ℝ, ∀ n, ∃ p : CutoffParameters,
    p.delta = q.delta ∧ p.neckRadius = q.neckRadius ∧
    p.fixed = q.fixed ∧ p.recenterConstant = q.recenterConstant ∧
    D ≤ p.modelRadius ∧ p.modelAccuracy ≤ ζ ∧ m ≤ p.modelOrder ∧
    ∃ records' : ∀ i : Fin (F.tower.history n).eventCount,
        T ≤ (F.tower.history n).time i.succ →
        GeometricCutoffRecord (F.tower.history n).toHistory i p,
      (∀ i hi b, linkedCanonicalWindow ((records' i hi).static b)) ∧
      ∀ i hi, (records' i hi).nominalRadius =
          (records n i).nominalRadius ∧
        (records' i hi).delta =
          (records n i).delta ∧
        (records' i hi).order =
          (records n i).order ∧
        (∀ α, HEq ((records' i hi).neck α) ((records n i).neck α)) ∧
        (∀ b, ((records' i hi).static b).neck.scale =
          ((records n i).static b).neck.scale) ∧
        ∀ (b) (z : Manifold.ThreeBall),
          ((records' i hi).static b).inclusion
              (((records' i hi).static b).witness.cap z) =
            ((records n i).static b).inclusion
              (((records n i).static b).witness.cap z) := by
  refine lateLinkedRecordsSupplyNom_of_astra S W F q records hfixed hrc ?_ ?_ hcof hlink
  · intro m i n hs
    obtain ⟨-, -, -, -, -, h⟩ := hmiOuter m i
    obtain ⟨j, hj, -, -, hδ, ho, hN, -⟩ := h n hs
    exact ⟨j, hj, hδ, ho, hN⟩
  · intro n j
    obtain ⟨m, -, i, -, -, hidx, htime, hIoc, hsame, -, -, -, -, hraw⟩ := hblockOuter n j
    refine ⟨m, i, hidx, htime, hIoc.2, hsame, fun b' => ?_⟩
    obtain ⟨b, raw, hb, hcan, hd, ho, hn, -, -, -, -, -, -, -, hwm, -, hsc, hci, -⟩ := hraw b'
    exact ⟨b, raw, hb, hcan, hd, ho, hn, hwm, hsc, hci⟩

end Outer

end DifferentialGeometry.RicciFlow.LongTime
