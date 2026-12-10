module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.History.PreparedSpatial.BirthBlockLookupPort
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.CutoffRecordRecenter
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.History.PreparedSpatial.LargerBallAccuracyPort
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.History.PreparedSpatial.DistanceChain
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.History.PreparedSpatial.SurgeryDecayPort
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.History.PreparedSpatial.SurgeryDistance
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.History.PreparedSpatialQualityTransport
import all DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.History.CutoffRecordConcatenation
import all DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.History.PreparedSpatialQualityTransport
import all DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.History.PreparedSpatialQualityTransport
import all DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Noncollapsing.SpatialWitnessTransport

public section

set_option autoImplicit false
noncomputable section
open Set Filter Manifold DifferentialGeometry DifferentialGeometry.RicciFlow
open DifferentialGeometry.Geometry.Neck DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow.Surgery.Topology
open scoped Manifold ContDiff NNReal ENNReal Topology
open scoped EuclideanSpace
namespace DifferentialGeometry.RicciFlow.LongTime.History.PreparedSpatial
universe u

open DifferentialGeometry.RicciFlow.Surgery (TerminalStaticPresentation)
open DifferentialGeometry.RicciFlow.Surgery.TerminalStaticPresentation (ofPresented toPresented Canonical delta order neck witness inclusion)

section QualitySurgeryPort

open DifferentialGeometry.RicciFlow.Surgery (quality_common_prefix_open_stage)
open DifferentialGeometry.RicciFlow.LongTime.History.PreparedSpatialChain (quality_nat_le_horizon)
open DifferentialGeometry.RicciFlow.LongTime.History.PreparedSpatialChain (history_isPrefixOf_of_le)
open DifferentialGeometry.RicciFlow.Surgery (overlapCastPoint overlapCastPoint_heq)
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness (metricScalarAt_eq_of_heq)
open DifferentialGeometry.RicciFlow.LongTime.History.PreparedSpatialChain (activation)

theorem _root_.DifferentialGeometry.RicciFlow.LongTime.History.PreparedSpatialChain.exists_surgery_with_retained_quality
    {pBase : CutoffParameters} {C : Surgery.ClosedBirthConstants}
    {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric} {Cdist : ℝ≥0}
    (S : PreparedSpatialChain pBase C P g)
    (hS : ∀ n, (S.state n).DistanceData Cdist)
    (εcut Dcut : ℕ → ℝ) (mcut : ℕ → ℕ)
    (W : ∀ n, PreparedSpatialStepRetention (S.state n) (S.state (n + 1))
      (S.accuracy n) (1 / ((n : ℝ) + 2)) (εcut n) (Dcut n) (mcut n))
    (hshift : ∀ n, (S.state (n + 1)).shift =
      (S.state n).history.time (Fin.last (S.state n).history.eventCount))
    (hoffset : ∀ n, (S.state (n + 1)).offset = (S.state n).history.eventCount)
    (hdrop : ∀ n, S.accuracy n ≤
      (S.state n).parameters.delta (Surgery.preparedSpatialHorizon n) / 4)
    (a₀ : ℝ)
    (initialControl : ∀ (H : EventData.ObservedHistory.{u}) (_ : InitialIdentification P g H),
      (∀ x, InFixedHamiltonIveyRegion (H.initialMetric 0) a₀ x) ∧
        ∀ x, -3 / a₀ ≤ metricScalarAt (H.initialMetric 0) x) :
    ∃ (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (q : CutoffParameters) (κ : ℝ → ℝ)
      (records : ∀ n, ∀ i : Fin (F.tower.history n).eventCount,
        GeometricCutoffRecord (F.tower.history n).toHistory i q),
      (
      F.tower = S.tower ∧
      (∀ (n : ℕ) (i : Fin (F.tower.history n).eventCount),
        ((F.tower.history n).toHistory.event i).HasUniformDistanceScalar Cdist) ∧
      (q.fixed = pBase.fixed ∧ q.modelRadius = pBase.modelRadius ∧
        q.modelOrder = pBase.modelOrder ∧ q.modelAccuracy = pBase.modelAccuracy ∧
        q.recenterConstant = pBase.recenterConstant) ∧
      (∀ t : ℝ, 0 < κ t) ∧ Antitone κ ∧
      AntitoneOn q.delta (Ici 0) ∧ AntitoneOn q.neckRadius (Ici 0) ∧
      (∀ n : ℕ, ∀ t ∈ Icc (0 : ℝ) (n : ℝ),
        q.delta t = (S.observation n).parameters.delta t ∧
        q.neckRadius t = (S.observation n).parameters.neckRadius t ∧
        q.protectedRadius t = (S.observation n).parameters.protectedRadius t) ∧
      (∀ (n : ℕ) (i : Fin (F.tower.history n).eventCount)
        (j : Fin (S.observation n).history.eventCount), i.val = j.val →
        HEq (records n i).nominalRadius ((S.observation n).records j).nominalRadius ∧
        HEq (records n i).delta ((S.observation n).records j).delta ∧
        HEq (records n i).order ((S.observation n).records j).order ∧
        HEq (records n i).neck ((S.observation n).records j).neck ∧
        HEq (records n i).static ((S.observation n).records j).static) ∧
      (∀ (n : ℕ) (t : Icc (0 : ℝ) (F.tower.history n).toHistory.horizon)
        (x : ((F.tower.history n).toHistory.stageAt t).Carrier),
        (q.neckRadius t ^ 2)⁻¹ < metricScalarAt
          ((F.tower.history n).toHistory.stageMetric
            ((F.tower.history n).toHistory.activeStage t) t) x →
        ∃ W : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness
          ((F.tower.history n).toHistory.stageMetric
            ((F.tower.history n).toHistory.activeStage t) t)
          C.epsilon (max C.C1s C.Cbirth) (max C.C2s (max C.Cbirth (C.Cgrad : ℝ))) x,
          W.capTubeHasNeckChart C.epsilon) ∧
      (∀ n i b, ((records n i).static b).hasCanonicalWindow) ∧
      (∀ (n : ℕ) (t : ℝ), t ∈ Icc (0 : ℝ) (n : ℝ) →
        (F.tower.history n).NoncollapsedBefore (κ t) C.epsilon t) ∧
      (∃ hc : Monotone (fun n => (F.tower.history n).eventCount),
        ∀ (m n : ℕ) (hmn : m ≤ n),
          (F.tower.initial m).IsPrefixOf (F.tower.initial n) ∧
          ∀ i : Fin (F.tower.history m).eventCount,
            HEq (records n (i.castLE (hc hmn))).nominalRadius (records m i).nominalRadius ∧
            HEq (records n (i.castLE (hc hmn))).delta (records m i).delta ∧
            HEq (records n (i.castLE (hc hmn))).order (records m i).order ∧
            HEq (records n (i.castLE (hc hmn))).neck (records m i).neck ∧
            HEq (records n (i.castLE (hc hmn))).static (records m i).static) ∧
      Filter.Tendsto q.delta Filter.atTop (nhds (0 : ℝ)) ∧
      ∀ η : ℝ, 0 < η → ∃ T : ℝ, 0 < T ∧
        ∀ t : ℝ, T ≤ t → ∀ n : ℕ,
        ∀ i : Fin (F.tower.history n).eventCount,
          (F.tower.history n).time i.succ ∈ Icc (t / 2) t →
          ∀ h, (records n i).nominalRadius h ≤ η * q.neckRadius t
      ) ∧
      (∀ t : ℝ, 0 ≤ t →
        q.delta t = (CutoffParameters.diagonal (fun n => (S.observation n).parameters)).delta t ∧
        q.neckRadius t =
          (CutoffParameters.diagonal (fun n => (S.observation n).parameters)).neckRadius t) ∧
      (∀ t : ℝ, 0 < t → q.delta t < S.diagonalLargerBallAccuracy (2 * t)) ∧
      (∀ n, (∀ x, InFixedHamiltonIveyRegion ((F.tower.history n).initialMetric 0) a₀ x) ∧
        ∀ x, -3 / a₀ ≤ metricScalarAt ((F.tower.history n).initialMetric 0) x) ∧
      (∀ m : ℕ, ∀ i : Fin (S.state (m + 1)).native.eventCount,
        let s := (S.state (m + 1)).native.time i.succ + (S.state (m + 1)).shift;
        s ∈ Ioc (Surgery.preparedSpatialHorizon m) ((3 : ℝ) ^ m) ∧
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
            (fun z => Surgery.translatePresentedStaticCap
              ((S.state (m + 1)).native.coreEvent i) (S.state (m + 1)).shift
              ((((W m).fineRecords i).restrictModelWindow ((W m).fineWindows i)
                (S.state m).parameters.modelRadius_pos
                (W m).full_radius (W m).full_order (W m).full_accuracy).static z))) ∧
      (∀ (m n : ℕ) (j : Fin ((F.tower.history n).eventCount + 1)),
        (S.state (m + 1)).offset ≤ j.val →
        ∀ (y : ((F.tower.history n).stage j).Carrier) (s : ℝ),
          s ∈ Ioo ((F.tower.history n).time j)
            ((F.tower.history n).toHistory.stageEndTime j) →
          s < (3 : ℝ) ^ (m + 1) →
          ((S.state (m + 1)).radius ^ 2)⁻¹ <
            metricScalarAt ((F.tower.history n).toHistory.stageMetric j s) y →
          |derivWithin (fun u =>
            metricScalarAt ((F.tower.history n).toHistory.stageMetric j u) y) (Iic s) s| ≤
            C.Ctime * metricScalarAt ((F.tower.history n).toHistory.stageMetric j s) y ^ 2) := by
  obtain ⟨F, q, κ, records, hOld⟩ :=
    S.exists_surgery_with_spatial_control_and_decay_with_distance_scalars hS
  have hOldKeep := hOld
  obtain ⟨hTower, hDistance, hStatic, hκpos, hκanti, hδanti, hρanti,
    hparameters, hrecords, hCanonical, hWindows, hNoncollapse,
    hCompatible, hDecay, hRecent⟩ := hOld
  have hdiagonal (t : ℝ) (ht : 0 ≤ t) :
      q.delta t = (CutoffParameters.diagonal (fun n => (S.observation n).parameters)).delta t ∧
      q.neckRadius t =
        (CutoffParameters.diagonal (fun n => (S.observation n).parameters)).neckRadius t := by
    have hh := hparameters (Nat.ceil t) t ⟨ht, Nat.le_ceil t⟩
    exact ⟨hh.1, hh.2.1⟩
  refine ⟨F, q, κ, records, hOldKeep, hdiagonal, ?_, ?_, ?_, ?_⟩
  · intro t ht
    rw [(hdiagonal t ht.le).1]
    exact (S.diagonalLargerBallAccuracy_spec hdrop).2.2.2.1 t ht
  · intro n
    exact initialControl (F.tower.history n).toHistory (F.tower.initial n)
  · intro m i
    let R := S.state (m + 1)
    let s := R.native.time i.succ + R.shift
    have hblock : s ∈ Ioc (Surgery.preparedSpatialHorizon m) ((3 : ℝ) ^ m) :=
      PreparedSpatialChain.quality_native_birth_block S hoffset m i
    have hs0 : 0 ≤ s :=
      ((Nat.cast_nonneg m).trans (PreparedSpatialChain.quality_nat_le_horizon m)).trans hblock.1.le
    have hdelta : q.delta s = S.accuracy m :=
      (hdiagonal s hs0).1.trans
        (S.diagonal_delta_eq_accuracy_on_block m s hblock.1 hblock.2)
    refine ⟨hblock, hdelta, ?_, ?_, ?_, ?_⟩
    · intro t hst
      exact (hδanti hs0 (hs0.trans hst) hst).trans_eq hdelta
    · intro T hT
      have hT0 : 0 ≤ T := hs0.trans hT.1
      rw [(hdiagonal T hT0).2]
      change R.radius ≤ (S.state (Nat.ceil T + 1)).parameters.neckRadius T
      have hmceil : m ≤ Nat.ceil T := by
        exact_mod_cast ((PreparedSpatialChain.quality_nat_le_horizon m).trans
          (hblock.1.le.trans (hT.1.trans (Nat.le_ceil T))))
      have hband : T ≤ PreparedSpatialChain.activation (m + 1) := by
        have hp : (0 : ℝ) < 3 ^ m := pow_pos (by norm_num) m
        change T ≤ (5 / 6 : ℝ) * 3 ^ (m + 1)
        rw [pow_succ]
        nlinarith [hT.2, hblock.2]
      exact PreparedSpatialChain.quality_radius_lower_on_next_band S m (Nat.ceil T + 1)
        (Nat.succ_le_succ hmceil) T (hblock.1.le.trans hT.1) hband
    · intro A hA heligible
      apply S.diagonalLargerBallAccuracy_birth_block_bound hdrop m A s hA hs0 hblock.2
      rwa [← (hdiagonal s hs0).1]
    · intro n hsn
      have hmn : m ≤ n := by
        exact_mod_cast
          ((PreparedSpatialChain.quality_nat_le_horizon m).trans (hblock.1.le.trans hsn))
      let iFull := R.affine.eventIndex i
      have htime : R.history.time iFull.succ = s := by
        have hh := R.affine.stageIndex_time i.succ
        rw [R.affine.stageIndex_succ] at hh
        exact hh
      obtain ⟨j, hjval, hjtime, hjr, hjd, hjo, hjn, hjs⟩ :=
        PreparedSpatialChain.quality_observation_record_of_state S m n hmn iFull
          (htime.trans_le hsn)
      have hcount : (F.tower.history n).eventCount = (S.observation n).history.eventCount := by
        rw [hTower]
        rfl
      let jF : Fin (F.tower.history n).eventCount := Fin.cast hcount.symm j
      have hbridge := hrecords n jF j rfl
      have hfine := (W m).full_records i
      refine ⟨jF, hjval, ?_, hbridge.1.trans (hjr.trans hfine.1),
        hbridge.2.1.trans (hjd.trans hfine.2.1),
        hbridge.2.2.1.trans (hjo.trans hfine.2.2.1),
        hbridge.2.2.2.1.trans (hjn.trans hfine.2.2.2.1),
        hbridge.2.2.2.2.trans (hjs.trans hfine.2.2.2.2)⟩
      have hh := hjtime.trans htime
      have hgen : ∀ (T : RetainedCoreObservationTower P g), T = S.tower →
          ∀ (hc : (T.history n).eventCount = (S.observation n).history.eventCount)
            (j : Fin (S.observation n).history.eventCount),
          (T.history n).time (Fin.cast hc.symm j).succ = (S.observation n).history.time j.succ := by
        intro T hT
        subst hT
        intro hc j
        rfl
      exact (hgen F.tower hTower hcount j).trans hh
  · rw [hTower]
    intro m n j hj y s hs hcap hscalar
    let H := (S.observation n).history
    let J := (S.state (m + 2)).history
    let K := (S.state (max (n + 1) (m + 2))).history
    have hHK : H.toHistory.IsPrefixOf K.toHistory :=
      ((S.state (n + 1)).initial.restrict_isPrefixOf (S.observationTime n)).1.trans
        (History.PreparedSpatialChain.history_isPrefixOf_of_le S (n + 1) (max (n + 1) (m + 2))
          (le_max_left _ _))
    have hJK : J.toHistory.IsPrefixOf K.toHistory :=
      History.PreparedSpatialChain.history_isPrefixOf_of_le S (m + 2) (max (n + 1) (m + 2)) (le_max_right _ _)
    have hsJ : s < J.horizon := by
      rw [show J.horizon = Surgery.preparedSpatialHorizon (m + 2) from (S.state (m + 2)).horizon_eq]
      exact hcap
    obtain ⟨k, hkval, hstage, hsk, hmetric⟩ :=
      quality_common_prefix_open_stage hHK hJK j s hs hsJ
    let z := overlapCastPoint hstage y
    have hpoint : HEq y z := (overlapCastPoint_heq hstage y).symm
    let f : ℝ → ℝ := fun t => metricScalarAt (H.toHistory.stageMetric j t) y
    let fJ : ℝ → ℝ := fun t => metricScalarAt (J.toHistory.stageMetric k t) z
    have hGerm : f =ᶠ[𝓝 s] fJ := by
      filter_upwards [hmetric] with t ht
      exact metricScalarAt_eq_of_heq hstage ht hpoint
    have hk : (S.state (m + 1)).offset ≤ k.val := by
      rw [hkval]
      exact hj
    have hscalarJ : ((S.state (m + 1)).radius ^ 2)⁻¹ < fJ s := by
      rw [← hGerm.eq_of_nhds]
      exact hscalar
    have hbound := (W (m + 1)).derivative_bound_on_old_native_tail
      (S.successor (m + 1)) (hshift (m + 1)) (hoffset (m + 1)) k hk z s hsk hscalarJ
    change |derivWithin f (Iic s) s| ≤ C.Ctime * f s ^ 2
    rw [hGerm.derivWithin_eq_of_nhds, hGerm.eq_of_nhds]
    exact hbound


end QualitySurgeryPort

private theorem terminal_cap_family_transport
    {P Q D₀ N₀ P' Q' D₁ N₁ : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}}
    {X : DifferentialGeometry.Topology.ThreeManifold.Surgery.SmoothCutCapTransition P Q D₀ N₀}
    {X' : DifferentialGeometry.Topology.ThreeManifold.Surgery.SmoothCutCapTransition P' Q' D₁ N₁}
    {U : TopologicalSpace.Opens P.Carrier} {U' : TopologicalSpace.Opens P'.Carrier}
    {h : SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel U}
    {h' : SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel U'} {g : Q.Metric} {g' : Q'.Metric}
    (hP : P = P') (hQ : Q = Q') (hD : D₀ = D₁) (hN : N₀ = N₁)
    (hX : HEq X X') (hU : HEq U U') (hh : HEq h h') (hg : HEq g g')
    {fixed fixed' : StaticCap.StaticCapScaffold} (hfixed : fixed = fixed')
    {D ε : ℝ} {m : ℕ}
    (S : ∀ b : {b : X.trace.tubes.Boundary //
      ∀ y, X.trace.tubes.coreBoundarySphere b y ∈ X.trace.retainedCore},
      TerminalStaticPresentation X U h g fixed D m ε b)
    (hS : ∀ b, (Surgery.TerminalStaticPresentation.Canonical (S b)))
    (b' : {b : X'.trace.tubes.Boundary //
      ∀ y, X'.trace.tubes.coreBoundarySphere b y ∈ X'.trace.retainedCore}) :
    ∃ (b : {b : X.trace.tubes.Boundary //
        ∀ y, X.trace.tubes.coreBoundarySphere b y ∈ X.trace.retainedCore})
      (T : TerminalStaticPresentation X' U' h' g' fixed' D m ε b'),
      HEq b b' ∧ Surgery.TerminalStaticPresentation.Canonical T ∧
      Surgery.TerminalStaticPresentation.delta T = Surgery.TerminalStaticPresentation.delta (S b) ∧
      Surgery.TerminalStaticPresentation.order T = Surgery.TerminalStaticPresentation.order (S b) ∧
      HEq (Surgery.TerminalStaticPresentation.neck T) (Surgery.TerminalStaticPresentation.neck (S b)) ∧
      HEq (Surgery.TerminalStaticPresentation.witness T) (Surgery.TerminalStaticPresentation.witness (S b)) ∧
      (Surgery.TerminalStaticPresentation.witness T).Output =
        (Surgery.TerminalStaticPresentation.witness (S b)).Output ∧
      HEq (Surgery.TerminalStaticPresentation.witness T).metric
        (Surgery.TerminalStaticPresentation.witness (S b)).metric ∧
      HEq (Surgery.TerminalStaticPresentation.inclusion T) (Surgery.TerminalStaticPresentation.inclusion (S b)) ∧
      HEq (Surgery.TerminalStaticPresentation.witness T).cap
        (Surgery.TerminalStaticPresentation.witness (S b)).cap ∧
      HEq (Surgery.TerminalStaticPresentation.witness T).retained
        (Surgery.TerminalStaticPresentation.witness (S b)).retained ∧
      HEq (Surgery.TerminalStaticPresentation.witness T).collapse
        (Surgery.TerminalStaticPresentation.witness (S b)).collapse ∧
      (Surgery.TerminalStaticPresentation.witness T).windowMetric =
        (Surgery.TerminalStaticPresentation.witness (S b)).windowMetric ∧
      (∀ x : StaticCap.standardCapWindow D,
        HEq (((Surgery.TerminalStaticPresentation.inclusion T).comp
            (Surgery.TerminalStaticPresentation.witness T).window) x)
          (((Surgery.TerminalStaticPresentation.inclusion (S b)).comp
            (Surgery.TerminalStaticPresentation.witness (S b)).window) x)) ∧
      (Surgery.TerminalStaticPresentation.neck T).scale = (Surgery.TerminalStaticPresentation.neck (S b)).scale ∧
      ∃ (x₀ : U) (δ : ℝ) (k : ℕ) (d : normalizedDatum h x₀ δ k)
        (w : Surgery.StandardCap.CanonicalStaticInsertionWitness d
          fixed.collarLength fixed.collar_pos D m ε),
        metricScalarAt h x₀ = (Surgery.TerminalStaticPresentation.neck T).scale ∧
        (∀ x (v z : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel x), w.windowMetric.inner x v z =
          (Surgery.TerminalStaticPresentation.neck T).scale * g.inner
            (((Surgery.TerminalStaticPresentation.inclusion (S b)).comp
              (Surgery.TerminalStaticPresentation.witness (S b)).window) x)
            (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel
              ((Surgery.TerminalStaticPresentation.inclusion (S b)).comp
                (Surgery.TerminalStaticPresentation.witness (S b)).window) x v)
            (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel
              ((Surgery.TerminalStaticPresentation.inclusion (S b)).comp
                (Surgery.TerminalStaticPresentation.witness (S b)).window) x z)) ∧
        (∀ x (v z : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel x), w.windowMetric.inner x v z =
          (Surgery.TerminalStaticPresentation.neck T).scale * g'.inner
            (((Surgery.TerminalStaticPresentation.inclusion T).comp
              (Surgery.TerminalStaticPresentation.witness T).window) x)
            (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel
              ((Surgery.TerminalStaticPresentation.inclusion T).comp
                (Surgery.TerminalStaticPresentation.witness T).window) x v)
            (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel
              ((Surgery.TerminalStaticPresentation.inclusion T).comp
                (Surgery.TerminalStaticPresentation.witness T).window) x z)) ∧
        ∀ z : Topology.Manifold.ThreeBall, ∃ x : StaticCap.standardCapWindow D,
          ‖x.val‖ ≤ DifferentialGeometry.Geometry.Neck.transitionEnd ∧
          ((Surgery.TerminalStaticPresentation.inclusion T).comp
            (Surgery.TerminalStaticPresentation.witness T).window) x =
            Surgery.TerminalStaticPresentation.inclusion T
              ((Surgery.TerminalStaticPresentation.witness T).cap z) := by
  cases hP
  cases hQ
  cases hD
  cases hN
  cases eq_of_heq hX
  cases eq_of_heq hU
  cases eq_of_heq hh
  cases eq_of_heq hg
  cases hfixed
  obtain ⟨x₀, δ, k, d, w, hscale, hmetric, hcap⟩ := hS b'
  exact ⟨b', S b', HEq.rfl, hS b', rfl, rfl, HEq.rfl, HEq.rfl,
    rfl, HEq.rfl, HEq.rfl, HEq.rfl, HEq.rfl, HEq.rfl, rfl,
    fun _ => HEq.rfl, rfl, x₀, δ, k, d, w, hscale, hmetric, hmetric, hcap⟩

private theorem terminal_parent_centers_and_scales
    {P P' : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}}
    {U : TopologicalSpace.Opens P.Carrier} {U' : TopologicalSpace.Opens P'.Carrier}
    {g : SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel U}
    {g' : SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel U'}
    (hP : P = P') (hU : HEq U U') (hg : HEq g g')
    {ι ι' : Type} (hι : ι = ι')
    (δ : ι → ℝ) (δ' : ι' → ℝ) (hδ : HEq δ' δ)
    (k : ι → ℕ) (k' : ι' → ℕ) (hk : HEq k' k)
    (N : ∀ i, StaticCap.NormalizedNeck g (δ i) (k i))
    (N' : ∀ i, StaticCap.NormalizedNeck g' (δ' i) (k' i)) (hN : HEq N' N)
    (i : ι) (i' : ι') (hi : HEq i i')
    (side side' : Bool) (hside : side = side')
    {x : U} {x' : U'} {q q' : ℝ}
    (hx : ∃ h : ((N i).sphereMark, (if side then (1 : ℝ) else -1)) ∈ StaticCap.neckBuffer (δ i),
      x = (N i).chart ⟨((N i).sphereMark, (if side then (1 : ℝ) else -1)), h⟩)
    (hx' : ∃ h : ((N' i').sphereMark, (if side' then (1 : ℝ) else -1)) ∈ StaticCap.neckBuffer (δ' i'),
      x' = (N' i').chart ⟨((N' i').sphereMark, (if side' then (1 : ℝ) else -1)), h⟩)
    (hq : q = metricScalarAt g x) (hq' : q' = metricScalarAt g' x') :
    HEq x x' ∧ q = q' := by
  cases hP
  cases eq_of_heq hU
  cases eq_of_heq hg
  cases hι
  cases eq_of_heq hδ
  cases eq_of_heq hk
  cases eq_of_heq hN
  cases eq_of_heq hi
  cases hside
  obtain ⟨_, hx⟩ := hx
  obtain ⟨_, hx'⟩ := hx'
  have hxx : x = x' := hx.trans hx'.symm
  exact ⟨heq_of_eq hxx, hq.trans ((congrArg (metricScalarAt g) hxx).trans hq'.symm)⟩

private theorem index_data_of_same_transition
    {P Q D₀ N₀ P' Q' D₁ N₁ : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}}
    {X : DifferentialGeometry.Topology.ThreeManifold.Surgery.SmoothCutCapTransition P Q D₀ N₀}
    {X' : DifferentialGeometry.Topology.ThreeManifold.Surgery.SmoothCutCapTransition P' Q' D₁ N₁}
    (hP : P = P') (hQ : Q = Q') (hD : D₀ = D₁) (hN : N₀ = N₁)
    (hX : HEq X X')
    (b : {b : X.trace.tubes.Boundary //
      ∀ y, X.trace.tubes.coreBoundarySphere b y ∈ X.trace.retainedCore})
    (b' : {b : X'.trace.tubes.Boundary //
      ∀ y, X'.trace.tubes.coreBoundarySphere b y ∈ X'.trace.retainedCore})
    (hb : HEq b b') :
    X.trace.tubes.Index = X'.trace.tubes.Index ∧
      HEq b.val.1 b'.val.1 ∧ b.val.2 = b'.val.2 := by
  cases hP
  cases hQ
  cases hD
  cases hN
  cases eq_of_heq hX
  cases eq_of_heq hb
  exact ⟨rfl, HEq.rfl, rfl⟩

private theorem static_center_eq_parent_neck_chart
    {H : EventData.ObservedHistory.{u}} {i : Fin H.eventCount} {p : CutoffParameters}
    (R : GeometricCutoffRecord H i p)
    (b : (H.event i).RetainedBoundaryIndex) :
    ∃ h : ((R.neck b.val.1).sphereMark,
        (if b.val.2 then (1 : ℝ) else -1)) ∈ StaticCap.neckBuffer (R.delta b.val.1),
      (R.static b).neck.center = (R.neck b.val.1).chart
        ⟨((R.neck b.val.1).sphereMark,
          (if b.val.2 then (1 : ℝ) else -1)), h⟩ :=
  DifferentialGeometry.RicciFlow.Surgery.Topology.GeometricCutoffRecord.static_neck_center_eq_parent_neck_chart
    R b

private theorem translated_record_static_centers_and_scales
    {N H : RetainedCoreHistory.{u}} {i : Fin N.eventCount} {j : Fin H.eventCount}
    (c : ℝ) (pFine pCoarse : CutoffParameters)
    (fine : GeometricCutoffRecord N.toHistory i pFine)
    (coarse : GeometricCutoffRecord H.toHistory j pCoarse)
    (hPresent : ((Surgery.translateRetainedCoreEvent (N.coreEvent i) c).toMetricCutCapEvent).SamePresentation
      (H.toHistory.event j))
    (hDelta : HEq coarse.delta fine.delta)
    (hOrder : HEq coarse.order fine.order)
    (hNeck : HEq coarse.neck fine.neck)
    (b : (N.toHistory.event i).RetainedBoundaryIndex)
    (b' : (H.toHistory.event j).RetainedBoundaryIndex) (hb : HEq b b') :
    HEq (fine.static b).neck.center (coarse.static b').neck.center ∧
      (fine.static b).neck.scale = (coarse.static b').neck.scale := by
  have hIndex := index_data_of_same_transition
    hPresent.incomingStage_eq hPresent.outgoingStage_eq
    hPresent.discarded_eq hPresent.capped_eq hPresent.transition_heq b b' hb
  have hOpen : HEq (N.toHistory.event i).incoming.terminalRegularOpen
      (H.toHistory.event j).incoming.terminalRegularOpen :=
    (heq_of_eq (Surgery.translated_terminal_open (N.coreEvent i).incoming c).symm).trans
      hPresent.terminalRegion_heq
  have hMetric : HEq (N.toHistory.event i).terminal.metric
      (H.toHistory.event j).terminal.metric :=
    (Surgery.translated_terminal_metric_heq (N.coreEvent i) c).symm.trans
      hPresent.terminalMetric_heq
  exact terminal_parent_centers_and_scales hPresent.incomingStage_eq hOpen hMetric
    hIndex.1 fine.delta coarse.delta hDelta fine.order coarse.order hOrder
    fine.neck coarse.neck hNeck b.val.1 b'.val.1 hIndex.2.1
    b.val.2 b'.val.2 hIndex.2.2
    (static_center_eq_parent_neck_chart fine b)
    (static_center_eq_parent_neck_chart coarse b')
    (fine.recenter_scale b) (coarse.recenter_scale b')

private theorem exists_raw_cap_of_translated_record_necks
    {N H : RetainedCoreHistory.{u}} {i : Fin N.eventCount} {j : Fin H.eventCount}
    (c : ℝ) (pFine pCoarse : CutoffParameters)
    (fine : GeometricCutoffRecord N.toHistory i pFine)
    (coarse : GeometricCutoffRecord H.toHistory j pCoarse)
    (hFine : ∀ b, (fine.static b).hasCanonicalWindow)
    (hfixed : pCoarse.fixed = pFine.fixed)
    (hPresent : ((Surgery.translateRetainedCoreEvent (N.coreEvent i) c).toMetricCutCapEvent).SamePresentation
      (H.toHistory.event j))
    (hDelta : HEq coarse.delta fine.delta)
    (hOrder : HEq coarse.order fine.order)
    (hNeck : HEq coarse.neck fine.neck)
    (b' : (H.toHistory.event j).RetainedBoundaryIndex) :
    ∃ (b : (N.toHistory.event i).RetainedBoundaryIndex)
      (raw : (H.toHistory.event j).PresentedStaticCap pCoarse.fixed
        pFine.modelRadius pFine.modelOrder pFine.modelAccuracy b'),
      HEq b b' ∧ raw.hasCanonicalWindow ∧
      raw.delta = (fine.static b).delta ∧ raw.order = (fine.static b).order ∧
      HEq raw.neck (fine.static b).neck ∧
      HEq raw.witness (fine.static b).witness ∧
      raw.witness.Output = (fine.static b).witness.Output ∧
      HEq raw.witness.metric (fine.static b).witness.metric ∧
      HEq raw.inclusion (fine.static b).inclusion ∧
      HEq raw.witness.cap (fine.static b).witness.cap ∧
      HEq raw.witness.retained (fine.static b).witness.retained ∧
      HEq raw.witness.collapse (fine.static b).witness.collapse ∧
      raw.witness.windowMetric = (fine.static b).witness.windowMetric ∧
      (∀ x : StaticCap.standardCapWindow pFine.modelRadius,
        HEq (raw.window x) ((fine.static b).window x)) ∧
      raw.neck.scale = (coarse.static b').neck.scale ∧
      (∀ z : Topology.Manifold.ThreeBall,
        raw.inclusion (raw.witness.cap z) =
          (coarse.static b').inclusion ((coarse.static b').witness.cap z)) ∧
      (∀ (z : Topology.Manifold.ThreeBall) (y : (H.stage j.succ).Carrier),
        (H.toHistory.event j).transition.trace.presentation
          ((H.toHistory.event j).transition.trace.capping.cap b'.val z) = Sum.inl y →
        raw.inclusion (raw.witness.cap z) = y) ∧
      (∀ x (v z : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel x), raw.witness.metric.inner x v z =
        (H.initialMetric j.succ).inner (raw.inclusion x)
          (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel raw.inclusion x v)
          (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel raw.inclusion x z)) ∧
      ∃ (x₀ : (N.toHistory.event i).incoming.terminalRegularOpen) (δ : ℝ) (k : ℕ)
        (d : normalizedDatum (N.toHistory.event i).terminal.metric x₀ δ k)
        (w : Surgery.StandardCap.CanonicalStaticInsertionWitness d
          pFine.fixed.collarLength pFine.fixed.collar_pos
          pFine.modelRadius pFine.modelOrder pFine.modelAccuracy),
        metricScalarAt (N.toHistory.event i).terminal.metric x₀ = raw.neck.scale ∧
        (∀ x (v z : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel x), w.windowMetric.inner x v z =
          raw.neck.scale * (N.toHistory.event i).outputMetric.inner ((fine.static b).window x)
            (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel (fine.static b).window x v)
            (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel (fine.static b).window x z)) ∧
        (∀ x (v z : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel x), w.windowMetric.inner x v z =
          raw.neck.scale * (H.initialMetric j.succ).inner (raw.window x)
            (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel raw.window x v)
            (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel raw.window x z)) ∧
        ∀ z : Topology.Manifold.ThreeBall, ∃ x : StaticCap.standardCapWindow pFine.modelRadius,
          ‖x.val‖ ≤ DifferentialGeometry.Geometry.Neck.transitionEnd ∧
          raw.window x = raw.inclusion (raw.witness.cap z) := by
  have hOpen : HEq (N.toHistory.event i).incoming.terminalRegularOpen
      (H.toHistory.event j).incoming.terminalRegularOpen :=
    (heq_of_eq (Surgery.translated_terminal_open (N.coreEvent i).incoming c).symm).trans
      hPresent.terminalRegion_heq
  have hMetric : HEq (N.toHistory.event i).terminal.metric
      (H.toHistory.event j).terminal.metric :=
    (Surgery.translated_terminal_metric_heq (N.coreEvent i) c).symm.trans
      hPresent.terminalMetric_heq
  obtain ⟨b, T, htransport⟩ :=
    terminal_cap_family_transport hPresent.incomingStage_eq hPresent.outgoingStage_eq
      hPresent.discarded_eq hPresent.capped_eq hPresent.transition_heq
      hOpen hMetric hPresent.outputMetric_heq hfixed.symm
      (fun b => Surgery.TerminalStaticPresentation.ofPresented (fine.static b)) hFine b'
  have hgeom := htransport.2.2
  have hmaps := hgeom.2.2.2.2
  have hwindow := hmaps.2.2.2.2
  have htail := hwindow.2.2.2.2
  obtain ⟨x₀, δ, k, d, w, hdatum⟩ := htail.2
  let raw : (H.toHistory.event j).PresentedStaticCap pCoarse.fixed
      pFine.modelRadius pFine.modelOrder pFine.modelAccuracy b' :=
    Surgery.TerminalStaticPresentation.toPresented T
  have hcommonScale : raw.neck.scale = (coarse.static b').neck.scale :=
    htail.1.trans (translated_record_static_centers_and_scales c pFine pCoarse
      fine coarse hPresent hDelta hOrder hNeck b b' htransport.1).2
  refine ⟨b, raw, htransport.1, htransport.2.1,
    hgeom.1, hgeom.2.1, hgeom.2.2.1, hgeom.2.2.2.1,
    hmaps.1, hmaps.2.1, hmaps.2.2.1, hmaps.2.2.2.1,
    hwindow.1, hwindow.2.1, hwindow.2.2.1, hwindow.2.2.2.1,
    hcommonScale, ?_, ?_, ?_, x₀, δ, k, d, w,
    hdatum.1, hdatum.2.1, ?_, hdatum.2.2.2⟩
  · intro z
    exact Sum.inl.inj ((raw.cap_eq z).symm.trans ((coarse.static b').cap_eq z))
  · intro z y hy
    exact Sum.inl.inj ((raw.cap_eq z).symm.trans hy)
  · intro x v z
    have hmetric := raw.inclusion_metric x v z
    rw [H.toHistory.event_output j] at hmetric
    exact hmetric
  · intro x v z
    refine (hdatum.2.2.1 x v z).trans ?_
    exact congrArg (fun G : (H.stage j.succ).Metric => raw.neck.scale * G.inner (raw.window x)
      (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel raw.window x v)
      (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel raw.window x z)) (H.toHistory.event_output j)

theorem _root_.DifferentialGeometry.RicciFlow.LongTime.History.PreparedSpatialChain.exists_surgery_with_retained_raw_caps
    {pBase : CutoffParameters} {C : Surgery.ClosedBirthConstants}
    {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric} {Cdist : ℝ≥0}
    (S : PreparedSpatialChain pBase C P g)
    (hS : ∀ n, (S.state n).DistanceData Cdist)
    (εcut Dcut : ℕ → ℝ) (mcut : ℕ → ℕ)
    (W : ∀ n, PreparedSpatialStepRetention (S.state n) (S.state (n + 1))
      (S.accuracy n) (1 / ((n : ℝ) + 2)) (εcut n) (Dcut n) (mcut n))
    (hshift : ∀ n, (S.state (n + 1)).shift =
      (S.state n).history.time (Fin.last (S.state n).history.eventCount))
    (hoffset : ∀ n, (S.state (n + 1)).offset = (S.state n).history.eventCount)
    (hdrop : ∀ n, S.accuracy n ≤
      (S.state n).parameters.delta (Surgery.preparedSpatialHorizon n) / 4)
    (a₀ : ℝ)
    (initialControl : ∀ (H : EventData.ObservedHistory.{u}) (_ : InitialIdentification P g H),
      (∀ x, InFixedHamiltonIveyRegion (H.initialMetric 0) a₀ x) ∧
        ∀ x, -3 / a₀ ≤ metricScalarAt (H.initialMetric 0) x) :
    ∃ (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (q : CutoffParameters) (κ : ℝ → ℝ)
      (records : ∀ n, ∀ i : Fin (F.tower.history n).eventCount,
        GeometricCutoffRecord (F.tower.history n).toHistory i q),
      (
      (
      F.tower = S.tower ∧
      (∀ (n : ℕ) (i : Fin (F.tower.history n).eventCount),
        ((F.tower.history n).toHistory.event i).HasUniformDistanceScalar Cdist) ∧
      (q.fixed = pBase.fixed ∧ q.modelRadius = pBase.modelRadius ∧
        q.modelOrder = pBase.modelOrder ∧ q.modelAccuracy = pBase.modelAccuracy ∧
        q.recenterConstant = pBase.recenterConstant) ∧
      (∀ t : ℝ, 0 < κ t) ∧ Antitone κ ∧
      AntitoneOn q.delta (Ici 0) ∧ AntitoneOn q.neckRadius (Ici 0) ∧
      (∀ n : ℕ, ∀ t ∈ Icc (0 : ℝ) (n : ℝ),
        q.delta t = (S.observation n).parameters.delta t ∧
        q.neckRadius t = (S.observation n).parameters.neckRadius t ∧
        q.protectedRadius t = (S.observation n).parameters.protectedRadius t) ∧
      (∀ (n : ℕ) (i : Fin (F.tower.history n).eventCount)
        (j : Fin (S.observation n).history.eventCount), i.val = j.val →
        HEq (records n i).nominalRadius ((S.observation n).records j).nominalRadius ∧
        HEq (records n i).delta ((S.observation n).records j).delta ∧
        HEq (records n i).order ((S.observation n).records j).order ∧
        HEq (records n i).neck ((S.observation n).records j).neck ∧
        HEq (records n i).static ((S.observation n).records j).static) ∧
      (∀ (n : ℕ) (t : Icc (0 : ℝ) (F.tower.history n).toHistory.horizon)
        (x : ((F.tower.history n).toHistory.stageAt t).Carrier),
        (q.neckRadius t ^ 2)⁻¹ < metricScalarAt
          ((F.tower.history n).toHistory.stageMetric
            ((F.tower.history n).toHistory.activeStage t) t) x →
        ∃ W : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness
          ((F.tower.history n).toHistory.stageMetric
            ((F.tower.history n).toHistory.activeStage t) t)
          C.epsilon (max C.C1s C.Cbirth) (max C.C2s (max C.Cbirth (C.Cgrad : ℝ))) x,
          W.capTubeHasNeckChart C.epsilon) ∧
      (∀ n i b, ((records n i).static b).hasCanonicalWindow) ∧
      (∀ (n : ℕ) (t : ℝ), t ∈ Icc (0 : ℝ) (n : ℝ) →
        (F.tower.history n).NoncollapsedBefore (κ t) C.epsilon t) ∧
      (∃ hc : Monotone (fun n => (F.tower.history n).eventCount),
        ∀ (m n : ℕ) (hmn : m ≤ n),
          (F.tower.initial m).IsPrefixOf (F.tower.initial n) ∧
          ∀ i : Fin (F.tower.history m).eventCount,
            HEq (records n (i.castLE (hc hmn))).nominalRadius (records m i).nominalRadius ∧
            HEq (records n (i.castLE (hc hmn))).delta (records m i).delta ∧
            HEq (records n (i.castLE (hc hmn))).order (records m i).order ∧
            HEq (records n (i.castLE (hc hmn))).neck (records m i).neck ∧
            HEq (records n (i.castLE (hc hmn))).static (records m i).static) ∧
      Filter.Tendsto q.delta Filter.atTop (nhds (0 : ℝ)) ∧
      ∀ η : ℝ, 0 < η → ∃ T : ℝ, 0 < T ∧
        ∀ t : ℝ, T ≤ t → ∀ n : ℕ,
        ∀ i : Fin (F.tower.history n).eventCount,
          (F.tower.history n).time i.succ ∈ Icc (t / 2) t →
          ∀ h, (records n i).nominalRadius h ≤ η * q.neckRadius t
      ) ∧
      (∀ t : ℝ, 0 ≤ t →
        q.delta t = (CutoffParameters.diagonal (fun n => (S.observation n).parameters)).delta t ∧
        q.neckRadius t =
          (CutoffParameters.diagonal (fun n => (S.observation n).parameters)).neckRadius t) ∧
      (∀ t : ℝ, 0 < t → q.delta t < S.diagonalLargerBallAccuracy (2 * t)) ∧
      (∀ n, (∀ x, InFixedHamiltonIveyRegion ((F.tower.history n).initialMetric 0) a₀ x) ∧
        ∀ x, -3 / a₀ ≤ metricScalarAt ((F.tower.history n).initialMetric 0) x) ∧
      (∀ m : ℕ, ∀ i : Fin (S.state (m + 1)).native.eventCount,
        let s := (S.state (m + 1)).native.time i.succ + (S.state (m + 1)).shift;
        s ∈ Ioc (Surgery.preparedSpatialHorizon m) ((3 : ℝ) ^ m) ∧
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
            (fun z => Surgery.translatePresentedStaticCap
              ((S.state (m + 1)).native.coreEvent i) (S.state (m + 1)).shift
              ((((W m).fineRecords i).restrictModelWindow ((W m).fineWindows i)
                (S.state m).parameters.modelRadius_pos
                (W m).full_radius (W m).full_order (W m).full_accuracy).static z))) ∧
      (∀ (m n : ℕ) (j : Fin ((F.tower.history n).eventCount + 1)),
        (S.state (m + 1)).offset ≤ j.val →
        ∀ (y : ((F.tower.history n).stage j).Carrier) (s : ℝ),
          s ∈ Ioo ((F.tower.history n).time j)
            ((F.tower.history n).toHistory.stageEndTime j) →
          s < (3 : ℝ) ^ (m + 1) →
          ((S.state (m + 1)).radius ^ 2)⁻¹ <
            metricScalarAt ((F.tower.history n).toHistory.stageMetric j s) y →
          |derivWithin (fun u =>
            metricScalarAt ((F.tower.history n).toHistory.stageMetric j u) y) (Iic s) s| ≤
            C.Ctime * metricScalarAt ((F.tower.history n).toHistory.stageMetric j s) y ^ 2)
      ) ∧
      (∀ (n : ℕ) (j : Fin (F.tower.history n).eventCount),
        ∃ m : ℕ, m ≤ n ∧ ∃ i : Fin (S.state (m + 1)).native.eventCount,
          (S.state m).history.eventCount ≤ j.val ∧
          j.val < (S.state (m + 1)).history.eventCount ∧
          j.val = ((S.state (m + 1)).affine.eventIndex i).val ∧
          (F.tower.history n).time j.succ =
            (S.state (m + 1)).native.time i.succ + (S.state (m + 1)).shift ∧
          (F.tower.history n).time j.succ ∈
            Ioc (Surgery.preparedSpatialHorizon m) ((3 : ℝ) ^ m) ∧
          ((Surgery.translateRetainedCoreEvent ((S.state (m + 1)).native.coreEvent i)
            (S.state (m + 1)).shift).toMetricCutCapEvent).SamePresentation
              ((F.tower.history n).toHistory.event j) ∧
          q.delta ((F.tower.history n).time j.succ) = S.accuracy m ∧
          Dcut m ≤ (W m).fineParameters.modelRadius ∧
          mcut m ≤ (W m).fineParameters.modelOrder ∧
          (W m).fineParameters.modelAccuracy ≤ εcut m ∧
          ∀ b' : ((F.tower.history n).toHistory.event j).RetainedBoundaryIndex,
            ∃ (b : ((S.state (m + 1)).native.toHistory.event i).RetainedBoundaryIndex)
              (raw : ((F.tower.history n).toHistory.event j).PresentedStaticCap q.fixed
                (W m).fineParameters.modelRadius (W m).fineParameters.modelOrder (W m).fineParameters.modelAccuracy b'),
              HEq b b' ∧ raw.hasCanonicalWindow ∧
              raw.delta = (((W m).fineRecords i).static b).delta ∧ raw.order = (((W m).fineRecords i).static b).order ∧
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
              (∀ z : Topology.Manifold.ThreeBall,
                raw.inclusion (raw.witness.cap z) =
                  ((records n j).static b').inclusion (((records n j).static b').witness.cap z)) ∧
              (∀ (z : Topology.Manifold.ThreeBall) (y : ((F.tower.history n).stage j.succ).Carrier),
                ((F.tower.history n).toHistory.event j).transition.trace.presentation
                  (((F.tower.history n).toHistory.event j).transition.trace.capping.cap b'.val z) = Sum.inl y →
                raw.inclusion (raw.witness.cap z) = y) ∧
              (∀ x (v z : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel x), raw.witness.metric.inner x v z =
                ((F.tower.history n).initialMetric j.succ).inner (raw.inclusion x)
                  (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel raw.inclusion x v)
                  (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel raw.inclusion x z)) ∧
              ∃ (x₀ : ((S.state (m + 1)).native.toHistory.event i).incoming.terminalRegularOpen) (δ : ℝ) (k : ℕ)
                (d : normalizedDatum ((S.state (m + 1)).native.toHistory.event i).terminal.metric x₀ δ k)
                (w : Surgery.StandardCap.CanonicalStaticInsertionWitness d
                  (W m).fineParameters.fixed.collarLength (W m).fineParameters.fixed.collar_pos
                  (W m).fineParameters.modelRadius (W m).fineParameters.modelOrder (W m).fineParameters.modelAccuracy),
                metricScalarAt ((S.state (m + 1)).native.toHistory.event i).terminal.metric x₀ = raw.neck.scale ∧
                (∀ x (v z : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel x), w.windowMetric.inner x v z =
                  raw.neck.scale * ((S.state (m + 1)).native.toHistory.event i).outputMetric.inner ((((W m).fineRecords i).static b).window x)
                    (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel (((W m).fineRecords i).static b).window x v)
                    (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel (((W m).fineRecords i).static b).window x z)) ∧
                (∀ x (v z : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel x), w.windowMetric.inner x v z =
                  raw.neck.scale * ((F.tower.history n).initialMetric j.succ).inner (raw.window x)
                    (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel raw.window x v)
                    (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel raw.window x z)) ∧
                ∀ z : Topology.Manifold.ThreeBall, ∃ x : StaticCap.standardCapWindow (W m).fineParameters.modelRadius,
                  ‖x.val‖ ≤ DifferentialGeometry.Geometry.Neck.transitionEnd ∧
                  raw.window x = raw.inclusion (raw.witness.cap z)) := by
  obtain ⟨F, q, κ, records, hOld⟩ :=
    S.exists_surgery_with_retained_quality hS εcut Dcut mcut W hshift hoffset
      hdrop a₀ initialControl
  have hTower : F.tower = S.tower := hOld.1.1
  have hfixed : q.fixed = pBase.fixed := hOld.1.2.2.1.1
  have hForward := hOld.2.2.2.2.1
  refine ⟨F, q, κ, records, hOld, ?_⟩
  clear hOld
  intro n j
  obtain ⟨m, hm⟩ :=
    S.exists_native_birth_block_of_observation_event hoffset hTower n j
  obtain ⟨i, hBlock⟩ := hm.2
  have hindex := hBlock.2.2.1
  have hbirth := hBlock.2.2.2.1
  have hblock := hBlock.2.2.2.2
  have hPresent := hblock.2.2
  have hEntry := hForward m i
  clear hTower hForward
  obtain ⟨j', hrecord⟩ :=
    hEntry.2.2.2.2.2 n (hbirth.symm.trans_le hblock.2.1)
  have hFields := hrecord.2.2.2
  have hj : j' = j := Fin.ext (hrecord.1.trans hindex.symm)
  have hData :
      HEq (records n j).delta ((W m).fineRecords i).delta ∧
      HEq (records n j).order ((W m).fineRecords i).order ∧
      HEq (records n j).neck ((W m).fineRecords i).neck :=
    hj ▸ ⟨hFields.1, hFields.2.1, hFields.2.2.1⟩
  have hδ : q.delta ((F.tower.history n).time j.succ) = S.accuracy m :=
    (congrArg q.delta hbirth).trans hEntry.2.1
  refine ⟨m, hm.1, i, hBlock.1, hBlock.2.1, hindex, hbirth, hblock.1, hPresent, hδ,
    (W m).fine_radius, (W m).fine_order, (W m).fine_accuracy, ?_⟩
  intro b'
  exact exists_raw_cap_of_translated_record_necks (S.state (m + 1)).shift
    (W m).fineParameters q ((W m).fineRecords i) (records n j)
    ((W m).fineWindows i) (hfixed.trans (W m).fine_fixed.symm)
    hPresent hData.1 hData.2.1 hData.2.2 b'

private theorem raw_cap_request_premise_of_selected_family
    {H : RetainedCoreHistory.{u}} {j : Fin H.eventCount}
    {q pFine : CutoffParameters}
    (coarse : GeometricCutoffRecord H.toHistory j q)
    (εreq Rreq : ℝ) (mreq : ℕ)
    (hR : Rreq ≤ pFine.modelRadius) (hm : mreq ≤ pFine.modelOrder)
    (hε : pFine.modelAccuracy ≤ εreq)
    (raw : ∀ b : (H.toHistory.event j).RetainedBoundaryIndex,
      (H.toHistory.event j).PresentedStaticCap q.fixed
        pFine.modelRadius pFine.modelOrder pFine.modelAccuracy b)
    (hCanonical : ∀ b, (raw b).hasCanonicalWindow)
    (hScale : ∀ b, (raw b).neck.scale = (coarse.static b).neck.scale) :
    ∀ b : (H.toHistory.event j).RetainedBoundaryIndex,
      ∃ (Dbig ζ : ℝ) (m : ℕ)
        (R : (H.toHistory.event j).PresentedStaticCap q.fixed Dbig m ζ b),
        Rreq ≤ Dbig ∧ mreq ≤ m ∧ ζ ≤ εreq ∧ R.hasCanonicalWindow ∧
          R.neck.scale = (coarse.static b).neck.scale := by
  intro b
  exact ⟨pFine.modelRadius, pFine.modelAccuracy, pFine.modelOrder, raw b,
    hR, hm, hε, hCanonical b, hScale b⟩

end DifferentialGeometry.RicciFlow.LongTime.History.PreparedSpatial
