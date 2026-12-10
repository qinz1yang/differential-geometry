module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Kappa.KappaNoEventWindow
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Outer.BlockStepDefs
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.PresentedStaticCapRestrictionPort
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.StandardCap.WindowMetricGeometry
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.History.CutoffRecordConcatenation
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.History.EventTimeTranslation
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.History.TerminalTimeTranslation
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.History.PreparedSpatial.LargerBallAccuracyPort
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.History.PreparedSpatial.StepRetention
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.History.PreparedSpatialChain
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.History.PreparedSpatialStatePort
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.SurgerySupplies
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.BoundedCurvatureAtDistanceConstants
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.History.HistoryEventControl
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.CutoffParameterGluing
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.CanonicalCapWindows
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.CanonicalNeighborhoodContinuationLeaves
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.CutoffRecordGeometry
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.GeometricCutoff
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.RetainedCoreTower
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Kappa.KappaFineCapContracts

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.RicciFlow.Surgery
open scoped Manifold ContDiff NNReal

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

section Translate

theorem normalizedNeck_scale_eq_of_heq {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}}
    {U V : TopologicalSpace.Opens P.Carrier} (hUV : U = V)
    {h : SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel U} {h' : SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel V}
    (hh : HEq h h') {δ δ' : ℝ} {k k' : ℕ} (hδ : δ = δ') (hk : k = k')
    {N : DifferentialGeometry.Geometry.Neck.StaticCap.NormalizedNeck h δ k} {N' : DifferentialGeometry.Geometry.Neck.StaticCap.NormalizedNeck h' δ' k'} (hN : HEq N N') :
    N.scale = N'.scale := by
  subst hUV hδ hk
  obtain rfl := eq_of_heq hh
  obtain rfl := eq_of_heq hN
  rfl

theorem capPoint_eq_of_heq {P Q : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}}
    {U V : TopologicalSpace.Opens P.Carrier} (hUV : U = V)
    {h : SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel U} {h' : SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel V}
    (hh : HEq h h') {δ δ' : ℝ} {k k' : ℕ} (hδ : δ = δ') (hk : k = k')
    {N : DifferentialGeometry.Geometry.Neck.StaticCap.NormalizedNeck h δ k} {N' : DifferentialGeometry.Geometry.Neck.StaticCap.NormalizedNeck h' δ' k'} (hN : HEq N N')
    {fixed : DifferentialGeometry.Geometry.Neck.StaticCap.StaticCapScaffold} {D ε : ℝ} {m : ℕ}
    {w : DifferentialGeometry.Geometry.Neck.StaticCap.StaticCapWitness N fixed D m ε} {w' : DifferentialGeometry.Geometry.Neck.StaticCap.StaticCapWitness N' fixed D m ε} (hw : HEq w w')
    {f : C(w.Output, Q.Carrier)} {f' : C(w'.Output, Q.Carrier)} (hf : HEq f f')
    (z : Topology.Manifold.ThreeBall) : f (w.cap z) = f' (w'.cap z) := by
  subst hUV hδ hk
  obtain rfl := eq_of_heq hh
  obtain rfl := eq_of_heq hN
  obtain rfl := eq_of_heq hw
  obtain rfl := eq_of_heq hf
  rfl

variable {P Q : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {a s : ℝ} (E : RetainedCoreEvent P Q a s) (c : ℝ)
  {fixed : DifferentialGeometry.Geometry.Neck.StaticCap.StaticCapScaffold} {D ε : ℝ} {m : ℕ}
  {b : E.toMetricCutCapEvent.RetainedBoundaryIndex}

theorem translatePresentedStaticCap_scale
    (S : E.toMetricCutCapEvent.PresentedStaticCap fixed D m ε b) :
    (translatePresentedStaticCap E c S).neck.scale = S.neck.scale := by
  obtain ⟨hδ, hk, hN, -⟩ := translatePresentedStaticCap_geometry E c S
  exact normalizedNeck_scale_eq_of_heq (translated_terminal_open E.incoming c)
    (translated_terminal_metric_heq E c) hδ hk hN

theorem translatePresentedStaticCap_capPoint
    (S : E.toMetricCutCapEvent.PresentedStaticCap fixed D m ε b) (z : Topology.Manifold.ThreeBall) :
    (translatePresentedStaticCap E c S).inclusion
        ((translatePresentedStaticCap E c S).witness.cap z) =
      S.inclusion (S.witness.cap z) := by
  obtain ⟨hδ, hk, hN, hw, -, -, hf, -⟩ := translatePresentedStaticCap_geometry E c S
  exact capPoint_eq_of_heq (translated_terminal_open E.incoming c)
    (translated_terminal_metric_heq E c) hδ hk hN hw hf z

end Translate

theorem fineCapRealization_of_retention {pBase : CutoffParameters}
    {C : ClosedBirthConstants} {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric} {E B Bnext : ℝ}
    {L : History.PreparedSpatialState pBase C P g E B} {R : History.PreparedSpatialState pBase C P g B Bnext}
    {d eta εcut Dcut : ℝ} {mcut : ℕ}
    (W : History.PreparedSpatial.PreparedSpatialStepRetention L R d eta εcut Dcut mcut) (i : Fin R.native.eventCount)
    (b : (R.native.toHistory.event i).RetainedBoundaryIndex) :
    FineCapRealization
      (translatePresentedStaticCap (R.native.coreEvent i) R.shift
        (((W.fineRecords i).restrictModelWindow (W.fineWindows i)
          L.parameters.modelRadius_pos W.full_radius W.full_order W.full_accuracy).static b))
      W.fineParameters.modelRadius W.fineParameters.modelOrder
      W.fineParameters.modelAccuracy := by
  have h1 := translatePresentedStaticCap_scale (R.native.coreEvent i) R.shift
    (((W.fineRecords i).restrictModelWindow (W.fineWindows i)
      L.parameters.modelRadius_pos W.full_radius W.full_order W.full_accuracy).static b)
  have h2 := translatePresentedStaticCap_scale (R.native.coreEvent i) R.shift
    ((W.fineRecords i).static b)
  have hc1 := translatePresentedStaticCap_capPoint (R.native.coreEvent i) R.shift
    (((W.fineRecords i).restrictModelWindow (W.fineWindows i)
      L.parameters.modelRadius_pos W.full_radius W.full_order W.full_accuracy).static b)
  have hc2 := translatePresentedStaticCap_capPoint (R.native.coreEvent i) R.shift
    ((W.fineRecords i).static b)
  exact DifferentialGeometry.RicciFlow.Surgery.StandardCap.fineCapRealization_of_sameCap
    (translatePresentedStaticCap (R.native.coreEvent i) R.shift
      (((W.fineRecords i).restrictModelWindow (W.fineWindows i)
        L.parameters.modelRadius_pos W.full_radius W.full_order W.full_accuracy).static b))
    (translatePresentedStaticCap (R.native.coreEvent i) R.shift ((W.fineRecords i).static b))
    (translatePresentedStaticCap_canonical _ _ _ (W.fineWindows i b)) (h2.trans h1.symm)
    (fun z => (hc2 z).trans (hc1 z).symm)

section Raw

variable {P Q : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {a s : ℝ} {E : EventData.MetricCutCapEvent P Q a s}
  {fixed : DifferentialGeometry.Geometry.Neck.StaticCap.StaticCapScaffold}

theorem fineCapRealization_of_raw {D ε : ℝ} {m : ℕ} {b : E.RetainedBoundaryIndex}
    (S : E.PresentedStaticCap fixed D m ε b) {Df εf : ℝ} {mf : ℕ}
    (raw : E.PresentedStaticCap fixed Df mf εf b) (hcan : raw.hasCanonicalWindow)
    (hscale : raw.neck.scale = S.neck.scale)
    (hcap : ∀ z, raw.inclusion (raw.witness.cap z) = S.inclusion (S.witness.cap z))
    {R₀ ε₀ : ℝ} {m₀ : ℕ} (hR₀ : DifferentialGeometry.Geometry.Neck.transitionEnd < R₀) (hD : R₀ ≤ Df)
    (hm : m₀ ≤ mf) (hε : εf ≤ ε₀) : FineCapRealization S R₀ m₀ ε₀ :=
  DifferentialGeometry.RicciFlow.Surgery.StandardCap.FineCapRealization.mono
    (DifferentialGeometry.RicciFlow.Surgery.StandardCap.fineCapRealization_of_sameCap
      S raw hcan hscale hcap)
    (DifferentialGeometry.Geometry.Neck.transitionEnd_pos.trans hR₀) hD (by linarith) hm hε

theorem uniformCaps_of_raw {D₀ ε₀ : ℝ} {m₀ : ℕ}
    (S₀ : ∀ c : E.RetainedBoundaryIndex, E.PresentedStaticCap fixed D₀ m₀ ε₀ c)
    {Df εf : ℝ} {mf : ℕ}
    (hraw : ∀ c, ∃ raw : E.PresentedStaticCap fixed Df mf εf c,
      raw.hasCanonicalWindow ∧ raw.neck.scale = (S₀ c).neck.scale)
    (req : ℝ × ℝ × ℕ × ℝ) (hD : req.2.1 ≤ Df) (hm : req.2.2.1 ≤ mf) (hε : εf ≤ req.1) :
    ∃ (Dcap εcap : ℝ) (ncap : ℕ) (S : ∀ c : E.RetainedBoundaryIndex,
        E.PresentedStaticCap fixed Dcap ncap εcap c),
      req.2.1 ≤ Dcap ∧ req.2.2.1 ≤ ncap ∧ εcap ≤ req.1 ∧
      (∀ c, (S c).hasCanonicalWindow) ∧ ∀ c, (S c).neck.scale = (S₀ c).neck.scale := by
  choose raw hcan hsc using hraw
  exact ⟨Df, εf, mf, raw, hD, hm, hε, hcan, hsc⟩

theorem blockCaps_of_raw {D₀ ε₀ : ℝ} {m₀ : ℕ}
    (S₀ : ∀ c : E.RetainedBoundaryIndex, E.PresentedStaticCap fixed D₀ m₀ ε₀ c)
    {Df εf : ℝ} {mf : ℕ}
    (hraw : ∀ c, ∃ raw : E.PresentedStaticCap fixed Df mf εf c,
      raw.hasCanonicalWindow ∧ raw.neck.scale = (S₀ c).neck.scale)
    (req : ℝ × ℝ × ℕ × ℝ) (hD : req.2.1 ≤ Df) (hm : req.2.2.1 ≤ mf) (hε : εf ≤ req.1) :
    ∀ c : E.RetainedBoundaryIndex,
      ∃ (Dbig ζ : ℝ) (n : ℕ) (S : E.PresentedStaticCap fixed Dbig n ζ c),
        req.2.1 ≤ Dbig ∧ req.2.2.1 ≤ n ∧ ζ ≤ req.1 ∧ S.hasCanonicalWindow ∧
          S.neck.scale = (S₀ c).neck.scale := by
  intro c
  obtain ⟨raw, hcan, hsc⟩ := hraw c
  exact ⟨Df, εf, mf, raw, hD, hm, hε, hcan, hsc⟩

end Raw

def joinRequest (r₁ r₂ : ℝ × ℝ × ℕ × ℝ) : ℝ × ℝ × ℕ × ℝ :=
  (min r₁.1 r₂.1, max r₁.2.1 r₂.2.1, max r₁.2.2.1 r₂.2.2.1, min r₁.2.2.2 r₂.2.2.2)

def k3Request (c : ℝ × ℝ × ℝ × ℕ) : ℝ × ℝ × ℕ × ℝ :=
  (c.2.1, c.2.2.1, c.2.2.2, c.1)

theorem diagonalLargerBallAccuracy_eq {pBase : CutoffParameters}
    {C : ClosedBirthConstants} {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    (S : History.PreparedSpatialChain pBase C P g) (q : CutoffParameters)
    (hq : ∀ t : ℝ, 0 ≤ t →
      q.delta t = (CutoffParameters.diagonal (fun n => (S.observation n).parameters)).delta t)
    (A s : ℝ) : S.diagonalLargerBallAccuracy A = diagonalAccuracy q.delta A s := by
  unfold History.PreparedSpatialChain.diagonalLargerBallAccuracy diagonalAccuracy
  rw [hq _ (le_max_left 0 _)]

theorem lt_of_accuracyGuard {pBase : CutoffParameters}
    {C : ClosedBirthConstants} {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    (S : History.PreparedSpatialChain pBase C P g) (q : CutoffParameters)
    (hq : ∀ t : ℝ, 0 ≤ t →
      q.delta t = (CutoffParameters.diagonal (fun n => (S.observation n).parameters)).delta t)
    {s A : ℝ} {m : ℕ} (hA : 0 < A)
    (hguardS : ∀ A : ℝ, 0 < A → q.delta s < S.diagonalLargerBallAccuracy A →
      A < 12 * (3 : ℝ) ^ m)
    (hguard : q.delta s < diagonalAccuracy q.delta A s) : A < 12 * (3 : ℝ) ^ m :=
  hguardS A hA (by rwa [diagonalLargerBallAccuracy_eq S q hq])

theorem cutoffBarrierConst_mono {A A' : ℝ} (hA : 0 ≤ A) (hAA : A ≤ A') :
    cutoffBarrierConst A ≤ cutoffBarrierConst A' := by
  unfold cutoffBarrierConst
  have hc : 0 ≤ 160 * DifferentialGeometry.Analysis.Calculus.Cutoff.Profile.derivBound ^ 2 + 3 / 40 := by
    positivity
  exact DifferentialGeometry.Analysis.Calculus.Cutoff.SingularBarrier.monotoneOn_bound
    (a := 2 * A + 160 * DifferentialGeometry.Analysis.Calculus.Cutoff.Profile.derivBound ^ 2 + 3 / 40)
    (b := 2 * A' + 160 * DifferentialGeometry.Analysis.Calculus.Cutoff.Profile.derivBound ^ 2 + 3 / 40)
    (by
      change (0 : ℝ) ≤ 2 * A + 160 * DifferentialGeometry.Analysis.Calculus.Cutoff.Profile.derivBound ^ 2 + 3 / 40
      linarith)
    (by
      change (0 : ℝ) ≤ 2 * A' + 160 * DifferentialGeometry.Analysis.Calculus.Cutoff.Profile.derivBound ^ 2 + 3 / 40
      linarith)
    (by linarith)

variable {pBase : CutoffParameters} {C : ClosedBirthConstants}
  {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}

theorem tower_of_blockSteps_policy {Cdist : ℝ≥0} {cMax Dstar εReserve : ℝ}
    (Q : ∀ j (X : BlockState pBase C P g j), BlockLookahead X → BlockRequest →
      Prop)
    (hW0 : ∀ j, ∀ X : BlockState pBase C P g j, Inv Cdist cMax Dstar εReserve X →
      ∀ ℓ : BlockLookahead X, LookaheadReady Cdist cMax Dstar εReserve X ℓ →
        ∃ req : BlockRequest, RequestReady X req ∧ Q j X ℓ req)
    (hstep : ∀ j, BlockStep pBase C P g Cdist cMax Dstar εReserve j)
    (X₀ : BlockState pBase C P g 0) (hX₀ : Inv Cdist cMax Dstar εReserve X₀)
    (hhist : X₀.history = RetainedCoreHistory.atZero P g) (hrad : X₀.radius ≤ 1) :
    ∃ T : BlockTower pBase C P g Cdist cMax Dstar εReserve,
      T.block 0 = X₀ ∧ ∀ j, Q j (T.block j) (T.lookahead j) (T.request j) := by
  classical
  let Certified (n : ℕ) :=
    {X : BlockState pBase C P g n // Inv Cdist cMax Dstar εReserve X}
  let look (n : ℕ) (X : Certified n) : BlockLookahead X.1 :=
    Classical.choose (hstep n X.1 X.2)
  have look_spec (n : ℕ) (X : Certified n) :=
    Classical.choose_spec (hstep n X.1 X.2)
  let req (n : ℕ) (X : Certified n) : BlockRequest :=
    Classical.choose (hW0 n X.1 X.2 (look n X) (look_spec n X).1)
  have req_spec (n : ℕ) (X : Certified n) :
      RequestReady X.1 (req n X) ∧ Q n X.1 (look n X) (req n X) :=
    Classical.choose_spec (hW0 n X.1 X.2 (look n X) (look_spec n X).1)
  have ext (n : ℕ) (X : Certified n) := (look_spec n X).2 (req n X) (req_spec n X).1
  let next (n : ℕ) (X : Certified n) : Certified (n + 1) :=
    ⟨Classical.choose (ext n X), (Classical.choose_spec (Classical.choose_spec (ext n X))).2⟩
  let acc (n : ℕ) (X : Certified n) : ℝ := Classical.choose (Classical.choose_spec (ext n X))
  have next_spec (n : ℕ) (X : Certified n) :
      PhysicalExtension X.1 (next n X).1 (look n X) (req n X) (acc n X) :=
    (Classical.choose_spec (Classical.choose_spec (ext n X))).1
  let chain : ∀ n : ℕ, Certified n := fun n => Nat.rec ⟨X₀, hX₀⟩ (fun n X => next n X) n
  exact ⟨{ block := fun n => (chain n).1
           lookahead := fun n => look n (chain n)
           request := fun n => req n (chain n)
           accuracy := fun n => acc n (chain n)
           inv := fun n => (chain n).2
           ready := fun n => ⟨(look_spec n (chain n)).1, (req_spec n (chain n)).1⟩
           extension := fun n => next_spec n (chain n)
           initial_history := hhist
           initial_radius_le := hrad }, rfl, fun n => (req_spec n (chain n)).2⟩

end DifferentialGeometry.RicciFlow.LongTime
