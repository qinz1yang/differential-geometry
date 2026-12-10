module

public import Batteries.Tactic.OpenPrivate
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.StandardCap.StaticCapWitness
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.FinitePresentedStaticCap
public import DifferentialGeometry.Topology.ThreeManifold.LocallyPathConnected
import all Mathlib.Algebra.Group.Action.Units
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Order.GroupWithZero.Basic
import all Mathlib.Algebra.Order.GroupWithZero.Defs
import all Mathlib.Algebra.Order.Ring.Defs
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Units
import all Mathlib.Analysis.Normed.Group.Constructions
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.RCLike.Lemmas
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Basic.FunLike.Equiv
import all Mathlib.Data.Set.BooleanAlgebra
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
import all Mathlib.LinearAlgebra.Ray
import all Mathlib.Order.Notation
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Ineq
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Topology.Algebra.Ring.Real

open DifferentialGeometry.Topology.Manifold.Background

@[expose] public section

open scoped EuclideanSpace


section

noncomputable section
open Set Function TopologicalSpace Manifold
open DifferentialGeometry DifferentialGeometry.Geometry.Neck
open DifferentialGeometry.Topology.ThreeManifold.Surgery
open DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.RicciFlow.Surgery.StandardCap
open scoped Manifold ContDiff

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

def chooseDependentFamilyWithRetainedProperties
    {α : Type*} {β : Type*} {γ : β → Type*}
    {p : α → Prop} {q₁ q₂ q₃ q₄ q₅ : (a : α) → (b : β) → γ b → Prop}
    (h : ∃ a, p a ∧ ∀ b, ∃ c,
      q₁ a b c ∧ q₂ a b c ∧ q₃ a b c ∧ q₄ a b c ∧ q₅ a b c) :
    Σ a, {s : ∀ b, γ b // p a ∧ ∀ b,
      q₁ a b (s b) ∧ q₂ a b (s b) ∧ q₃ a b (s b) ∧ q₅ a b (s b)} := by
  classical
  exact ⟨h.choose, ⟨fun b => (h.choose_spec.2 b).choose,
    h.choose_spec.1, fun b =>
      ⟨(h.choose_spec.2 b).choose_spec.1, (h.choose_spec.2 b).choose_spec.2.1,
        (h.choose_spec.2 b).choose_spec.2.2.1, (h.choose_spec.2 b).choose_spec.2.2.2.2⟩⟩⟩

variable {M : Type u} [TopologicalSpace M] [T2Space M] [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace M]
  [hSmooth : IsManifold ThreeModel ∞ M] [CompactSpace M]
  {ι : Type} [Fintype ι] {precision : ι → ℝ}
  (hδ : ∀ i, 0 < precision i) (hδ1 : ∀ i, precision i < 1)
  (f : ∀ i : ι, bufferedCylinder (precision i) → M)
  (hf : ∀ i, _root_.Topology.IsOpenEmbedding (f i))
  (hdisj : Pairwise fun i j => Disjoint (range (f i)) (range (f j)))
  (hs : ∀ i, IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ)) ThreeModel ∞ (f i))
  (R : Set (ConnectedComponents (cutCore f)))
  (o : SmoothOrientation ThreeModel M)
  (hnontrivial : Nonempty ι ∨ Nonempty (retainedCore f Rᶜ))

local notation "Q" => FiniteCapQuotient transitionEnd_pos hδ f
  (fun i => _root_.Topology.IsEmbedding.injective
    (_root_.Topology.IsOpenEmbedding.toIsEmbedding (hf i))) hdisj
local notation "T" => DifferentialGeometry.Topology.ThreeManifold.TubeSystem.ofBufferedCharts hδ hδ1 f hf hdisj
open scoped LocallyPathConnectedSpace
local notation "Ret" => finiteCapRetained transitionEnd_pos hδ f hf hdisj R
local notation "Disc" => finiteCapDiscarded transitionEnd_pos hδ f hf hdisj R
local notation "Bidx" => {b : ι × Bool // cuttingSphereComponent hδ f hf hdisj b ∈ R}

attribute [local instance] threeBallChartedSpace threeBall_isManifold

variable {t₀ t₁ : ℝ} {fixed : StaticCap.StaticCapScaffold} {D ε : ℝ} {m : ℕ}

theorem exists_presentedStaticCap_neck_heq_window_eq_coordinates_of_finiteMetricEvent (hD : 0 < D) :
    letI : ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace Q :=
      finiteCapChartedSpace ThreeModel finrank_threeSpace_eq_three transitionEnd_pos hδ f hf hdisj
    letI : IsManifold ThreeModel ∞ Q :=
      finiteCapQuotient_isManifold finrank_threeSpace_eq_three transitionEnd_pos hδ f hf hdisj hs
    letI : T2Space Q := finiteCapQuotient_t2Space transitionEnd_pos hδ f hf hdisj
    letI : CompactSpace Q := finiteCapQuotient_compactSpace transitionEnd_pos hδ f hf hdisj
    letI : CompactSpace Ret :=
      (finiteCapRetained_discarded_compactSpace transitionEnd_pos hδ f hf hdisj R).1
    letI : CompactSpace Disc :=
      (finiteCapRetained_discarded_compactSpace transitionEnd_pos hδ f hf hdisj R).2
    ∀ (oQ : SmoothOrientation ThreeModel Q) (oRet : SmoothOrientation ThreeModel Ret)
      (oDisc : SmoothOrientation ThreeModel Disc)
      (E : EventData.MetricCutCapEvent (DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.ofSmoothOrientation M o)
        (DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.ofSmoothOrientation Ret oRet) t₀ t₁)
      (A : (ι × Bool) → DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace ≃ₗᵢ[ℝ] DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace)
      (B : (ι × Bool) → ThreeBall ≃ₜ ThreeBall)
      (a : (ι × Bool) → DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2 ≃ₘ⟮𝓡 2, 𝓡 2⟯ DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2)
      (hboundary : ∀ b y, B b (sphereToThreeBall y) = sphereToThreeBall (a b y)),
      (∀ b x, (B b x : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) = A b x) →
      E.discarded = DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.ofSmoothOrientation Disc oDisc →
      E.capped = DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.ofSmoothOrientation Q oQ →
      HEq E.transition.trace
        ((DifferentialGeometry.Topology.ThreeManifold.CutCapTopology.ofBufferedFiniteCaps transitionEnd_pos hδ hδ1 f hf hdisj R hnontrivial).reparametrizeCaps B (fun b => (a b).toHomeomorph) hboundary) →
      ∀ (hRet : MapsTo (Subtype.val : cutCore f → M) (retainedCore f R)
          {x : M | x ∈ E.incoming.terminalRegularRegion})
        (c : ℝ) (hc : 4 ≤ c) (x₀ : ι → E.incoming.terminalRegularOpen) (order : ι → ℕ)
        (d₀ : ∀ i, normalizedDatum E.terminal.metric (x₀ i) (precision i) (order i))
        (hOriginal : ∀ i, f i = neckAmbientMap E.incoming.terminalRegularOpen (d₀ i))
        (k' : Bidx → ℕ)
        (hrec : ∀ b : Bidx, (c * precision b.val.1)⁻¹ + 1 ≤ (precision b.val.1)⁻¹)
        (d : ∀ b : Bidx, normalizedDatum E.terminal.metric
          ((d₀ b.val.1).offsetPoint (cuttingSign_sq b.val.2)) (c * precision b.val.1) (k' b))
        (hmap : ∀ b : Bidx, (d b).map =
          (d₀ b.val.1).recenteringMap (cuttingSign_sq b.val.2) (hrec b))
        (hside : ∀ b : Bidx, (d b).retainedSide = true)
        (w : ∀ b : Bidx,
          CanonicalStaticInsertionWitness (d b) fixed.collarLength fixed.collar_pos D m ε),
        E.outputMetric = finiteFullPreparedMetric ThreeModel hδ f hf hdisj hs
          E.incoming.terminalRegularOpen E.terminal.metric R hRet c hc x₀ order d₀
          hOriginal hrec d hmap hside w →
        ∃ e : E.RetainedBoundaryIndex ≃ Bidx,
          (∀ b, HEq b.val (e b).val) ∧
          ∀ b : E.RetainedBoundaryIndex,
            ∃ S : E.PresentedStaticCap fixed D m ε b,
              S.delta = c * precision (e b).val.1 ∧ S.order = k' (e b) ∧
              HEq S.neck (d (e b)).oriented.toNormalizedNeck ∧
              S.witness.HasRadialCoordinates ∧
              ∀ u : StaticCap.standardCapWindow D,
                S.inclusion (S.witness.window u) =
                  finiteFullWitnessMap ThreeModel (by simp) transitionEnd_pos
                    hδ f hf hdisj hs R c hc (e b) ((w (e b)).window u) := by
  let : ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace Q :=
    finiteCapChartedSpace ThreeModel finrank_threeSpace_eq_three transitionEnd_pos hδ f hf hdisj
  let : IsManifold ThreeModel ∞ Q :=
    finiteCapQuotient_isManifold finrank_threeSpace_eq_three transitionEnd_pos hδ f hf hdisj hs
  let : T2Space Q := finiteCapQuotient_t2Space transitionEnd_pos hδ f hf hdisj
  let : CompactSpace Q := finiteCapQuotient_compactSpace transitionEnd_pos hδ f hf hdisj
  let : CompactSpace Ret :=
    (finiteCapRetained_discarded_compactSpace transitionEnd_pos hδ f hf hdisj R).1
  let : CompactSpace Disc :=
    (finiteCapRetained_discarded_compactSpace transitionEnd_pos hδ f hf hdisj R).2
  intro oQ oRet oDisc E A B a hboundary hB hDisc hCap htrace
  rcases E with @⟨discarded, capped, X, G, gLimit, gRet, old, holdc, holdr, oldcharts,
    oldsmooth, oldinduced, oldTerminal, oldTerminaleq, oldOutput, oldOutputeq,
    oldMetric, oldContains, oldMeet⟩
  dsimp only at hDisc hCap htrace
  subst discarded
  subst capped
  rcases X with @⟨trace, sourceNonempty, tubesSmooth, coreCharts, coreSmooth, coreInduced,
    coreBoundary, coreInclusion, ballCharts, ballSmooth, ballInduced, ballBoundary,
    capSmooth, attaching, attachingEq, corePositive, capPositive, presentation,
    presentationEq, presentationPositive⟩
  dsimp only at htrace
  have ht := eq_of_heq htrace
  clear htrace
  cases ht
  intro hRet c hc x₀ order d₀ hOriginal k' hrec d hmap hside w hOutput
  have hretainedBoundary (b : ι × Bool) :
      (∀ y, (T).coreBoundarySphere b y ∈
        (DifferentialGeometry.Topology.ThreeManifold.CutCapTopology.ofBufferedFiniteCaps transitionEnd_pos hδ hδ1 f hf hdisj R
          hnontrivial).retainedCore) ↔ cuttingSphereComponent hδ f hf hdisj b ∈ R :=
    DifferentialGeometry.Topology.ThreeManifold.CutCapTopology.ofBufferedFiniteCaps_retainedBoundary_iff transitionEnd_pos hδ hδ1
      f hf hdisj R hnontrivial b
  let e := Equiv.subtypeEquivRight hretainedBoundary
  refine ⟨e, (fun _ => HEq.rfl), ?_⟩
  intro b
  let b' : Bidx := e b
  let S := (w b').toStaticCapWitness hD
  let inclusion := finiteStaticCapInclusion hδ f hf hdisj hs G.terminalRegularOpen
    gLimit.metric R c hc x₀ order d₀ d w b' hD
  refine ⟨EventData.MetricCutCapEvent.PresentedStaticCap.ofReparametrizedCapping _ b S
    (DifferentialGeometry.Topology.ThreeManifold.Capping.ofBufferedFiniteCaps transitionEnd_pos hδ hδ1 f hf hdisj)
    B a hboundary rfl (A b.val) (hB b.val) inclusion ?_ ?_ ?_ ?_
    (finiteStaticRetainedTubePoint hδ f hf hdisj R c hc hδ1 b') ?_ ?_, rfl, rfl, HEq.rfl, ?_, fun _ => rfl⟩
  · exact finiteStaticCapInclusion_smooth hδ f hf hdisj hs G.terminalRegularOpen
      gLimit.metric R c hc x₀ order d₀ d w b' hD
  · intro q v z
    have hmetric := finiteFullPreparedMetric_staticCap_inclusion_inner hδ f hf hdisj hs
      G.terminalRegularOpen gLimit.metric R hRet c hc x₀ order d₀ hOriginal
      hrec d hmap hside w b' hD q v z
    apply hmetric.trans
    congr 3
    exact hOutput.symm
  · rfl
  · exact finiteStaticCapInclusion_cap_presentation hδ f hf hdisj hs
      G.terminalRegularOpen gLimit.metric R c hc x₀ order d₀ d w hδ1 hnontrivial b' hD
  · exact @finiteStaticRetainedTubePoint_eq_neck M _ _ _ hSmooth ι _ precision
      hδ f hf hdisj G.terminalRegularOpen gLimit.metric R c hc x₀ order d₀
      hOriginal k' hrec d hmap hside _ hδ1 b'
  · exact finiteStaticCapInclusion_retained_presentation hδ f hf hdisj hs
      G.terminalRegularOpen gLimit.metric R c hc x₀ order d₀ d w hδ1 hnontrivial b' hD
  · exact (w b').toStaticCapWitness_hasRadialCoordinates hD

theorem exists_presentedStaticCap_neck_heq_window_eq_coordinates_of_finiteMetricEvent_terminal (hD : 0 < D) :
    letI : ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace Q :=
      finiteCapChartedSpace ThreeModel finrank_threeSpace_eq_three transitionEnd_pos hδ f hf hdisj
    letI : IsManifold ThreeModel ∞ Q :=
      finiteCapQuotient_isManifold finrank_threeSpace_eq_three transitionEnd_pos hδ f hf hdisj hs
    letI : T2Space Q := finiteCapQuotient_t2Space transitionEnd_pos hδ f hf hdisj
    letI : CompactSpace Q := finiteCapQuotient_compactSpace transitionEnd_pos hδ f hf hdisj
    letI : CompactSpace Ret :=
      (finiteCapRetained_discarded_compactSpace transitionEnd_pos hδ f hf hdisj R).1
    letI : CompactSpace Disc :=
      (finiteCapRetained_discarded_compactSpace transitionEnd_pos hδ f hf hdisj R).2
    ∀ (oQ : SmoothOrientation ThreeModel Q) (oRet : SmoothOrientation ThreeModel Ret)
      (oDisc : SmoothOrientation ThreeModel Disc)
      (G : (DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.ofSmoothOrientation M o).IncomingSlab t₀ t₁)
      (L : G.TerminalLimitMetric)
      (E : EventData.MetricCutCapEvent (DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.ofSmoothOrientation M o)
        (DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.ofSmoothOrientation Ret oRet) t₀ t₁)
      (A : (ι × Bool) → DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace ≃ₗᵢ[ℝ] DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace)
      (B : (ι × Bool) → ThreeBall ≃ₜ ThreeBall)
      (a : (ι × Bool) → DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2 ≃ₘ⟮𝓡 2, 𝓡 2⟯ DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2)
      (hboundary : ∀ b y, B b (sphereToThreeBall y) = sphereToThreeBall (a b y)),
      (∀ b x, (B b x : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) = A b x) →
      E.discarded = DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.ofSmoothOrientation Disc oDisc →
      E.capped = DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.ofSmoothOrientation Q oQ →
      HEq E.transition.trace
        ((DifferentialGeometry.Topology.ThreeManifold.CutCapTopology.ofBufferedFiniteCaps transitionEnd_pos hδ hδ1 f hf hdisj R hnontrivial).reparametrizeCaps B (fun b => (a b).toHomeomorph) hboundary) →
      E.incoming = G → HEq E.terminal L →
      ∀ (hRet : MapsTo (Subtype.val : cutCore f → M) (retainedCore f R)
          {x : M | x ∈ G.terminalRegularRegion})
        (c : ℝ) (hc : 4 ≤ c) (x₀ : ι → G.terminalRegularOpen) (order : ι → ℕ)
        (d₀ : ∀ i, normalizedDatum L.metric (x₀ i) (precision i) (order i))
        (hOriginal : ∀ i, f i = neckAmbientMap G.terminalRegularOpen (d₀ i))
        (k' : Bidx → ℕ)
        (hrec : ∀ b : Bidx, (c * precision b.val.1)⁻¹ + 1 ≤ (precision b.val.1)⁻¹)
        (d : ∀ b : Bidx, normalizedDatum L.metric
          ((d₀ b.val.1).offsetPoint (cuttingSign_sq b.val.2)) (c * precision b.val.1) (k' b))
        (hmap : ∀ b : Bidx, (d b).map =
          (d₀ b.val.1).recenteringMap (cuttingSign_sq b.val.2) (hrec b))
        (hside : ∀ b : Bidx, (d b).retainedSide = true)
        (w : ∀ b : Bidx,
          CanonicalStaticInsertionWitness (d b) fixed.collarLength fixed.collar_pos D m ε),
        E.outputMetric = finiteFullPreparedMetric ThreeModel hδ f hf hdisj hs
          G.terminalRegularOpen L.metric R hRet c hc x₀ order d₀
          hOriginal hrec d hmap hside w →
        ∃ e : E.RetainedBoundaryIndex ≃ Bidx,
          (∀ b, HEq b.val (e b).val) ∧
          ∀ b : E.RetainedBoundaryIndex,
            ∃ S : E.PresentedStaticCap fixed D m ε b,
              S.delta = c * precision (e b).val.1 ∧ S.order = k' (e b) ∧
              HEq S.neck (d (e b)).oriented.toNormalizedNeck ∧
              S.witness.HasRadialCoordinates ∧
              ∀ u : StaticCap.standardCapWindow D,
                S.inclusion (S.witness.window u) =
                  finiteFullWitnessMap ThreeModel (by simp) transitionEnd_pos
                    hδ f hf hdisj hs R c hc (e b) ((w (e b)).window u) := by
  intro oQ oRet oDisc G L E A B a hboundary hB hDisc hCap htrace hG hL
  subst hG
  subst hL
  exact exists_presentedStaticCap_neck_heq_window_eq_coordinates_of_finiteMetricEvent hδ hδ1 f hf hdisj hs R o
    hnontrivial hD oQ oRet oDisc E A B a hboundary hB hDisc hCap htrace

def finitePresentedStaticCapsWithRadialCoordinates (hD : 0 < D) :
    letI : ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace Q :=
      finiteCapChartedSpace ThreeModel finrank_threeSpace_eq_three transitionEnd_pos hδ f hf hdisj
    letI : IsManifold ThreeModel ∞ Q :=
      finiteCapQuotient_isManifold finrank_threeSpace_eq_three transitionEnd_pos hδ f hf hdisj hs
    letI : T2Space Q := finiteCapQuotient_t2Space transitionEnd_pos hδ f hf hdisj
    letI : CompactSpace Q := finiteCapQuotient_compactSpace transitionEnd_pos hδ f hf hdisj
    letI : CompactSpace Ret :=
      (finiteCapRetained_discarded_compactSpace transitionEnd_pos hδ f hf hdisj R).1
    letI : CompactSpace Disc :=
      (finiteCapRetained_discarded_compactSpace transitionEnd_pos hδ f hf hdisj R).2
    ∀ (oQ : SmoothOrientation ThreeModel Q) (oRet : SmoothOrientation ThreeModel Ret)
      (oDisc : SmoothOrientation ThreeModel Disc)
      (E : EventData.MetricCutCapEvent (DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.ofSmoothOrientation M o)
        (DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.ofSmoothOrientation Ret oRet) t₀ t₁)
      (A : (ι × Bool) → DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace ≃ₗᵢ[ℝ] DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace)
      (B : (ι × Bool) → ThreeBall ≃ₜ ThreeBall)
      (a : (ι × Bool) → DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2 ≃ₘ⟮𝓡 2, 𝓡 2⟯ DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2)
      (hboundary : ∀ b y, B b (sphereToThreeBall y) = sphereToThreeBall (a b y)),
      (∀ b x, (B b x : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) = A b x) →
      E.discarded = DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.ofSmoothOrientation Disc oDisc →
      E.capped = DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.ofSmoothOrientation Q oQ →
      HEq E.transition.trace
        ((DifferentialGeometry.Topology.ThreeManifold.CutCapTopology.ofBufferedFiniteCaps transitionEnd_pos hδ hδ1 f hf hdisj R hnontrivial).reparametrizeCaps B (fun b => (a b).toHomeomorph) hboundary) →
      ∀ (hRet : MapsTo (Subtype.val : cutCore f → M) (retainedCore f R)
          {x : M | x ∈ E.incoming.terminalRegularRegion})
        (c : ℝ) (hc : 4 ≤ c) (x₀ : ι → E.incoming.terminalRegularOpen) (order : ι → ℕ)
        (d₀ : ∀ i, normalizedDatum E.terminal.metric (x₀ i) (precision i) (order i))
        (hOriginal : ∀ i, f i = neckAmbientMap E.incoming.terminalRegularOpen (d₀ i))
        (k' : Bidx → ℕ)
        (hrec : ∀ b : Bidx, (c * precision b.val.1)⁻¹ + 1 ≤ (precision b.val.1)⁻¹)
        (d : ∀ b : Bidx, normalizedDatum E.terminal.metric
          ((d₀ b.val.1).offsetPoint (cuttingSign_sq b.val.2)) (c * precision b.val.1) (k' b))
        (hmap : ∀ b : Bidx, (d b).map =
          (d₀ b.val.1).recenteringMap (cuttingSign_sq b.val.2) (hrec b))
        (hside : ∀ b : Bidx, (d b).retainedSide = true)
        (w : ∀ b : Bidx,
          CanonicalStaticInsertionWitness (d b) fixed.collarLength fixed.collar_pos D m ε),
        E.outputMetric = finiteFullPreparedMetric ThreeModel hδ f hf hdisj hs
          E.incoming.terminalRegularOpen E.terminal.metric R hRet c hc x₀ order d₀
          hOriginal hrec d hmap hside w →
        Σ e : E.RetainedBoundaryIndex ≃ Bidx,
          {S : ∀ b : E.RetainedBoundaryIndex, E.PresentedStaticCap fixed D m ε b //
            (∀ b, HEq b.val (e b).val) ∧
            ∀ b, (S b).delta = c * precision (e b).val.1 ∧
              (S b).order = k' (e b) ∧
              HEq (S b).neck (d (e b)).oriented.toNormalizedNeck ∧
              ∀ u : StaticCap.standardCapWindow D,
                (S b).inclusion ((S b).witness.window u) =
                  finiteFullWitnessMap ThreeModel (by simp) transitionEnd_pos
                    hδ f hf hdisj hs R c hc (e b) ((w (e b)).window u)} := by
  let : ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace Q :=
    finiteCapChartedSpace ThreeModel finrank_threeSpace_eq_three transitionEnd_pos hδ f hf hdisj
  let : IsManifold ThreeModel ∞ Q :=
    finiteCapQuotient_isManifold finrank_threeSpace_eq_three transitionEnd_pos hδ f hf hdisj hs
  let : T2Space Q := finiteCapQuotient_t2Space transitionEnd_pos hδ f hf hdisj
  let : CompactSpace Q := finiteCapQuotient_compactSpace transitionEnd_pos hδ f hf hdisj
  let : CompactSpace Ret :=
    (finiteCapRetained_discarded_compactSpace transitionEnd_pos hδ f hf hdisj R).1
  let : CompactSpace Disc :=
    (finiteCapRetained_discarded_compactSpace transitionEnd_pos hδ f hf hdisj R).2
  intro oQ oRet oDisc E A B a hboundary hB hDisc hCap htrace
    hRet c hc x₀ order d₀ hOriginal k' hrec d hmap hside w hOutput
  classical
  let hex := exists_presentedStaticCap_neck_heq_window_eq_coordinates_of_finiteMetricEvent
    hδ hδ1 f hf hdisj hs R o hnontrivial hD oQ oRet oDisc E A B a hboundary hB
    hDisc hCap htrace hRet c hc x₀ order d₀ hOriginal k' hrec d hmap hside w hOutput
  exact chooseDependentFamilyWithRetainedProperties hex

theorem finitePresentedStaticCaps_hasRadialCoordinates (hD : 0 < D) :
    letI : ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace Q :=
      finiteCapChartedSpace ThreeModel finrank_threeSpace_eq_three transitionEnd_pos hδ f hf hdisj
    letI : IsManifold ThreeModel ∞ Q :=
      finiteCapQuotient_isManifold finrank_threeSpace_eq_three transitionEnd_pos hδ f hf hdisj hs
    letI : T2Space Q := finiteCapQuotient_t2Space transitionEnd_pos hδ f hf hdisj
    letI : CompactSpace Q := finiteCapQuotient_compactSpace transitionEnd_pos hδ f hf hdisj
    letI : CompactSpace Ret :=
      (finiteCapRetained_discarded_compactSpace transitionEnd_pos hδ f hf hdisj R).1
    letI : CompactSpace Disc :=
      (finiteCapRetained_discarded_compactSpace transitionEnd_pos hδ f hf hdisj R).2
    ∀ (oQ : SmoothOrientation ThreeModel Q) (oRet : SmoothOrientation ThreeModel Ret)
      (oDisc : SmoothOrientation ThreeModel Disc)
      (E : EventData.MetricCutCapEvent (DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.ofSmoothOrientation M o)
        (DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.ofSmoothOrientation Ret oRet) t₀ t₁)
      (A : (ι × Bool) → DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace ≃ₗᵢ[ℝ] DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace)
      (B : (ι × Bool) → ThreeBall ≃ₜ ThreeBall)
      (a : (ι × Bool) → DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2 ≃ₘ⟮𝓡 2, 𝓡 2⟯ DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2)
      (hboundary : ∀ b y, B b (sphereToThreeBall y) = sphereToThreeBall (a b y)),
      ∀ (hB : ∀ b x, (B b x : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) = A b x),
      ∀ (hDisc : E.discarded = DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.ofSmoothOrientation Disc oDisc),
      ∀ (hCap : E.capped = DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.ofSmoothOrientation Q oQ),
      ∀ (htrace : HEq E.transition.trace
        ((DifferentialGeometry.Topology.ThreeManifold.CutCapTopology.ofBufferedFiniteCaps transitionEnd_pos hδ hδ1 f hf hdisj R hnontrivial).reparametrizeCaps B (fun b => (a b).toHomeomorph) hboundary)),
      ∀ (hRet : MapsTo (Subtype.val : cutCore f → M) (retainedCore f R)
          {x : M | x ∈ E.incoming.terminalRegularRegion})
        (c : ℝ) (hc : 4 ≤ c) (x₀ : ι → E.incoming.terminalRegularOpen) (order : ι → ℕ)
        (d₀ : ∀ i, normalizedDatum E.terminal.metric (x₀ i) (precision i) (order i))
        (hOriginal : ∀ i, f i = neckAmbientMap E.incoming.terminalRegularOpen (d₀ i))
        (k' : Bidx → ℕ)
        (hrec : ∀ b : Bidx, (c * precision b.val.1)⁻¹ + 1 ≤ (precision b.val.1)⁻¹)
        (d : ∀ b : Bidx, normalizedDatum E.terminal.metric
          ((d₀ b.val.1).offsetPoint (cuttingSign_sq b.val.2)) (c * precision b.val.1) (k' b))
        (hmap : ∀ b : Bidx, (d b).map =
          (d₀ b.val.1).recenteringMap (cuttingSign_sq b.val.2) (hrec b))
        (hside : ∀ b : Bidx, (d b).retainedSide = true)
        (w : ∀ b : Bidx,
          CanonicalStaticInsertionWitness (d b) fixed.collarLength fixed.collar_pos D m ε),
        ∀ (hOutput : E.outputMetric = finiteFullPreparedMetric ThreeModel hδ f hf hdisj hs
          E.incoming.terminalRegularOpen E.terminal.metric R hRet c hc x₀ order d₀
          hOriginal hrec d hmap hside w),
        ∀ b, ((finitePresentedStaticCapsWithRadialCoordinates hδ hδ1 f hf hdisj hs R o hnontrivial hD
          oQ oRet oDisc E A B a hboundary hB hDisc hCap htrace hRet
          c hc x₀ order d₀ hOriginal k' hrec d hmap hside w hOutput).2.1 b).witness.HasRadialCoordinates := by
  let : ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace Q :=
    finiteCapChartedSpace ThreeModel finrank_threeSpace_eq_three transitionEnd_pos hδ f hf hdisj
  let : IsManifold ThreeModel ∞ Q :=
    finiteCapQuotient_isManifold finrank_threeSpace_eq_three transitionEnd_pos hδ f hf hdisj hs
  let : T2Space Q := finiteCapQuotient_t2Space transitionEnd_pos hδ f hf hdisj
  let : CompactSpace Q := finiteCapQuotient_compactSpace transitionEnd_pos hδ f hf hdisj
  let : CompactSpace Ret :=
    (finiteCapRetained_discarded_compactSpace transitionEnd_pos hδ f hf hdisj R).1
  let : CompactSpace Disc :=
    (finiteCapRetained_discarded_compactSpace transitionEnd_pos hδ f hf hdisj R).2
  intro oQ oRet oDisc E A B a hboundary hB hDisc hCap htrace
    hRet c hc x₀ order d₀ hOriginal k' hrec d hmap hside w hOutput
  classical
  let hex := exists_presentedStaticCap_neck_heq_window_eq_coordinates_of_finiteMetricEvent
    hδ hδ1 f hf hdisj hs R o hnontrivial hD oQ oRet oDisc E A B a hboundary hB
    hDisc hCap htrace hRet c hc x₀ order d₀ hOriginal k' hrec d hmap hside w hOutput
  change ∀ b, ((hex.choose_spec.2 b).choose).witness.HasRadialCoordinates
  exact fun b => (hex.choose_spec.2 b).choose_spec.2.2.2.1

def finitePresentedStaticCapsOfTerminalWithRadialCoordinates (hD : 0 < D) :
    letI : ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace Q :=
      finiteCapChartedSpace ThreeModel finrank_threeSpace_eq_three transitionEnd_pos hδ f hf hdisj
    letI : IsManifold ThreeModel ∞ Q :=
      finiteCapQuotient_isManifold finrank_threeSpace_eq_three transitionEnd_pos hδ f hf hdisj hs
    letI : T2Space Q := finiteCapQuotient_t2Space transitionEnd_pos hδ f hf hdisj
    letI : CompactSpace Q := finiteCapQuotient_compactSpace transitionEnd_pos hδ f hf hdisj
    letI : CompactSpace Ret :=
      (finiteCapRetained_discarded_compactSpace transitionEnd_pos hδ f hf hdisj R).1
    letI : CompactSpace Disc :=
      (finiteCapRetained_discarded_compactSpace transitionEnd_pos hδ f hf hdisj R).2
    ∀ (oQ : SmoothOrientation ThreeModel Q) (oRet : SmoothOrientation ThreeModel Ret)
      (oDisc : SmoothOrientation ThreeModel Disc)
      (G : (DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.ofSmoothOrientation M o).IncomingSlab t₀ t₁)
      (L : G.TerminalLimitMetric)
      (E : EventData.MetricCutCapEvent (DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.ofSmoothOrientation M o)
        (DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.ofSmoothOrientation Ret oRet) t₀ t₁)
      (A : (ι × Bool) → DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace ≃ₗᵢ[ℝ] DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace)
      (B : (ι × Bool) → ThreeBall ≃ₜ ThreeBall)
      (a : (ι × Bool) → DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2 ≃ₘ⟮𝓡 2, 𝓡 2⟯ DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2)
      (hboundary : ∀ b y, B b (sphereToThreeBall y) = sphereToThreeBall (a b y)),
      (∀ b x, (B b x : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) = A b x) →
      E.discarded = DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.ofSmoothOrientation Disc oDisc →
      E.capped = DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.ofSmoothOrientation Q oQ →
      HEq E.transition.trace
        ((DifferentialGeometry.Topology.ThreeManifold.CutCapTopology.ofBufferedFiniteCaps transitionEnd_pos hδ hδ1 f hf hdisj R hnontrivial).reparametrizeCaps B (fun b => (a b).toHomeomorph) hboundary) →
      E.incoming = G → HEq E.terminal L →
      ∀ (hRet : MapsTo (Subtype.val : cutCore f → M) (retainedCore f R)
          {x : M | x ∈ G.terminalRegularRegion})
        (c : ℝ) (hc : 4 ≤ c) (x₀ : ι → G.terminalRegularOpen) (order : ι → ℕ)
        (d₀ : ∀ i, normalizedDatum L.metric (x₀ i) (precision i) (order i))
        (hOriginal : ∀ i, f i = neckAmbientMap G.terminalRegularOpen (d₀ i))
        (k' : Bidx → ℕ)
        (hrec : ∀ b : Bidx, (c * precision b.val.1)⁻¹ + 1 ≤ (precision b.val.1)⁻¹)
        (d : ∀ b : Bidx, normalizedDatum L.metric
          ((d₀ b.val.1).offsetPoint (cuttingSign_sq b.val.2)) (c * precision b.val.1) (k' b))
        (hmap : ∀ b : Bidx, (d b).map =
          (d₀ b.val.1).recenteringMap (cuttingSign_sq b.val.2) (hrec b))
        (hside : ∀ b : Bidx, (d b).retainedSide = true)
        (w : ∀ b : Bidx,
          CanonicalStaticInsertionWitness (d b) fixed.collarLength fixed.collar_pos D m ε),
        E.outputMetric = finiteFullPreparedMetric ThreeModel hδ f hf hdisj hs
          G.terminalRegularOpen L.metric R hRet c hc x₀ order d₀
          hOriginal hrec d hmap hside w →
        Σ e : E.RetainedBoundaryIndex ≃ Bidx,
          {S : ∀ b : E.RetainedBoundaryIndex, E.PresentedStaticCap fixed D m ε b //
            (∀ b, HEq b.val (e b).val) ∧
            ∀ b, (S b).delta = c * precision (e b).val.1 ∧
              (S b).order = k' (e b) ∧
              HEq (S b).neck (d (e b)).oriented.toNormalizedNeck ∧
              ∀ u : StaticCap.standardCapWindow D,
                (S b).inclusion ((S b).witness.window u) =
                  finiteFullWitnessMap ThreeModel (by simp) transitionEnd_pos
                    hδ f hf hdisj hs R c hc (e b) ((w (e b)).window u)} := by
  let : ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace Q :=
    finiteCapChartedSpace ThreeModel finrank_threeSpace_eq_three transitionEnd_pos hδ f hf hdisj
  let : IsManifold ThreeModel ∞ Q :=
    finiteCapQuotient_isManifold finrank_threeSpace_eq_three transitionEnd_pos hδ f hf hdisj hs
  let : T2Space Q := finiteCapQuotient_t2Space transitionEnd_pos hδ f hf hdisj
  let : CompactSpace Q := finiteCapQuotient_compactSpace transitionEnd_pos hδ f hf hdisj
  let : CompactSpace Ret :=
    (finiteCapRetained_discarded_compactSpace transitionEnd_pos hδ f hf hdisj R).1
  let : CompactSpace Disc :=
    (finiteCapRetained_discarded_compactSpace transitionEnd_pos hδ f hf hdisj R).2
  intro oQ oRet oDisc G L E A B a hboundary hB hDisc hCap htrace hG hL
    hRet c hc x₀ order d₀ hOriginal k' hrec d hmap hside w hOutput
  classical
  let hex := exists_presentedStaticCap_neck_heq_window_eq_coordinates_of_finiteMetricEvent_terminal
    hδ hδ1 f hf hdisj hs R o hnontrivial hD oQ oRet oDisc G L E A B a hboundary hB
    hDisc hCap htrace hG hL hRet c hc x₀ order d₀ hOriginal k' hrec d hmap hside w hOutput
  exact chooseDependentFamilyWithRetainedProperties hex

theorem finitePresentedStaticCapsOfTerminal_hasRadialCoordinates (hD : 0 < D) :
    letI : ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace Q :=
      finiteCapChartedSpace ThreeModel finrank_threeSpace_eq_three transitionEnd_pos hδ f hf hdisj
    letI : IsManifold ThreeModel ∞ Q :=
      finiteCapQuotient_isManifold finrank_threeSpace_eq_three transitionEnd_pos hδ f hf hdisj hs
    letI : T2Space Q := finiteCapQuotient_t2Space transitionEnd_pos hδ f hf hdisj
    letI : CompactSpace Q := finiteCapQuotient_compactSpace transitionEnd_pos hδ f hf hdisj
    letI : CompactSpace Ret :=
      (finiteCapRetained_discarded_compactSpace transitionEnd_pos hδ f hf hdisj R).1
    letI : CompactSpace Disc :=
      (finiteCapRetained_discarded_compactSpace transitionEnd_pos hδ f hf hdisj R).2
    ∀ (oQ : SmoothOrientation ThreeModel Q) (oRet : SmoothOrientation ThreeModel Ret)
      (oDisc : SmoothOrientation ThreeModel Disc)
      (G : (DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.ofSmoothOrientation M o).IncomingSlab t₀ t₁)
      (L : G.TerminalLimitMetric)
      (E : EventData.MetricCutCapEvent (DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.ofSmoothOrientation M o)
        (DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.ofSmoothOrientation Ret oRet) t₀ t₁)
      (A : (ι × Bool) → DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace ≃ₗᵢ[ℝ] DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace)
      (B : (ι × Bool) → ThreeBall ≃ₜ ThreeBall)
      (a : (ι × Bool) → DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2 ≃ₘ⟮𝓡 2, 𝓡 2⟯ DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2)
      (hboundary : ∀ b y, B b (sphereToThreeBall y) = sphereToThreeBall (a b y)),
      ∀ (hB : ∀ b x, (B b x : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) = A b x),
      ∀ (hDisc : E.discarded = DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.ofSmoothOrientation Disc oDisc),
      ∀ (hCap : E.capped = DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.ofSmoothOrientation Q oQ),
      ∀ (htrace : HEq E.transition.trace
        ((DifferentialGeometry.Topology.ThreeManifold.CutCapTopology.ofBufferedFiniteCaps transitionEnd_pos hδ hδ1 f hf hdisj R hnontrivial).reparametrizeCaps B (fun b => (a b).toHomeomorph) hboundary)),
      ∀ (hG : E.incoming = G) (hL : HEq E.terminal L),
      ∀ (hRet : MapsTo (Subtype.val : cutCore f → M) (retainedCore f R)
          {x : M | x ∈ G.terminalRegularRegion})
        (c : ℝ) (hc : 4 ≤ c) (x₀ : ι → G.terminalRegularOpen) (order : ι → ℕ)
        (d₀ : ∀ i, normalizedDatum L.metric (x₀ i) (precision i) (order i))
        (hOriginal : ∀ i, f i = neckAmbientMap G.terminalRegularOpen (d₀ i))
        (k' : Bidx → ℕ)
        (hrec : ∀ b : Bidx, (c * precision b.val.1)⁻¹ + 1 ≤ (precision b.val.1)⁻¹)
        (d : ∀ b : Bidx, normalizedDatum L.metric
          ((d₀ b.val.1).offsetPoint (cuttingSign_sq b.val.2)) (c * precision b.val.1) (k' b))
        (hmap : ∀ b : Bidx, (d b).map =
          (d₀ b.val.1).recenteringMap (cuttingSign_sq b.val.2) (hrec b))
        (hside : ∀ b : Bidx, (d b).retainedSide = true)
        (w : ∀ b : Bidx,
          CanonicalStaticInsertionWitness (d b) fixed.collarLength fixed.collar_pos D m ε),
        ∀ (hOutput : E.outputMetric = finiteFullPreparedMetric ThreeModel hδ f hf hdisj hs
          G.terminalRegularOpen L.metric R hRet c hc x₀ order d₀
          hOriginal hrec d hmap hside w),
        ∀ b, ((finitePresentedStaticCapsOfTerminalWithRadialCoordinates hδ hδ1 f hf hdisj hs R o hnontrivial hD
          oQ oRet oDisc G L E A B a hboundary hB hDisc hCap htrace hG hL hRet
          c hc x₀ order d₀ hOriginal k' hrec d hmap hside w hOutput).2.1 b).witness.HasRadialCoordinates := by
  let : ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace Q :=
    finiteCapChartedSpace ThreeModel finrank_threeSpace_eq_three transitionEnd_pos hδ f hf hdisj
  let : IsManifold ThreeModel ∞ Q :=
    finiteCapQuotient_isManifold finrank_threeSpace_eq_three transitionEnd_pos hδ f hf hdisj hs
  let : T2Space Q := finiteCapQuotient_t2Space transitionEnd_pos hδ f hf hdisj
  let : CompactSpace Q := finiteCapQuotient_compactSpace transitionEnd_pos hδ f hf hdisj
  let : CompactSpace Ret :=
    (finiteCapRetained_discarded_compactSpace transitionEnd_pos hδ f hf hdisj R).1
  let : CompactSpace Disc :=
    (finiteCapRetained_discarded_compactSpace transitionEnd_pos hδ f hf hdisj R).2
  intro oQ oRet oDisc G L E A B a hboundary hB hDisc hCap htrace hG hL
    hRet c hc x₀ order d₀ hOriginal k' hrec d hmap hside w hOutput
  classical
  let hex := exists_presentedStaticCap_neck_heq_window_eq_coordinates_of_finiteMetricEvent_terminal
    hδ hδ1 f hf hdisj hs R o hnontrivial hD oQ oRet oDisc G L E A B a hboundary hB
    hDisc hCap htrace hG hL hRet c hc x₀ order d₀ hOriginal k' hrec d hmap hside w hOutput
  change ∀ b, ((hex.choose_spec.2 b).choose).witness.HasRadialCoordinates
  exact fun b => (hex.choose_spec.2 b).choose_spec.2.2.2.1

end DifferentialGeometry.RicciFlow.Surgery.Topology

end

end
