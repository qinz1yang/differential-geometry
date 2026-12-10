module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.StandardCap.PreparedMetricCurvature
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.StandardCap.PreparedMetricRetainedCore
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.BufferedMetricCutCapEvent
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.HamiltonIveyPinching
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.MetricCutCapEvent
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.TerminalMetricTransport
public import DifferentialGeometry.Topology.ThreeManifold.LocallyPathConnected
import all DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.StandardCap.PreparedMetricRetainedCore
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Analysis.Normed.Group.Constructions
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.RCLike.Lemmas
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Basic.FunLike.Equiv
import all Mathlib.Data.Set.BooleanAlgebra
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
import all Mathlib.Order.Notation
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.MetricSpace.ProperSpace
import all DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.MetricCutCapEvent
import all DifferentialGeometry.Topology.ThreeManifold.Surgery.FiniteCap.FiniteCutCapGeometry
import all DifferentialGeometry.Topology.ThreeManifold.Surgery.FiniteCap.NativeBoundaryComponents
import all DifferentialGeometry.Topology.ThreeManifold.Surgery.FiniteCap.NativeCoreBoundaryOrientation
import all DifferentialGeometry.Topology.ThreeManifold.Surgery.FiniteCap.NativeCoreInducedBoundaryOrientation
import all DifferentialGeometry.Topology.ThreeManifold.Surgery.FiniteCap.OrientedFiniteCutCapGeometry

public section

noncomputable section

open Set Function TopologicalSpace Manifold
open DifferentialGeometry DifferentialGeometry.Geometry.Neck
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Topology.ThreeManifold.Surgery
open DifferentialGeometry.Topology.Manifold DifferentialGeometry.Manifold
open DifferentialGeometry.RicciFlow.Surgery.StandardCap
open scoped Manifold ContDiff
open scoped EuclideanSpace

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

attribute [local instance] threeBallChartedSpace threeBall_isManifold

private theorem output_curvature_of_metric_eq
    {P Q : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {t₀ t₁ : ℝ}
    (E : EventData.MetricCutCapEvent P Q t₀ t₁) (G : P.IncomingSlab t₀ t₁)
    (L : G.TerminalLimitMetric) (hG : E.incoming = G) (hL : HEq E.terminal L)
    (gRet : Q.Metric) (hout : E.outputMetric = gRet)
    (hpin : ∀ a : ℝ, 0 < a →
      (∀ x : G.terminalRegularOpen, InFixedHamiltonIveyRegion L.metric a x) →
      ∀ x : Q.Carrier, InFixedHamiltonIveyRegion gRet a x)
    (hscalar : ∀ L₀ : ℝ, L₀ ≤ 0 →
      (∀ x : G.terminalRegularOpen, L₀ ≤ metricScalarAt L.metric x) →
      ∀ x : Q.Carrier, L₀ ≤ metricScalarAt gRet x) :
    (∀ a : ℝ, 0 < a →
      (∀ x : E.incoming.terminalRegularOpen, InFixedHamiltonIveyRegion E.terminal.metric a x) →
      ∀ x : Q.Carrier, InFixedHamiltonIveyRegion E.outputMetric a x) ∧
    (∀ L₀ : ℝ, L₀ ≤ 0 →
      (∀ x : E.incoming.terminalRegularOpen, L₀ ≤ metricScalarAt E.terminal.metric x) →
      ∀ x : Q.Carrier, L₀ ≤ metricScalarAt E.outputMetric x) := by
  cases hG
  cases eq_of_heq hL
  simpa only [hout] using And.intro hpin hscalar

theorem exists_uniform_metricCutCapEvent_curvature_preserving :
    ∃ (c : ℝ) (hc : 4 ≤ c), ∃ C : ℕ → ℝ, (∀ j, 0 < C j) ∧
      ∃ (A : ℝ) (hA : 0 < A), 2 * A < 1 / 2 ∧
      ∀ (D : ℝ), 0 < D → ∀ (m : ℕ) (ε : ℝ), 0 < ε →
      ∃ δ₀ : ℝ, 0 < δ₀ ∧ δ₀ < 1 / 4 ∧
      ∀ {M : Type u} [TopologicalSpace M] [T2Space M] [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace M]
        [IsManifold Background.ThreeModel ∞ M] [CompactSpace M],
      ∀ (o : SmoothOrientation Background.ThreeModel M) {t₀ t₁ : ℝ}
        (G : (DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.ofSmoothOrientation M o).IncomingSlab t₀ t₁)
        (L : G.TerminalLimitMetric)
        {ι : Type} [Fintype ι] (precision : ι → ℝ) (hδ : ∀ i, 0 < precision i),
      (∀ i, precision i ≤ δ₀) → ∀ (x₀ : ι → G.terminalRegularOpen)
        (d₀ : ∀ i, normalizedDatum L.metric (x₀ i) (precision i) (m + 6))
        (f : ∀ i : ι, bufferedCylinder (precision i) → M)
        (hf : ∀ i, _root_.Topology.IsOpenEmbedding (f i))
        (hdisj : Pairwise fun i j => Disjoint (range (f i)) (range (f j)))
        (hs : ∀ i, IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ)) Background.ThreeModel ∞ (f i))
        (hOriginal : ∀ i, f i = neckAmbientMap G.terminalRegularOpen (d₀ i))
        (R : Set (ConnectedComponents (cutCore f)))
        (hRet : MapsTo (Subtype.val : cutCore f → M) (retainedCore f R)
          {x : M | x ∈ G.terminalRegularRegion})
        (hnontrivial : Nonempty ι ∨ Nonempty (retainedCore f Rᶜ)),
      let Bidx := {b : ι × Bool // cuttingSphereComponent hδ f hf hdisj b ∈ R}
      let Q := FiniteCapQuotient transitionEnd_pos hδ f (fun i => (hf i).injective) hdisj
      letI : LocallyPathConnectedSpace M :=
        originalModel_locallyPathConnected Background.ThreeModel finrank_threeSpace_eq_three
      let Ret := finiteCapRetained transitionEnd_pos hδ f hf hdisj R
      let Disc := finiteCapDiscarded transitionEnd_pos hδ f hf hdisj R
      letI : ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace Q :=
        finiteCapChartedSpace Background.ThreeModel finrank_threeSpace_eq_three transitionEnd_pos hδ f hf hdisj
      letI : IsManifold Background.ThreeModel ∞ Q :=
        finiteCapQuotient_isManifold finrank_threeSpace_eq_three transitionEnd_pos hδ f hf hdisj hs
      letI : T2Space Q := finiteCapQuotient_t2Space transitionEnd_pos hδ f hf hdisj
      letI : CompactSpace Q := finiteCapQuotient_compactSpace transitionEnd_pos hδ f hf hdisj
      letI : CompactSpace Ret :=
        (finiteCapRetained_discarded_compactSpace transitionEnd_pos hδ f hf hdisj R).1
      letI : CompactSpace Disc :=
        (finiteCapRetained_discarded_compactSpace transitionEnd_pos hδ f hf hdisj R).2
      ∃ hrec : ∀ b : Bidx, (c * precision b.val.1)⁻¹ + 1 ≤ (precision b.val.1)⁻¹,
      ∃ d : ∀ b : Bidx, normalizedDatum L.metric
        ((d₀ b.val.1).offsetPoint (cuttingSign_sq b.val.2)) (c * precision b.val.1) (m + 4),
      ∃ hmap : ∀ b : Bidx, (d b).map =
        (d₀ b.val.1).recenteringMap (cuttingSign_sq b.val.2) (hrec b),
      ∃ hside : ∀ b : Bidx, (d b).retainedSide = true,
      ∃ w : ∀ b : Bidx, CanonicalStaticInsertionWitness (d b) A hA D m ε,
        (∀ b : Bidx, |metricScalarAt L.metric ((d₀ b.val.1).offsetPoint (cuttingSign_sq b.val.2)) /
          metricScalarAt L.metric (x₀ b.val.1) - 1| ≤ c * precision b.val.1) ∧
        (∀ b : Bidx, DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.StandardCap.StaticInsertionAdditionalProperties C (w b)) ∧
      ∃ (oQ : SmoothOrientation Background.ThreeModel Q) (oRet : SmoothOrientation Background.ThreeModel Ret)
        (oDisc : SmoothOrientation Background.ThreeModel Disc)
        (F : (ι × Bool) → DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace ≃ₗᵢ[ℝ] DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace)
        (B : (ι × Bool) → ThreeBall ≃ₘ⟮𝓡∂ 3, 𝓡∂ 3⟯ ThreeBall)
        (a : (ι × Bool) → DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2 ≃ₘ⟮𝓡 2, 𝓡 2⟯ DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2)
        (hboundary : ∀ b y, B b (sphereToThreeBall y) = sphereToThreeBall (a b y)),
        (∀ b, F b = LinearIsometryEquiv.refl ℝ DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace ∨ F b = LinearIsometryEquiv.neg ℝ) ∧
        (∀ b x, (B b x : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) = F b x) ∧
      ∃ E : EventData.MetricCutCapEvent (DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.ofSmoothOrientation M o)
        (DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.ofSmoothOrientation Ret oRet) t₀ t₁,
        E.discarded = DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.ofSmoothOrientation Disc oDisc ∧
        E.capped = DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.ofSmoothOrientation Q oQ ∧
        HEq E.transition.trace
          ((DifferentialGeometry.Topology.ThreeManifold.CutCapTopology.ofBufferedFiniteCaps transitionEnd_pos hδ
            (fun i => (d₀ i).precision_lt_one) f hf hdisj R hnontrivial).reparametrizeCaps
              (fun b => (B b).toHomeomorph) (fun b => (a b).toHomeomorph) hboundary) ∧
        E.incoming = G ∧ HEq E.terminal L ∧
        E.outputMetric = finiteFullPreparedMetric Background.ThreeModel hδ f hf hdisj hs
          G.terminalRegularOpen L.metric R hRet c hc x₀ (fun _ => m + 6) d₀
          hOriginal hrec d hmap hside w ∧
        E.old = E.transition.trace.retainedCore ∧ E.transition.boundaryFrameReversing ∧
        (∀ a : ℝ, 0 < a →
          (∀ x : E.incoming.terminalRegularOpen, InFixedHamiltonIveyRegion E.terminal.metric a x) →
          ∀ x : Ret, InFixedHamiltonIveyRegion E.outputMetric a x) ∧
        (∀ L₀ : ℝ, L₀ ≤ 0 →
          (∀ x : E.incoming.terminalRegularOpen, L₀ ≤ metricScalarAt E.terminal.metric x) →
          ∀ x : Ret, L₀ ≤ metricScalarAt E.outputMetric x) := by
  classical
  obtain ⟨c, hc, C, hC, A, hA, hsmall, hmod⟩ :=
    exists_uniform_prepared_collar_correspondence.{0, 0, u}
  refine ⟨c, hc, C, hC, A, hA, hsmall, ?_⟩
  intro D hD m ε hε
  obtain ⟨δ₀, hδ₀, hquarter, hprep⟩ := hmod D hD m ε hε
  refine ⟨δ₀, hδ₀, hquarter, ?_⟩
  intro M _ _ _ _ _ o t₀ t₁ G L ι _ precision hδ hle x₀ d₀ f hf hdisj hs hOriginal R hRet hnontrivial
  let Bidx := {b : ι × Bool // cuttingSphereComponent hδ f hf hdisj b ∈ R}
  let Q := FiniteCapQuotient transitionEnd_pos hδ f (fun i => (hf i).injective) hdisj
  let : LocallyPathConnectedSpace M :=
    originalModel_locallyPathConnected Background.ThreeModel finrank_threeSpace_eq_three
  let Ret := finiteCapRetained transitionEnd_pos hδ f hf hdisj R
  let Disc := finiteCapDiscarded transitionEnd_pos hδ f hf hdisj R
  let : ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace Q :=
    finiteCapChartedSpace Background.ThreeModel finrank_threeSpace_eq_three transitionEnd_pos hδ f hf hdisj
  let : IsManifold Background.ThreeModel ∞ Q :=
    finiteCapQuotient_isManifold finrank_threeSpace_eq_three transitionEnd_pos hδ f hf hdisj hs
  let : T2Space Q := finiteCapQuotient_t2Space transitionEnd_pos hδ f hf hdisj
  let : CompactSpace Q := finiteCapQuotient_compactSpace transitionEnd_pos hδ f hf hdisj
  let : CompactSpace Ret :=
    (finiteCapRetained_discarded_compactSpace transitionEnd_pos hδ f hf hdisj R).1
  let : CompactSpace Disc :=
    (finiteCapRetained_discarded_compactSpace transitionEnd_pos hδ f hf hdisj R).2
  let : Nonempty M := hnontrivial.elim
    (fun ⟨i⟩ => ⟨(x₀ i).val⟩) (fun ⟨p⟩ => ⟨p.val.val⟩)
  let : ChartedSpace EuclideanHalfSpaceProdModel (retainedCore f R) :=
    retainedCoreChartedSpace Background.ThreeModel finrank_threeSpace_eq_three hδ f hf hdisj R
  have hp (b : Bidx) := hprep (precision b.val.1) (hδ b.val.1) (hle b.val.1)
    L.metric (x₀ b.val.1) (d₀ b.val.1) b.val.2
  choose hrec d hmap hside hratio w hw hcorr using hp
  let gRet : SmoothRiemannianMetric Background.ThreeModel Ret := finiteFullPreparedMetric Background.ThreeModel hδ f hf hdisj hs
    G.terminalRegularOpen L.metric R hRet c hc x₀ (fun _ => m + 6) d₀ hOriginal hrec d hmap hside w
  have hTensor := finiteFullPreparedMetric_retainedCore_inner Background.ThreeModel hδ f hf hdisj hs
    G.terminalRegularOpen L.metric R hRet c hc x₀ (fun _ => m + 6) d₀ hOriginal hrec d hmap hside w
  obtain ⟨oQ, oRet, oDisc, F, B, a, hboundary, hchoice, hB, E, hDisc, hCap,
    htrace, hG, hL, hOutput, hOld, hBoundary⟩ :=
    exists_metricCutCapEvent_boundaryFrameReversing_of_buffered_finite_caps transitionEnd_pos hδ
      (fun i => (d₀ i).precision_lt_one) f hf hdisj hs R o hnontrivial G L hRet gRet
      (fun p v z => (hTensor p v z).symm)
  refine ⟨hrec, d, hmap, hside, w, hratio, hw, oQ, oRet, oDisc, F, B, a,
    hboundary, hchoice, hB, E, hDisc, hCap, htrace, hG, hL, hOutput, hOld, hBoundary, ?_⟩
  apply output_curvature_of_metric_eq E G L hG hL gRet hOutput
  · intro a ha hin x
    apply (inFixedHamiltonIveyRegion_iff_mem_fixedHamiltonIveyRegion _ a x).mpr
    exact finiteFullPreparedMetric_hamiltonIvey Background.ThreeModel hδ f hf hdisj hs
      G.terminalRegularOpen L.metric R hRet c hc x₀ (fun _ => m + 6)
      d₀ hOriginal hrec d hmap hside w hw a ha
      (fun p => (inFixedHamiltonIveyRegion_iff_mem_fixedHamiltonIveyRegion L.metric a p).mp (hin p)) x
  · intro L₀ hL₀ hin x
    exact finiteFullPreparedMetric_scalar_floor Background.ThreeModel hδ f hf hdisj hs
      G.terminalRegularOpen L.metric R hRet c hc x₀ (fun _ => m + 6)
      d₀ hOriginal hrec d hmap hside w hw L₀ hL₀ hin x

end DifferentialGeometry.RicciFlow.Surgery.Topology

end

set_option autoImplicit false
noncomputable section

open Set Function Manifold
open DifferentialGeometry.Geometry.Neck
open DifferentialGeometry.Topology.ThreeManifold.Surgery
open DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Manifold
open scoped Manifold ContDiff

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

private theorem codRestrict_metric_eq_of_heq
    {M : Type*} [TopologicalSpace M] [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace M] [IsManifold Background.ThreeModel ∞ M]
    {S : Type*} [TopologicalSpace S] [ChartedSpace EuclideanHalfSpaceProdModel S]
    {U V : TopologicalSpace.Opens M} (hUV : U = V)
    {gU : SmoothRiemannianMetric Background.ThreeModel U} {gV : SmoothRiemannianMetric Background.ThreeModel V}
    (hg : HEq gU gV) (F : S → M) (hU : ∀ x, F x ∈ U) (hV : ∀ x, F x ∈ V)
    (x : S) (v w : TangentSpace ((𝓡 2).prod (𝓡∂ 1)) x) :
    gU.inner ⟨F x, hU x⟩
      (mfderiv ((𝓡 2).prod (𝓡∂ 1)) Background.ThreeModel (fun y => (⟨F y, hU y⟩ : U)) x v)
      (mfderiv ((𝓡 2).prod (𝓡∂ 1)) Background.ThreeModel (fun y => (⟨F y, hU y⟩ : U)) x w) =
    gV.inner ⟨F x, hV x⟩
      (mfderiv ((𝓡 2).prod (𝓡∂ 1)) Background.ThreeModel (fun y => (⟨F y, hV y⟩ : V)) x v)
      (mfderiv ((𝓡 2).prod (𝓡∂ 1)) Background.ThreeModel (fun y => (⟨F y, hV y⟩ : V)) x w) := by
  subst V
  have heq : gU = gV := eq_of_heq hg
  subst gV
  rfl

private theorem terminalLimitMetric_metric_heq
    {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage} {a s : ℝ} {G H : P.IncomingSlab a s}
    {L : G.TerminalLimitMetric} {K : H.TerminalLimitMetric}
    (hG : G = H) (h : HEq L K) : HEq L.metric K.metric := by
  subst H
  exact heq_of_eq (congrArg DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.IncomingSlab.TerminalLimitMetric.metric (eq_of_heq h))

universe u

attribute [local instance] threeBallChartedSpace threeBall_isManifold

variable {M : Type u} [hTopology : TopologicalSpace M] [T2Space M] [hCharts : ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace M]
  [hSmooth : IsManifold Background.ThreeModel ∞ M] [CompactSpace M] [Nonempty M]
  {ι : Type} [Fintype ι] {δ : ι → ℝ} {L : ℝ}
  (hL : 0 < L) (hδ : ∀ i, 0 < δ i) (hδ1 : ∀ i, δ i < 1)
  (f : ∀ i : ι, bufferedCylinder (δ i) → M)
  (hf : ∀ i, _root_.Topology.IsOpenEmbedding (f i))
  (hdisj : Pairwise fun i j => Disjoint (range (f i)) (range (f j)))
  (hs : ∀ i, IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ)) Background.ThreeModel ∞ (f i))
  (R : Set (ConnectedComponents (cutCore f)))
  (o : SmoothOrientation Background.ThreeModel M)
  (hnontrivial : Nonempty ι ∨ Nonempty (retainedCore f Rᶜ))

local notation "Q" => FiniteCapQuotient hL hδ f (fun i => _root_.Topology.IsEmbedding.injective (_root_.Topology.IsOpenEmbedding.toIsEmbedding (hf i))) hdisj
local notation "T" => DifferentialGeometry.Topology.ThreeManifold.TubeSystem.ofBufferedCharts hδ hδ1 f hf hdisj

open scoped LocallyPathConnectedSpace
local notation "Ret" => finiteCapRetained hL hδ f hf hdisj R
local notation "Disc" => finiteCapDiscarded hL hδ f hf hdisj R

variable {t₀ t₁ : ℝ}
  (G : (DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.ofSmoothOrientation M o).IncomingSlab t₀ t₁)

local notation "U₀" => DifferentialGeometry.Geometry.Metric.terminalRegularRegion (M := M) (I := Background.ThreeModel)
  (DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.metric ((DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.IncomingSlab.flow G))) t₀ t₁
local notation "Uc" => (TopologicalSpace.Opens.mk
  (fun x : M => DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.IncomingSlab.terminalRegularRegion G x)
  (DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.IncomingSlab.terminalRegularRegion_isOpen G) : TopologicalSpace.Opens M)
variable (hRet : MapsTo (Subtype.val : cutCore f → M) (retainedCore f R)
  (DifferentialGeometry.Geometry.Metric.terminalRegularRegion (M := M) (I := Background.ThreeModel) G.flow.metric t₀ t₁))

include hs in
omit [Nonempty M] in
theorem exists_metricCutCapEvent_boundaryFrameReversing_of_metricCutCapEventOn :
    letI : ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace Q := finiteCapChartedSpace Background.ThreeModel finrank_threeSpace_eq_three hL hδ f hf hdisj
    letI : IsManifold Background.ThreeModel ∞ Q := finiteCapQuotient_isManifold finrank_threeSpace_eq_three hL hδ f hf hdisj hs
    letI : T2Space Q := (finiteCapQuotient_topological_properties Background.ThreeModel finrank_threeSpace_eq_three hL hδ f hf hdisj).2.1
    letI : CompactSpace Q := finiteCapQuotient_compactSpace hL hδ f hf hdisj
    letI : IsManifold Background.ThreeModel ∞ Ret := (finiteCapSelected_isManifold Background.ThreeModel finrank_threeSpace_eq_three hL hδ f hf hdisj hs R).1
    letI : IsManifold Background.ThreeModel ∞ Disc := (finiteCapSelected_isManifold Background.ThreeModel finrank_threeSpace_eq_three hL hδ f hf hdisj hs R).2
    letI : CompactSpace Ret := (finiteCapRetained_discarded_compactSpace hL hδ f hf hdisj R).1
    letI : CompactSpace Disc := (finiteCapRetained_discarded_compactSpace hL hδ f hf hdisj R).2
    letI : ChartedSpace EuclideanHalfSpaceProdModel (retainedCore f R) :=
      retainedCoreChartedSpace Background.ThreeModel finrank_threeSpace_eq_three hδ f hf hdisj R
    ∀ (gBar : SmoothRiemannianMetric Background.ThreeModel U₀)
      (gRet : SmoothRiemannianMetric Background.ThreeModel Ret),
      MetricCutCapEventOn Background.ThreeModel t₀ t₁ G.lt G.flow gBar finrank_threeSpace_eq_three
        hL hδ f hf hdisj hs hδ1 R hRet o gRet →
      ∃ (oQ : SmoothOrientation Background.ThreeModel Q) (oRet : SmoothOrientation Background.ThreeModel Ret)
        (oDisc : SmoothOrientation Background.ThreeModel Disc)
        (A : (ι × Bool) → DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace ≃ₗᵢ[ℝ] DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace)
        (B : (ι × Bool) → ThreeBall ≃ₘ⟮𝓡∂ 3, 𝓡∂ 3⟯ ThreeBall)
        (a : (ι × Bool) → DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2 ≃ₘ⟮𝓡 2, 𝓡 2⟯ DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2)
        (hboundary : ∀ b y, B b (sphereToThreeBall y) = sphereToThreeBall (a b y)),
        (∀ b, A b = LinearIsometryEquiv.refl ℝ DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace ∨ A b = LinearIsometryEquiv.neg ℝ) ∧
        (∀ b x, (B b x : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) = A b x) ∧
        ∃ E : EventData.MetricCutCapEvent (DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.ofSmoothOrientation M o)
          (DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.ofSmoothOrientation Ret oRet) t₀ t₁,
          E.discarded = DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.ofSmoothOrientation Disc oDisc ∧
          E.capped = DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.ofSmoothOrientation Q oQ ∧
          HEq E.transition.trace
            ((DifferentialGeometry.Topology.ThreeManifold.CutCapTopology.ofBufferedFiniteCaps hL hδ hδ1 f hf hdisj R hnontrivial).reparametrizeCaps
              (fun b => (B b).toHomeomorph) (fun b => (a b).toHomeomorph) hboundary) ∧
          E.incoming = G ∧ HEq E.terminal.metric gBar ∧ E.outputMetric = gRet ∧
          E.old = E.transition.trace.retainedCore ∧ E.transition.boundaryFrameReversing := by
  let : ChartedSpace EuclideanHalfSpaceProdModel (retainedCore f R) := retainedCoreChartedSpace Background.ThreeModel finrank_threeSpace_eq_three hδ f hf hdisj R
  intro gBar gRet hEvent
  have hTerminal := hEvent.2.1
  have hTensor := hEvent.2.2.2.2.1
  let : Nonempty M := by
    obtain ⟨_, _, _, _, _, _, hFinite, _⟩ := hEvent.2.2.1
    exact hFinite.1
  let L := G.terminalLimitMetricOfIsTerminalLimitMetric gBar hTerminal
  have hMetric : HEq L.metric gBar :=
    G.terminalLimitMetricOfIsTerminalLimitMetric_metric_heq gBar hTerminal
  have hU := G.terminalRegularOpen_eq
  have hRet' : MapsTo (Subtype.val : cutCore f → M) (retainedCore f R)
      {x : M | x ∈ G.terminalRegularRegion} := by
    intro p hp
    change p.val ∈ G.terminalRegularOpen
    rw [hU]
    exact hRet hp
  obtain ⟨oQ, oRet, oDisc, A, B, a, hboundary, hchoice, hB, E, hD, hN, htrace, hG, hL, hOutput, hOld, hEboundary⟩ :=
    exists_metricCutCapEvent_boundaryFrameReversing_of_buffered_finite_caps hL hδ hδ1 f hf hdisj hs R o hnontrivial
      G L hRet' gRet (fun p v w =>
        (@codRestrict_metric_eq_of_heq M hTopology hCharts hSmooth (retainedCore f R) _ _ _ _ hU L.metric gBar hMetric (fun q : retainedCore f R => q.val.val)
          (fun q => hRet' q.property) (fun q => hRet q.property) p v w).trans (hTensor p v w))
  exact ⟨oQ, oRet, oDisc, A, B, a, hboundary, hchoice, hB, E, hD, hN, htrace, hG,
    (terminalLimitMetric_metric_heq hG hL).trans hMetric, hOutput, hOld, hEboundary⟩

end DifferentialGeometry.RicciFlow.Surgery.Topology

end
