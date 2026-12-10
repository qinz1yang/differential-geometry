module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.EventData
public import DifferentialGeometry.Topology.ThreeManifold.Surgery.BufferedTubeSystem
public import DifferentialGeometry.Topology.Manifold.ScaledClosedBall
public import DifferentialGeometry.Topology.ThreeManifold.Surgery.FiniteCap.FiniteCapExhaustiveness
public import DifferentialGeometry.Topology.ThreeManifold.Surgery.BufferedCutCapPresentation
public import DifferentialGeometry.Topology.Manifold.SmoothModelTransportSource
public import DifferentialGeometry.Topology.ThreeManifold.Surgery.FiniteCap.FiniteCoreSmoothEmbedding
public import DifferentialGeometry.Topology.ThreeManifold.Surgery.FiniteCap.FiniteCapPatchSelection
public import DifferentialGeometry.Topology.ThreeManifold.Surgery.FiniteCap.RetainedCoreBall
public import DifferentialGeometry.Topology.Manifold.CylinderCollar.Coordinates
public import DifferentialGeometry.Topology.Manifold.EuclideanHalfSpaceProd
public import DifferentialGeometry.Topology.ThreeManifold.Surgery.FiniteCap.SelectedCoreSmoothManifolds
public import DifferentialGeometry.Topology.ThreeManifold.Surgery.FiniteCap.FullRetainedUnchangedLocus
public import DifferentialGeometry.Topology.ThreeManifold.Surgery.BufferedSmoothCutCapTransition
public import DifferentialGeometry.Topology.ThreeManifold.LocallyPathConnected

@[expose] public section

section BufferedRetainedCoreSmooth

set_option autoImplicit false
noncomputable section

open Set Function Manifold
open DifferentialGeometry.Geometry.Neck
open DifferentialGeometry.Topology.ThreeManifold.Surgery
open DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Topology.Handle
open DifferentialGeometry.Manifold
open scoped Manifold ContDiff

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace M]
  [IsManifold Background.ThreeModel ∞ M] {ι : Type} [Fintype ι] {δ : ι → ℝ} {L : ℝ}
  (hL : 0 < L) (hδ : ∀ i, 0 < δ i) (hδ1 : ∀ i, δ i < 1)
  (f : ∀ i : ι, bufferedCylinder (δ i) → M)
  (hf : ∀ i, _root_.Topology.IsOpenEmbedding (f i))
  (hdisj : Pairwise fun i j => Disjoint (range (f i)) (range (f j)))
  (R : Set (ConnectedComponents (cutCore f)))
  (hs : ∀ i, IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ)) Background.ThreeModel ∞ (f i))

local notation "T" => DifferentialGeometry.Topology.ThreeManifold.TubeSystem.ofBufferedCharts hδ hδ1 f hf hdisj
local notation "S" => (bufferedCutCoreHomeomorph hδ hδ1 f hf hdisj) ⁻¹' retainedCore f R
local notation "Q" => FiniteCapQuotient hL hδ f (fun i => _root_.Topology.IsEmbedding.injective (_root_.Topology.IsOpenEmbedding.toIsEmbedding (hf i))) hdisj

def bufferedRetainedCoreHomeomorph : S ≃ₜ retainedCore f R :=
  (bufferedCutCoreHomeomorph hδ hδ1 f hf hdisj).subtype (fun _ => Iff.rfl)

@[instance_reducible]
def bufferedRetainedCoreChartedSpace : ChartedSpace (EuclideanHalfSpace 3) S := by
  letI : ChartedSpace EuclideanHalfSpaceProdModel (retainedCore f R) :=
    retainedCoreChartedSpace Background.ThreeModel finrank_threeSpace_eq_three hδ f hf hdisj R
  letI := euclideanHalfSpaceProdChartedSpace (retainedCore f R)
  exact chartedSpaceOfHomeomorph (bufferedRetainedCoreHomeomorph hδ hδ1 f hf hdisj R)

include hs in
theorem bufferedRetainedCore_isManifold :
    letI := bufferedRetainedCoreChartedSpace hδ hδ1 f hf hdisj R
    IsManifold (𝓡∂ 3) ∞ S := by
  let : ChartedSpace EuclideanHalfSpaceProdModel (retainedCore f R) :=
    retainedCoreChartedSpace Background.ThreeModel finrank_threeSpace_eq_three hδ f hf hdisj R
  let : IsManifold ((𝓡 2).prod (𝓡∂ 1)) ∞ (retainedCore f R) :=
    retainedCore_isManifold Background.ThreeModel finrank_threeSpace_eq_three hδ f hf hdisj R hs
  let := euclideanHalfSpaceProdChartedSpace (retainedCore f R)
  let : IsManifold (𝓡∂ 3) ∞ (retainedCore f R) := euclideanHalfSpaceProd_isManifold (retainedCore f R)
  exact isManifoldOfHomeomorph (𝓡∂ 3) (bufferedRetainedCoreHomeomorph hδ hδ1 f hf hdisj R)

def bufferedRetainedCoreDiffeomorph :
    letI : ChartedSpace EuclideanHalfSpaceProdModel (retainedCore f R) :=
      retainedCoreChartedSpace Background.ThreeModel finrank_threeSpace_eq_three hδ f hf hdisj R
    letI := bufferedRetainedCoreChartedSpace hδ hδ1 f hf hdisj R
    S ≃ₘ⟮𝓡∂ 3, (𝓡 2).prod (𝓡∂ 1)⟯ retainedCore f R := by
  letI : ChartedSpace EuclideanHalfSpaceProdModel (retainedCore f R) :=
    retainedCoreChartedSpace Background.ThreeModel finrank_threeSpace_eq_three hδ f hf hdisj R
  letI : IsManifold ((𝓡 2).prod (𝓡∂ 1)) ∞ (retainedCore f R) :=
    retainedCore_isManifold Background.ThreeModel finrank_threeSpace_eq_three hδ f hf hdisj R hs
  letI := euclideanHalfSpaceProdChartedSpace (retainedCore f R)
  letI : IsManifold (𝓡∂ 3) ∞ (retainedCore f R) := euclideanHalfSpaceProd_isManifold (retainedCore f R)
  letI := bufferedRetainedCoreChartedSpace hδ hδ1 f hf hdisj R
  let D : S ≃ₘ⟮𝓡∂ 3, 𝓡∂ 3⟯ retainedCore f R :=
    { toEquiv := (bufferedRetainedCoreHomeomorph hδ hδ1 f hf hdisj R).toEquiv
      contMDiff_toFun := contMDiff_homeomorph_of_chartedSpaceOfHomeomorph
        (bufferedRetainedCoreHomeomorph hδ hδ1 f hf hdisj R) (𝓡∂ 3) ∞
      contMDiff_invFun := contMDiff_homeomorph_symm_of_chartedSpaceOfHomeomorph
        (bufferedRetainedCoreHomeomorph hδ hδ1 f hf hdisj R) (𝓡∂ 3) ∞ }
  exact D.trans (euclideanHalfSpaceProdDiffeomorph (retainedCore f R))

include hs in
theorem bufferedRetainedCore_isSmoothEmbedding :
    letI := bufferedRetainedCoreChartedSpace hδ hδ1 f hf hdisj R
    IsSmoothEmbedding (𝓡∂ 3) Background.ThreeModel ∞ (fun x : S => (x.val.val : M)) := by
  let : ChartedSpace EuclideanHalfSpaceProdModel (retainedCore f R) :=
    retainedCoreChartedSpace Background.ThreeModel finrank_threeSpace_eq_three hδ f hf hdisj R
  let : IsManifold ((𝓡 2).prod (𝓡∂ 1)) ∞ (retainedCore f R) :=
    retainedCore_isManifold Background.ThreeModel finrank_threeSpace_eq_three hδ f hf hdisj R hs
  let := euclideanHalfSpaceProdChartedSpace (retainedCore f R)
  let := bufferedRetainedCoreChartedSpace hδ hδ1 f hf hdisj R
  let : IsManifold (𝓡∂ 3) ∞ S := bufferedRetainedCore_isManifold hδ hδ1 f hf hdisj R hs
  let : IsManifold (𝓡∂ 3) ∞ (retainedCore f R) := euclideanHalfSpaceProd_isManifold (retainedCore f R)
  let D : S ≃ₘ⟮𝓡∂ 3, 𝓡∂ 3⟯ retainedCore f R :=
    { toEquiv := (bufferedRetainedCoreHomeomorph hδ hδ1 f hf hdisj R).toEquiv
      contMDiff_toFun := contMDiff_homeomorph_of_chartedSpaceOfHomeomorph
        (bufferedRetainedCoreHomeomorph hδ hδ1 f hf hdisj R) (𝓡∂ 3) ∞
      contMDiff_invFun := contMDiff_homeomorph_symm_of_chartedSpaceOfHomeomorph
        (bufferedRetainedCoreHomeomorph hδ hδ1 f hf hdisj R) (𝓡∂ 3) ∞ }
  exact isSmoothEmbedding_diffeomorph_precomp (fun p : retainedCore f R => (p.val.val : M))
    (DifferentialGeometry.Manifold.isSmoothEmbedding_coreInclusion_of_euclideanHalfSpaceProd _
      (retainedCore_ambientInclusion_isSmoothEmbedding Background.ThreeModel finrank_threeSpace_eq_three
        hδ f hf hdisj R hs)) D

omit [IsManifold Background.ThreeModel ∞ M] in
theorem isCompact_bufferedRetainedCore [CompactSpace M] : IsCompact S := by
  let : LocallyPathConnectedSpace M := originalModel_locallyPathConnected Background.ThreeModel finrank_threeSpace_eq_three
  exact (bufferedCutCoreHomeomorph hδ hδ1 f hf hdisj).isCompact_preimage.mpr
    (isCompact_retained_discardedCore hδ f hf hdisj R).1

private theorem inner_mfderiv_comp
    {HX HY HZ : Type*} [TopologicalSpace HX] [TopologicalSpace HY] [TopologicalSpace HZ]
    {EX EY EZ : Type*} [NormedAddCommGroup EX] [NormedSpace ℝ EX]
    [NormedAddCommGroup EY] [NormedSpace ℝ EY] [NormedAddCommGroup EZ] [NormedSpace ℝ EZ]
    (IX : ModelWithCorners ℝ EX HX) (IY : ModelWithCorners ℝ EY HY)
    (IZ : ModelWithCorners ℝ EZ HZ)
    {X Y Z : Type*} [TopologicalSpace X] [ChartedSpace HX X]
    [TopologicalSpace Y] [ChartedSpace HY Y] [TopologicalSpace Z] [ChartedSpace HZ Z]
    (inner : ∀ z : Z, TangentSpace IZ z → TangentSpace IZ z → ℝ)
    (F : Y → Z) (D : X → Y) (x : X)
    (hF : MDifferentiableAt IY IZ F (D x)) (hD : MDifferentiableAt IX IY D x)
    (v w : TangentSpace IX x) :
    inner (F (D x)) (mfderiv IX IZ (F ∘ D) x v) (mfderiv IX IZ (F ∘ D) x w) =
      inner (F (D x)) (mfderiv IY IZ F (D x) (mfderiv IX IY D x v))
        (mfderiv IY IZ F (D x) (mfderiv IX IY D x w)) := by
  exact congrArg (fun d : TangentSpace IX x →L[ℝ] TangentSpace IZ (F (D x)) =>
    inner (F (D x)) (d v) (d w)) (mfderiv_comp x hF hD)

include hs in
theorem bufferedRetainedCore_metric_eq
    (U : TopologicalSpace.Opens M)
    (hRet : MapsTo (Subtype.val : cutCore f → M) (retainedCore f R) U) :
    letI : LocallyPathConnectedSpace M := originalModel_locallyPathConnected Background.ThreeModel finrank_threeSpace_eq_three
    letI : ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace Q := finiteCapChartedSpace Background.ThreeModel finrank_threeSpace_eq_three hL hδ f hf hdisj
    letI : IsManifold Background.ThreeModel ∞ Q := finiteCapQuotient_isManifold finrank_threeSpace_eq_three hL hδ f hf hdisj hs
    letI : ChartedSpace EuclideanHalfSpaceProdModel (retainedCore f R) :=
      retainedCoreChartedSpace Background.ThreeModel finrank_threeSpace_eq_three hδ f hf hdisj R
    ∀ (g : SmoothRiemannianMetric Background.ThreeModel U)
      (gRet : SmoothRiemannianMetric Background.ThreeModel (finiteCapRetained hL hδ f hf hdisj R)),
      (∀ (p : retainedCore f R) (v w : TangentSpace ((𝓡 2).prod (𝓡∂ 1)) p),
        g.inner (retainedCoreDomainMap f R U hRet p)
          (mfderiv ((𝓡 2).prod (𝓡∂ 1)) Background.ThreeModel (retainedCoreDomainMap f R U hRet) p v)
          (mfderiv ((𝓡 2).prod (𝓡∂ 1)) Background.ThreeModel (retainedCoreDomainMap f R U hRet) p w) =
        gRet.inner (finiteRetainedCoreInclusion hL hδ f hf hdisj R p)
          (mfderiv ((𝓡 2).prod (𝓡∂ 1)) Background.ThreeModel (finiteRetainedCoreInclusion hL hδ f hf hdisj R) p v)
          (mfderiv ((𝓡 2).prod (𝓡∂ 1)) Background.ThreeModel (finiteRetainedCoreInclusion hL hδ f hf hdisj R) p w)) →
      letI := bufferedRetainedCoreChartedSpace hδ hδ1 f hf hdisj R
      ∀ (x : S) (v w : TangentSpace (𝓡∂ 3) x),
        g.inner (retainedCoreDomainMap f R U hRet (bufferedRetainedCoreHomeomorph hδ hδ1 f hf hdisj R x))
          (mfderiv (𝓡∂ 3) Background.ThreeModel
            (retainedCoreDomainMap f R U hRet ∘ bufferedRetainedCoreHomeomorph hδ hδ1 f hf hdisj R) x v)
          (mfderiv (𝓡∂ 3) Background.ThreeModel
            (retainedCoreDomainMap f R U hRet ∘ bufferedRetainedCoreHomeomorph hδ hδ1 f hf hdisj R) x w) =
        gRet.inner (finiteRetainedCoreInclusion hL hδ f hf hdisj R (bufferedRetainedCoreHomeomorph hδ hδ1 f hf hdisj R x))
          (mfderiv (𝓡∂ 3) Background.ThreeModel
            (finiteRetainedCoreInclusion hL hδ f hf hdisj R ∘ bufferedRetainedCoreHomeomorph hδ hδ1 f hf hdisj R) x v)
          (mfderiv (𝓡∂ 3) Background.ThreeModel
            (finiteRetainedCoreInclusion hL hδ f hf hdisj R ∘ bufferedRetainedCoreHomeomorph hδ hδ1 f hf hdisj R) x w) := by
  let : LocallyPathConnectedSpace M := originalModel_locallyPathConnected Background.ThreeModel finrank_threeSpace_eq_three
  let : ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace Q := finiteCapChartedSpace Background.ThreeModel finrank_threeSpace_eq_three hL hδ f hf hdisj
  let : IsManifold Background.ThreeModel ∞ Q := finiteCapQuotient_isManifold finrank_threeSpace_eq_three hL hδ f hf hdisj hs
  let : ChartedSpace EuclideanHalfSpaceProdModel (retainedCore f R) :=
    retainedCoreChartedSpace Background.ThreeModel finrank_threeSpace_eq_three hδ f hf hdisj R
  intro g gRet hTensor
  let := bufferedRetainedCoreChartedSpace hδ hδ1 f hf hdisj R
  intro x v w
  let D := bufferedRetainedCoreDiffeomorph hδ hδ1 f hf hdisj R hs
  have hD : MDifferentiableAt (𝓡∂ 3) ((𝓡 2).prod (𝓡∂ 1)) D x := D.contMDiff.mdifferentiableAt (by simp)
  have hΨ := (retainedCoreDomainMap_isSmoothEmbedding Background.ThreeModel finrank_threeSpace_eq_three
    hδ f hf hdisj hs R U hRet).contMDiff.mdifferentiableAt (by simp) (x := D x)
  have hΦ := (finiteRetainedCoreInclusion_isSmoothEmbedding Background.ThreeModel finrank_threeSpace_eq_three
    hL hδ f hf hdisj hs R).contMDiff.mdifferentiableAt (by simp) (x := D x)
  have hLeft := inner_mfderiv_comp (𝓡∂ 3) ((𝓡 2).prod (𝓡∂ 1)) Background.ThreeModel
    (fun p a b => g.inner p a b) (retainedCoreDomainMap f R U hRet) D x hΨ hD v w
  have hRight := inner_mfderiv_comp (𝓡∂ 3) ((𝓡 2).prod (𝓡∂ 1)) Background.ThreeModel
    (fun p a b => gRet.inner p a b) (finiteRetainedCoreInclusion hL hδ f hf hdisj R) D x hΦ hD v w
  exact hLeft.trans ((hTensor (D x)
    (mfderiv (𝓡∂ 3) ((𝓡 2).prod (𝓡∂ 1)) D x v)
    (mfderiv (𝓡∂ 3) ((𝓡 2).prod (𝓡∂ 1)) D x w)).trans hRight.symm)

end DifferentialGeometry.RicciFlow.Surgery.Topology
end
end BufferedRetainedCoreSmooth

set_option autoImplicit false
noncomputable section

open Set Function Manifold
open DifferentialGeometry.Geometry.Neck
open DifferentialGeometry.Topology.ThreeManifold.Surgery
open DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Manifold
open scoped Manifold ContDiff

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

attribute [local instance] threeBallChartedSpace threeBall_isManifold

variable {M : Type u} [TopologicalSpace M] [T2Space M] [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace M]
  [IsManifold Background.ThreeModel ∞ M] [CompactSpace M] [Nonempty M]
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
  (gLimit : G.TerminalLimitMetric)

local notation "U" => (TopologicalSpace.Opens.mk
  (Set.ofPred fun x : M => x ∈ DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.IncomingSlab.terminalRegularRegion G)
  (DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.IncomingSlab.terminalRegularRegion_isOpen G) : TopologicalSpace.Opens M)
variable (hRet : MapsTo (Subtype.val : cutCore f → M) (retainedCore f R)
  {x : M | x ∈ G.terminalRegularRegion})

include hs in
omit [Nonempty M] in
private theorem exists_metricCutCapEvent_boundaryFrameReversing_of_buffered_finite_caps_trace :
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
    ∀ (oQ : SmoothOrientation Background.ThreeModel Q) (oRet : SmoothOrientation Background.ThreeModel Ret)
      (oDisc : SmoothOrientation Background.ThreeModel Disc)
      (B : (ι × Bool) → ThreeBall ≃ₘ⟮𝓡∂ 3, 𝓡∂ 3⟯ ThreeBall)
      (a : (ι × Bool) → DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2 ≃ₘ⟮𝓡 2, 𝓡 2⟯ DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2)
      (hboundary : ∀ b y, B b (sphereToThreeBall y) = sphereToThreeBall (a b y))
      (X : SmoothCutCapTransition (DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.ofSmoothOrientation M o)
        (DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.ofSmoothOrientation Ret oRet)
        (DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.ofSmoothOrientation Disc oDisc)
        (DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.ofSmoothOrientation Q oQ)),
      X.trace = (DifferentialGeometry.Topology.ThreeManifold.CutCapTopology.ofBufferedFiniteCaps hL hδ hδ1 f hf hdisj R hnontrivial).reparametrizeCaps
        (fun b => (B b).toHomeomorph) (fun b => (a b).toHomeomorph) hboundary →
      X.boundaryFrameReversing →
      ∀ (gRet : SmoothRiemannianMetric Background.ThreeModel Ret),
      (∀ (p : retainedCore f R) (v w : TangentSpace ((𝓡 2).prod (𝓡∂ 1)) p),
        gLimit.metric.inner (retainedCoreDomainMap f R U hRet p)
          (mfderiv ((𝓡 2).prod (𝓡∂ 1)) Background.ThreeModel (retainedCoreDomainMap f R U hRet) p v)
          (mfderiv ((𝓡 2).prod (𝓡∂ 1)) Background.ThreeModel (retainedCoreDomainMap f R U hRet) p w) =
        gRet.inner (finiteRetainedCoreInclusion hL hδ f hf hdisj R p)
          (mfderiv ((𝓡 2).prod (𝓡∂ 1)) Background.ThreeModel (finiteRetainedCoreInclusion hL hδ f hf hdisj R) p v)
          (mfderiv ((𝓡 2).prod (𝓡∂ 1)) Background.ThreeModel (finiteRetainedCoreInclusion hL hδ f hf hdisj R) p w)) →
      ∃ E : EventData.MetricCutCapEvent (DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.ofSmoothOrientation M o)
          (DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.ofSmoothOrientation Ret oRet) t₀ t₁,
        E.discarded = DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.ofSmoothOrientation Disc oDisc ∧
        E.capped = DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.ofSmoothOrientation Q oQ ∧
        HEq E.transition X ∧ E.incoming = G ∧ HEq E.terminal gLimit ∧ E.outputMetric = gRet ∧
        E.old = E.transition.trace.retainedCore ∧ E.transition.boundaryFrameReversing := by
  let : ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace Q := finiteCapChartedSpace Background.ThreeModel finrank_threeSpace_eq_three hL hδ f hf hdisj
  let : IsManifold Background.ThreeModel ∞ Q := finiteCapQuotient_isManifold finrank_threeSpace_eq_three hL hδ f hf hdisj hs
  let : T2Space Q := (finiteCapQuotient_topological_properties Background.ThreeModel finrank_threeSpace_eq_three hL hδ f hf hdisj).2.1
  let : CompactSpace Q := finiteCapQuotient_compactSpace hL hδ f hf hdisj
  let : IsManifold Background.ThreeModel ∞ Ret := (finiteCapSelected_isManifold Background.ThreeModel finrank_threeSpace_eq_three hL hδ f hf hdisj hs R).1
  let : IsManifold Background.ThreeModel ∞ Disc := (finiteCapSelected_isManifold Background.ThreeModel finrank_threeSpace_eq_three hL hδ f hf hdisj hs R).2
  let : CompactSpace Ret := (finiteCapRetained_discarded_compactSpace hL hδ f hf hdisj R).1
  let : CompactSpace Disc := (finiteCapRetained_discarded_compactSpace hL hδ f hf hdisj R).2
  let : ChartedSpace EuclideanHalfSpaceProdModel (retainedCore f R) := retainedCoreChartedSpace Background.ThreeModel finrank_threeSpace_eq_three hδ f hf hdisj R
  intro oQ oRet oDisc B a hboundary X htrace hsign gRet hTensor
  let tr := (DifferentialGeometry.Topology.ThreeManifold.CutCapTopology.ofBufferedFiniteCaps hL hδ hδ1 f hf hdisj R hnontrivial).reparametrizeCaps
    (fun b => (B b).toHomeomorph) (fun b => (a b).toHomeomorph) hboundary
  change X.trace = tr at htrace
  rcases X with @⟨trace, hne, htube, ccharts, csmooth, cind, cbound, cincl, bcharts, bsmooth, bind,
    bbound, capsmooth, attach, hat, corepos, cappos, pres, hpreseq, prespos⟩
  dsimp only at htrace
  subst trace
  let X : SmoothCutCapTransition (DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.ofSmoothOrientation M o)
      (DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.ofSmoothOrientation Ret oRet)
      (DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.ofSmoothOrientation Disc oDisc)
      (DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.ofSmoothOrientation Q oQ) :=
    @SmoothCutCapTransition.mk (DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.ofSmoothOrientation M o)
      (DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.ofSmoothOrientation Ret oRet)
      (DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.ofSmoothOrientation Disc oDisc)
      (DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.ofSmoothOrientation Q oQ)
      tr hne htube ccharts csmooth cind cbound cincl bcharts bsmooth bind
      bbound capsmooth attach hat corepos cappos pres hpreseq prespos
  let S : Set (T).core := (bufferedCutCoreHomeomorph hδ hδ1 f hf hdisj) ⁻¹' retainedCore f R
  let e := bufferedRetainedCoreHomeomorph hδ hδ1 f hf hdisj R
  have hS : tr.retainedCore = S :=
    DifferentialGeometry.Topology.ThreeManifold.CutCapTopology.ofBufferedFiniteCaps_retainedCore hL hδ hδ1 f hf hdisj R hnontrivial
  let := bufferedRetainedCoreChartedSpace hδ hδ1 f hf hdisj R
  let : IsManifold (𝓡∂ 3) ∞ S := bufferedRetainedCore_isManifold hδ hδ1 f hf hdisj R hs
  let Ψ : C(S, U) :=
    ⟨retainedCoreDomainMap f R U hRet ∘ e,
      (retainedCoreDomainMap_isSmoothEmbedding Background.ThreeModel finrank_threeSpace_eq_three hδ f hf hdisj hs R U hRet).contMDiff.continuous.comp e.continuous⟩
  let Φ : C(S, Ret) :=
    ⟨finiteRetainedCoreInclusion hL hδ f hf hdisj R ∘ e,
      (finiteRetainedCoreInclusion_isSmoothEmbedding Background.ThreeModel finrank_threeSpace_eq_three hL hδ f hf hdisj hs R).contMDiff.continuous.comp e.continuous⟩
  have hMetric := bufferedRetainedCore_metric_eq hL hδ hδ1 f hf hdisj R hs U hRet gLimit.metric gRet hTensor
  let E : EventData.MetricCutCapEvent (DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.ofSmoothOrientation M o)
      (DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.ofSmoothOrientation Ret oRet) t₀ t₁ :=
    { discarded := DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.ofSmoothOrientation Disc oDisc
      capped := DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.ofSmoothOrientation Q oQ
      transition := X
      incoming := G
      terminal := gLimit
      outputMetric := gRet
      old := S
      old_compact := isCompact_bufferedRetainedCore hδ hδ1 f hf hdisj R
      old_retained := by
        intro x hx
        change x ∈ tr.retainedCore
        rwa [hS]
      oldCharts := bufferedRetainedCoreChartedSpace hδ hδ1 f hf hdisj R
      oldSmooth := bufferedRetainedCore_isManifold hδ hδ1 f hf hdisj R hs
      old_induced := bufferedRetainedCore_isSmoothEmbedding hδ hδ1 f hf hdisj R hs
      oldTerminal := Ψ
      oldTerminal_eq := fun _ => rfl
      oldOutput := Φ
      oldOutput_eq := by
        intro x
        exact finiteCapSelectedDiffeomorph_symm_retained Background.ThreeModel finrank_threeSpace_eq_three hL hδ f hf hdisj R
          (finiteCoreInclusion hL hδ f (fun i => (hf i).injective) hdisj (e x).val) (e x).property
      old_metric_eq := hMetric
      old_contains_outside := fun x hx _ => hS ▸ hx
      every_child_meets_old := by
        intro c
        obtain ⟨q, rfl⟩ := ConnectedComponents.surjective_coe c
        obtain ⟨p, hp⟩ := finiteCapRetained_component_meets_original_core hL hδ f hf hdisj R q
        refine ⟨e.symm p, ?_⟩
        change ConnectedComponents.mk (finiteRetainedCoreInclusion hL hδ f hf hdisj R (e (e.symm p))) = ConnectedComponents.mk q
        rw [e.apply_symm_apply]
        exact ConnectedComponents.coe_eq_coe'.mpr hp }
  exact ⟨E, rfl, rfl, HEq.rfl, rfl, HEq.rfl, rfl, hS.symm, hsign⟩

private theorem smoothCutCapTransition_trace_heq
    {Psrc Qtgt Disc₀ Disc₁ Cap₀ Cap₁ : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}}
    {X : SmoothCutCapTransition Psrc Qtgt Disc₀ Cap₀} {Y : SmoothCutCapTransition Psrc Qtgt Disc₁ Cap₁}
    (hD : Disc₀ = Disc₁) (hN : Cap₀ = Cap₁) (h : HEq X Y) : HEq X.trace Y.trace := by
  cases hD
  cases hN
  exact heq_of_eq (congrArg SmoothCutCapTransition.trace (eq_of_heq h))

include hs in
theorem exists_metricCutCapEvent_boundaryFrameReversing_of_buffered_finite_caps :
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
    ∀ (gRet : SmoothRiemannianMetric Background.ThreeModel Ret),
      (∀ (p : retainedCore f R) (v w : TangentSpace ((𝓡 2).prod (𝓡∂ 1)) p),
        gLimit.metric.inner (retainedCoreDomainMap f R U hRet p)
          (mfderiv ((𝓡 2).prod (𝓡∂ 1)) Background.ThreeModel (retainedCoreDomainMap f R U hRet) p v)
          (mfderiv ((𝓡 2).prod (𝓡∂ 1)) Background.ThreeModel (retainedCoreDomainMap f R U hRet) p w) =
        gRet.inner (finiteRetainedCoreInclusion hL hδ f hf hdisj R p)
          (mfderiv ((𝓡 2).prod (𝓡∂ 1)) Background.ThreeModel (finiteRetainedCoreInclusion hL hδ f hf hdisj R) p v)
          (mfderiv ((𝓡 2).prod (𝓡∂ 1)) Background.ThreeModel (finiteRetainedCoreInclusion hL hδ f hf hdisj R) p w)) →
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
          E.incoming = G ∧ HEq E.terminal gLimit ∧ E.outputMetric = gRet ∧
          E.old = E.transition.trace.retainedCore ∧ E.transition.boundaryFrameReversing := by
  let : ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace Q := finiteCapChartedSpace Background.ThreeModel finrank_threeSpace_eq_three hL hδ f hf hdisj
  let : IsManifold Background.ThreeModel ∞ Q := finiteCapQuotient_isManifold finrank_threeSpace_eq_three hL hδ f hf hdisj hs
  let : T2Space Q := (finiteCapQuotient_topological_properties Background.ThreeModel finrank_threeSpace_eq_three hL hδ f hf hdisj).2.1
  let : CompactSpace Q := finiteCapQuotient_compactSpace hL hδ f hf hdisj
  let : IsManifold Background.ThreeModel ∞ Ret := (finiteCapSelected_isManifold Background.ThreeModel finrank_threeSpace_eq_three hL hδ f hf hdisj hs R).1
  let : IsManifold Background.ThreeModel ∞ Disc := (finiteCapSelected_isManifold Background.ThreeModel finrank_threeSpace_eq_three hL hδ f hf hdisj hs R).2
  let : CompactSpace Ret := (finiteCapRetained_discarded_compactSpace hL hδ f hf hdisj R).1
  let : CompactSpace Disc := (finiteCapRetained_discarded_compactSpace hL hδ f hf hdisj R).2
  let : ChartedSpace EuclideanHalfSpaceProdModel (retainedCore f R) := retainedCoreChartedSpace Background.ThreeModel finrank_threeSpace_eq_three hδ f hf hdisj R
  intro gRet hTensor
  obtain ⟨oQ, oRet, oDisc, A, B, a, hboundary, hchoice, hB, X, htrace, hsign⟩ :=
    exists_smoothCutCapTransition_boundaryFrameReversing_of_buffered_finite_caps hL hδ hδ1 f hf hdisj hs R o hnontrivial
  obtain ⟨E, hD, hN, hX, hG, hLimit, hOutput, hOld, hEboundary⟩ :=
    exists_metricCutCapEvent_boundaryFrameReversing_of_buffered_finite_caps_trace hL hδ hδ1 f hf hdisj hs R o hnontrivial
      G gLimit hRet oQ oRet oDisc B a hboundary X htrace hsign gRet hTensor
  have ht : HEq E.transition.trace X.trace := smoothCutCapTransition_trace_heq hD hN hX
  exact ⟨oQ, oRet, oDisc, A, B, a, hboundary, hchoice, hB,
    E, hD, hN, ht.trans (heq_of_eq htrace), hG, hLimit, hOutput, hOld, hEboundary⟩

end DifferentialGeometry.RicciFlow.Surgery.Topology

end

noncomputable section
open Set Function Manifold
open DifferentialGeometry.Geometry.Neck
open DifferentialGeometry.Topology.ThreeManifold.Surgery
open DifferentialGeometry.Topology.Manifold DifferentialGeometry.Manifold
open scoped Manifold ContDiff

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

private def retainedOutputSet {M Q D N : Type*}
    [TopologicalSpace M] [TopologicalSpace Q] [TopologicalSpace D] [TopologicalSpace N]
    (T : DifferentialGeometry.Topology.ThreeManifold.CutCapTopology M Q D N) : Set Q :=
  {q | ∃ x : T.tubes.core, T.presentation (T.capping.coreInclusion x) = Sum.inl q}

private theorem range_oldOutput_eq_retainedOutputSet
    {P Q : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {a s : ℝ} (E : EventData.MetricCutCapEvent P Q a s)
    (hOld : E.old = E.transition.trace.retainedCore) :
    range E.oldOutput = retainedOutputSet E.transition.trace := by
  ext q
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨x.val, E.oldOutput_eq x⟩
  · rintro ⟨x, hx⟩
    have hxold : x ∈ E.old := by
      rw [hOld]
      exact ⟨q, hx⟩
    refine ⟨⟨x, hxold⟩, ?_⟩
    exact Sum.inl_injective ((E.oldOutput_eq ⟨x, hxold⟩).symm.trans hx)

private theorem retainedOutputSet_eq_of_trace_heq
    {P Q D D' N N' : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}}
    (hD : D = D') (hN : N = N')
    {T : DifferentialGeometry.Topology.ThreeManifold.CutCapTopology P.Carrier Q.Carrier D.Carrier N.Carrier}
    {T' : DifferentialGeometry.Topology.ThreeManifold.CutCapTopology P.Carrier Q.Carrier D'.Carrier N'.Carrier}
    (h : HEq T T') : retainedOutputSet T = retainedOutputSet T' := by
  cases hD
  cases hN
  cases eq_of_heq h
  rfl

variable {M : Type u} [TopologicalSpace M] [T2Space M] [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace M]
  [IsManifold Background.ThreeModel ∞ M] [CompactSpace M]
  {ι : Type} [Fintype ι] {δ : ι → ℝ} {L : ℝ}
  (hL : 0 < L) (hδ : ∀ i, 0 < δ i) (hδ1 : ∀ i, δ i < 1)
  (f : ∀ i : ι, bufferedCylinder (δ i) → M)
  (hf : ∀ i, _root_.Topology.IsOpenEmbedding (f i))
  (hdisj : Pairwise fun i j => Disjoint (range (f i)) (range (f j)))
  (hs : ∀ i, IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ)) Background.ThreeModel ∞ (f i))
  (R : Set (ConnectedComponents (cutCore f)))
  (o : SmoothOrientation Background.ThreeModel M)
  (hnontrivial : Nonempty ι ∨ Nonempty (retainedCore f Rᶜ))

local notation "Q" => FiniteCapQuotient hL hδ f
  (fun i => _root_.Topology.IsEmbedding.injective (_root_.Topology.IsOpenEmbedding.toIsEmbedding (hf i))) hdisj
open scoped LocallyPathConnectedSpace
local notation "Ret" => finiteCapRetained hL hδ f hf hdisj R
local notation "Disc" => finiteCapDiscarded hL hδ f hf hdisj R

omit [IsManifold Background.ThreeModel ∞ M] [CompactSpace M] in
private theorem retainedOutputSet_of_buffered_finite_caps :
    retainedOutputSet (DifferentialGeometry.Topology.ThreeManifold.CutCapTopology.ofBufferedFiniteCaps hL hδ hδ1 f hf hdisj R hnontrivial) =
      range (finiteRetainedCoreInclusion hL hδ f hf hdisj R) := by
  let : ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace Q := finiteCapChartedSpace Background.ThreeModel finrank_threeSpace_eq_three hL hδ f hf hdisj
  let e := bufferedCutCoreHomeomorph hδ hδ1 f hf hdisj
  ext q
  constructor
  · rintro ⟨x, hx⟩
    have hx' : (finiteCapSelectedDiffeomorph Background.ThreeModel finrank_threeSpace_eq_three
        hL hδ f hf hdisj R).symm
          (finiteCoreInclusion hL hδ f (fun i => (hf i).injective) hdisj (e x)) = Sum.inl q := hx
    have heq := congrArg (finiteCapSelectedDiffeomorph Background.ThreeModel finrank_threeSpace_eq_three
      hL hδ f hf hdisj R) hx'
    rw [Diffeomorph.apply_symm_apply, finiteCapSelectedDiffeomorph_inl] at heq
    have hxR : e x ∈ retainedCore f R := by
      change finiteCoreInclusion hL hδ f (fun i => (hf i).injective) hdisj (e x) ∈ Ret
      rw [heq]
      exact q.property
    refine ⟨⟨e x, hxR⟩, ?_⟩
    exact Subtype.ext heq
  · rintro ⟨x, rfl⟩
    refine ⟨e.symm x.val, ?_⟩
    change (finiteCapSelectedDiffeomorph Background.ThreeModel finrank_threeSpace_eq_three
      hL hδ f hf hdisj R).symm
        (finiteCoreInclusion hL hδ f (fun i => (hf i).injective) hdisj (e (e.symm x.val))) = _
    rw [e.apply_symm_apply]
    exact finiteCapSelectedDiffeomorph_symm_retained Background.ThreeModel finrank_threeSpace_eq_three
      hL hδ f hf hdisj R
      (finiteCoreInclusion hL hδ f (fun i => (hf i).injective) hdisj x.val) x.property

attribute [local instance] threeBallChartedSpace threeBall_isManifold

theorem _root_.DifferentialGeometry.RicciFlow.EventData.MetricCutCapEvent.range_oldOutput_eq_of_buffered_trace :
    let : ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace Q := finiteCapChartedSpace Background.ThreeModel finrank_threeSpace_eq_three hL hδ f hf hdisj
    let : IsManifold Background.ThreeModel ∞ Q := finiteCapQuotient_isManifold finrank_threeSpace_eq_three hL hδ f hf hdisj hs
    let : T2Space Q := finiteCapQuotient_t2Space hL hδ f hf hdisj
    let : CompactSpace Q := finiteCapQuotient_compactSpace hL hδ f hf hdisj
    let : CompactSpace Ret := (finiteCapRetained_discarded_compactSpace hL hδ f hf hdisj R).1
    let : CompactSpace Disc := (finiteCapRetained_discarded_compactSpace hL hδ f hf hdisj R).2
    ∀ (oQ : SmoothOrientation Background.ThreeModel Q) (oRet : SmoothOrientation Background.ThreeModel Ret)
      (oDisc : SmoothOrientation Background.ThreeModel Disc)
      (B : (ι × Bool) → ThreeBall ≃ₘ⟮𝓡∂ 3, 𝓡∂ 3⟯ ThreeBall)
      (a : (ι × Bool) → DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2 ≃ₘ⟮𝓡 2, 𝓡 2⟯ DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2)
      (hboundary : ∀ b y, B b (sphereToThreeBall y) = sphereToThreeBall (a b y))
      {t₀ t₁ : ℝ}
      (E : EventData.MetricCutCapEvent (DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.ofSmoothOrientation M o)
        (DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.ofSmoothOrientation Ret oRet) t₀ t₁),
      E.discarded = DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.ofSmoothOrientation Disc oDisc →
      E.capped = DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.ofSmoothOrientation Q oQ →
      HEq E.transition.trace
        ((DifferentialGeometry.Topology.ThreeManifold.CutCapTopology.ofBufferedFiniteCaps hL hδ hδ1 f hf hdisj R hnontrivial).reparametrizeCaps
          (fun b => (B b).toHomeomorph) (fun b => (a b).toHomeomorph) hboundary) →
      E.old = E.transition.trace.retainedCore →
      range E.oldOutput = range (finiteRetainedCoreInclusion hL hδ f hf hdisj R) := by
  let : ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace Q := finiteCapChartedSpace Background.ThreeModel finrank_threeSpace_eq_three hL hδ f hf hdisj
  let : IsManifold Background.ThreeModel ∞ Q := finiteCapQuotient_isManifold finrank_threeSpace_eq_three hL hδ f hf hdisj hs
  let : T2Space Q := finiteCapQuotient_t2Space hL hδ f hf hdisj
  let : CompactSpace Q := finiteCapQuotient_compactSpace hL hδ f hf hdisj
  let : CompactSpace Ret := (finiteCapRetained_discarded_compactSpace hL hδ f hf hdisj R).1
  let : CompactSpace Disc := (finiteCapRetained_discarded_compactSpace hL hδ f hf hdisj R).2
  dsimp only
  intro oQ oRet oDisc B a hboundary t₀ t₁ E hD hN htrace hOld
  rw [range_oldOutput_eq_retainedOutputSet E hOld]
  have hh := retainedOutputSet_eq_of_trace_heq hD hN htrace
  refine hh.trans ?_
  exact retainedOutputSet_of_buffered_finite_caps hL hδ hδ1 f hf hdisj R hnontrivial

end DifferentialGeometry.RicciFlow.Surgery.Topology
