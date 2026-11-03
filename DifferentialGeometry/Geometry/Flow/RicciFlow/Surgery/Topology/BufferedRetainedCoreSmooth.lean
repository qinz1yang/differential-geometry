module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.BufferedFiniteCapping
public import DifferentialGeometry.Topology.Manifold.SmoothModelTransportSource
public import DifferentialGeometry.Topology.ThreeManifold.Surgery.FiniteCap.FiniteCoreSmoothEmbedding
public import DifferentialGeometry.Topology.ThreeManifold.Surgery.FiniteCap.RetainedCoreDomainSmooth

@[expose] public section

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

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace ThreeSpace M]
  [IsManifold ThreeModel ∞ M] {ι : Type} [Fintype ι] {δ : ι → ℝ} {L : ℝ}
  (hL : 0 < L) (hδ : ∀ i, 0 < δ i) (hδ1 : ∀ i, δ i < 1)
  (f : ∀ i : ι, bufferedCylinder (δ i) → M)
  (hf : ∀ i, _root_.Topology.IsOpenEmbedding (f i))
  (hdisj : Pairwise fun i j => Disjoint (range (f i)) (range (f j)))
  (R : Set (ConnectedComponents (cutCore f)))
  (hs : ∀ i, IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ)) ThreeModel ∞ (f i))

local notation "T" => TubeSystem.ofBufferedCharts hδ hδ1 f hf hdisj
local notation "S" => (bufferedCutCoreHomeomorph hδ hδ1 f hf hdisj) ⁻¹' retainedCore f R
local notation "Q" => FiniteCapQuotient hL hδ f (fun i => _root_.Topology.IsEmbedding.injective (_root_.Topology.IsOpenEmbedding.toIsEmbedding (hf i))) hdisj

def bufferedRetainedCoreHomeomorph : S ≃ₜ retainedCore f R :=
  (bufferedCutCoreHomeomorph hδ hδ1 f hf hdisj).subtype (fun _ => Iff.rfl)

@[instance_reducible]
def bufferedRetainedCoreChartedSpace : ChartedSpace (EuclideanHalfSpace 3) S := by
  letI : ChartedSpace EuclideanHalfSpaceProdModel (retainedCore f R) :=
    retainedCoreChartedSpace ThreeModel finrank_threeSpace_eq_three hδ f hf hdisj R
  letI := euclideanHalfSpaceProdChartedSpace (retainedCore f R)
  exact chartedSpaceOfHomeomorph (bufferedRetainedCoreHomeomorph hδ hδ1 f hf hdisj R)

include hs in
theorem bufferedRetainedCore_isManifold :
    letI := bufferedRetainedCoreChartedSpace hδ hδ1 f hf hdisj R
    IsManifold (𝓡∂ 3) ∞ S := by
  let : ChartedSpace EuclideanHalfSpaceProdModel (retainedCore f R) :=
    retainedCoreChartedSpace ThreeModel finrank_threeSpace_eq_three hδ f hf hdisj R
  let : IsManifold ((𝓡 2).prod (𝓡∂ 1)) ∞ (retainedCore f R) :=
    retainedCore_isManifold ThreeModel finrank_threeSpace_eq_three hδ f hf hdisj R hs
  let := euclideanHalfSpaceProdChartedSpace (retainedCore f R)
  let : IsManifold (𝓡∂ 3) ∞ (retainedCore f R) := euclideanHalfSpaceProd_isManifold (retainedCore f R)
  exact isManifoldOfHomeomorph (𝓡∂ 3) (bufferedRetainedCoreHomeomorph hδ hδ1 f hf hdisj R)

def bufferedRetainedCoreDiffeomorph :
    letI : ChartedSpace EuclideanHalfSpaceProdModel (retainedCore f R) :=
      retainedCoreChartedSpace ThreeModel finrank_threeSpace_eq_three hδ f hf hdisj R
    letI := bufferedRetainedCoreChartedSpace hδ hδ1 f hf hdisj R
    S ≃ₘ⟮𝓡∂ 3, (𝓡 2).prod (𝓡∂ 1)⟯ retainedCore f R := by
  letI : ChartedSpace EuclideanHalfSpaceProdModel (retainedCore f R) :=
    retainedCoreChartedSpace ThreeModel finrank_threeSpace_eq_three hδ f hf hdisj R
  letI : IsManifold ((𝓡 2).prod (𝓡∂ 1)) ∞ (retainedCore f R) :=
    retainedCore_isManifold ThreeModel finrank_threeSpace_eq_three hδ f hf hdisj R hs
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
    IsSmoothEmbedding (𝓡∂ 3) ThreeModel ∞ (fun x : S => (x.val.val : M)) := by
  let : ChartedSpace EuclideanHalfSpaceProdModel (retainedCore f R) :=
    retainedCoreChartedSpace ThreeModel finrank_threeSpace_eq_three hδ f hf hdisj R
  let : IsManifold ((𝓡 2).prod (𝓡∂ 1)) ∞ (retainedCore f R) :=
    retainedCore_isManifold ThreeModel finrank_threeSpace_eq_three hδ f hf hdisj R hs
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
      (retainedCore_ambientInclusion_isSmoothEmbedding ThreeModel finrank_threeSpace_eq_three
        hδ f hf hdisj R hs)) D

omit [IsManifold ThreeModel ∞ M] in
theorem isCompact_bufferedRetainedCore [CompactSpace M] : IsCompact S := by
  let : LocallyPathConnectedSpace M := originalModel_locallyPathConnected ThreeModel finrank_threeSpace_eq_three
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
    letI : LocallyPathConnectedSpace M := originalModel_locallyPathConnected ThreeModel finrank_threeSpace_eq_three
    letI : ChartedSpace ThreeSpace Q := finiteCapChartedSpace ThreeModel finrank_threeSpace_eq_three hL hδ f hf hdisj
    letI : IsManifold ThreeModel ∞ Q := finiteCapQuotient_isManifold finrank_threeSpace_eq_three hL hδ f hf hdisj hs
    letI : ChartedSpace EuclideanHalfSpaceProdModel (retainedCore f R) :=
      retainedCoreChartedSpace ThreeModel finrank_threeSpace_eq_three hδ f hf hdisj R
    ∀ (g : SmoothRiemannianMetric ThreeModel U)
      (gRet : SmoothRiemannianMetric ThreeModel (finiteCapRetained hL hδ f hf hdisj R)),
      (∀ (p : retainedCore f R) (v w : TangentSpace ((𝓡 2).prod (𝓡∂ 1)) p),
        g.inner (retainedCoreDomainMap f R U hRet p)
          (mfderiv ((𝓡 2).prod (𝓡∂ 1)) ThreeModel (retainedCoreDomainMap f R U hRet) p v)
          (mfderiv ((𝓡 2).prod (𝓡∂ 1)) ThreeModel (retainedCoreDomainMap f R U hRet) p w) =
        gRet.inner (finiteRetainedCoreInclusion hL hδ f hf hdisj R p)
          (mfderiv ((𝓡 2).prod (𝓡∂ 1)) ThreeModel (finiteRetainedCoreInclusion hL hδ f hf hdisj R) p v)
          (mfderiv ((𝓡 2).prod (𝓡∂ 1)) ThreeModel (finiteRetainedCoreInclusion hL hδ f hf hdisj R) p w)) →
      letI := bufferedRetainedCoreChartedSpace hδ hδ1 f hf hdisj R
      ∀ (x : S) (v w : TangentSpace (𝓡∂ 3) x),
        g.inner (retainedCoreDomainMap f R U hRet (bufferedRetainedCoreHomeomorph hδ hδ1 f hf hdisj R x))
          (mfderiv (𝓡∂ 3) ThreeModel
            (retainedCoreDomainMap f R U hRet ∘ bufferedRetainedCoreHomeomorph hδ hδ1 f hf hdisj R) x v)
          (mfderiv (𝓡∂ 3) ThreeModel
            (retainedCoreDomainMap f R U hRet ∘ bufferedRetainedCoreHomeomorph hδ hδ1 f hf hdisj R) x w) =
        gRet.inner (finiteRetainedCoreInclusion hL hδ f hf hdisj R (bufferedRetainedCoreHomeomorph hδ hδ1 f hf hdisj R x))
          (mfderiv (𝓡∂ 3) ThreeModel
            (finiteRetainedCoreInclusion hL hδ f hf hdisj R ∘ bufferedRetainedCoreHomeomorph hδ hδ1 f hf hdisj R) x v)
          (mfderiv (𝓡∂ 3) ThreeModel
            (finiteRetainedCoreInclusion hL hδ f hf hdisj R ∘ bufferedRetainedCoreHomeomorph hδ hδ1 f hf hdisj R) x w) := by
  let : LocallyPathConnectedSpace M := originalModel_locallyPathConnected ThreeModel finrank_threeSpace_eq_three
  let : ChartedSpace ThreeSpace Q := finiteCapChartedSpace ThreeModel finrank_threeSpace_eq_three hL hδ f hf hdisj
  let : IsManifold ThreeModel ∞ Q := finiteCapQuotient_isManifold finrank_threeSpace_eq_three hL hδ f hf hdisj hs
  let : ChartedSpace EuclideanHalfSpaceProdModel (retainedCore f R) :=
    retainedCoreChartedSpace ThreeModel finrank_threeSpace_eq_three hδ f hf hdisj R
  intro g gRet hTensor
  let := bufferedRetainedCoreChartedSpace hδ hδ1 f hf hdisj R
  intro x v w
  let D := bufferedRetainedCoreDiffeomorph hδ hδ1 f hf hdisj R hs
  have hD : MDifferentiableAt (𝓡∂ 3) ((𝓡 2).prod (𝓡∂ 1)) D x := D.contMDiff.mdifferentiableAt (by simp)
  have hΨ := (retainedCoreDomainMap_isSmoothEmbedding ThreeModel finrank_threeSpace_eq_three
    hδ f hf hdisj hs R U hRet).contMDiff.mdifferentiableAt (by simp) (x := D x)
  have hΦ := (finiteRetainedCoreInclusion_isSmoothEmbedding ThreeModel finrank_threeSpace_eq_three
    hL hδ f hf hdisj hs R).contMDiff.mdifferentiableAt (by simp) (x := D x)
  have hLeft := inner_mfderiv_comp (𝓡∂ 3) ((𝓡 2).prod (𝓡∂ 1)) ThreeModel
    (fun p a b => g.inner p a b) (retainedCoreDomainMap f R U hRet) D x hΨ hD v w
  have hRight := inner_mfderiv_comp (𝓡∂ 3) ((𝓡 2).prod (𝓡∂ 1)) ThreeModel
    (fun p a b => gRet.inner p a b) (finiteRetainedCoreInclusion hL hδ f hf hdisj R) D x hΦ hD v w
  exact hLeft.trans ((hTensor (D x)
    (mfderiv (𝓡∂ 3) ((𝓡 2).prod (𝓡∂ 1)) D x v)
    (mfderiv (𝓡∂ 3) ((𝓡 2).prod (𝓡∂ 1)) D x w)).trans hRight.symm)

end DifferentialGeometry.RicciFlow.Surgery.Topology
