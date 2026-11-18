module

public import DifferentialGeometry.Topology.Manifold.ProductHalfSpaceBoundary
public import DifferentialGeometry.Geometry.Curvature.EmbeddingIsometry
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.StandardCap.FullMetricBoundaryCollar
import all Mathlib.Algebra.CharZero.Defs
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.GroupWithZero.Nat
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Order.GroupWithZero.Basic
import all Mathlib.Algebra.Order.GroupWithZero.Defs
import all Mathlib.Algebra.Order.Ring.Defs
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.Normed.Group.Constructions
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.RCLike.Lemmas
import all Mathlib.Data.FunLike.Basic
import all Mathlib.Data.Set.BooleanAlgebra
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
import all Mathlib.Order.Notation
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.MetricSpace.ProperSpace
public import DifferentialGeometry.Analysis.LinearAlgebra.FinrankFacts

@[expose] public section

open DifferentialGeometry.CheegerGromovCompactness

set_option autoImplicit false
noncomputable section
open Set Function TopologicalSpace Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Neck DifferentialGeometry.Geometry.Metric
  DifferentialGeometry.Topology.ThreeManifold.Surgery DifferentialGeometry.Topology.Manifold.Attachment
open DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology ENNReal
namespace DifferentialGeometry.RicciFlow.StandardCap
private local instance {B : ℝ} {hB : 0 < B} : ChartedSpace (EuclideanSpace ℝ (Fin 3)) (InsertionQuotient hB) :=
  radialCapAttachmentChartedSpace transitionEnd_pos hB
private local instance {B : ℝ} {hB : 0 < B} : IsManifold (𝓡 3) ∞ (InsertionQuotient hB) :=
  radialCapAttachment_isManifold transitionEnd_pos hB
abbrev SeamS2 := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

private theorem fullMetricSeam_curvature_of_restriction
    {Q₃ : Type*} [TopologicalSpace Q₃] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Q₃] [T2Space Q₃]
    [IsManifold (𝓡 3) ∞ Q₃] (oldOpen newOpen : Opens Q₃) [SigmaCompactSpace oldOpen]
    (hOpen : oldOpen ≤ newOpen)
    (oldMetric : SmoothRiemannianMetric (𝓡 3) oldOpen)
    (newMetric : SmoothRiemannianMetric (𝓡 3) newOpen)
    (hrestrict : newMetric.restrictOpenOfSubset hOpen = oldMetric) (q : oldOpen) :
    metricScalarAt oldMetric q = metricScalarAt newMetric (Opens.inclusion hOpen q) ∧
      leastCurvatureOperatorEigenvalueAt oldMetric q (metricAlgebraicCurvatureTensorAt oldMetric q) =
        leastCurvatureOperatorEigenvalueAt newMetric (Opens.inclusion hOpen q)
          (metricAlgebraicCurvatureTensorAt newMetric (Opens.inclusion hOpen q)) := by
  let inc : oldOpen → newOpen := Opens.inclusion hOpen
  have hi : Injective inc := fun _ _ he =>
    Subtype.ext (congrArg (fun p : newOpen => p.val) he)
  have hl : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ inc := by
    apply DifferentialGeometry.Topology.Manifold.isLocalDiffeomorph_of_injective_mfderiv _
      (contMDiff_inclusion (n := ∞) hOpen) _ rfl
    intro p
    rw [mfderiv_opens_incl]
    exact fun _ _ he => he
  have hm : ∀ (p : oldOpen) (v z : TangentSpace (𝓡 3) p),
      oldMetric.inner p v z = newMetric.inner (inc p)
        (mfderiv (𝓡 3) (𝓡 3) inc p v) (mfderiv (𝓡 3) (𝓡 3) inc p z) := by
    intro p v z
    dsimp only [inc]
    rw [mfderiv_opens_incl]
    exact (congrArg (fun metric : SmoothRiemannianMetric (𝓡 3) oldOpen =>
      metric.inner p v z) hrestrict).symm
  exact curvature_of_injective_local_isometry oldMetric newMetric inc hl hi hm q

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable [Fact (Module.finrank ℝ E = 3)] [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
variable [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M] [SigmaCompactSpace M]
variable {ι : Type*} [Finite ι] {precision : ι → ℝ}
variable (hδ : ∀ i, 0 < precision i) (f : ∀ i : ι, bufferedCylinder (precision i) → M)
variable (hf : ∀ i, _root_.Topology.IsOpenEmbedding (f i))
variable (hdisj : Pairwise (fun i j => Disjoint (range (f i)) (range (f j))))
variable (hs : ∀ i, IsLocalDiffeomorph CylinderModel I ∞ (f i))
local notation "SeamQ" => FiniteCapQuotient transitionEnd_pos hδ f (fun i => _root_.Topology.IsEmbedding.injective (_root_.Topology.IsOpenEmbedding.toIsEmbedding (hf i))) hdisj
variable (U : Opens M) (g : SmoothRiemannianMetric I U)
variable (R : Set (ConnectedComponents (cutCore f)))
variable (hRet : MapsTo (Subtype.val : cutCore f → M) (retainedCore f R) U)
variable (c : ℝ) (hc : 4 ≤ c)
local notation "SeamRet" => finiteCapRetained transitionEnd_pos hδ f hf hdisj R
local notation "SeamOld" => finiteRetainedInteriorOpens transitionEnd_pos hδ f hf hdisj R
local notation "SeamB" => {b : ι × Bool // cuttingSphereComponent hδ f hf hdisj b ∈ R}
variable (x₀ : ι → U) (order : ι → ℕ)
variable (d₀ : ∀ i, normalizedDatum g (x₀ i) (precision i) (order i))
variable (hOriginal : ∀ i, f i = neckAmbientMap U (d₀ i))
variable {k' : {b : ι × Bool // cuttingSphereComponent hδ f hf hdisj b ∈ R} → ℕ}
variable (hrec : ∀ b : {b : ι × Bool // cuttingSphereComponent hδ f hf hdisj b ∈ R}, (c * precision b.val.1)⁻¹ + 1 ≤ (precision b.val.1)⁻¹)
variable (d : ∀ b : {b : ι × Bool // cuttingSphereComponent hδ f hf hdisj b ∈ R}, normalizedDatum g
  ((d₀ b.val.1).offsetPoint (cuttingSign_sq b.val.2)) (c * precision b.val.1) (k' b))
variable (hmap : ∀ b : {b : ι × Bool // cuttingSphereComponent hδ f hf hdisj b ∈ R}, (d b).map = (d₀ b.val.1).recenteringMap (cuttingSign_sq b.val.2) (hrec b))
variable (hside : ∀ b : {b : ι × Bool // cuttingSphereComponent hδ f hf hdisj b ∈ R}, (d b).retainedSide = true)
variable {A D ε : ℝ} {hA : 0 < A} {m : ℕ}
variable (w : ∀ b : {b : ι × Bool // cuttingSphereComponent hδ f hf hdisj b ∈ R}, CanonicalStaticInsertionWitness (d b) A hA D m ε)

omit [SigmaCompactSpace M] in
theorem finiteFullPreparedMetric_restrict_retainedInterior :
    let : LocallyPathConnectedSpace M := originalModel_locallyPathConnected I Fact.out
    let : ChartedSpace (EuclideanSpace ℝ (Fin 3)) SeamQ := finiteCapChartedSpace I Fact.out transitionEnd_pos hδ f hf hdisj
    let : IsManifold (𝓡 3) ∞ SeamQ := finiteCapQuotient_isManifold Fact.out transitionEnd_pos hδ f hf hdisj hs
    let : T2Space SeamQ := finiteCapQuotient_t2Space transitionEnd_pos hδ f hf hdisj
    (finiteFullPreparedMetric I hδ f hf hdisj hs U g R hRet c hc x₀ order d₀ hOriginal hrec d hmap hside w).restrictOpenOfSubset inf_le_left =
      finiteOldMetric I Fact.out transitionEnd_pos hδ f hf hdisj hs U g R hRet := by
  let : LocallyPathConnectedSpace M := originalModel_locallyPathConnected I Fact.out
  let : ChartedSpace (EuclideanSpace ℝ (Fin 3)) SeamQ := finiteCapChartedSpace I Fact.out transitionEnd_pos hδ f hf hdisj
  let : IsManifold (𝓡 3) ∞ SeamQ := finiteCapQuotient_isManifold Fact.out transitionEnd_pos hδ f hf hdisj hs
  let : T2Space SeamQ := finiteCapQuotient_t2Space transitionEnd_pos hδ f hf hdisj
  apply SmoothRiemannianMetric.ext_inner
  intro q v z
  exact finiteGluedMetric_inner_old I hδ f hf hdisj hs U g R hRet
    (fun b => (c * precision b.1)⁻¹) (fun b => (preparedFullCapWidth_bounds c (precision b.1) hc (hδ b.1)).1)
    x₀ order d₀ hOriginal hrec d hmap hside w
    (fun b => (preparedFullCapWidth_bounds c (precision b.val.1) hc (hδ b.val.1)).2.le)
    (fun _ => le_rfl) q v z

theorem finiteFullPreparedMetric_curvature_retainedInterior :
    let : LocallyPathConnectedSpace M := originalModel_locallyPathConnected I Fact.out
    let : ChartedSpace (EuclideanSpace ℝ (Fin 3)) SeamQ := finiteCapChartedSpace I Fact.out transitionEnd_pos hδ f hf hdisj
    let : IsManifold (𝓡 3) ∞ SeamQ := finiteCapQuotient_isManifold Fact.out transitionEnd_pos hδ f hf hdisj hs
    let : T2Space SeamQ := finiteCapQuotient_t2Space transitionEnd_pos hδ f hf hdisj
    let gRet := finiteFullPreparedMetric I hδ f hf hdisj hs U g R hRet c hc x₀ order d₀ hOriginal hrec d hmap hside w
    let Ψ := finiteRetainedInteriorOriginalMap transitionEnd_pos hδ f hf hdisj U R hRet
    ∀ q : SeamOld,
      metricScalarAt gRet (Opens.inclusion inf_le_left q) = metricScalarAt g (Ψ q) ∧
        leastCurvatureOperatorEigenvalueAt gRet (Opens.inclusion inf_le_left q)
            (metricAlgebraicCurvatureTensorAt gRet (Opens.inclusion inf_le_left q)) =
          leastCurvatureOperatorEigenvalueAt g (Ψ q) (metricAlgebraicCurvatureTensorAt g (Ψ q)) := by
  let : LocallyPathConnectedSpace M := originalModel_locallyPathConnected I Fact.out
  let : ChartedSpace (EuclideanSpace ℝ (Fin 3)) SeamQ := finiteCapChartedSpace I Fact.out transitionEnd_pos hδ f hf hdisj
  let : IsManifold (𝓡 3) ∞ SeamQ := finiteCapQuotient_isManifold Fact.out transitionEnd_pos hδ f hf hdisj hs
  let : T2Space SeamQ := finiteCapQuotient_t2Space transitionEnd_pos hδ f hf hdisj
  let : SecondCountableTopology H := I.secondCountableTopology
  let : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact H M
  let F := finiteRetainedInteriorOriginalMap transitionEnd_pos hδ f hf hdisj U R hRet
  have hlocal := isLocalDiffeomorph_finiteRetainedInteriorOriginalMap transitionEnd_pos hδ f hf hdisj I Fact.out hs U R hRet
  have hi : _root_.Topology.IsOpenEmbedding F :=
    .of_continuous_injective_isOpenMap hlocal.contMDiff.continuous
      (injective_finiteRetainedInteriorOriginalMap transitionEnd_pos hδ f hf hdisj U R hRet) hlocal.isOpenMap
  let : SecondCountableTopology SeamOld := hi.isEmbedding.secondCountableTopology
  let : LocallyCompactSpace SeamOld := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin 3)) SeamOld
  let : SigmaCompactSpace SeamOld := inferInstance
  let old := finiteOldMetric I Fact.out transitionEnd_pos hδ f hf hdisj hs U g R hRet
  let gRet := finiteFullPreparedMetric I hδ f hf hdisj hs U g R hRet c hc x₀ order d₀ hOriginal hrec d hmap hside w
  let inc : SeamOld → SeamRet := Opens.inclusion inf_le_left
  dsimp only
  intro q
  have hglobal := fullMetricSeam_curvature_of_restriction SeamOld SeamRet inf_le_left old gRet
    (finiteFullPreparedMetric_restrict_retainedInterior I hδ f hf hdisj hs U g R hRet c hc
      x₀ order d₀ hOriginal hrec d hmap hside w) q
  have horiginal := curvature_of_injective_local_isometry old g F hlocal
    (injective_finiteRetainedInteriorOriginalMap transitionEnd_pos hδ f hf hdisj U R hRet)
    (finiteOldMetric_inner I Fact.out transitionEnd_pos hδ f hf hdisj hs U g R hRet) q
  exact ⟨hglobal.1.symm.trans horiginal.1, hglobal.2.symm.trans horiginal.2⟩

omit [SigmaCompactSpace M] in
theorem finiteFullPreparedMetric_collar_comparison (b : SeamB) :
    let : LocallyPathConnectedSpace M := originalModel_locallyPathConnected I Fact.out
    let : ChartedSpace (EuclideanSpace ℝ (Fin 3)) SeamQ := finiteCapChartedSpace I Fact.out transitionEnd_pos hδ f hf hdisj
    let : IsManifold (𝓡 3) ∞ SeamQ := finiteCapQuotient_isManifold Fact.out transitionEnd_pos hδ f hf hdisj hs
    let : ChartedSpace (EuclideanHalfSpace 1) (Ico (0 : ℝ) (c * precision b.val.1)⁻¹) :=
      halfClosedIntervalChartedSpace (inv_pos.mpr (d b).precision_pos)
    let gRet := finiteFullPreparedMetric I hδ f hf hdisj hs U g R hRet c hc x₀ order d₀ hOriginal hrec d hmap hside w
    let Φ := finiteRetainedCoreInclusion transitionEnd_pos hδ f hf hdisj R ∘ (finiteRetainedCollarCoreMap transitionEnd_pos hδ f hf hdisj R b (preparedFullCapWidth_bounds c (precision b.val.1) hc (hδ b.val.1)).2.le)
    let Ψ := retainedCoreDomainMap f R U hRet ∘ (finiteRetainedCollarCoreMap transitionEnd_pos hδ f hf hdisj R b (preparedFullCapWidth_bounds c (precision b.val.1) hc (hδ b.val.1)).2.le)
    (∀ (q : SeamS2 × Ico (0 : ℝ) (c * precision b.val.1)⁻¹) (v : TangentSpace ProductHalfSpaceBoundary.SphereHalfSpaceModel q),
      gRet.inner (Φ q) (mfderiv ProductHalfSpaceBoundary.SphereHalfSpaceModel (𝓡 3) Φ q v) (mfderiv ProductHalfSpaceBoundary.SphereHalfSpaceModel (𝓡 3) Φ q v) ≤
        g.inner (Ψ q) (mfderiv ProductHalfSpaceBoundary.SphereHalfSpaceModel I Ψ q v) (mfderiv ProductHalfSpaceBoundary.SphereHalfSpaceModel I Ψ q v)) ∧
    (∀ (q : SeamS2 × Ico (0 : ℝ) (c * precision b.val.1)⁻¹) (v : TangentSpace ProductHalfSpaceBoundary.SphereHalfSpaceModel q),
      g.inner (Ψ q) (mfderiv ProductHalfSpaceBoundary.SphereHalfSpaceModel I Ψ q v) (mfderiv ProductHalfSpaceBoundary.SphereHalfSpaceModel I Ψ q v) ≤
        gRet.inner (Φ q) (mfderiv ProductHalfSpaceBoundary.SphereHalfSpaceModel (𝓡 3) Φ q v) (mfderiv ProductHalfSpaceBoundary.SphereHalfSpaceModel (𝓡 3) Φ q v)) := by
  let : LocallyPathConnectedSpace M := originalModel_locallyPathConnected I Fact.out
  let : ChartedSpace (EuclideanSpace ℝ (Fin 3)) SeamQ := finiteCapChartedSpace I Fact.out transitionEnd_pos hδ f hf hdisj
  let : IsManifold (𝓡 3) ∞ SeamQ := finiteCapQuotient_isManifold Fact.out transitionEnd_pos hδ f hf hdisj hs
  dsimp only
  have h := finiteFullPreparedMetric_closed_collar I hδ f hf hdisj hs U g R hRet c hc
    x₀ order d₀ hOriginal hrec d hmap hside w b
  exact ⟨fun q v => (h q v v).le, fun q v => (h q v v).ge⟩

end DifferentialGeometry.RicciFlow.StandardCap
