module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.EventData
public import DifferentialGeometry.Topology.ThreeManifold.Surgery.WorldBridges
public import DifferentialGeometry.Topology.Manifold.ProductHalfSpaceBoundary
public import DifferentialGeometry.Geometry.Curvature.EmbeddingIsometry
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.StandardCap.FullMetricBoundaryCollar
public import DifferentialGeometry.Analysis.LinearAlgebra.FinrankIdentities
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.StandardCap.PreparedMetricCurvature
public import DifferentialGeometry.Topology.ThreeManifold.Surgery.FiniteCap.FiniteCapExhaustiveness
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Analysis.Normed.Group.Constructions
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.RCLike.Lemmas
import all Mathlib.Data.Set.BooleanAlgebra
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
import all Mathlib.Order.Notation
import all Mathlib.Topology.MetricSpace.ProperSpace
import all Mathlib.Algebra.CharZero.Defs
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.GroupWithZero.Nat
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Order.GroupWithZero.Basic
import all Mathlib.Algebra.Order.GroupWithZero.Defs
import all Mathlib.Algebra.Order.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Basic.Finite.Prod
import all Mathlib.Basic.FunLike.Equiv
import all Mathlib.Data.Set.Finite.Range
import all Mathlib.Data.Set.Image
import all Mathlib.Order.MinMax
import all Mathlib.Tactic.CancelDenoms.Core
import all Mathlib.Tactic.Linarith.Lemmas
import all Mathlib.Tactic.Linarith.Preprocessing
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Ineq
import all Mathlib.Tactic.NormNum.Inv
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Positivity.Core
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common

@[expose] public section

section


set_option autoImplicit false
noncomputable section
open Set Function TopologicalSpace Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Neck
  DifferentialGeometry.Topology.ThreeManifold.Surgery DifferentialGeometry.Topology.Manifold.Attachment
open DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology ENNReal
namespace DifferentialGeometry.RicciFlow.Surgery.Topology
private local instance {B : ℝ} {hB : 0 < B} : ChartedSpace (EuclideanSpace ℝ (Fin 3)) (StandardCap.InsertionQuotient hB) :=
  radialCapAttachmentChartedSpace transitionEnd_pos hB
private local instance {B : ℝ} {hB : 0 < B} : IsManifold (𝓡 3) ∞ (StandardCap.InsertionQuotient hB) :=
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
variable (w : ∀ b : {b : ι × Bool // cuttingSphereComponent hδ f hf hdisj b ∈ R}, StandardCap.CanonicalStaticInsertionWitness (d b) A hA D m ε)

omit [SigmaCompactSpace M] in
theorem finiteFullPreparedMetric_restrict_retainedInterior :
    let : LocallyPathConnectedSpace M := originalModel_locallyPathConnected I Fact.out
    let : ChartedSpace (EuclideanSpace ℝ (Fin 3)) SeamQ := finiteCapChartedSpace I Fact.out transitionEnd_pos hδ f hf hdisj
    let : IsManifold (𝓡 3) ∞ SeamQ := finiteCapQuotient_isManifold Fact.out transitionEnd_pos hδ f hf hdisj hs
    let : T2Space SeamQ := finiteCapQuotient_t2Space transitionEnd_pos hδ f hf hdisj
    (StandardCap.finiteFullPreparedMetric I hδ f hf hdisj hs U g R hRet c hc x₀ order d₀ hOriginal hrec d hmap hside w).restrictOpenOfSubset inf_le_left =
      StandardCap.finiteOldMetric I Fact.out transitionEnd_pos hδ f hf hdisj hs U g R hRet := by
  let : LocallyPathConnectedSpace M := originalModel_locallyPathConnected I Fact.out
  let : ChartedSpace (EuclideanSpace ℝ (Fin 3)) SeamQ := finiteCapChartedSpace I Fact.out transitionEnd_pos hδ f hf hdisj
  let : IsManifold (𝓡 3) ∞ SeamQ := finiteCapQuotient_isManifold Fact.out transitionEnd_pos hδ f hf hdisj hs
  let : T2Space SeamQ := finiteCapQuotient_t2Space transitionEnd_pos hδ f hf hdisj
  apply SmoothRiemannianMetric.ext_inner
  intro q v z
  exact StandardCap.finiteGluedMetric_inner_old I hδ f hf hdisj hs U g R hRet
    (fun b => (c * precision b.1)⁻¹) (fun b => (preparedFullCapWidth_bounds c (precision b.1) hc (hδ b.1)).1)
    x₀ order d₀ hOriginal hrec d hmap hside w
    (fun b => (preparedFullCapWidth_bounds c (precision b.val.1) hc (hδ b.val.1)).2.le)
    (fun _ => le_rfl) q v z

theorem finiteFullPreparedMetric_curvature_retainedInterior :
    let : LocallyPathConnectedSpace M := originalModel_locallyPathConnected I Fact.out
    let : ChartedSpace (EuclideanSpace ℝ (Fin 3)) SeamQ := finiteCapChartedSpace I Fact.out transitionEnd_pos hδ f hf hdisj
    let : IsManifold (𝓡 3) ∞ SeamQ := finiteCapQuotient_isManifold Fact.out transitionEnd_pos hδ f hf hdisj hs
    let : T2Space SeamQ := finiteCapQuotient_t2Space transitionEnd_pos hδ f hf hdisj
    let gRet := StandardCap.finiteFullPreparedMetric I hδ f hf hdisj hs U g R hRet c hc x₀ order d₀ hOriginal hrec d hmap hside w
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
  let old := StandardCap.finiteOldMetric I Fact.out transitionEnd_pos hδ f hf hdisj hs U g R hRet
  let gRet := StandardCap.finiteFullPreparedMetric I hδ f hf hdisj hs U g R hRet c hc x₀ order d₀ hOriginal hrec d hmap hside w
  let inc : SeamOld → SeamRet := Opens.inclusion inf_le_left
  dsimp only
  intro q
  have hglobal := fullMetricSeam_curvature_of_restriction SeamOld SeamRet inf_le_left old gRet
    (finiteFullPreparedMetric_restrict_retainedInterior I hδ f hf hdisj hs U g R hRet c hc
      x₀ order d₀ hOriginal hrec d hmap hside w) q
  have horiginal := curvature_of_injective_local_isometry old g F hlocal
    (injective_finiteRetainedInteriorOriginalMap transitionEnd_pos hδ f hf hdisj U R hRet)
    (StandardCap.finiteOldMetric_inner I Fact.out transitionEnd_pos hδ f hf hdisj hs U g R hRet) q
  exact ⟨hglobal.1.symm.trans horiginal.1, hglobal.2.symm.trans horiginal.2⟩

omit [SigmaCompactSpace M] in
theorem finiteFullPreparedMetric_collar_comparison (b : SeamB) :
    let : LocallyPathConnectedSpace M := originalModel_locallyPathConnected I Fact.out
    let : ChartedSpace (EuclideanSpace ℝ (Fin 3)) SeamQ := finiteCapChartedSpace I Fact.out transitionEnd_pos hδ f hf hdisj
    let : IsManifold (𝓡 3) ∞ SeamQ := finiteCapQuotient_isManifold Fact.out transitionEnd_pos hδ f hf hdisj hs
    let : ChartedSpace (EuclideanHalfSpace 1) (Ico (0 : ℝ) (c * precision b.val.1)⁻¹) :=
      halfClosedIntervalChartedSpace (inv_pos.mpr (d b).precision_pos)
    let gRet := StandardCap.finiteFullPreparedMetric I hδ f hf hdisj hs U g R hRet c hc x₀ order d₀ hOriginal hrec d hmap hside w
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
  have h := StandardCap.finiteFullPreparedMetric_closed_collar I hδ f hf hdisj hs U g R hRet c hc
    x₀ order d₀ hOriginal hrec d hmap hside w b
  exact ⟨fun q v => (h q v v).le, fun q v => (h q v v).ge⟩

end DifferentialGeometry.RicciFlow.Surgery.Topology
end
end

section

set_option autoImplicit false
noncomputable section
open Set Function TopologicalSpace Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Neck
  DifferentialGeometry.Topology.ThreeManifold.Surgery
  DifferentialGeometry.Topology.Manifold.Attachment
open DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff
namespace DifferentialGeometry.RicciFlow.Surgery.Topology
abbrev _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.MetricCutCapScalarBound.E3 := EuclideanSpace ℝ (Fin 3)
private local instance {B : ℝ} {hB : 0 < B} : ChartedSpace DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.MetricCutCapScalarBound.E3 (StandardCap.InsertionQuotient hB) :=
  radialCapAttachmentChartedSpace transitionEnd_pos hB
private local instance {B : ℝ} {hB : 0 < B} : IsManifold (𝓡 3) ∞ (StandardCap.InsertionQuotient hB) :=
  radialCapAttachment_isManifold transitionEnd_pos hB
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable [Fact (Module.finrank ℝ E = 3)] [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  [I.Boundaryless]
variable [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [SigmaCompactSpace M]
variable {ι : Type*} [Finite ι] {precision : ι → ℝ}
variable (hδ : ∀ i, 0 < precision i) (f : ∀ i : ι, bufferedCylinder (precision i) → M)
variable (hf : ∀ i, _root_.Topology.IsOpenEmbedding (f i))
variable (hdisj : Pairwise (fun i j => Disjoint (range (f i)) (range (f j))))
variable (hs : ∀ i, IsLocalDiffeomorph CylinderModel I ∞ (f i))
local notation "Q" => FiniteCapQuotient transitionEnd_pos hδ f (fun i =>
  _root_.Topology.IsEmbedding.injective (_root_.Topology.IsOpenEmbedding.toIsEmbedding (hf i)))
  hdisj
variable (U : Opens M) (g : SmoothRiemannianMetric I U)
variable (R : Set (ConnectedComponents (cutCore f)))
variable (hRet : MapsTo (Subtype.val : cutCore f → M) (retainedCore f R) U)
variable (c : ℝ) (hc : 4 ≤ c)
local notation "Ret" => finiteCapRetained transitionEnd_pos hδ f hf hdisj R
local notation "Old" => finiteRetainedInteriorOpens transitionEnd_pos hδ f hf hdisj R
local notation "Boundary" => {b : ι × Bool // cuttingSphereComponent hδ f hf hdisj b ∈ R}
variable (x₀ : ι → U) (order : ι → ℕ)
variable (d₀ : ∀ i, normalizedDatum g (x₀ i) (precision i) (order i))
variable (hOriginal : ∀ i, f i = neckAmbientMap U (d₀ i))
variable {k' : {b : ι × Bool // cuttingSphereComponent hδ f hf hdisj b ∈ R} → ℕ}
variable (hrec : ∀ b : {b : ι × Bool // cuttingSphereComponent hδ f hf hdisj b ∈ R}, (c * precision
  b.val.1)⁻¹ + 1 ≤ (precision b.val.1)⁻¹)
variable (d : ∀ b : {b : ι × Bool // cuttingSphereComponent hδ f hf hdisj b ∈ R}, normalizedDatum g
  ((d₀ b.val.1).offsetPoint (cuttingSign_sq b.val.2)) (c * precision b.val.1) (k' b))
variable (hmap : ∀ b : {b : ι × Bool // cuttingSphereComponent hδ f hf hdisj b ∈ R}, (d b).map =
  (d₀ b.val.1).recenteringMap (cuttingSign_sq b.val.2) (hrec b))
variable (hside : ∀ b : {b : ι × Bool // cuttingSphereComponent hδ f hf hdisj b ∈ R}, (d
  b).retainedSide = true)
variable {A D ε : ℝ} {hA : 0 < A} {m : ℕ}
variable (w : ∀ b : {b : ι × Bool // cuttingSphereComponent hδ f hf hdisj b ∈ R},
  StandardCap.CanonicalStaticInsertionWitness (d b) A hA D m ε)

theorem finiteFullPreparedMetric_scalar_le_of_retained_bound {C : ℕ → ℝ}
    (hw : ∀ b : Boundary, DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.StandardCap.StaticInsertionAdditionalProperties C (w b))
    (K : ℝ) (hin : ∀ p : retainedCore f R,
      metricScalarAt g (retainedCoreDomainMap f R U hRet p) ≤ K) :
    let : LocallyPathConnectedSpace M := originalModel_locallyPathConnected I Fact.out
    let : ChartedSpace DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.MetricCutCapScalarBound.E3 Q :=
      finiteCapChartedSpace I Fact.out transitionEnd_pos hδ f hf hdisj
    let : IsManifold (𝓡 3) ∞ Q :=
      finiteCapQuotient_isManifold Fact.out transitionEnd_pos hδ f hf hdisj hs
    let : T2Space Q := finiteCapQuotient_t2Space transitionEnd_pos hδ f hf hdisj
    let gRet := StandardCap.finiteFullPreparedMetric I hδ f hf hdisj hs U g R hRet c hc
      x₀ order d₀ hOriginal hrec d hmap hside w
    ∀ q : Ret, metricScalarAt gRet q ≤
      max K (sSup (range (fun b : Boundary =>
        C 0 * metricScalarAt g ((d₀ b.val.1).offsetPoint (cuttingSign_sq b.val.2))))) := by
  let : LocallyPathConnectedSpace M := originalModel_locallyPathConnected I Fact.out
  let : ChartedSpace DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.MetricCutCapScalarBound.E3 Q :=
    finiteCapChartedSpace I Fact.out transitionEnd_pos hδ f hf hdisj
  let : IsManifold (𝓡 3) ∞ Q :=
    finiteCapQuotient_isManifold Fact.out transitionEnd_pos hδ f hf hdisj hs
  let : T2Space Q := finiteCapQuotient_t2Space transitionEnd_pos hδ f hf hdisj
  dsimp only
  intro q
  by_cases hold : q.val ∈ finiteCoreInterior transitionEnd_pos hδ f
      (fun i => (hf i).injective) hdisj
  · let p : Old := ⟨q.val, q.property, hold⟩
    have hscalar := (finiteFullPreparedMetric_curvature_retainedInterior I hδ f hf hdisj hs
      U g R hRet c hc x₀ order d₀ hOriginal hrec d hmap hside w p).1
    change metricScalarAt _ q = _ at hscalar
    rw [hscalar]
    let x := (finiteCoreInteriorHomeomorph transitionEnd_pos hδ f hf hdisj).symm
      (Opens.inclusion inf_le_right p)
    have hxR : (⟨x.val, interior_subset x.property⟩ : cutCore f) ∈ retainedCore f R := by
      change finiteCapComponentLabel transitionEnd_pos hδ f hf hdisj
        (finiteCoreInteriorMap transitionEnd_pos hδ f (fun i => (hf i).injective) hdisj x) ∈ R
      rw [finiteRetainedInterior_original_point]
      exact p.property.1
    exact (hin ⟨⟨x.val, interior_subset x.property⟩, hxR⟩).trans (le_max_left _ _)
  · have hcap : q.val ∈ range (finiteCapInclusion transitionEnd_pos hδ f
        (fun i => (hf i).injective) hdisj) := by
      rw [← finiteCap_compl_interior_core transitionEnd_pos hδ f hf hdisj,
        finiteCoreInclusion_interior_range transitionEnd_pos hδ f hf hdisj]
      exact hold
    obtain ⟨⟨b, x⟩, hx⟩ := hcap
    have hb : cuttingSphereComponent hδ f hf hdisj b ∈ R := by
      have hq := q.property
      rw [← hx] at hq
      exact hq
    let b' : Boundary := ⟨b, hb⟩
    have hplaced : finiteFullWitnessMap I Fact.out transitionEnd_pos hδ f hf hdisj hs R c hc b'
        ((w b').data.capMap x) = q := by
      rw [(w b').properties.capMap_eq, (w b').properties.capInclusion_eq]
      apply Subtype.ext
      exact (congrArg (fun p : finiteCapRestrictedNeighborhood transitionEnd_pos hδ f hf hdisj
          b ((c * precision b.1)⁻¹) => p.val)
        (finiteCapFullInsertionDiffeomorph_symm_cap I Fact.out transitionEnd_pos hδ f hf hdisj
          hs b (preparedFullCapWidth_bounds c (precision b.1) hc (hδ b.1)).2.le
          (preparedFullCapWidth_bounds c (precision b.1) hc (hδ b.1)).1 x)).trans hx
    have hscalar := (StandardCap.finiteFullPreparedMetric_witness_scalar I hδ f hf hdisj hs U g R hRet
      c hc x₀ order d₀ hOriginal hrec d hmap hside w hw b').2
      ((w b').data.capMap x) ⟨x, rfl⟩
    rw [hplaced] at hscalar
    apply hscalar.trans
    have hsup : C 0 * metricScalarAt g
        ((d₀ b'.val.1).offsetPoint (cuttingSign_sq b'.val.2)) ≤
        sSup (range (fun b : Boundary => C 0 * metricScalarAt g
          ((d₀ b.val.1).offsetPoint (cuttingSign_sq b.val.2)))) :=
      le_csSup (Set.finite_range _).bddAbove ⟨b', rfl⟩
    exact hsup.trans (le_max_right _ _)

theorem finiteFullPreparedMetric_scalar_le_of_neck_scale_bound {C : ℕ → ℝ}
    (hw : ∀ b : Boundary, DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.StandardCap.StaticInsertionAdditionalProperties C (w b))
    (hC : 0 ≤ C 0)
    (hratio : ∀ b : Boundary,
      |metricScalarAt g ((d₀ b.val.1).offsetPoint (cuttingSign_sq b.val.2)) /
        metricScalarAt g (x₀ b.val.1) - 1| ≤ c * precision b.val.1)
    (K Qmax : ℝ) (hQmax : 0 ≤ Qmax)
    (hin : ∀ p : retainedCore f R,
      metricScalarAt g (retainedCoreDomainMap f R U hRet p) ≤ K)
    (hscale : ∀ b : Boundary, metricScalarAt g (x₀ b.val.1) ≤ Qmax) :
    let : LocallyPathConnectedSpace M := originalModel_locallyPathConnected I Fact.out
    let : ChartedSpace DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.MetricCutCapScalarBound.E3 Q :=
      finiteCapChartedSpace I Fact.out transitionEnd_pos hδ f hf hdisj
    let : IsManifold (𝓡 3) ∞ Q :=
      finiteCapQuotient_isManifold Fact.out transitionEnd_pos hδ f hf hdisj hs
    let : T2Space Q := finiteCapQuotient_t2Space transitionEnd_pos hδ f hf hdisj
    let gRet := StandardCap.finiteFullPreparedMetric I hδ f hf hdisj hs U g R hRet c hc
      x₀ order d₀ hOriginal hrec d hmap hside w
    ∀ q : Ret, metricScalarAt gRet q ≤ max K (2 * C 0 * Qmax) := by
  let : LocallyPathConnectedSpace M := originalModel_locallyPathConnected I Fact.out
  let : ChartedSpace DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.MetricCutCapScalarBound.E3 Q :=
    finiteCapChartedSpace I Fact.out transitionEnd_pos hδ f hf hdisj
  let : IsManifold (𝓡 3) ∞ Q :=
    finiteCapQuotient_isManifold Fact.out transitionEnd_pos hδ f hf hdisj hs
  let : T2Space Q := finiteCapQuotient_t2Space transitionEnd_pos hδ f hf hdisj
  dsimp only
  intro q
  apply (finiteFullPreparedMetric_scalar_le_of_retained_bound I hδ f hf hdisj hs
    U g R hRet c hc x₀ order d₀ hOriginal hrec d hmap hside w hw K hin q).trans
  apply max_le_max_left
  rcases isEmpty_or_nonempty Boundary with hempty | hnonempty
  · let _ := hempty
    simp only [Set.range_eq_empty, Real.sSup_empty]
    positivity
  · apply csSup_le (Set.range_nonempty _)
    rintro z ⟨b, rfl⟩
    have hQ : 0 < metricScalarAt g (x₀ b.val.1) := (d₀ b.val.1).scalar_pos
    have hsmall : c * precision b.val.1 < 1 := (d b).precision_lt_one
    have hupper : metricScalarAt g ((d₀ b.val.1).offsetPoint (cuttingSign_sq b.val.2)) /
        metricScalarAt g (x₀ b.val.1) ≤ 2 := by
      have hb := (abs_le.mp (hratio b)).2
      linarith
    have hoffset : metricScalarAt g ((d₀ b.val.1).offsetPoint (cuttingSign_sq b.val.2)) ≤
        2 * Qmax :=
      ((div_le_iff₀ hQ).mp hupper).trans (mul_le_mul_of_nonneg_left (hscale b) (by norm_num))
    calc
      C 0 * metricScalarAt g ((d₀ b.val.1).offsetPoint (cuttingSign_sq b.val.2)) ≤
          C 0 * (2 * Qmax) := mul_le_mul_of_nonneg_left hoffset hC
      _ = 2 * C 0 * Qmax := by ring

end DifferentialGeometry.RicciFlow.Surgery.Topology
end
end


set_option autoImplicit false
noncomputable section
open Set Function TopologicalSpace Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Neck
  DifferentialGeometry.Topology.ThreeManifold.Surgery
  DifferentialGeometry.Topology.Manifold.Attachment
open DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff
namespace DifferentialGeometry.RicciFlow.Surgery.Topology

open DifferentialGeometry.RicciFlow.Surgery.StandardCap
abbrev MetricCutCapScalarBound.E3 := EuclideanSpace ℝ (Fin 3)
private local instance {B : ℝ} {hB : 0 < B} : ChartedSpace MetricCutCapScalarBound.E3 (InsertionQuotient hB) :=
  radialCapAttachmentChartedSpace transitionEnd_pos hB
private local instance {B : ℝ} {hB : 0 < B} : IsManifold (𝓡 3) ∞ (InsertionQuotient hB) :=
  radialCapAttachment_isManifold transitionEnd_pos hB
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable [Fact (Module.finrank ℝ E = 3)] [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  [I.Boundaryless]
variable [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [SigmaCompactSpace M]
variable {ι : Type*} [Finite ι] {precision : ι → ℝ}
variable (hδ : ∀ i, 0 < precision i) (f : ∀ i : ι, bufferedCylinder (precision i) → M)
variable (hf : ∀ i, _root_.Topology.IsOpenEmbedding (f i))
variable (hdisj : Pairwise (fun i j => Disjoint (range (f i)) (range (f j))))
variable (hs : ∀ i, IsLocalDiffeomorph DifferentialGeometry.Geometry.Neck.CylinderModel I ∞ (f i))
local notation "Q" => FiniteCapQuotient transitionEnd_pos hδ f (fun i =>
  _root_.Topology.IsEmbedding.injective (_root_.Topology.IsOpenEmbedding.toIsEmbedding (hf i)))
  hdisj
variable (U : Opens M) (g : SmoothRiemannianMetric I U)
variable (R : Set (ConnectedComponents (cutCore f)))
variable (hRet : MapsTo (Subtype.val : cutCore f → M) (retainedCore f R) U)
variable (c : ℝ) (hc : 4 ≤ c)
local notation "Ret" => finiteCapRetained transitionEnd_pos hδ f hf hdisj R
local notation "Boundary" => {b : ι × Bool // cuttingSphereComponent hδ f hf hdisj b ∈ R}
variable (x₀ : ι → U) (order : ι → ℕ)
variable (d₀ : ∀ i, normalizedDatum g (x₀ i) (precision i) (order i))
variable (hOriginal : ∀ i, f i = neckAmbientMap U (d₀ i))
variable {k' : {b : ι × Bool // cuttingSphereComponent hδ f hf hdisj b ∈ R} → ℕ}
variable (hrec : ∀ b : {b : ι × Bool // cuttingSphereComponent hδ f hf hdisj b ∈ R}, (c * precision
  b.val.1)⁻¹ + 1 ≤ (precision b.val.1)⁻¹)
variable (d : ∀ b : {b : ι × Bool // cuttingSphereComponent hδ f hf hdisj b ∈ R}, normalizedDatum g
  ((d₀ b.val.1).offsetPoint (cuttingSign_sq b.val.2)) (c * precision b.val.1) (k' b))
variable (hmap : ∀ b : {b : ι × Bool // cuttingSphereComponent hδ f hf hdisj b ∈ R}, (d b).map =
  (d₀ b.val.1).recenteringMap (cuttingSign_sq b.val.2) (hrec b))
variable (hside : ∀ b : {b : ι × Bool // cuttingSphereComponent hδ f hf hdisj b ∈ R}, (d
  b).retainedSide = true)
variable {A D ε : ℝ} {hA : 0 < A} {m : ℕ}
variable (w : ∀ b : {b : ι × Bool // cuttingSphereComponent hδ f hf hdisj b ∈ R},
  CanonicalStaticInsertionWitness (d b) A hA D m ε)

theorem _root_.DifferentialGeometry.RicciFlow.EventData.MetricCutCapEvent.scalar_le_of_finiteFullPreparedMetric
    {C : ℕ → ℝ} (hw : ∀ b : Boundary, DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.StandardCap.StaticInsertionAdditionalProperties C (w b))
    (hC : 0 ≤ C 0)
    (hratio : ∀ b : Boundary,
      |metricScalarAt g ((d₀ b.val.1).offsetPoint (cuttingSign_sq b.val.2)) /
        metricScalarAt g (x₀ b.val.1) - 1| ≤ c * precision b.val.1)
    (K Qmax : ℝ) (hQmax : 0 ≤ Qmax)
    (hin : ∀ p : retainedCore f R,
      metricScalarAt g (retainedCoreDomainMap f R U hRet p) ≤ K)
    (hscale : ∀ b : Boundary, metricScalarAt g (x₀ b.val.1) ≤ Qmax) :
    let : LocallyPathConnectedSpace M := originalModel_locallyPathConnected I Fact.out
    let : ChartedSpace MetricCutCapScalarBound.E3 Q :=
      finiteCapChartedSpace I Fact.out transitionEnd_pos hδ f hf hdisj
    let : IsManifold (𝓡 3) ∞ Q :=
      finiteCapQuotient_isManifold Fact.out transitionEnd_pos hδ f hf hdisj hs
    let : T2Space Q := finiteCapQuotient_t2Space transitionEnd_pos hδ f hf hdisj
    ∀ [CompactSpace Ret] (oRet : SmoothOrientation (𝓡 3) Ret)
      {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage} {a s : ℝ}
      (event : EventData.MetricCutCapEvent P
        (DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.ofSmoothOrientation Ret oRet) a s),
      event.outputMetric = finiteFullPreparedMetric I hδ f hf hdisj hs U g R hRet c hc
        x₀ order d₀ hOriginal hrec d hmap hside w →
      ∀ q : Ret, metricScalarAt event.outputMetric q ≤ max K (2 * C 0 * Qmax) := by
  let : LocallyPathConnectedSpace M := originalModel_locallyPathConnected I Fact.out
  let : ChartedSpace MetricCutCapScalarBound.E3 Q :=
    finiteCapChartedSpace I Fact.out transitionEnd_pos hδ f hf hdisj
  let : IsManifold (𝓡 3) ∞ Q :=
    finiteCapQuotient_isManifold Fact.out transitionEnd_pos hδ f hf hdisj hs
  let : T2Space Q := finiteCapQuotient_t2Space transitionEnd_pos hδ f hf hdisj
  dsimp only
  intro hcompact oRet P a s event hout q
  rw [hout]
  exact finiteFullPreparedMetric_scalar_le_of_neck_scale_bound I hδ f hf hdisj hs U g R hRet
    c hc x₀ order d₀ hOriginal hrec d hmap hside w hw hC hratio K Qmax hQmax hin hscale q

end DifferentialGeometry.RicciFlow.Surgery.Topology
