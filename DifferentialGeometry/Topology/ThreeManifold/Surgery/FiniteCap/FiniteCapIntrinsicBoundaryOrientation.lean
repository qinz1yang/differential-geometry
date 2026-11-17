module

public import DifferentialGeometry.Geometry.Boundary.Model.NonemptyBoundaryH
public import DifferentialGeometry.Topology.Manifold.ClosedBallInducedBoundaryOrientation
public import DifferentialGeometry.Topology.ThreeManifold.Surgery.FiniteCap.NativeCoreInducedBoundaryOrientation
public import DifferentialGeometry.Topology.ThreeManifold.Surgery.FiniteCap.SelectedInclusionOrientation
import all DifferentialGeometry.Topology.Manifold.Attachment.RadialCollarOrientation
import all DifferentialGeometry.Topology.ThreeManifold.Surgery.FiniteCap.CuttingCollarOrientation
import all DifferentialGeometry.Topology.ThreeManifold.Surgery.FiniteCap.NativeCoreBoundaryOrientation
import all DifferentialGeometry.Topology.ThreeManifold.Surgery.FiniteCap.NativeCoreInducedBoundaryOrientation
import all DifferentialGeometry.Topology.ThreeManifold.Surgery.FiniteCap.SelectedInclusionOrientation
import all Mathlib.Algebra.Group.Action.Pi
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Module.Prod
import all Mathlib.Algebra.Notation.Prod
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Analysis.Normed.Group.Constructions
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.RCLike.Lemmas
import all Mathlib.Data.FunLike.Basic
import all Mathlib.Data.FunLike.Equiv
import all Mathlib.Data.Set.BooleanAlgebra
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
import all Mathlib.LinearAlgebra.Ray
import all Mathlib.Order.Notation
import all Mathlib.RingTheory.Finiteness.Prod
import all Mathlib.RingTheory.Flat.TorsionFree
import all Mathlib.RingTheory.SimpleRing.Basic
import all Mathlib.RingTheory.SimpleRing.Principal
public import DifferentialGeometry.Analysis.LinearAlgebra.FinrankFacts

@[expose] public section

noncomputable section
open Set Function Module TopologicalSpace Manifold
open DifferentialGeometry.Integral.DivergenceTheorem.WithBoundary
open DifferentialGeometry.Geometry.Neck DifferentialGeometry.Topology.Manifold DifferentialGeometry.Topology.Manifold.Attachment
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Topology.ThreeManifold.Surgery
abbrev FiniteCapIntrinsicBoundaryOrientation.E3 := EuclideanSpace ℝ (Fin 3)
abbrev FiniteCapIntrinsicBoundaryOrientation.Ball (L : ℝ) := {x : FiniteCapIntrinsicBoundaryOrientation.E3 // ‖x‖ ≤ L}
abbrev FiniteCapIntrinsicBoundaryOrientation.E2 := EuclideanSpace ℝ (Fin 2)
abbrev FiniteCapIntrinsicBoundaryOrientation.ER := FiniteCapIntrinsicBoundaryOrientation.E2 × EuclideanSpace ℝ (Fin 1)
abbrev FiniteCapIntrinsicBoundaryOrientation.halfSpaceProdModel := (𝓡 2).prod (𝓡∂ 1)
abbrev FiniteCapIntrinsicBoundaryOrientation.IH := ModelProd FiniteCapIntrinsicBoundaryOrientation.E2 (EuclideanHalfSpace 1)
abbrev FiniteCapIntrinsicBoundaryOrientation.S2 := Metric.sphere (0 : FiniteCapIntrinsicBoundaryOrientation.E3) 1
abbrev FiniteCapIntrinsicBoundaryOrientation.IC := (𝓡 2).prod 𝓘(ℝ)
local instance FiniteCapIntrinsicBoundaryOrientation.instHasSmoothBoundaryERIHIR : HasSmoothBoundary FiniteCapIntrinsicBoundaryOrientation.ER IH FiniteCapIntrinsicBoundaryOrientation.halfSpaceProdModel := productHalfSpaceBoundaryModel
private local instance : Nonempty (HasSmoothBoundary.boundaryH FiniteCapIntrinsicBoundaryOrientation.halfSpaceProdModel) := show Nonempty FiniteCapIntrinsicBoundaryOrientation.E2 from inferInstance
local instance FiniteCapIntrinsicBoundaryOrientation.instChartedSpaceE2BoundaryManifoldProdEuclideanSpaceRealFinOfNatNatModelProdEuclideanHalfSpaceIROfIsManifoldSomeENatTop {X : Type*} [TopologicalSpace X] [ChartedSpace FiniteCapIntrinsicBoundaryOrientation.IH X] [IsManifold FiniteCapIntrinsicBoundaryOrientation.halfSpaceProdModel ∞ X] :
    ChartedSpace FiniteCapIntrinsicBoundaryOrientation.E2 (BoundaryManifold FiniteCapIntrinsicBoundaryOrientation.halfSpaceProdModel X) := BoundaryManifold.chartedSpace (I := FiniteCapIntrinsicBoundaryOrientation.halfSpaceProdModel)
local instance FiniteCapIntrinsicBoundaryOrientation.instIsManifoldRealEuclideanSpaceFinOfNatNatModelWithCornersSelfSomeENatTopBoundaryManifoldProdModelProdEuclideanHalfSpaceIR {X : Type*} [TopologicalSpace X] [ChartedSpace FiniteCapIntrinsicBoundaryOrientation.IH X] [IsManifold FiniteCapIntrinsicBoundaryOrientation.halfSpaceProdModel ∞ X] :
    IsManifold (𝓡 2) ∞ (BoundaryManifold FiniteCapIntrinsicBoundaryOrientation.halfSpaceProdModel X) := BoundaryManifold.isManifold (I := FiniteCapIntrinsicBoundaryOrientation.halfSpaceProdModel)
local instance instChartedSpaceFiniteCapIntrinsicBoundaryOrientation {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X] :
    ChartedSpace FiniteCapIntrinsicBoundaryOrientation.E2 (BoundaryManifold (𝓡∂ 3) X) := BoundaryManifold.chartedSpace (I := 𝓡∂ 3)
local instance instIsManifoldFiniteCapIntrinsicBoundaryOrientation {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X] :
    IsManifold (𝓡 2) ∞ (BoundaryManifold (𝓡∂ 3) X) := BoundaryManifold.isManifold (I := 𝓡∂ 3)

def FiniteCapIntrinsicBoundaryOrientation.b2 : Basis (Fin 2) ℝ FiniteCapIntrinsicBoundaryOrientation.E2 := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
def FiniteCapIntrinsicBoundaryOrientation.i2 : Fin 2 ≃ Fin (Module.finrank ℝ FiniteCapIntrinsicBoundaryOrientation.E2) := finCongr (by simp)
def FiniteCapIntrinsicBoundaryOrientation.i3 : Fin 3 ≃ Fin (Module.finrank ℝ FiniteCapIntrinsicBoundaryOrientation.E3) := finCongr (by simp)
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
variable [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
variable {ι : Type*} [Finite ι] {precision : ι → ℝ} {L : ℝ}
variable (hdim : Module.finrank ℝ E = 3) (hL : 0 < L) (hδ : ∀ i, 0 < precision i)
variable (f : ∀ i : ι, bufferedCylinder (precision i) → M)
variable (hf : ∀ i, _root_.Topology.IsOpenEmbedding (f i))
variable (hdisj : Pairwise (fun i j => Disjoint (range (f i)) (range (f j))))
variable (hs : ∀ i, IsLocalDiffeomorph FiniteCapIntrinsicBoundaryOrientation.IC I ∞ (f i))
local notation "OrientedQ" => FiniteCapQuotient hL hδ f (fun i => _root_.Topology.IsEmbedding.injective (_root_.Topology.IsOpenEmbedding.toIsEmbedding (hf i))) hdisj

theorem exists_finiteCapSelectedSmoothOrientations_with_intrinsic_boundary
    (R : Set (ConnectedComponents (cutCore f))) (o : SmoothOrientation I M) :
    let : LocallyPathConnectedSpace M := originalModel_locallyPathConnected I hdim
    letI := closedBallChartedSpace hL
    letI := closedBall_isManifold hL
    let : ChartedSpace FiniteCapIntrinsicBoundaryOrientation.IH (cutCore f) := cutCoreBoundaryChartedSpace I hdim hδ f hf hdisj
    let : IsManifold FiniteCapIntrinsicBoundaryOrientation.halfSpaceProdModel ∞ (cutCore f) := cutCore_isManifold I hdim hδ f hf hdisj hs
    let : ChartedSpace FiniteCapIntrinsicBoundaryOrientation.IH (retainedCore f R) := retainedCoreChartedSpace I hdim hδ f hf hdisj R
    let : IsManifold FiniteCapIntrinsicBoundaryOrientation.halfSpaceProdModel ∞ (retainedCore f R) := retainedCore_isManifold I hdim hδ f hf hdisj R hs
    let : ChartedSpace FiniteCapIntrinsicBoundaryOrientation.IH (retainedCore f Rᶜ) := retainedCoreChartedSpace I hdim hδ f hf hdisj Rᶜ
    let : IsManifold FiniteCapIntrinsicBoundaryOrientation.halfSpaceProdModel ∞ (retainedCore f Rᶜ) := retainedCore_isManifold I hdim hδ f hf hdisj Rᶜ hs
    let : ChartedSpace FiniteCapIntrinsicBoundaryOrientation.E3 OrientedQ := finiteCapChartedSpace I hdim hL hδ f hf hdisj
    let : IsManifold (𝓡 3) ∞ OrientedQ := finiteCapQuotient_isManifold hdim hL hδ f hf hdisj hs
    let F := finiteCapSelectedDiffeomorph I hdim hL hδ f hf hdisj R
    ∃ oE : (ι × Bool) → Orientation ℝ FiniteCapIntrinsicBoundaryOrientation.E3 (Fin (Module.finrank ℝ FiniteCapIntrinsicBoundaryOrientation.E3)),
      ∃ oQ : SmoothOrientation (𝓡 3) OrientedQ,
      ∃ oRet : SmoothOrientation (𝓡 3) (finiteCapRetained hL hδ f hf hdisj R),
      ∃ oDisc : SmoothOrientation (𝓡 3) (finiteCapDiscarded hL hδ f hf hdisj R),
      ∃ oSum : SmoothOrientation (𝓡 3)
        (finiteCapRetained hL hδ f hf hdisj R ⊕ finiteCapDiscarded hL hδ f hf hdisj R),
      ∃ oN : SmoothOrientation (𝓡 2) (BoundaryManifold FiniteCapIntrinsicBoundaryOrientation.halfSpaceProdModel (cutCore f)),
        (
        (∀ b, oE b = (Module.finBasis ℝ FiniteCapIntrinsicBoundaryOrientation.E3).orientation ∨ oE b = -(Module.finBasis ℝ FiniteCapIntrinsicBoundaryOrientation.E3).orientation) ∧
        (∀ b : ι × Bool,
          letI := halfClosedIntervalChartedSpace (cuttingCollarWidth_pos (hδ b.1))
          letI := halfClosedInterval_isManifold (cuttingCollarWidth_pos (hδ b.1))
          ∀ q : FiniteCapIntrinsicBoundaryOrientation.S2 × Ico (0 : ℝ) (cuttingCollarWidth (precision b.1)),
            (radialCollarSmoothOrientation hL (cuttingCollarWidth_pos (hδ b.1)) (oE b)).val q =
              (cuttingCollarSmoothOrientation I hdim hδ f hf hdisj hs b o).val q) ∧
        (∀ p : finiteCoreInteriorOpens hL hδ f hf hdisj,
          oQ.val p.val = (finiteOldSmoothOrientation I hdim hL hδ f hf hdisj hs o).val p) ∧
        (∀ (b : ι × Bool) (p : finiteCapNeighborhoodOpens hL hδ f hf hdisj b),
          oQ.val p.val = (finiteCapNeighborhoodSmoothOrientation I hdim hL hδ f hf hdisj hs b (oE b)).val p) ∧
        (∀ p : cutCore f,
          tangentOrientationEquiv (differentialEquivOfBijective FiniteCapIntrinsicBoundaryOrientation.halfSpaceProdModel (𝓡 3)
            (finiteCoreInclusion hL hδ f (fun i => (hf i).injective) hdisj)
            (finiteCoreInclusion_mfderiv_bijective I hdim hL hδ f hf hdisj hs) p).toLinearEquiv
              ((cutCoreSmoothOrientation I hdim hδ f hf hdisj hs o).val p) =
                oQ.val (finiteCoreInclusion hL hδ f (fun i => (hf i).injective) hdisj p) ) ∧
        (∀ (b : ι × Bool) (x : FiniteCapIntrinsicBoundaryOrientation.Ball L),
          tangentOrientationEquiv (differentialEquivOfBijective (𝓡∂ 3) (𝓡 3)
            (fun y : FiniteCapIntrinsicBoundaryOrientation.Ball L => finiteCapInclusion hL hδ f (fun i => (hf i).injective) hdisj ⟨b, y⟩)
            (finiteCapInclusion_ball_mfderiv_bijective I hdim hL hδ f hf hdisj hs b) x).toLinearEquiv
              ((closedBallSmoothOrientation hL (oE b)).val x) =
                oQ.val (finiteCapInclusion hL hδ f (fun i => (hf i).injective) hdisj ⟨b, x⟩) ) ∧
        (∀ p : finiteCapRetained hL hδ f hf hdisj R, oRet.val p = oQ.val p.val) ∧
        (∀ p : finiteCapDiscarded hL hδ f hf hdisj R, oDisc.val p = oQ.val p.val) ∧
        (∀ p : finiteCapRetained hL hδ f hf hdisj R, oSum.val (Sum.inl p) = oRet.val p) ∧
        (∀ p : finiteCapDiscarded hL hδ f hf hdisj R, oSum.val (Sum.inr p) = oDisc.val p) ∧
        (∀ p : finiteCapRetained hL hδ f hf hdisj R ⊕ finiteCapDiscarded hL hδ f hf hdisj R,
          tangentOrientationEquiv (differentialEquivOfBijective (𝓡 3) (𝓡 3) F
            (fun x => by
              rw [← Diffeomorph.mfderivToContinuousLinearEquiv_coe F (by simp)]
              exact (F.mfderivToContinuousLinearEquiv (by simp) x).bijective) p).toLinearEquiv
              (oSum.val p) = oQ.val (F p)) ∧
        (∀ p : OrientedQ,
          tangentOrientationEquiv (differentialEquivOfBijective (𝓡 3) (𝓡 3) F.symm
            (fun x => by
              rw [← Diffeomorph.mfderivToContinuousLinearEquiv_coe F.symm (by simp)]
              exact (F.symm.mfderivToContinuousLinearEquiv (by simp) x).bijective) p).toLinearEquiv
              (oQ.val p) = oSum.val (F.symm p)) ∧
        (∀ p : retainedCore f R,
          tangentOrientationEquiv (differentialEquivOfBijective FiniteCapIntrinsicBoundaryOrientation.halfSpaceProdModel (𝓡 3) (finiteRetainedCoreInclusion hL hδ f hf hdisj R) (finiteRetainedCoreInclusion_mfderiv_bijective I hdim hL hδ f hf hdisj hs R) p).toLinearEquiv
            ((retainedCoreSmoothOrientation I hdim hδ f hf hdisj hs R o).val p) =
              oRet.val (finiteRetainedCoreInclusion hL hδ f hf hdisj R p)) ∧
        (∀ p : retainedCore f Rᶜ,
          tangentOrientationEquiv (differentialEquivOfBijective FiniteCapIntrinsicBoundaryOrientation.halfSpaceProdModel (𝓡 3) (finiteRetainedCoreInclusion hL hδ f hf hdisj Rᶜ) (finiteRetainedCoreInclusion_mfderiv_bijective I hdim hL hδ f hf hdisj hs Rᶜ) p).toLinearEquiv
            ((retainedCoreSmoothOrientation I hdim hδ f hf hdisj hs Rᶜ o).val p) =
              oDisc.val (finiteRetainedCoreInclusion hL hδ f hf hdisj Rᶜ p)) ∧
        (∀ (b : ι × Bool) (hb : cuttingSphereComponent hδ f hf hdisj b ∈ R) (x : FiniteCapIntrinsicBoundaryOrientation.Ball L),
          tangentOrientationEquiv (differentialEquivOfBijective (𝓡∂ 3) (𝓡 3) (fun y : FiniteCapIntrinsicBoundaryOrientation.Ball L => (⟨finiteCapInclusion hL hδ f (fun i => (hf i).injective) hdisj ⟨b, y⟩, hb⟩ : finiteCapRetained hL hδ f hf hdisj R)) (finiteRetainedCapInclusion_mfderiv_bijective I hdim hL hδ f hf hdisj hs R b hb) x).toLinearEquiv
            ((closedBallSmoothOrientation hL (oE b)).val x) = oRet.val ⟨finiteCapInclusion hL hδ f (fun i => (hf i).injective) hdisj ⟨b, x⟩, hb⟩) ∧
        (∀ (b : ι × Bool) (hb : cuttingSphereComponent hδ f hf hdisj b ∈ Rᶜ) (x : FiniteCapIntrinsicBoundaryOrientation.Ball L),
          tangentOrientationEquiv (differentialEquivOfBijective (𝓡∂ 3) (𝓡 3) (fun y : FiniteCapIntrinsicBoundaryOrientation.Ball L => (⟨finiteCapInclusion hL hδ f (fun i => (hf i).injective) hdisj ⟨b, y⟩, hb⟩ : finiteCapRetained hL hδ f hf hdisj Rᶜ)) (finiteRetainedCapInclusion_mfderiv_bijective I hdim hL hδ f hf hdisj hs Rᶜ b hb) x).toLinearEquiv
            ((closedBallSmoothOrientation hL (oE b)).val x) = oDisc.val ⟨finiteCapInclusion hL hδ f (fun i => (hf i).injective) hdisj ⟨b, x⟩, hb⟩)
        ) ∧
        oN = nativeCoreBoundarySmoothOrientation I hdim hδ f hf hdisj hs hL (fun b => Orientation.reindex ℝ FiniteCapIntrinsicBoundaryOrientation.E3 FiniteCapIntrinsicBoundaryOrientation.i3.symm (oE b)) ∧
        (∀ (b : ι × Bool) (x : FiniteCapIntrinsicBoundaryOrientation.Ball L),
          Orientation.reindex ℝ FiniteCapIntrinsicBoundaryOrientation.E3 FiniteCapIntrinsicBoundaryOrientation.i3 (closedBallTangentOrientationThree hL (Orientation.reindex ℝ FiniteCapIntrinsicBoundaryOrientation.E3 FiniteCapIntrinsicBoundaryOrientation.i3.symm (oE b)) x) =
            (closedBallSmoothOrientation hL (oE b)).val x) ∧
        (∀ (b : ι × Bool) (x : BoundaryManifold (𝓡∂ 3) (FiniteCapIntrinsicBoundaryOrientation.Ball L)),
          (closedBallBoundarySmoothOrientation hL (Orientation.reindex ℝ FiniteCapIntrinsicBoundaryOrientation.E3 FiniteCapIntrinsicBoundaryOrientation.i3.symm (oE b))).val x =
            Orientation.reindex ℝ FiniteCapIntrinsicBoundaryOrientation.E2 FiniteCapIntrinsicBoundaryOrientation.i2 (normalFirstOrientation (closedBallBoundaryIntrinsicFrame hL x) FiniteCapIntrinsicBoundaryOrientation.b2
              (closedBallTangentOrientationThree hL (Orientation.reindex ℝ FiniteCapIntrinsicBoundaryOrientation.E3 FiniteCapIntrinsicBoundaryOrientation.i3.symm (oE b)) x.val))) ∧
        (∀ b : ι × Bool,
          let hB := cuttingCollarWidth_pos (hδ b.1)
          letI := halfClosedIntervalChartedSpace hB
          letI := halfClosedInterval_isManifold hB
          letI := retainedFaceChartedSpace hB
          letI := retainedFace_isManifold hB
          ∀ q : retainedFace (cuttingCollarWidth (precision b.1)),
            oN.val (nativeCoreFaceDiffeomorph I hdim hδ f hf hdisj hs b q).val =
              Orientation.reindex ℝ FiniteCapIntrinsicBoundaryOrientation.E2 FiniteCapIntrinsicBoundaryOrientation.i2 (normalFirstOrientation (nativeCoreBoundaryIntrinsicFrame I hdim hδ f hf hdisj hs hL b q) FiniteCapIntrinsicBoundaryOrientation.b2
                (nativeCoreTangentOrientationThree I hdim hδ f hf hdisj hs o (nativeCoreFaceDiffeomorph I hdim hδ f hf hdisj hs b q).val.val))) ∧
        (∀ b : ι × Bool,
          let hB := cuttingCollarWidth_pos (hδ b.1)
          letI := halfClosedIntervalChartedSpace hB
          letI := halfClosedInterval_isManifold hB
          letI := retainedFaceChartedSpace hB
          letI := retainedFace_isManifold hB
          ∀ q : retainedFace (cuttingCollarWidth (precision b.1)), ∀ t : ℝ, ∀ v : FiniteCapIntrinsicBoundaryOrientation.E2,
            let D : FiniteCapIntrinsicBoundaryOrientation.E2 →L[ℝ] ER := mfderiv (𝓡 2) FiniteCapIntrinsicBoundaryOrientation.halfSpaceProdModel (boundaryInclusion FiniteCapIntrinsicBoundaryOrientation.halfSpaceProdModel (cutCore f)) (nativeCoreFaceDiffeomorph I hdim hδ f hf hdisj hs b q).val
            let K := differentialEquivOfBijective FiniteCapIntrinsicBoundaryOrientation.halfSpaceProdModel FiniteCapIntrinsicBoundaryOrientation.halfSpaceProdModel (cuttingCollarMap hδ f (fun i => (hf i).injective) hdisj b)
              (cuttingCollarMap_mfderiv_bijective I hdim hδ f hf hdisj hs b) q.val
            let T := differentialEquivOfBijective FiniteCapIntrinsicBoundaryOrientation.halfSpaceProdModel (𝓡 3) (radialCollarOrientationMap L (cuttingCollarWidth (precision b.1)))
              (radialCollarOrientationMap_mfderiv_bijective hL hB) q.val
            nativeCoreBoundaryIntrinsicFrame I hdim hδ f hf hdisj hs hL b q (t, v) =
              t • K (T.symm (retainedFaceOutwardNormal (cuttingCollarWidth (precision b.1)) q)) + D v) ∧
        (∀ (b : ι × Bool) (x : BoundaryManifold (𝓡∂ 3) (FiniteCapIntrinsicBoundaryOrientation.Ball L)),
          let φ := nativeCoreBoundaryAttachingDiffeomorph I hdim hδ f hf hdisj hs hL b
          tangentOrientationEquiv (φ.mfderivToContinuousLinearEquiv (by simp) x).toLinearEquiv
            ((closedBallBoundarySmoothOrientation hL (Orientation.reindex ℝ FiniteCapIntrinsicBoundaryOrientation.E3 FiniteCapIntrinsicBoundaryOrientation.i3.symm (oE b))).val x) = -oN.val (φ x).val ∧
          (φ x).val.val = cuttingSphereAttachment hδ f (fun i => (hf i).injective) hdisj ⟨b, closedBallBoundaryDiffeomorph hL x⟩ ∧
          finiteCapInclusion hL hδ f (fun i => (hf i).injective) hdisj ⟨b, x.val⟩ =
            finiteCoreInclusion hL hδ f (fun i => (hf i).injective) hdisj (φ x).val.val) := by
  let : LocallyPathConnectedSpace M := originalModel_locallyPathConnected I hdim
  let := closedBallChartedSpace hL
  let := closedBall_isManifold hL
  let : ChartedSpace FiniteCapIntrinsicBoundaryOrientation.IH (cutCore f) := cutCoreBoundaryChartedSpace I hdim hδ f hf hdisj
  let : IsManifold FiniteCapIntrinsicBoundaryOrientation.halfSpaceProdModel ∞ (cutCore f) := cutCore_isManifold I hdim hδ f hf hdisj hs
  let : ChartedSpace FiniteCapIntrinsicBoundaryOrientation.IH (retainedCore f R) := retainedCoreChartedSpace I hdim hδ f hf hdisj R
  let : IsManifold FiniteCapIntrinsicBoundaryOrientation.halfSpaceProdModel ∞ (retainedCore f R) := retainedCore_isManifold I hdim hδ f hf hdisj R hs
  let : ChartedSpace FiniteCapIntrinsicBoundaryOrientation.IH (retainedCore f Rᶜ) := retainedCoreChartedSpace I hdim hδ f hf hdisj Rᶜ
  let : IsManifold FiniteCapIntrinsicBoundaryOrientation.halfSpaceProdModel ∞ (retainedCore f Rᶜ) := retainedCore_isManifold I hdim hδ f hf hdisj Rᶜ hs
  let : ChartedSpace FiniteCapIntrinsicBoundaryOrientation.E3 OrientedQ := finiteCapChartedSpace I hdim hL hδ f hf hdisj
  let : IsManifold (𝓡 3) ∞ OrientedQ := finiteCapQuotient_isManifold hdim hL hδ f hf hdisj hs
  let F := finiteCapSelectedDiffeomorph I hdim hL hδ f hf hdisj R
  have hSource := exists_finiteCapSelectedSmoothOrientations_preserving_inclusions I hdim hL hδ f hf hdisj hs R o
  dsimp only at hSource
  dsimp only
  obtain ⟨oE, oQ, oRet, oDisc, oSum, hData⟩ := hSource
  let O3 := fun b => Orientation.reindex ℝ FiniteCapIntrinsicBoundaryOrientation.E3 FiniteCapIntrinsicBoundaryOrientation.i3.symm (oE b)
  have hc (b : ι × Bool) : Orientation.reindex ℝ FiniteCapIntrinsicBoundaryOrientation.E3 FiniteCapIntrinsicBoundaryOrientation.i3 (O3 b) = oE b :=
    (Orientation.reindex ℝ FiniteCapIntrinsicBoundaryOrientation.E3 FiniteCapIntrinsicBoundaryOrientation.i3).apply_symm_apply (oE b)
  refine ⟨oE, oQ, oRet, oDisc, oSum,
    nativeCoreBoundarySmoothOrientation I hdim hδ f hf hdisj hs hL O3,
    hData, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · intro b x
    exact (closedBallTangentOrientationThree_eq hL (O3 b) x).trans
      (congrArg (fun u : Orientation ℝ FiniteCapIntrinsicBoundaryOrientation.E3 (Fin (Module.finrank ℝ FiniteCapIntrinsicBoundaryOrientation.E3)) => (closedBallSmoothOrientation hL u).val x) (hc b))
  · intro b x
    exact closedBallBoundarySmoothOrientation_induced hL (O3 b) x
  · intro b
    let hB := cuttingCollarWidth_pos (hδ b.1)
    let := halfClosedIntervalChartedSpace hB
    let := halfClosedInterval_isManifold hB
    let := retainedFaceChartedSpace hB
    let := retainedFace_isManifold hB
    have hm : ∀ q : FiniteCapIntrinsicBoundaryOrientation.S2 × Ico (0 : ℝ) (cuttingCollarWidth (precision b.1)),
        (radialCollarSmoothOrientation hL hB (Orientation.reindex ℝ FiniteCapIntrinsicBoundaryOrientation.E3 FiniteCapIntrinsicBoundaryOrientation.i3 (O3 b))).val q =
          (cuttingCollarSmoothOrientation I hdim hδ f hf hdisj hs b o).val q := by
      simpa only [hc b] using hData.2.1 b
    exact nativeCoreBoundarySmoothOrientation_induced I hdim hδ f hf hdisj hs hL O3 b o hm
  · intro b
    exact nativeCoreBoundaryIntrinsicFrame_apply I hdim hδ f hf hdisj hs hL b
  · intro b x
    exact ⟨nativeCoreBoundaryAttachingDiffeomorph_reverses_orientation I hdim hδ f hf hdisj hs hL O3 b x,
      nativeCoreBoundaryAttachingDiffeomorph_apply I hdim hδ f hf hdisj hs hL b x,
      nativeCoreBoundaryAttachingDiffeomorph_coherence I hdim hδ f hf hdisj hs hL b x⟩
end DifferentialGeometry.Topology.ThreeManifold.Surgery
