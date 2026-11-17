module

public import DifferentialGeometry.Geometry.Boundary.Model.NonemptyBoundaryH
public import DifferentialGeometry.Topology.ThreeManifold.Surgery.FiniteCap.FiniteCapIntrinsicBoundaryOrientation
public import DifferentialGeometry.Topology.ThreeManifold.Surgery.FiniteCap.FiniteCutCapGeometry
import all DifferentialGeometry.Topology.Manifold.Attachment.RadialCollarOrientation
import all DifferentialGeometry.Topology.ThreeManifold.Surgery.FiniteCap.CuttingCollarOrientation
import all DifferentialGeometry.Topology.ThreeManifold.Surgery.FiniteCap.FiniteCapIntrinsicBoundaryOrientation
import all DifferentialGeometry.Topology.ThreeManifold.Surgery.FiniteCap.NativeCoreBoundaryOrientation
import all DifferentialGeometry.Topology.ThreeManifold.Surgery.FiniteCap.NativeCoreInducedBoundaryOrientation
public import Mathlib.CategoryTheory.Localization.HasLocalization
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
abbrev OrientedFiniteCutCapGeometry.E3 := EuclideanSpace ℝ (Fin 3)
abbrev OrientedFiniteCutCapGeometry.Ball (L : ℝ) := {x : OrientedFiniteCutCapGeometry.E3 // ‖x‖ ≤ L}
abbrev OrientedFiniteCutCapGeometry.E2 := EuclideanSpace ℝ (Fin 2)
abbrev OrientedFiniteCutCapGeometry.ER := OrientedFiniteCutCapGeometry.E2 × EuclideanSpace ℝ (Fin 1)
abbrev OrientedFiniteCutCapGeometry.halfSpaceProdModel := (𝓡 2).prod (𝓡∂ 1)
abbrev OrientedFiniteCutCapGeometry.IH := ModelProd OrientedFiniteCutCapGeometry.E2 (EuclideanHalfSpace 1)
abbrev OrientedFiniteCutCapGeometry.S2 := Metric.sphere (0 : OrientedFiniteCutCapGeometry.E3) 1
abbrev OrientedFiniteCutCapGeometry.IC := (𝓡 2).prod 𝓘(ℝ)
local instance OrientedFiniteCutCapGeometry.instHasSmoothBoundaryERIHIR : HasSmoothBoundary OrientedFiniteCutCapGeometry.ER OrientedFiniteCutCapGeometry.IH OrientedFiniteCutCapGeometry.halfSpaceProdModel := productHalfSpaceBoundaryModel
private local instance : Nonempty (HasSmoothBoundary.boundaryH OrientedFiniteCutCapGeometry.halfSpaceProdModel) := show Nonempty OrientedFiniteCutCapGeometry.E2 from inferInstance
local instance OrientedFiniteCutCapGeometry.instChartedSpaceE2BoundaryManifoldProdEuclideanSpaceRealFinOfNatNatModelProdEuclideanHalfSpaceIROfIsManifoldSomeENatTop {X : Type*} [TopologicalSpace X] [ChartedSpace OrientedFiniteCutCapGeometry.IH X] [IsManifold OrientedFiniteCutCapGeometry.halfSpaceProdModel ∞ X] :
    ChartedSpace OrientedFiniteCutCapGeometry.E2 (BoundaryManifold OrientedFiniteCutCapGeometry.halfSpaceProdModel X) := BoundaryManifold.chartedSpace (I := OrientedFiniteCutCapGeometry.halfSpaceProdModel)
local instance OrientedFiniteCutCapGeometry.instIsManifoldBoundaryManifoldIR {X : Type*} [TopologicalSpace X] [ChartedSpace OrientedFiniteCutCapGeometry.IH X] [IsManifold OrientedFiniteCutCapGeometry.halfSpaceProdModel ∞ X] :
    IsManifold (𝓡 2) ∞ (BoundaryManifold OrientedFiniteCutCapGeometry.halfSpaceProdModel X) := BoundaryManifold.isManifold (I := OrientedFiniteCutCapGeometry.halfSpaceProdModel)
local instance OrientedFiniteCutCapGeometry.instChartedSpaceE2BoundaryManifoldEuclideanSpaceRealFinOfNatNatEuclideanHalfSpaceModelWithCornersEuclideanHalfSpaceOfIsManifoldSomeENatTop {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X] :
    ChartedSpace OrientedFiniteCutCapGeometry.E2 (BoundaryManifold (𝓡∂ 3) X) := BoundaryManifold.chartedSpace (I := 𝓡∂ 3)
private local instance {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X] :
    IsManifold (𝓡 2) ∞ (BoundaryManifold (𝓡∂ 3) X) := BoundaryManifold.isManifold (I := 𝓡∂ 3)

def OrientedFiniteCutCapGeometry.b2 : Basis (Fin 2) ℝ OrientedFiniteCutCapGeometry.E2 := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
def OrientedFiniteCutCapGeometry.i2 : Fin 2 ≃ Fin (Module.finrank ℝ OrientedFiniteCutCapGeometry.E2) := finCongr (by simp)
def OrientedFiniteCutCapGeometry.i3 : Fin 3 ≃ Fin (Module.finrank ℝ OrientedFiniteCutCapGeometry.E3) := finCongr (by simp)
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
variable [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
variable {ι : Type*} [Finite ι] {precision : ι → ℝ} {L : ℝ}
variable (hdim : Module.finrank ℝ E = 3) (hL : 0 < L) (hδ : ∀ i, 0 < precision i)
variable (f : ∀ i : ι, bufferedCylinder (precision i) → M)
variable (hf : ∀ i, _root_.Topology.IsOpenEmbedding (f i))
variable (hdisj : Pairwise (fun i j => Disjoint (range (f i)) (range (f j))))
variable (hs : ∀ i, IsLocalDiffeomorph OrientedFiniteCutCapGeometry.IC I ∞ (f i))
local notation "OrientedQ" => FiniteCapQuotient hL hδ f (fun i => _root_.Topology.IsEmbedding.injective (_root_.Topology.IsOpenEmbedding.toIsEmbedding (hf i))) hdisj

def OrientedFiniteCutCapGeometry (hδ1 : ∀ i, precision i < 1)
    (R : Set (ConnectedComponents (cutCore f))) (o : SmoothOrientation I M) : Prop :=
    let : LocallyPathConnectedSpace M := originalModel_locallyPathConnected I hdim
    letI := closedBallChartedSpace hL
    letI := closedBall_isManifold hL
    let : ChartedSpace OrientedFiniteCutCapGeometry.IH (cutCore f) := cutCoreBoundaryChartedSpace I hdim hδ f hf hdisj
    let : IsManifold OrientedFiniteCutCapGeometry.halfSpaceProdModel ∞ (cutCore f) := cutCore_isManifold I hdim hδ f hf hdisj hs
    let : ChartedSpace OrientedFiniteCutCapGeometry.IH (retainedCore f R) := retainedCoreChartedSpace I hdim hδ f hf hdisj R
    let : IsManifold OrientedFiniteCutCapGeometry.halfSpaceProdModel ∞ (retainedCore f R) := retainedCore_isManifold I hdim hδ f hf hdisj R hs
    let : ChartedSpace OrientedFiniteCutCapGeometry.IH (retainedCore f Rᶜ) := retainedCoreChartedSpace I hdim hδ f hf hdisj Rᶜ
    let : IsManifold OrientedFiniteCutCapGeometry.halfSpaceProdModel ∞ (retainedCore f Rᶜ) := retainedCore_isManifold I hdim hδ f hf hdisj Rᶜ hs
    let : ChartedSpace OrientedFiniteCutCapGeometry.E3 OrientedQ := finiteCapChartedSpace I hdim hL hδ f hf hdisj
    let : IsManifold (𝓡 3) ∞ OrientedQ := finiteCapQuotient_isManifold hdim hL hδ f hf hdisj hs
    let F := finiteCapSelectedDiffeomorph I hdim hL hδ f hf hdisj R
    ∃ oE : (ι × Bool) → Orientation ℝ OrientedFiniteCutCapGeometry.E3 (Fin (Module.finrank ℝ OrientedFiniteCutCapGeometry.E3)),
      ∃ oQ : SmoothOrientation (𝓡 3) OrientedQ,
      ∃ oRet : SmoothOrientation (𝓡 3) (finiteCapRetained hL hδ f hf hdisj R),
      ∃ oDisc : SmoothOrientation (𝓡 3) (finiteCapDiscarded hL hδ f hf hdisj R),
      ∃ oSum : SmoothOrientation (𝓡 3)
        (finiteCapRetained hL hδ f hf hdisj R ⊕ finiteCapDiscarded hL hδ f hf hdisj R),
      ∃ oN : SmoothOrientation (𝓡 2) (BoundaryManifold OrientedFiniteCutCapGeometry.halfSpaceProdModel (cutCore f)),
        FiniteCutCapGeometry I hdim hL hδ f hf hdisj hs hδ1 R ∧
        (
        (∀ b, oE b = (Module.finBasis ℝ OrientedFiniteCutCapGeometry.E3).orientation ∨ oE b = -(Module.finBasis ℝ OrientedFiniteCutCapGeometry.E3).orientation) ∧
        (∀ b : ι × Bool,
          letI := halfClosedIntervalChartedSpace (cuttingCollarWidth_pos (hδ b.1))
          letI := halfClosedInterval_isManifold (cuttingCollarWidth_pos (hδ b.1))
          ∀ q : OrientedFiniteCutCapGeometry.S2 × Ico (0 : ℝ) (cuttingCollarWidth (precision b.1)),
            (radialCollarSmoothOrientation hL (cuttingCollarWidth_pos (hδ b.1)) (oE b)).val q =
              (cuttingCollarSmoothOrientation I hdim hδ f hf hdisj hs b o).val q) ∧
        (∀ p : finiteCoreInteriorOpens hL hδ f hf hdisj,
          oQ.val p.val = (finiteOldSmoothOrientation I hdim hL hδ f hf hdisj hs o).val p) ∧
        (∀ (b : ι × Bool) (p : finiteCapNeighborhoodOpens hL hδ f hf hdisj b),
          oQ.val p.val = (finiteCapNeighborhoodSmoothOrientation I hdim hL hδ f hf hdisj hs b (oE b)).val p) ∧
        (∀ p : cutCore f,
          tangentOrientationEquiv (differentialEquivOfBijective OrientedFiniteCutCapGeometry.halfSpaceProdModel (𝓡 3)
            (finiteCoreInclusion hL hδ f (fun i => (hf i).injective) hdisj)
            (finiteCoreInclusion_mfderiv_bijective I hdim hL hδ f hf hdisj hs) p).toLinearEquiv
              ((cutCoreSmoothOrientation I hdim hδ f hf hdisj hs o).val p) =
                oQ.val (finiteCoreInclusion hL hδ f (fun i => (hf i).injective) hdisj p) ) ∧
        (∀ (b : ι × Bool) (x : OrientedFiniteCutCapGeometry.Ball L),
          tangentOrientationEquiv (differentialEquivOfBijective (𝓡∂ 3) (𝓡 3)
            (fun y : OrientedFiniteCutCapGeometry.Ball L => finiteCapInclusion hL hδ f (fun i => (hf i).injective) hdisj ⟨b, y⟩)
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
          tangentOrientationEquiv (differentialEquivOfBijective OrientedFiniteCutCapGeometry.halfSpaceProdModel (𝓡 3) (finiteRetainedCoreInclusion hL hδ f hf hdisj R) (finiteRetainedCoreInclusion_mfderiv_bijective I hdim hL hδ f hf hdisj hs R) p).toLinearEquiv
            ((retainedCoreSmoothOrientation I hdim hδ f hf hdisj hs R o).val p) =
              oRet.val (finiteRetainedCoreInclusion hL hδ f hf hdisj R p)) ∧
        (∀ p : retainedCore f Rᶜ,
          tangentOrientationEquiv (differentialEquivOfBijective OrientedFiniteCutCapGeometry.halfSpaceProdModel (𝓡 3) (finiteRetainedCoreInclusion hL hδ f hf hdisj Rᶜ) (finiteRetainedCoreInclusion_mfderiv_bijective I hdim hL hδ f hf hdisj hs Rᶜ) p).toLinearEquiv
            ((retainedCoreSmoothOrientation I hdim hδ f hf hdisj hs Rᶜ o).val p) =
              oDisc.val (finiteRetainedCoreInclusion hL hδ f hf hdisj Rᶜ p)) ∧
        (∀ (b : ι × Bool) (hb : cuttingSphereComponent hδ f hf hdisj b ∈ R) (x : OrientedFiniteCutCapGeometry.Ball L),
          tangentOrientationEquiv (differentialEquivOfBijective (𝓡∂ 3) (𝓡 3) (fun y : OrientedFiniteCutCapGeometry.Ball L => (⟨finiteCapInclusion hL hδ f (fun i => (hf i).injective) hdisj ⟨b, y⟩, hb⟩ : finiteCapRetained hL hδ f hf hdisj R)) (finiteRetainedCapInclusion_mfderiv_bijective I hdim hL hδ f hf hdisj hs R b hb) x).toLinearEquiv
            ((closedBallSmoothOrientation hL (oE b)).val x) = oRet.val ⟨finiteCapInclusion hL hδ f (fun i => (hf i).injective) hdisj ⟨b, x⟩, hb⟩) ∧
        (∀ (b : ι × Bool) (hb : cuttingSphereComponent hδ f hf hdisj b ∈ Rᶜ) (x : OrientedFiniteCutCapGeometry.Ball L),
          tangentOrientationEquiv (differentialEquivOfBijective (𝓡∂ 3) (𝓡 3) (fun y : OrientedFiniteCutCapGeometry.Ball L => (⟨finiteCapInclusion hL hδ f (fun i => (hf i).injective) hdisj ⟨b, y⟩, hb⟩ : finiteCapRetained hL hδ f hf hdisj Rᶜ)) (finiteRetainedCapInclusion_mfderiv_bijective I hdim hL hδ f hf hdisj hs Rᶜ b hb) x).toLinearEquiv
            ((closedBallSmoothOrientation hL (oE b)).val x) = oDisc.val ⟨finiteCapInclusion hL hδ f (fun i => (hf i).injective) hdisj ⟨b, x⟩, hb⟩)
        ) ∧
        oN = nativeCoreBoundarySmoothOrientation I hdim hδ f hf hdisj hs hL (fun b => Orientation.reindex ℝ OrientedFiniteCutCapGeometry.E3 OrientedFiniteCutCapGeometry.i3.symm (oE b)) ∧
        (∀ (b : ι × Bool) (x : OrientedFiniteCutCapGeometry.Ball L),
          Orientation.reindex ℝ OrientedFiniteCutCapGeometry.E3 OrientedFiniteCutCapGeometry.i3 (closedBallTangentOrientationThree hL (Orientation.reindex ℝ OrientedFiniteCutCapGeometry.E3 OrientedFiniteCutCapGeometry.i3.symm (oE b)) x) =
            (closedBallSmoothOrientation hL (oE b)).val x) ∧
        (∀ (b : ι × Bool) (x : BoundaryManifold (𝓡∂ 3) (OrientedFiniteCutCapGeometry.Ball L)),
          (closedBallBoundarySmoothOrientation hL (Orientation.reindex ℝ OrientedFiniteCutCapGeometry.E3 OrientedFiniteCutCapGeometry.i3.symm (oE b))).val x =
            Orientation.reindex ℝ OrientedFiniteCutCapGeometry.E2 OrientedFiniteCutCapGeometry.i2 (normalFirstOrientation (closedBallBoundaryIntrinsicFrame hL x) OrientedFiniteCutCapGeometry.b2
              (closedBallTangentOrientationThree hL (Orientation.reindex ℝ OrientedFiniteCutCapGeometry.E3 OrientedFiniteCutCapGeometry.i3.symm (oE b)) x.val))) ∧
        (∀ b : ι × Bool,
          let hB := cuttingCollarWidth_pos (hδ b.1)
          letI := halfClosedIntervalChartedSpace hB
          letI := halfClosedInterval_isManifold hB
          letI := retainedFaceChartedSpace hB
          letI := retainedFace_isManifold hB
          ∀ q : retainedFace (cuttingCollarWidth (precision b.1)),
            oN.val (nativeCoreFaceDiffeomorph I hdim hδ f hf hdisj hs b q).val =
              Orientation.reindex ℝ OrientedFiniteCutCapGeometry.E2 OrientedFiniteCutCapGeometry.i2 (normalFirstOrientation (nativeCoreBoundaryIntrinsicFrame I hdim hδ f hf hdisj hs hL b q) OrientedFiniteCutCapGeometry.b2
                (nativeCoreTangentOrientationThree I hdim hδ f hf hdisj hs o (nativeCoreFaceDiffeomorph I hdim hδ f hf hdisj hs b q).val.val))) ∧
        (∀ b : ι × Bool,
          let hB := cuttingCollarWidth_pos (hδ b.1)
          letI := halfClosedIntervalChartedSpace hB
          letI := halfClosedInterval_isManifold hB
          letI := retainedFaceChartedSpace hB
          letI := retainedFace_isManifold hB
          ∀ q : retainedFace (cuttingCollarWidth (precision b.1)), ∀ t : ℝ, ∀ v : OrientedFiniteCutCapGeometry.E2,
            let D : OrientedFiniteCutCapGeometry.E2 →L[ℝ] OrientedFiniteCutCapGeometry.ER := mfderiv (𝓡 2) OrientedFiniteCutCapGeometry.halfSpaceProdModel (boundaryInclusion OrientedFiniteCutCapGeometry.halfSpaceProdModel (cutCore f)) (nativeCoreFaceDiffeomorph I hdim hδ f hf hdisj hs b q).val
            let K := differentialEquivOfBijective OrientedFiniteCutCapGeometry.halfSpaceProdModel OrientedFiniteCutCapGeometry.halfSpaceProdModel (cuttingCollarMap hδ f (fun i => (hf i).injective) hdisj b)
              (cuttingCollarMap_mfderiv_bijective I hdim hδ f hf hdisj hs b) q.val
            let T := differentialEquivOfBijective OrientedFiniteCutCapGeometry.halfSpaceProdModel (𝓡 3) (radialCollarOrientationMap L (cuttingCollarWidth (precision b.1)))
              (radialCollarOrientationMap_mfderiv_bijective hL hB) q.val
            nativeCoreBoundaryIntrinsicFrame I hdim hδ f hf hdisj hs hL b q (t, v) =
              t • K (T.symm (retainedFaceOutwardNormal (cuttingCollarWidth (precision b.1)) q)) + D v) ∧
        (∀ (b : ι × Bool) (x : BoundaryManifold (𝓡∂ 3) (OrientedFiniteCutCapGeometry.Ball L)),
          let φ := nativeCoreBoundaryAttachingDiffeomorph I hdim hδ f hf hdisj hs hL b
          tangentOrientationEquiv (φ.mfderivToContinuousLinearEquiv (by simp) x).toLinearEquiv
            ((closedBallBoundarySmoothOrientation hL (Orientation.reindex ℝ OrientedFiniteCutCapGeometry.E3 OrientedFiniteCutCapGeometry.i3.symm (oE b))).val x) = -oN.val (φ x).val ∧
          (φ x).val.val = cuttingSphereAttachment hδ f (fun i => (hf i).injective) hdisj ⟨b, closedBallBoundaryDiffeomorph hL x⟩ ∧
          finiteCapInclusion hL hδ f (fun i => (hf i).injective) hdisj ⟨b, x.val⟩ =
            finiteCoreInclusion hL hδ f (fun i => (hf i).injective) hdisj (φ x).val.val)

theorem orientedFiniteCutCapGeometry [CompactSpace M] [Nonempty M]
    (hδ1 : ∀ i, precision i < 1) (R : Set (ConnectedComponents (cutCore f)))
    (o : SmoothOrientation I M) (hnontrivial : Nonempty ι ∨ Nonempty (retainedCore f Rᶜ)) :
    OrientedFiniteCutCapGeometry I hdim hL hδ f hf hdisj hs hδ1 R o := by
  let : LocallyPathConnectedSpace M := originalModel_locallyPathConnected I hdim
  let := closedBallChartedSpace hL
  let := closedBall_isManifold hL
  let : ChartedSpace OrientedFiniteCutCapGeometry.IH (cutCore f) := cutCoreBoundaryChartedSpace I hdim hδ f hf hdisj
  let : IsManifold OrientedFiniteCutCapGeometry.halfSpaceProdModel ∞ (cutCore f) := cutCore_isManifold I hdim hδ f hf hdisj hs
  let : ChartedSpace OrientedFiniteCutCapGeometry.IH (retainedCore f R) := retainedCoreChartedSpace I hdim hδ f hf hdisj R
  let : IsManifold OrientedFiniteCutCapGeometry.halfSpaceProdModel ∞ (retainedCore f R) := retainedCore_isManifold I hdim hδ f hf hdisj R hs
  let : ChartedSpace OrientedFiniteCutCapGeometry.IH (retainedCore f Rᶜ) := retainedCoreChartedSpace I hdim hδ f hf hdisj Rᶜ
  let : IsManifold OrientedFiniteCutCapGeometry.halfSpaceProdModel ∞ (retainedCore f Rᶜ) := retainedCore_isManifold I hdim hδ f hf hdisj Rᶜ hs
  let : ChartedSpace OrientedFiniteCutCapGeometry.E3 OrientedQ := finiteCapChartedSpace I hdim hL hδ f hf hdisj
  let : IsManifold (𝓡 3) ∞ OrientedQ := finiteCapQuotient_isManifold hdim hL hδ f hf hdisj hs
  let F := finiteCapSelectedDiffeomorph I hdim hL hδ f hf hdisj R
  obtain ⟨oE, oQ, oRet, oDisc, oSum, oN, hOri⟩ :=
    exists_finiteCapSelectedSmoothOrientations_with_intrinsic_boundary I hdim hL hδ f hf hdisj hs R o
  exact ⟨oE, oQ, oRet, oDisc, oSum, oN,
    finiteCutCapGeometry I hdim hL hδ f hf hdisj hs hδ1 R hnontrivial, hOri⟩
end DifferentialGeometry.Topology.ThreeManifold.Surgery
