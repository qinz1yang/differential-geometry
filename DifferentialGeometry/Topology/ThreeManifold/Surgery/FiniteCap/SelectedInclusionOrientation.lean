module

public import DifferentialGeometry.Topology.Manifold.CylinderCollar.Coordinates
public import DifferentialGeometry.Topology.Manifold.EuclideanHalfSpaceProd
public import DifferentialGeometry.Topology.ThreeManifold.Surgery.FiniteCap.FiniteCapSelectedOrientation
public import DifferentialGeometry.Topology.ThreeManifold.Surgery.FiniteCap.SelectedInclusionDifferential
import all DifferentialGeometry.Topology.Manifold.Attachment.RadialCollarOrientation
import all DifferentialGeometry.Topology.ThreeManifold.Surgery.FiniteCap.CuttingCollarOrientation
import all DifferentialGeometry.Topology.ThreeManifold.Surgery.FiniteCap.FiniteCapSelectedOrientation
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Module.Prod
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

set_option autoImplicit false
noncomputable section
open Set Function TopologicalSpace Manifold
open DifferentialGeometry.Geometry.Neck DifferentialGeometry.Topology.Manifold DifferentialGeometry.Topology.Manifold.Attachment
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Topology.ThreeManifold.Surgery
abbrev SelectedInclusionOrientation.E3 := EuclideanSpace ℝ (Fin 3)
abbrev SelectedInclusionOrientation.Ball (L : ℝ) := {x : SelectedInclusionOrientation.E3 // ‖x‖ ≤ L}
abbrev SelectedInclusionOrientation.E2 := EuclideanSpace ℝ (Fin 2)
private abbrev ER := SelectedInclusionOrientation.E2 × EuclideanSpace ℝ (Fin 1)
abbrev SelectedInclusionOrientation.halfSpaceProdModel := (𝓡 2).prod (𝓡∂ 1)
abbrev SelectedInclusionOrientation.S2 := Metric.sphere (0 : SelectedInclusionOrientation.E3) 1
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
variable [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
variable {ι : Type*} [Finite ι] {precision : ι → ℝ} {L : ℝ}
variable (hdim : Module.finrank ℝ E = 3) (hL : 0 < L) (hδ : ∀ i, 0 < precision i)
variable (f : ∀ i : ι, bufferedCylinder (precision i) → M)
variable (hf : ∀ i, _root_.Topology.IsOpenEmbedding (f i))
variable (hdisj : Pairwise (fun i j => Disjoint (range (f i)) (range (f j))))
variable (hs : ∀ i, IsLocalDiffeomorph SphereCylinderModel I ∞ (f i))
local notation "OrientedQ" => FiniteCapQuotient hL hδ f (fun i => _root_.Topology.IsEmbedding.injective (_root_.Topology.IsOpenEmbedding.toIsEmbedding (hf i))) hdisj

theorem exists_finiteCapSelectedSmoothOrientations_preserving_inclusions
    (R : Set (ConnectedComponents (cutCore f))) (o : SmoothOrientation I M) :
    let : LocallyPathConnectedSpace M := originalModel_locallyPathConnected I hdim
    letI := closedBallChartedSpace hL
    letI := closedBall_isManifold hL
    let : ChartedSpace DifferentialGeometry.Manifold.ProdModel (cutCore f) := cutCoreBoundaryChartedSpace I hdim hδ f hf hdisj
    let : IsManifold SelectedInclusionOrientation.halfSpaceProdModel ∞ (cutCore f) := cutCore_isManifold I hdim hδ f hf hdisj hs
    let : ChartedSpace DifferentialGeometry.Manifold.ProdModel (retainedCore f R) := retainedCoreChartedSpace I hdim hδ f hf hdisj R
    let : IsManifold SelectedInclusionOrientation.halfSpaceProdModel ∞ (retainedCore f R) := retainedCore_isManifold I hdim hδ f hf hdisj R hs
    let : ChartedSpace DifferentialGeometry.Manifold.ProdModel (retainedCore f Rᶜ) := retainedCoreChartedSpace I hdim hδ f hf hdisj Rᶜ
    let : IsManifold SelectedInclusionOrientation.halfSpaceProdModel ∞ (retainedCore f Rᶜ) := retainedCore_isManifold I hdim hδ f hf hdisj Rᶜ hs
    let : ChartedSpace SelectedInclusionOrientation.E3 OrientedQ := finiteCapChartedSpace I hdim hL hδ f hf hdisj
    let : IsManifold (𝓡 3) ∞ OrientedQ := finiteCapQuotient_isManifold hdim hL hδ f hf hdisj hs
    let F := finiteCapSelectedDiffeomorph I hdim hL hδ f hf hdisj R
    ∃ oE : (ι × Bool) → Orientation ℝ SelectedInclusionOrientation.E3 (Fin (Module.finrank ℝ SelectedInclusionOrientation.E3)),
      ∃ oQ : SmoothOrientation (𝓡 3) OrientedQ,
      ∃ oRet : SmoothOrientation (𝓡 3) (finiteCapRetained hL hδ f hf hdisj R),
      ∃ oDisc : SmoothOrientation (𝓡 3) (finiteCapDiscarded hL hδ f hf hdisj R),
      ∃ oSum : SmoothOrientation (𝓡 3)
        (finiteCapRetained hL hδ f hf hdisj R ⊕ finiteCapDiscarded hL hδ f hf hdisj R),
        (∀ b, oE b = (Module.finBasis ℝ SelectedInclusionOrientation.E3).orientation ∨ oE b = -(Module.finBasis ℝ SelectedInclusionOrientation.E3).orientation) ∧
        (∀ b : ι × Bool,
          letI := halfClosedIntervalChartedSpace (cuttingCollarWidth_pos (hδ b.1))
          letI := halfClosedInterval_isManifold (cuttingCollarWidth_pos (hδ b.1))
          ∀ q : SelectedInclusionOrientation.S2 × Ico (0 : ℝ) (cuttingCollarWidth (precision b.1)),
            (radialCollarSmoothOrientation hL (cuttingCollarWidth_pos (hδ b.1)) (oE b)).val q =
              (cuttingCollarSmoothOrientation I hdim hδ f hf hdisj hs b o).val q) ∧
        (∀ p : finiteCoreInteriorOpens hL hδ f hf hdisj,
          oQ.val p.val = (finiteOldSmoothOrientation I hdim hL hδ f hf hdisj hs o).val p) ∧
        (∀ (b : ι × Bool) (p : finiteCapNeighborhoodOpens hL hδ f hf hdisj b),
          oQ.val p.val = (finiteCapNeighborhoodSmoothOrientation I hdim hL hδ f hf hdisj hs b (oE b)).val p) ∧
        (∀ p : cutCore f,
          tangentOrientationEquiv (differentialEquivOfBijective SelectedInclusionOrientation.halfSpaceProdModel (𝓡 3)
            (finiteCoreInclusion hL hδ f (fun i => (hf i).injective) hdisj)
            (finiteCoreInclusion_mfderiv_bijective I hdim hL hδ f hf hdisj hs) p).toLinearEquiv
              ((cutCoreSmoothOrientation I hdim hδ f hf hdisj hs o).val p) =
                oQ.val (finiteCoreInclusion hL hδ f (fun i => (hf i).injective) hdisj p) ) ∧
        (∀ (b : ι × Bool) (x : SelectedInclusionOrientation.Ball L),
          tangentOrientationEquiv (differentialEquivOfBijective (𝓡∂ 3) (𝓡 3)
            (fun y : SelectedInclusionOrientation.Ball L => finiteCapInclusion hL hδ f (fun i => (hf i).injective) hdisj ⟨b, y⟩)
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
          tangentOrientationEquiv (differentialEquivOfBijective SelectedInclusionOrientation.halfSpaceProdModel (𝓡 3) (finiteRetainedCoreInclusion hL hδ f hf hdisj R) (finiteRetainedCoreInclusion_mfderiv_bijective I hdim hL hδ f hf hdisj hs R) p).toLinearEquiv
            ((retainedCoreSmoothOrientation I hdim hδ f hf hdisj hs R o).val p) =
              oRet.val (finiteRetainedCoreInclusion hL hδ f hf hdisj R p)) ∧
        (∀ p : retainedCore f Rᶜ,
          tangentOrientationEquiv (differentialEquivOfBijective SelectedInclusionOrientation.halfSpaceProdModel (𝓡 3) (finiteRetainedCoreInclusion hL hδ f hf hdisj Rᶜ) (finiteRetainedCoreInclusion_mfderiv_bijective I hdim hL hδ f hf hdisj hs Rᶜ) p).toLinearEquiv
            ((retainedCoreSmoothOrientation I hdim hδ f hf hdisj hs Rᶜ o).val p) =
              oDisc.val (finiteRetainedCoreInclusion hL hδ f hf hdisj Rᶜ p)) ∧
        (∀ (b : ι × Bool) (hb : cuttingSphereComponent hδ f hf hdisj b ∈ R) (x : SelectedInclusionOrientation.Ball L),
          tangentOrientationEquiv (differentialEquivOfBijective (𝓡∂ 3) (𝓡 3) (fun y : SelectedInclusionOrientation.Ball L => (⟨finiteCapInclusion hL hδ f (fun i => (hf i).injective) hdisj ⟨b, y⟩, hb⟩ : finiteCapRetained hL hδ f hf hdisj R)) (finiteRetainedCapInclusion_mfderiv_bijective I hdim hL hδ f hf hdisj hs R b hb) x).toLinearEquiv
            ((closedBallSmoothOrientation hL (oE b)).val x) = oRet.val ⟨finiteCapInclusion hL hδ f (fun i => (hf i).injective) hdisj ⟨b, x⟩, hb⟩) ∧
        (∀ (b : ι × Bool) (hb : cuttingSphereComponent hδ f hf hdisj b ∈ Rᶜ) (x : SelectedInclusionOrientation.Ball L),
          tangentOrientationEquiv (differentialEquivOfBijective (𝓡∂ 3) (𝓡 3) (fun y : SelectedInclusionOrientation.Ball L => (⟨finiteCapInclusion hL hδ f (fun i => (hf i).injective) hdisj ⟨b, y⟩, hb⟩ : finiteCapRetained hL hδ f hf hdisj Rᶜ)) (finiteRetainedCapInclusion_mfderiv_bijective I hdim hL hδ f hf hdisj hs Rᶜ b hb) x).toLinearEquiv
            ((closedBallSmoothOrientation hL (oE b)).val x) = oDisc.val ⟨finiteCapInclusion hL hδ f (fun i => (hf i).injective) hdisj ⟨b, x⟩, hb⟩) := by
  let : LocallyPathConnectedSpace M := originalModel_locallyPathConnected I hdim
  let := closedBallChartedSpace hL
  let := closedBall_isManifold hL
  let : ChartedSpace DifferentialGeometry.Manifold.ProdModel (cutCore f) := cutCoreBoundaryChartedSpace I hdim hδ f hf hdisj
  let : IsManifold SelectedInclusionOrientation.halfSpaceProdModel ∞ (cutCore f) := cutCore_isManifold I hdim hδ f hf hdisj hs
  let : ChartedSpace DifferentialGeometry.Manifold.ProdModel (retainedCore f R) := retainedCoreChartedSpace I hdim hδ f hf hdisj R
  let : IsManifold SelectedInclusionOrientation.halfSpaceProdModel ∞ (retainedCore f R) := retainedCore_isManifold I hdim hδ f hf hdisj R hs
  let : ChartedSpace DifferentialGeometry.Manifold.ProdModel (retainedCore f Rᶜ) := retainedCoreChartedSpace I hdim hδ f hf hdisj Rᶜ
  let : IsManifold SelectedInclusionOrientation.halfSpaceProdModel ∞ (retainedCore f Rᶜ) := retainedCore_isManifold I hdim hδ f hf hdisj Rᶜ hs
  let : ChartedSpace SelectedInclusionOrientation.E3 OrientedQ := finiteCapChartedSpace I hdim hL hδ f hf hdisj
  let : IsManifold (𝓡 3) ∞ OrientedQ := finiteCapQuotient_isManifold hdim hL hδ f hf hdisj hs
  let F := finiteCapSelectedDiffeomorph I hdim hL hδ f hf hdisj R
  have hSource := exists_finiteCapSelectedSmoothOrientations I hdim hL hδ f hf hdisj hs R o
  dsimp only at hSource
  dsimp only
  obtain ⟨oE, oQ, oRet, oDisc, oSum, hData⟩ := hSource
  have hCore := hData.2.2.2.2.1
  have hBall := hData.2.2.2.2.2.1
  have hRet := hData.2.2.2.2.2.2.1
  have hDisc := hData.2.2.2.2.2.2.2.1
  refine ⟨oE, oQ, oRet, oDisc, oSum,
    hData.1,
    hData.2.1,
    hData.2.2.1,
    hData.2.2.2.1,
    hData.2.2.2.2.1,
    hData.2.2.2.2.2.1,
    hData.2.2.2.2.2.2.1,
    hData.2.2.2.2.2.2.2.1,
    hData.2.2.2.2.2.2.2.2.1,
    hData.2.2.2.2.2.2.2.2.2.1,
    hData.2.2.2.2.2.2.2.2.2.2.1,
    hData.2.2.2.2.2.2.2.2.2.2.2, ?_, ?_, ?_, ?_⟩
  · intro p
    have he : differentialEquivOfBijective SelectedInclusionOrientation.halfSpaceProdModel (𝓡 3) (finiteRetainedCoreInclusion hL hδ f hf hdisj R) (finiteRetainedCoreInclusion_mfderiv_bijective I hdim hL hδ f hf hdisj hs R) p = differentialEquivOfBijective SelectedInclusionOrientation.halfSpaceProdModel (𝓡 3) (finiteCoreInclusion hL hδ f (fun i => (hf i).injective) hdisj) (finiteCoreInclusion_mfderiv_bijective I hdim hL hδ f hf hdisj hs) p.val := by
      apply ContinuousLinearEquiv.ext
      funext v
      exact congrArg (fun d : ER →L[ℝ] SelectedInclusionOrientation.E3 => d v)
        (finiteRetainedCoreInclusion_mfderiv_eq_original I hdim hL hδ f hf hdisj hs R p)
    rw [he, retainedCoreSmoothOrientation_apply I hdim hδ f hf hdisj hs R o p]
    exact (hCore p.val).trans (hRet (finiteRetainedCoreInclusion hL hδ f hf hdisj R p)).symm
  · intro p
    have he : differentialEquivOfBijective SelectedInclusionOrientation.halfSpaceProdModel (𝓡 3) (finiteRetainedCoreInclusion hL hδ f hf hdisj Rᶜ) (finiteRetainedCoreInclusion_mfderiv_bijective I hdim hL hδ f hf hdisj hs Rᶜ) p = differentialEquivOfBijective SelectedInclusionOrientation.halfSpaceProdModel (𝓡 3) (finiteCoreInclusion hL hδ f (fun i => (hf i).injective) hdisj) (finiteCoreInclusion_mfderiv_bijective I hdim hL hδ f hf hdisj hs) p.val := by
      apply ContinuousLinearEquiv.ext
      funext v
      exact congrArg (fun d : ER →L[ℝ] SelectedInclusionOrientation.E3 => d v)
        (finiteRetainedCoreInclusion_mfderiv_eq_original I hdim hL hδ f hf hdisj hs Rᶜ p)
    rw [he, retainedCoreSmoothOrientation_apply I hdim hδ f hf hdisj hs Rᶜ o p]
    exact (hCore p.val).trans (hDisc (finiteRetainedCoreInclusion hL hδ f hf hdisj Rᶜ p)).symm
  · intro b hb x
    have he : differentialEquivOfBijective (𝓡∂ 3) (𝓡 3) (fun y : SelectedInclusionOrientation.Ball L => (⟨finiteCapInclusion hL hδ f (fun i => (hf i).injective) hdisj ⟨b, y⟩, hb⟩ : finiteCapRetained hL hδ f hf hdisj R)) (finiteRetainedCapInclusion_mfderiv_bijective I hdim hL hδ f hf hdisj hs R b hb) x = differentialEquivOfBijective (𝓡∂ 3) (𝓡 3) (fun y : SelectedInclusionOrientation.Ball L => finiteCapInclusion hL hδ f (fun i => (hf i).injective) hdisj ⟨b, y⟩) (finiteCapInclusion_ball_mfderiv_bijective I hdim hL hδ f hf hdisj hs b) x := by
      apply ContinuousLinearEquiv.ext
      funext v
      exact congrArg (fun d : SelectedInclusionOrientation.E3 →L[ℝ] SelectedInclusionOrientation.E3 => d v)
        (finiteRetainedCapInclusion_mfderiv_eq_original I hdim hL hδ f hf hdisj hs R b hb x)
    rw [he]
    exact (hBall b x).trans (hRet ⟨finiteCapInclusion hL hδ f (fun i => (hf i).injective) hdisj ⟨b, x⟩, hb⟩).symm
  · intro b hb x
    have he : differentialEquivOfBijective (𝓡∂ 3) (𝓡 3) (fun y : SelectedInclusionOrientation.Ball L => (⟨finiteCapInclusion hL hδ f (fun i => (hf i).injective) hdisj ⟨b, y⟩, hb⟩ : finiteCapRetained hL hδ f hf hdisj Rᶜ)) (finiteRetainedCapInclusion_mfderiv_bijective I hdim hL hδ f hf hdisj hs Rᶜ b hb) x = differentialEquivOfBijective (𝓡∂ 3) (𝓡 3) (fun y : SelectedInclusionOrientation.Ball L => finiteCapInclusion hL hδ f (fun i => (hf i).injective) hdisj ⟨b, y⟩) (finiteCapInclusion_ball_mfderiv_bijective I hdim hL hδ f hf hdisj hs b) x := by
      apply ContinuousLinearEquiv.ext
      funext v
      exact congrArg (fun d : SelectedInclusionOrientation.E3 →L[ℝ] SelectedInclusionOrientation.E3 => d v)
        (finiteRetainedCapInclusion_mfderiv_eq_original I hdim hL hδ f hf hdisj hs Rᶜ b hb x)
    rw [he]
    exact (hBall b x).trans (hDisc ⟨finiteCapInclusion hL hδ f (fun i => (hf i).injective) hdisj ⟨b, x⟩, hb⟩).symm
end DifferentialGeometry.Topology.ThreeManifold.Surgery
