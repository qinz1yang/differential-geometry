module

public import DifferentialGeometry.Topology.Manifold.EuclideanHalfSpaceProd
public import DifferentialGeometry.Topology.Manifold.CylinderCollar.Coordinates
public import DifferentialGeometry.Geometry.Boundary.Model.NonemptyBoundaryH
public import DifferentialGeometry.Topology.ThreeManifold.Surgery.FiniteCap.FiniteCutCapGeometry
import all DifferentialGeometry.Topology.Manifold.Attachment.RadialCollarOrientation
import all DifferentialGeometry.Topology.ThreeManifold.Surgery.FiniteCap.CuttingCollarOrientation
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
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Basic.FunLike.Equiv
import all Mathlib.Data.Set.BooleanAlgebra
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
import all Mathlib.LinearAlgebra.Ray
import all Mathlib.Order.Notation
import all Mathlib.RingTheory.Finiteness.Prod
import all Mathlib.RingTheory.Flat.TorsionFree
import all Mathlib.RingTheory.SimpleRing.Basic
import all Mathlib.RingTheory.SimpleRing.Principal
public import DifferentialGeometry.Analysis.LinearAlgebra.FinrankIdentities
public import DifferentialGeometry.Topology.Manifold.OpenSubtypeDifferential
public import DifferentialGeometry.Topology.Manifold.SmoothOrientationOpen
public import DifferentialGeometry.Topology.ThreeManifold.Surgery.FiniteCap.CutCoreOrientation
public import DifferentialGeometry.Topology.ThreeManifold.Surgery.FiniteCap.FiniteCapSelectedOrientation
import all DifferentialGeometry.Topology.ThreeManifold.Surgery.FiniteCap.FiniteCapSelectedOrientation
public import DifferentialGeometry.Topology.Manifold.ClosedBallInducedBoundaryOrientation
public import DifferentialGeometry.Topology.ThreeManifold.Surgery.FiniteCap.NativeCoreInducedBoundaryOrientation

@[expose] public section

section

set_option autoImplicit false
noncomputable section
open Set Function TopologicalSpace Manifold
open DifferentialGeometry.Geometry.Neck DifferentialGeometry.Topology.Manifold
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Topology.ThreeManifold.Surgery
abbrev FiniteCap.OrientedFiniteCutCapGeometry.SelectedInclusionDifferential.E3 := EuclideanSpace ℝ (Fin 3)
abbrev FiniteCap.OrientedFiniteCutCapGeometry.SelectedInclusionDifferential.E2 := EuclideanSpace ℝ (Fin 2)
abbrev FiniteCap.OrientedFiniteCutCapGeometry.SelectedInclusionDifferential.halfSpaceProdModel := (𝓡 2).prod (𝓡∂ 1)
abbrev FiniteCap.OrientedFiniteCutCapGeometry.SelectedInclusionDifferential.Ball (L : ℝ) := {x : SelectedInclusionDifferential.E3 // ‖x‖ ≤ L}
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
variable [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
variable {ι : Type*} [Finite ι] {precision : ι → ℝ} {L : ℝ}
variable (hdim : Module.finrank ℝ E = 3) (hL : 0 < L) (hδ : ∀ i, 0 < precision i)
variable (f : ∀ i : ι, bufferedCylinder (precision i) → M)
variable (hf : ∀ i, _root_.Topology.IsOpenEmbedding (f i))
variable (hdisj : Pairwise (fun i j => Disjoint (range (f i)) (range (f j))))
variable (hs : ∀ i, IsLocalDiffeomorph SphereCylinderModel I ∞ (f i))
local notation "SelectedDerivativeQ" => FiniteCapQuotient hL hδ f (fun i => _root_.Topology.IsEmbedding.injective (_root_.Topology.IsOpenEmbedding.toIsEmbedding (hf i))) hdisj

include hs in
theorem finiteRetainedCoreInclusion_mfderiv_eq_original
    (R : Set (ConnectedComponents (cutCore f))) (p : retainedCore f R) :
    let : LocallyPathConnectedSpace M := originalModel_locallyPathConnected I hdim
    let : ChartedSpace DifferentialGeometry.Manifold.ProdModel (cutCore f) := cutCoreBoundaryChartedSpace I hdim hδ f hf hdisj
    let : ChartedSpace DifferentialGeometry.Manifold.ProdModel (retainedCore f R) := retainedCoreChartedSpace I hdim hδ f hf hdisj R
    let : ChartedSpace FiniteCap.OrientedFiniteCutCapGeometry.SelectedInclusionDifferential.E3 SelectedDerivativeQ := finiteCapChartedSpace I hdim hL hδ f hf hdisj
    mfderiv FiniteCap.OrientedFiniteCutCapGeometry.SelectedInclusionDifferential.halfSpaceProdModel (𝓡 3) (finiteRetainedCoreInclusion hL hδ f hf hdisj R) p =
      mfderiv FiniteCap.OrientedFiniteCutCapGeometry.SelectedInclusionDifferential.halfSpaceProdModel (𝓡 3) (finiteCoreInclusion hL hδ f (fun i => (hf i).injective) hdisj) p.val := by
  let : LocallyPathConnectedSpace M := originalModel_locallyPathConnected I hdim
  let : ChartedSpace DifferentialGeometry.Manifold.ProdModel (cutCore f) := cutCoreBoundaryChartedSpace I hdim hδ f hf hdisj
  let : ChartedSpace DifferentialGeometry.Manifold.ProdModel (retainedCore f R) := retainedCoreChartedSpace I hdim hδ f hf hdisj R
  let : ChartedSpace FiniteCap.OrientedFiniteCutCapGeometry.SelectedInclusionDifferential.E3 SelectedDerivativeQ := finiteCapChartedSpace I hdim hL hδ f hf hdisj
  have ht := mfderiv_comp_open_val FiniteCap.OrientedFiniteCutCapGeometry.SelectedInclusionDifferential.halfSpaceProdModel (𝓡 3) (finiteCapRetained hL hδ f hf hdisj R)
    (finiteRetainedCoreInclusion hL hδ f hf hdisj R)
    (finiteRetainedCoreInclusion_isSmoothEmbedding I hdim hL hδ f hf hdisj hs R).contMDiff p
  have hs' := DifferentialGeometry.mfderiv_restrict_open (I := FiniteCap.OrientedFiniteCutCapGeometry.SelectedInclusionDifferential.halfSpaceProdModel) (J := 𝓡 3)
    (finiteCoreInclusion hL hδ f (fun i => (hf i).injective) hdisj)
    (retainedCoreOpen I hdim hδ f hf hdisj R) p
  exact ht.symm.trans hs'

include hs in
theorem finiteRetainedCoreInclusion_mfderiv_bijective
    (R : Set (ConnectedComponents (cutCore f))) (p : retainedCore f R) :
    let : LocallyPathConnectedSpace M := originalModel_locallyPathConnected I hdim
    let : ChartedSpace DifferentialGeometry.Manifold.ProdModel (retainedCore f R) := retainedCoreChartedSpace I hdim hδ f hf hdisj R
    let : ChartedSpace FiniteCap.OrientedFiniteCutCapGeometry.SelectedInclusionDifferential.E3 SelectedDerivativeQ := finiteCapChartedSpace I hdim hL hδ f hf hdisj
    Bijective (mfderiv FiniteCap.OrientedFiniteCutCapGeometry.SelectedInclusionDifferential.halfSpaceProdModel (𝓡 3) (finiteRetainedCoreInclusion hL hδ f hf hdisj R) p) := by
  let : LocallyPathConnectedSpace M := originalModel_locallyPathConnected I hdim
  let : ChartedSpace DifferentialGeometry.Manifold.ProdModel (cutCore f) := cutCoreBoundaryChartedSpace I hdim hδ f hf hdisj
  let : ChartedSpace DifferentialGeometry.Manifold.ProdModel (retainedCore f R) := retainedCoreChartedSpace I hdim hδ f hf hdisj R
  let : ChartedSpace FiniteCap.OrientedFiniteCutCapGeometry.SelectedInclusionDifferential.E3 SelectedDerivativeQ := finiteCapChartedSpace I hdim hL hδ f hf hdisj
  dsimp only
  rw [finiteRetainedCoreInclusion_mfderiv_eq_original I hdim hL hδ f hf hdisj hs R p]
  exact finiteCoreInclusion_mfderiv_bijective I hdim hL hδ f hf hdisj hs p.val

def retainedCoreSmoothOrientation (R : Set (ConnectedComponents (cutCore f))) (o : SmoothOrientation I M) :
    let : ChartedSpace DifferentialGeometry.Manifold.ProdModel (retainedCore f R) := retainedCoreChartedSpace I hdim hδ f hf hdisj R
    let : IsManifold FiniteCap.OrientedFiniteCutCapGeometry.SelectedInclusionDifferential.halfSpaceProdModel ∞ (retainedCore f R) := retainedCore_isManifold I hdim hδ f hf hdisj R hs
    SmoothOrientation FiniteCap.OrientedFiniteCutCapGeometry.SelectedInclusionDifferential.halfSpaceProdModel (retainedCore f R) := by
  let : ChartedSpace DifferentialGeometry.Manifold.ProdModel (cutCore f) := cutCoreBoundaryChartedSpace I hdim hδ f hf hdisj
  let : IsManifold FiniteCap.OrientedFiniteCutCapGeometry.SelectedInclusionDifferential.halfSpaceProdModel ∞ (cutCore f) := cutCore_isManifold I hdim hδ f hf hdisj hs
  let : ChartedSpace DifferentialGeometry.Manifold.ProdModel (retainedCore f R) := retainedCoreChartedSpace I hdim hδ f hf hdisj R
  let : IsManifold FiniteCap.OrientedFiniteCutCapGeometry.SelectedInclusionDifferential.halfSpaceProdModel ∞ (retainedCore f R) := retainedCore_isManifold I hdim hδ f hf hdisj R hs
  exact restrictSmoothOrientation FiniteCap.OrientedFiniteCutCapGeometry.SelectedInclusionDifferential.halfSpaceProdModel (retainedCoreOpen I hdim hδ f hf hdisj R)
    (cutCoreSmoothOrientation I hdim hδ f hf hdisj hs o)

theorem retainedCoreSmoothOrientation_apply (R : Set (ConnectedComponents (cutCore f))) (o : SmoothOrientation I M)
    (p : retainedCore f R) :
    let : ChartedSpace DifferentialGeometry.Manifold.ProdModel (cutCore f) := cutCoreBoundaryChartedSpace I hdim hδ f hf hdisj
    let : IsManifold FiniteCap.OrientedFiniteCutCapGeometry.SelectedInclusionDifferential.halfSpaceProdModel ∞ (cutCore f) := cutCore_isManifold I hdim hδ f hf hdisj hs
    let : ChartedSpace DifferentialGeometry.Manifold.ProdModel (retainedCore f R) := retainedCoreChartedSpace I hdim hδ f hf hdisj R
    let : IsManifold FiniteCap.OrientedFiniteCutCapGeometry.SelectedInclusionDifferential.halfSpaceProdModel ∞ (retainedCore f R) := retainedCore_isManifold I hdim hδ f hf hdisj R hs
    (retainedCoreSmoothOrientation I hdim hδ f hf hdisj hs R o).val p =
      (cutCoreSmoothOrientation I hdim hδ f hf hdisj hs o).val p.val := rfl

include hs in
theorem finiteRetainedCapInclusion_mfderiv_eq_original
    (R : Set (ConnectedComponents (cutCore f))) (b : ι × Bool)
    (hb : cuttingSphereComponent hδ f hf hdisj b ∈ R) (x : FiniteCap.OrientedFiniteCutCapGeometry.SelectedInclusionDifferential.Ball L) :
    let : LocallyPathConnectedSpace M := originalModel_locallyPathConnected I hdim
    letI := closedBallChartedSpace hL
    let : ChartedSpace FiniteCap.OrientedFiniteCutCapGeometry.SelectedInclusionDifferential.E3 SelectedDerivativeQ := finiteCapChartedSpace I hdim hL hδ f hf hdisj
    mfderiv (𝓡∂ 3) (𝓡 3)
      (fun y : FiniteCap.OrientedFiniteCutCapGeometry.SelectedInclusionDifferential.Ball L => (⟨finiteCapInclusion hL hδ f (fun i => (hf i).injective) hdisj ⟨b, y⟩, hb⟩ :
        finiteCapRetained hL hδ f hf hdisj R)) x =
      mfderiv (𝓡∂ 3) (𝓡 3)
        (fun y : FiniteCap.OrientedFiniteCutCapGeometry.SelectedInclusionDifferential.Ball L => finiteCapInclusion hL hδ f (fun i => (hf i).injective) hdisj ⟨b, y⟩) x := by
  let : LocallyPathConnectedSpace M := originalModel_locallyPathConnected I hdim
  let := closedBallChartedSpace hL
  let : ChartedSpace FiniteCap.OrientedFiniteCutCapGeometry.SelectedInclusionDifferential.E3 SelectedDerivativeQ := finiteCapChartedSpace I hdim hL hδ f hf hdisj
  exact (mfderiv_comp_open_val (𝓡∂ 3) (𝓡 3) (finiteCapRetained hL hδ f hf hdisj R) _
    (finiteRetainedCapInclusion_isSmoothEmbedding I hdim hL hδ f hf hdisj hs R b hb).contMDiff x).symm

include hs in
theorem finiteRetainedCapInclusion_mfderiv_bijective
    (R : Set (ConnectedComponents (cutCore f))) (b : ι × Bool)
    (hb : cuttingSphereComponent hδ f hf hdisj b ∈ R) (x : FiniteCap.OrientedFiniteCutCapGeometry.SelectedInclusionDifferential.Ball L) :
    let : LocallyPathConnectedSpace M := originalModel_locallyPathConnected I hdim
    letI := closedBallChartedSpace hL
    let : ChartedSpace FiniteCap.OrientedFiniteCutCapGeometry.SelectedInclusionDifferential.E3 SelectedDerivativeQ := finiteCapChartedSpace I hdim hL hδ f hf hdisj
    Bijective (mfderiv (𝓡∂ 3) (𝓡 3)
      (fun y : FiniteCap.OrientedFiniteCutCapGeometry.SelectedInclusionDifferential.Ball L => (⟨finiteCapInclusion hL hδ f (fun i => (hf i).injective) hdisj ⟨b, y⟩, hb⟩ :
        finiteCapRetained hL hδ f hf hdisj R)) x) := by
  let : LocallyPathConnectedSpace M := originalModel_locallyPathConnected I hdim
  let := closedBallChartedSpace hL
  let : ChartedSpace FiniteCap.OrientedFiniteCutCapGeometry.SelectedInclusionDifferential.E3 SelectedDerivativeQ := finiteCapChartedSpace I hdim hL hδ f hf hdisj
  dsimp only
  rw [finiteRetainedCapInclusion_mfderiv_eq_original I hdim hL hδ f hf hdisj hs R b hb x]
  exact finiteCapInclusion_ball_mfderiv_bijective I hdim hL hδ f hf hdisj hs b x
end DifferentialGeometry.Topology.ThreeManifold.Surgery
end
end
section

set_option autoImplicit false
noncomputable section
open Set Function TopologicalSpace Manifold
open DifferentialGeometry.Geometry.Neck DifferentialGeometry.Topology.Manifold DifferentialGeometry.Topology.Manifold.Attachment
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Topology.ThreeManifold.Surgery
abbrev FiniteCap.OrientedFiniteCutCapGeometry.SelectedInclusionOrientation.E3 := EuclideanSpace ℝ (Fin 3)
abbrev FiniteCap.OrientedFiniteCutCapGeometry.SelectedInclusionOrientation.Ball (L : ℝ) := {x : SelectedInclusionOrientation.E3 // ‖x‖ ≤ L}
abbrev FiniteCap.OrientedFiniteCutCapGeometry.SelectedInclusionOrientation.E2 := EuclideanSpace ℝ (Fin 2)
private abbrev ER := FiniteCap.OrientedFiniteCutCapGeometry.SelectedInclusionOrientation.E2 × EuclideanSpace ℝ (Fin 1)
abbrev FiniteCap.OrientedFiniteCutCapGeometry.SelectedInclusionOrientation.halfSpaceProdModel := (𝓡 2).prod (𝓡∂ 1)
abbrev FiniteCap.OrientedFiniteCutCapGeometry.SelectedInclusionOrientation.S2 := Metric.sphere (0 : SelectedInclusionOrientation.E3) 1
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
    let : IsManifold FiniteCap.OrientedFiniteCutCapGeometry.SelectedInclusionOrientation.halfSpaceProdModel ∞ (cutCore f) := cutCore_isManifold I hdim hδ f hf hdisj hs
    let : ChartedSpace DifferentialGeometry.Manifold.ProdModel (retainedCore f R) := retainedCoreChartedSpace I hdim hδ f hf hdisj R
    let : IsManifold FiniteCap.OrientedFiniteCutCapGeometry.SelectedInclusionOrientation.halfSpaceProdModel ∞ (retainedCore f R) := retainedCore_isManifold I hdim hδ f hf hdisj R hs
    let : ChartedSpace DifferentialGeometry.Manifold.ProdModel (retainedCore f Rᶜ) := retainedCoreChartedSpace I hdim hδ f hf hdisj Rᶜ
    let : IsManifold FiniteCap.OrientedFiniteCutCapGeometry.SelectedInclusionOrientation.halfSpaceProdModel ∞ (retainedCore f Rᶜ) := retainedCore_isManifold I hdim hδ f hf hdisj Rᶜ hs
    let : ChartedSpace FiniteCap.OrientedFiniteCutCapGeometry.SelectedInclusionOrientation.E3 OrientedQ := finiteCapChartedSpace I hdim hL hδ f hf hdisj
    let : IsManifold (𝓡 3) ∞ OrientedQ := finiteCapQuotient_isManifold hdim hL hδ f hf hdisj hs
    let F := finiteCapSelectedDiffeomorph I hdim hL hδ f hf hdisj R
    ∃ oE : (ι × Bool) → Orientation ℝ FiniteCap.OrientedFiniteCutCapGeometry.SelectedInclusionOrientation.E3 (Fin (Module.finrank ℝ FiniteCap.OrientedFiniteCutCapGeometry.SelectedInclusionOrientation.E3)),
      ∃ oQ : SmoothOrientation (𝓡 3) OrientedQ,
      ∃ oRet : SmoothOrientation (𝓡 3) (finiteCapRetained hL hδ f hf hdisj R),
      ∃ oDisc : SmoothOrientation (𝓡 3) (finiteCapDiscarded hL hδ f hf hdisj R),
      ∃ oSum : SmoothOrientation (𝓡 3)
        (finiteCapRetained hL hδ f hf hdisj R ⊕ finiteCapDiscarded hL hδ f hf hdisj R),
        (∀ b, oE b = (Module.finBasis ℝ FiniteCap.OrientedFiniteCutCapGeometry.SelectedInclusionOrientation.E3).orientation ∨ oE b = -(Module.finBasis ℝ FiniteCap.OrientedFiniteCutCapGeometry.SelectedInclusionOrientation.E3).orientation) ∧
        (∀ b : ι × Bool,
          letI := halfClosedIntervalChartedSpace (cuttingCollarWidth_pos (hδ b.1))
          letI := halfClosedInterval_isManifold (cuttingCollarWidth_pos (hδ b.1))
          ∀ q : FiniteCap.OrientedFiniteCutCapGeometry.SelectedInclusionOrientation.S2 × Ico (0 : ℝ) (cuttingCollarWidth (precision b.1)),
            (radialCollarSmoothOrientation hL (cuttingCollarWidth_pos (hδ b.1)) (oE b)).val q =
              (cuttingCollarSmoothOrientation I hdim hδ f hf hdisj hs b o).val q) ∧
        (∀ p : finiteCoreInteriorOpens hL hδ f hf hdisj,
          oQ.val p.val = (finiteOldSmoothOrientation I hdim hL hδ f hf hdisj hs o).val p) ∧
        (∀ (b : ι × Bool) (p : finiteCapNeighborhoodOpens hL hδ f hf hdisj b),
          oQ.val p.val = (finiteCapNeighborhoodSmoothOrientation I hdim hL hδ f hf hdisj hs b (oE b)).val p) ∧
        (∀ p : cutCore f,
          tangentOrientationEquiv (differentialEquivOfBijective FiniteCap.OrientedFiniteCutCapGeometry.SelectedInclusionOrientation.halfSpaceProdModel (𝓡 3)
            (finiteCoreInclusion hL hδ f (fun i => (hf i).injective) hdisj)
            (finiteCoreInclusion_mfderiv_bijective I hdim hL hδ f hf hdisj hs) p).toLinearEquiv
              ((cutCoreSmoothOrientation I hdim hδ f hf hdisj hs o).val p) =
                oQ.val (finiteCoreInclusion hL hδ f (fun i => (hf i).injective) hdisj p) ) ∧
        (∀ (b : ι × Bool) (x : FiniteCap.OrientedFiniteCutCapGeometry.SelectedInclusionOrientation.Ball L),
          tangentOrientationEquiv (differentialEquivOfBijective (𝓡∂ 3) (𝓡 3)
            (fun y : FiniteCap.OrientedFiniteCutCapGeometry.SelectedInclusionOrientation.Ball L => finiteCapInclusion hL hδ f (fun i => (hf i).injective) hdisj ⟨b, y⟩)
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
          tangentOrientationEquiv (differentialEquivOfBijective FiniteCap.OrientedFiniteCutCapGeometry.SelectedInclusionOrientation.halfSpaceProdModel (𝓡 3) (finiteRetainedCoreInclusion hL hδ f hf hdisj R) (finiteRetainedCoreInclusion_mfderiv_bijective I hdim hL hδ f hf hdisj hs R) p).toLinearEquiv
            ((retainedCoreSmoothOrientation I hdim hδ f hf hdisj hs R o).val p) =
              oRet.val (finiteRetainedCoreInclusion hL hδ f hf hdisj R p)) ∧
        (∀ p : retainedCore f Rᶜ,
          tangentOrientationEquiv (differentialEquivOfBijective FiniteCap.OrientedFiniteCutCapGeometry.SelectedInclusionOrientation.halfSpaceProdModel (𝓡 3) (finiteRetainedCoreInclusion hL hδ f hf hdisj Rᶜ) (finiteRetainedCoreInclusion_mfderiv_bijective I hdim hL hδ f hf hdisj hs Rᶜ) p).toLinearEquiv
            ((retainedCoreSmoothOrientation I hdim hδ f hf hdisj hs Rᶜ o).val p) =
              oDisc.val (finiteRetainedCoreInclusion hL hδ f hf hdisj Rᶜ p)) ∧
        (∀ (b : ι × Bool) (hb : cuttingSphereComponent hδ f hf hdisj b ∈ R) (x : FiniteCap.OrientedFiniteCutCapGeometry.SelectedInclusionOrientation.Ball L),
          tangentOrientationEquiv (differentialEquivOfBijective (𝓡∂ 3) (𝓡 3) (fun y : FiniteCap.OrientedFiniteCutCapGeometry.SelectedInclusionOrientation.Ball L => (⟨finiteCapInclusion hL hδ f (fun i => (hf i).injective) hdisj ⟨b, y⟩, hb⟩ : finiteCapRetained hL hδ f hf hdisj R)) (finiteRetainedCapInclusion_mfderiv_bijective I hdim hL hδ f hf hdisj hs R b hb) x).toLinearEquiv
            ((closedBallSmoothOrientation hL (oE b)).val x) = oRet.val ⟨finiteCapInclusion hL hδ f (fun i => (hf i).injective) hdisj ⟨b, x⟩, hb⟩) ∧
        (∀ (b : ι × Bool) (hb : cuttingSphereComponent hδ f hf hdisj b ∈ Rᶜ) (x : FiniteCap.OrientedFiniteCutCapGeometry.SelectedInclusionOrientation.Ball L),
          tangentOrientationEquiv (differentialEquivOfBijective (𝓡∂ 3) (𝓡 3) (fun y : FiniteCap.OrientedFiniteCutCapGeometry.SelectedInclusionOrientation.Ball L => (⟨finiteCapInclusion hL hδ f (fun i => (hf i).injective) hdisj ⟨b, y⟩, hb⟩ : finiteCapRetained hL hδ f hf hdisj Rᶜ)) (finiteRetainedCapInclusion_mfderiv_bijective I hdim hL hδ f hf hdisj hs Rᶜ b hb) x).toLinearEquiv
            ((closedBallSmoothOrientation hL (oE b)).val x) = oDisc.val ⟨finiteCapInclusion hL hδ f (fun i => (hf i).injective) hdisj ⟨b, x⟩, hb⟩) := by
  let : LocallyPathConnectedSpace M := originalModel_locallyPathConnected I hdim
  let := closedBallChartedSpace hL
  let := closedBall_isManifold hL
  let : ChartedSpace DifferentialGeometry.Manifold.ProdModel (cutCore f) := cutCoreBoundaryChartedSpace I hdim hδ f hf hdisj
  let : IsManifold FiniteCap.OrientedFiniteCutCapGeometry.SelectedInclusionOrientation.halfSpaceProdModel ∞ (cutCore f) := cutCore_isManifold I hdim hδ f hf hdisj hs
  let : ChartedSpace DifferentialGeometry.Manifold.ProdModel (retainedCore f R) := retainedCoreChartedSpace I hdim hδ f hf hdisj R
  let : IsManifold FiniteCap.OrientedFiniteCutCapGeometry.SelectedInclusionOrientation.halfSpaceProdModel ∞ (retainedCore f R) := retainedCore_isManifold I hdim hδ f hf hdisj R hs
  let : ChartedSpace DifferentialGeometry.Manifold.ProdModel (retainedCore f Rᶜ) := retainedCoreChartedSpace I hdim hδ f hf hdisj Rᶜ
  let : IsManifold FiniteCap.OrientedFiniteCutCapGeometry.SelectedInclusionOrientation.halfSpaceProdModel ∞ (retainedCore f Rᶜ) := retainedCore_isManifold I hdim hδ f hf hdisj Rᶜ hs
  let : ChartedSpace FiniteCap.OrientedFiniteCutCapGeometry.SelectedInclusionOrientation.E3 OrientedQ := finiteCapChartedSpace I hdim hL hδ f hf hdisj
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
    have he : differentialEquivOfBijective FiniteCap.OrientedFiniteCutCapGeometry.SelectedInclusionOrientation.halfSpaceProdModel (𝓡 3) (finiteRetainedCoreInclusion hL hδ f hf hdisj R) (finiteRetainedCoreInclusion_mfderiv_bijective I hdim hL hδ f hf hdisj hs R) p = differentialEquivOfBijective FiniteCap.OrientedFiniteCutCapGeometry.SelectedInclusionOrientation.halfSpaceProdModel (𝓡 3) (finiteCoreInclusion hL hδ f (fun i => (hf i).injective) hdisj) (finiteCoreInclusion_mfderiv_bijective I hdim hL hδ f hf hdisj hs) p.val := by
      apply ContinuousLinearEquiv.ext
      funext v
      exact congrArg (fun d : ER →L[ℝ] FiniteCap.OrientedFiniteCutCapGeometry.SelectedInclusionOrientation.E3 => d v)
        (finiteRetainedCoreInclusion_mfderiv_eq_original I hdim hL hδ f hf hdisj hs R p)
    rw [he, retainedCoreSmoothOrientation_apply I hdim hδ f hf hdisj hs R o p]
    exact (hCore p.val).trans (hRet (finiteRetainedCoreInclusion hL hδ f hf hdisj R p)).symm
  · intro p
    have he : differentialEquivOfBijective FiniteCap.OrientedFiniteCutCapGeometry.SelectedInclusionOrientation.halfSpaceProdModel (𝓡 3) (finiteRetainedCoreInclusion hL hδ f hf hdisj Rᶜ) (finiteRetainedCoreInclusion_mfderiv_bijective I hdim hL hδ f hf hdisj hs Rᶜ) p = differentialEquivOfBijective FiniteCap.OrientedFiniteCutCapGeometry.SelectedInclusionOrientation.halfSpaceProdModel (𝓡 3) (finiteCoreInclusion hL hδ f (fun i => (hf i).injective) hdisj) (finiteCoreInclusion_mfderiv_bijective I hdim hL hδ f hf hdisj hs) p.val := by
      apply ContinuousLinearEquiv.ext
      funext v
      exact congrArg (fun d : ER →L[ℝ] FiniteCap.OrientedFiniteCutCapGeometry.SelectedInclusionOrientation.E3 => d v)
        (finiteRetainedCoreInclusion_mfderiv_eq_original I hdim hL hδ f hf hdisj hs Rᶜ p)
    rw [he, retainedCoreSmoothOrientation_apply I hdim hδ f hf hdisj hs Rᶜ o p]
    exact (hCore p.val).trans (hDisc (finiteRetainedCoreInclusion hL hδ f hf hdisj Rᶜ p)).symm
  · intro b hb x
    have he : differentialEquivOfBijective (𝓡∂ 3) (𝓡 3) (fun y : FiniteCap.OrientedFiniteCutCapGeometry.SelectedInclusionOrientation.Ball L => (⟨finiteCapInclusion hL hδ f (fun i => (hf i).injective) hdisj ⟨b, y⟩, hb⟩ : finiteCapRetained hL hδ f hf hdisj R)) (finiteRetainedCapInclusion_mfderiv_bijective I hdim hL hδ f hf hdisj hs R b hb) x = differentialEquivOfBijective (𝓡∂ 3) (𝓡 3) (fun y : FiniteCap.OrientedFiniteCutCapGeometry.SelectedInclusionOrientation.Ball L => finiteCapInclusion hL hδ f (fun i => (hf i).injective) hdisj ⟨b, y⟩) (finiteCapInclusion_ball_mfderiv_bijective I hdim hL hδ f hf hdisj hs b) x := by
      apply ContinuousLinearEquiv.ext
      funext v
      exact congrArg (fun d : FiniteCap.OrientedFiniteCutCapGeometry.SelectedInclusionOrientation.E3 →L[ℝ] FiniteCap.OrientedFiniteCutCapGeometry.SelectedInclusionOrientation.E3 => d v)
        (finiteRetainedCapInclusion_mfderiv_eq_original I hdim hL hδ f hf hdisj hs R b hb x)
    rw [he]
    exact (hBall b x).trans (hRet ⟨finiteCapInclusion hL hδ f (fun i => (hf i).injective) hdisj ⟨b, x⟩, hb⟩).symm
  · intro b hb x
    have he : differentialEquivOfBijective (𝓡∂ 3) (𝓡 3) (fun y : FiniteCap.OrientedFiniteCutCapGeometry.SelectedInclusionOrientation.Ball L => (⟨finiteCapInclusion hL hδ f (fun i => (hf i).injective) hdisj ⟨b, y⟩, hb⟩ : finiteCapRetained hL hδ f hf hdisj Rᶜ)) (finiteRetainedCapInclusion_mfderiv_bijective I hdim hL hδ f hf hdisj hs Rᶜ b hb) x = differentialEquivOfBijective (𝓡∂ 3) (𝓡 3) (fun y : FiniteCap.OrientedFiniteCutCapGeometry.SelectedInclusionOrientation.Ball L => finiteCapInclusion hL hδ f (fun i => (hf i).injective) hdisj ⟨b, y⟩) (finiteCapInclusion_ball_mfderiv_bijective I hdim hL hδ f hf hdisj hs b) x := by
      apply ContinuousLinearEquiv.ext
      funext v
      exact congrArg (fun d : FiniteCap.OrientedFiniteCutCapGeometry.SelectedInclusionOrientation.E3 →L[ℝ] FiniteCap.OrientedFiniteCutCapGeometry.SelectedInclusionOrientation.E3 => d v)
        (finiteRetainedCapInclusion_mfderiv_eq_original I hdim hL hδ f hf hdisj hs Rᶜ b hb x)
    rw [he]
    exact (hBall b x).trans (hDisc ⟨finiteCapInclusion hL hδ f (fun i => (hf i).injective) hdisj ⟨b, x⟩, hb⟩).symm
end DifferentialGeometry.Topology.ThreeManifold.Surgery
end
end
section

noncomputable section
open Set Function Module TopologicalSpace Manifold
open DifferentialGeometry.Geometry.Boundary.Manifold
open DifferentialGeometry.Geometry.Neck DifferentialGeometry.Topology.Manifold DifferentialGeometry.Topology.Manifold.Attachment
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Topology.ThreeManifold.Surgery
abbrev FiniteCap.OrientedFiniteCutCapGeometry.FiniteCapIntrinsicBoundaryOrientation.E3 := EuclideanSpace ℝ (Fin 3)
abbrev FiniteCap.OrientedFiniteCutCapGeometry.FiniteCapIntrinsicBoundaryOrientation.Ball (L : ℝ) := {x : FiniteCapIntrinsicBoundaryOrientation.E3 // ‖x‖ ≤ L}
abbrev FiniteCap.OrientedFiniteCutCapGeometry.FiniteCapIntrinsicBoundaryOrientation.E2 := EuclideanSpace ℝ (Fin 2)
abbrev FiniteCap.OrientedFiniteCutCapGeometry.FiniteCapIntrinsicBoundaryOrientation.halfSpaceProdModel := (𝓡 2).prod (𝓡∂ 1)
abbrev FiniteCap.OrientedFiniteCutCapGeometry.FiniteCapIntrinsicBoundaryOrientation.S2 := Metric.sphere (0 : FiniteCapIntrinsicBoundaryOrientation.E3) 1
local instance FiniteCap.OrientedFiniteCutCapGeometry.FiniteCapIntrinsicBoundaryOrientation.instHasSmoothBoundary : DifferentialGeometry.Geometry.Boundary.Model.HasSmoothBoundary DifferentialGeometry.Manifold.ProdSpace DifferentialGeometry.Manifold.ProdModel FiniteCapIntrinsicBoundaryOrientation.halfSpaceProdModel := productHalfSpaceBoundaryModel
private local instance : Nonempty (DifferentialGeometry.Geometry.Boundary.Model.HasSmoothBoundary.boundaryH FiniteCap.OrientedFiniteCutCapGeometry.FiniteCapIntrinsicBoundaryOrientation.halfSpaceProdModel) := show Nonempty FiniteCap.OrientedFiniteCutCapGeometry.FiniteCapIntrinsicBoundaryOrientation.E2 from inferInstance
local instance FiniteCap.OrientedFiniteCutCapGeometry.FiniteCapIntrinsicBoundaryOrientation.instChartedSpaceE2BoundaryManifoldProdEuclideanSpaceRealFinOfNatNatModelProdEuclideanHalfSpaceIROfIsManifoldSomeENatTop {X : Type*} [TopologicalSpace X] [ChartedSpace DifferentialGeometry.Manifold.ProdModel X] [IsManifold FiniteCapIntrinsicBoundaryOrientation.halfSpaceProdModel ∞ X] :
    ChartedSpace FiniteCapIntrinsicBoundaryOrientation.E2 (BoundaryManifold FiniteCapIntrinsicBoundaryOrientation.halfSpaceProdModel X) := BoundaryManifold.chartedSpace (I := FiniteCapIntrinsicBoundaryOrientation.halfSpaceProdModel)
local instance FiniteCap.OrientedFiniteCutCapGeometry.FiniteCapIntrinsicBoundaryOrientation.instIsManifoldRealEuclideanSpaceFinOfNatNatModelWithCornersSelfSomeENatTopBoundaryManifoldProdModelProdEuclideanHalfSpaceIR {X : Type*} [TopologicalSpace X] [ChartedSpace DifferentialGeometry.Manifold.ProdModel X] [IsManifold FiniteCapIntrinsicBoundaryOrientation.halfSpaceProdModel ∞ X] :
    IsManifold (𝓡 2) ∞ (BoundaryManifold FiniteCapIntrinsicBoundaryOrientation.halfSpaceProdModel X) := BoundaryManifold.isManifold (I := FiniteCapIntrinsicBoundaryOrientation.halfSpaceProdModel)
local instance instChartedSpaceFiniteCapIntrinsicBoundaryOrientation {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X] :
    ChartedSpace FiniteCap.OrientedFiniteCutCapGeometry.FiniteCapIntrinsicBoundaryOrientation.E2 (BoundaryManifold (𝓡∂ 3) X) := BoundaryManifold.chartedSpace (I := 𝓡∂ 3)
local instance instIsManifoldFiniteCapIntrinsicBoundaryOrientation {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X] :
    IsManifold (𝓡 2) ∞ (BoundaryManifold (𝓡∂ 3) X) := BoundaryManifold.isManifold (I := 𝓡∂ 3)

def FiniteCap.OrientedFiniteCutCapGeometry.FiniteCapIntrinsicBoundaryOrientation.b2 : Basis (Fin 2) ℝ FiniteCapIntrinsicBoundaryOrientation.E2 := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
def FiniteCap.OrientedFiniteCutCapGeometry.FiniteCapIntrinsicBoundaryOrientation.i2 : Fin 2 ≃ Fin (Module.finrank ℝ FiniteCapIntrinsicBoundaryOrientation.E2) := finCongr (by simp)
def FiniteCap.OrientedFiniteCutCapGeometry.FiniteCapIntrinsicBoundaryOrientation.i3 : Fin 3 ≃ Fin (Module.finrank ℝ FiniteCapIntrinsicBoundaryOrientation.E3) := finCongr (by simp)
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

theorem exists_finiteCapSelectedSmoothOrientations_with_intrinsic_boundary
    (R : Set (ConnectedComponents (cutCore f))) (o : SmoothOrientation I M) :
    let : LocallyPathConnectedSpace M := originalModel_locallyPathConnected I hdim
    letI := closedBallChartedSpace hL
    letI := closedBall_isManifold hL
    let : ChartedSpace DifferentialGeometry.Manifold.ProdModel (cutCore f) := cutCoreBoundaryChartedSpace I hdim hδ f hf hdisj
    let : IsManifold FiniteCap.OrientedFiniteCutCapGeometry.FiniteCapIntrinsicBoundaryOrientation.halfSpaceProdModel ∞ (cutCore f) := cutCore_isManifold I hdim hδ f hf hdisj hs
    let : ChartedSpace DifferentialGeometry.Manifold.ProdModel (retainedCore f R) := retainedCoreChartedSpace I hdim hδ f hf hdisj R
    let : IsManifold FiniteCap.OrientedFiniteCutCapGeometry.FiniteCapIntrinsicBoundaryOrientation.halfSpaceProdModel ∞ (retainedCore f R) := retainedCore_isManifold I hdim hδ f hf hdisj R hs
    let : ChartedSpace DifferentialGeometry.Manifold.ProdModel (retainedCore f Rᶜ) := retainedCoreChartedSpace I hdim hδ f hf hdisj Rᶜ
    let : IsManifold FiniteCap.OrientedFiniteCutCapGeometry.FiniteCapIntrinsicBoundaryOrientation.halfSpaceProdModel ∞ (retainedCore f Rᶜ) := retainedCore_isManifold I hdim hδ f hf hdisj Rᶜ hs
    let : ChartedSpace FiniteCap.OrientedFiniteCutCapGeometry.FiniteCapIntrinsicBoundaryOrientation.E3 OrientedQ := finiteCapChartedSpace I hdim hL hδ f hf hdisj
    let : IsManifold (𝓡 3) ∞ OrientedQ := finiteCapQuotient_isManifold hdim hL hδ f hf hdisj hs
    let F := finiteCapSelectedDiffeomorph I hdim hL hδ f hf hdisj R
    ∃ oE : (ι × Bool) → Orientation ℝ FiniteCap.OrientedFiniteCutCapGeometry.FiniteCapIntrinsicBoundaryOrientation.E3 (Fin (Module.finrank ℝ FiniteCap.OrientedFiniteCutCapGeometry.FiniteCapIntrinsicBoundaryOrientation.E3)),
      ∃ oQ : SmoothOrientation (𝓡 3) OrientedQ,
      ∃ oRet : SmoothOrientation (𝓡 3) (finiteCapRetained hL hδ f hf hdisj R),
      ∃ oDisc : SmoothOrientation (𝓡 3) (finiteCapDiscarded hL hδ f hf hdisj R),
      ∃ oSum : SmoothOrientation (𝓡 3)
        (finiteCapRetained hL hδ f hf hdisj R ⊕ finiteCapDiscarded hL hδ f hf hdisj R),
      ∃ oN : SmoothOrientation (𝓡 2) (BoundaryManifold FiniteCap.OrientedFiniteCutCapGeometry.FiniteCapIntrinsicBoundaryOrientation.halfSpaceProdModel (cutCore f)),
        (
        (∀ b, oE b = (Module.finBasis ℝ FiniteCap.OrientedFiniteCutCapGeometry.FiniteCapIntrinsicBoundaryOrientation.E3).orientation ∨ oE b = -(Module.finBasis ℝ FiniteCap.OrientedFiniteCutCapGeometry.FiniteCapIntrinsicBoundaryOrientation.E3).orientation) ∧
        (∀ b : ι × Bool,
          letI := halfClosedIntervalChartedSpace (cuttingCollarWidth_pos (hδ b.1))
          letI := halfClosedInterval_isManifold (cuttingCollarWidth_pos (hδ b.1))
          ∀ q : FiniteCap.OrientedFiniteCutCapGeometry.FiniteCapIntrinsicBoundaryOrientation.S2 × Ico (0 : ℝ) (cuttingCollarWidth (precision b.1)),
            (radialCollarSmoothOrientation hL (cuttingCollarWidth_pos (hδ b.1)) (oE b)).val q =
              (cuttingCollarSmoothOrientation I hdim hδ f hf hdisj hs b o).val q) ∧
        (∀ p : finiteCoreInteriorOpens hL hδ f hf hdisj,
          oQ.val p.val = (finiteOldSmoothOrientation I hdim hL hδ f hf hdisj hs o).val p) ∧
        (∀ (b : ι × Bool) (p : finiteCapNeighborhoodOpens hL hδ f hf hdisj b),
          oQ.val p.val = (finiteCapNeighborhoodSmoothOrientation I hdim hL hδ f hf hdisj hs b (oE b)).val p) ∧
        (∀ p : cutCore f,
          tangentOrientationEquiv (differentialEquivOfBijective FiniteCap.OrientedFiniteCutCapGeometry.FiniteCapIntrinsicBoundaryOrientation.halfSpaceProdModel (𝓡 3)
            (finiteCoreInclusion hL hδ f (fun i => (hf i).injective) hdisj)
            (finiteCoreInclusion_mfderiv_bijective I hdim hL hδ f hf hdisj hs) p).toLinearEquiv
              ((cutCoreSmoothOrientation I hdim hδ f hf hdisj hs o).val p) =
                oQ.val (finiteCoreInclusion hL hδ f (fun i => (hf i).injective) hdisj p) ) ∧
        (∀ (b : ι × Bool) (x : FiniteCap.OrientedFiniteCutCapGeometry.FiniteCapIntrinsicBoundaryOrientation.Ball L),
          tangentOrientationEquiv (differentialEquivOfBijective (𝓡∂ 3) (𝓡 3)
            (fun y : FiniteCap.OrientedFiniteCutCapGeometry.FiniteCapIntrinsicBoundaryOrientation.Ball L => finiteCapInclusion hL hδ f (fun i => (hf i).injective) hdisj ⟨b, y⟩)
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
          tangentOrientationEquiv (differentialEquivOfBijective FiniteCap.OrientedFiniteCutCapGeometry.FiniteCapIntrinsicBoundaryOrientation.halfSpaceProdModel (𝓡 3) (finiteRetainedCoreInclusion hL hδ f hf hdisj R) (finiteRetainedCoreInclusion_mfderiv_bijective I hdim hL hδ f hf hdisj hs R) p).toLinearEquiv
            ((retainedCoreSmoothOrientation I hdim hδ f hf hdisj hs R o).val p) =
              oRet.val (finiteRetainedCoreInclusion hL hδ f hf hdisj R p)) ∧
        (∀ p : retainedCore f Rᶜ,
          tangentOrientationEquiv (differentialEquivOfBijective FiniteCap.OrientedFiniteCutCapGeometry.FiniteCapIntrinsicBoundaryOrientation.halfSpaceProdModel (𝓡 3) (finiteRetainedCoreInclusion hL hδ f hf hdisj Rᶜ) (finiteRetainedCoreInclusion_mfderiv_bijective I hdim hL hδ f hf hdisj hs Rᶜ) p).toLinearEquiv
            ((retainedCoreSmoothOrientation I hdim hδ f hf hdisj hs Rᶜ o).val p) =
              oDisc.val (finiteRetainedCoreInclusion hL hδ f hf hdisj Rᶜ p)) ∧
        (∀ (b : ι × Bool) (hb : cuttingSphereComponent hδ f hf hdisj b ∈ R) (x : FiniteCap.OrientedFiniteCutCapGeometry.FiniteCapIntrinsicBoundaryOrientation.Ball L),
          tangentOrientationEquiv (differentialEquivOfBijective (𝓡∂ 3) (𝓡 3) (fun y : FiniteCap.OrientedFiniteCutCapGeometry.FiniteCapIntrinsicBoundaryOrientation.Ball L => (⟨finiteCapInclusion hL hδ f (fun i => (hf i).injective) hdisj ⟨b, y⟩, hb⟩ : finiteCapRetained hL hδ f hf hdisj R)) (finiteRetainedCapInclusion_mfderiv_bijective I hdim hL hδ f hf hdisj hs R b hb) x).toLinearEquiv
            ((closedBallSmoothOrientation hL (oE b)).val x) = oRet.val ⟨finiteCapInclusion hL hδ f (fun i => (hf i).injective) hdisj ⟨b, x⟩, hb⟩) ∧
        (∀ (b : ι × Bool) (hb : cuttingSphereComponent hδ f hf hdisj b ∈ Rᶜ) (x : FiniteCap.OrientedFiniteCutCapGeometry.FiniteCapIntrinsicBoundaryOrientation.Ball L),
          tangentOrientationEquiv (differentialEquivOfBijective (𝓡∂ 3) (𝓡 3) (fun y : FiniteCap.OrientedFiniteCutCapGeometry.FiniteCapIntrinsicBoundaryOrientation.Ball L => (⟨finiteCapInclusion hL hδ f (fun i => (hf i).injective) hdisj ⟨b, y⟩, hb⟩ : finiteCapRetained hL hδ f hf hdisj Rᶜ)) (finiteRetainedCapInclusion_mfderiv_bijective I hdim hL hδ f hf hdisj hs Rᶜ b hb) x).toLinearEquiv
            ((closedBallSmoothOrientation hL (oE b)).val x) = oDisc.val ⟨finiteCapInclusion hL hδ f (fun i => (hf i).injective) hdisj ⟨b, x⟩, hb⟩)
        ) ∧
        oN = nativeCoreBoundarySmoothOrientation I hdim hδ f hf hdisj hs hL (fun b => Orientation.reindex ℝ FiniteCap.OrientedFiniteCutCapGeometry.FiniteCapIntrinsicBoundaryOrientation.E3 FiniteCap.OrientedFiniteCutCapGeometry.FiniteCapIntrinsicBoundaryOrientation.i3.symm (oE b)) ∧
        (∀ (b : ι × Bool) (x : FiniteCap.OrientedFiniteCutCapGeometry.FiniteCapIntrinsicBoundaryOrientation.Ball L),
          Orientation.reindex ℝ FiniteCap.OrientedFiniteCutCapGeometry.FiniteCapIntrinsicBoundaryOrientation.E3 FiniteCap.OrientedFiniteCutCapGeometry.FiniteCapIntrinsicBoundaryOrientation.i3 (closedBallTangentOrientationThree hL (Orientation.reindex ℝ FiniteCap.OrientedFiniteCutCapGeometry.FiniteCapIntrinsicBoundaryOrientation.E3 FiniteCap.OrientedFiniteCutCapGeometry.FiniteCapIntrinsicBoundaryOrientation.i3.symm (oE b)) x) =
            (closedBallSmoothOrientation hL (oE b)).val x) ∧
        (∀ (b : ι × Bool) (x : BoundaryManifold (𝓡∂ 3) (FiniteCap.OrientedFiniteCutCapGeometry.FiniteCapIntrinsicBoundaryOrientation.Ball L)),
          (closedBallBoundarySmoothOrientation hL (Orientation.reindex ℝ FiniteCap.OrientedFiniteCutCapGeometry.FiniteCapIntrinsicBoundaryOrientation.E3 FiniteCap.OrientedFiniteCutCapGeometry.FiniteCapIntrinsicBoundaryOrientation.i3.symm (oE b))).val x =
            Orientation.reindex ℝ FiniteCap.OrientedFiniteCutCapGeometry.FiniteCapIntrinsicBoundaryOrientation.E2 FiniteCap.OrientedFiniteCutCapGeometry.FiniteCapIntrinsicBoundaryOrientation.i2 (normalFirstOrientation (closedBallBoundaryIntrinsicFrame hL x) FiniteCap.OrientedFiniteCutCapGeometry.FiniteCapIntrinsicBoundaryOrientation.b2
              (closedBallTangentOrientationThree hL (Orientation.reindex ℝ FiniteCap.OrientedFiniteCutCapGeometry.FiniteCapIntrinsicBoundaryOrientation.E3 FiniteCap.OrientedFiniteCutCapGeometry.FiniteCapIntrinsicBoundaryOrientation.i3.symm (oE b)) x.val))) ∧
        (∀ b : ι × Bool,
          let hB := cuttingCollarWidth_pos (hδ b.1)
          letI := halfClosedIntervalChartedSpace hB
          letI := halfClosedInterval_isManifold hB
          letI := retainedFaceChartedSpace hB
          letI := retainedFace_isManifold hB
          ∀ q : retainedFace (cuttingCollarWidth (precision b.1)),
            oN.val (nativeCoreFaceDiffeomorph I hdim hδ f hf hdisj hs b q).val =
              Orientation.reindex ℝ FiniteCap.OrientedFiniteCutCapGeometry.FiniteCapIntrinsicBoundaryOrientation.E2 FiniteCap.OrientedFiniteCutCapGeometry.FiniteCapIntrinsicBoundaryOrientation.i2 (normalFirstOrientation (nativeCoreBoundaryIntrinsicFrame I hdim hδ f hf hdisj hs hL b q) FiniteCap.OrientedFiniteCutCapGeometry.FiniteCapIntrinsicBoundaryOrientation.b2
                (nativeCoreTangentOrientationThree I hdim hδ f hf hdisj hs o (nativeCoreFaceDiffeomorph I hdim hδ f hf hdisj hs b q).val.val))) ∧
        (∀ b : ι × Bool,
          let hB := cuttingCollarWidth_pos (hδ b.1)
          letI := halfClosedIntervalChartedSpace hB
          letI := halfClosedInterval_isManifold hB
          letI := retainedFaceChartedSpace hB
          letI := retainedFace_isManifold hB
          ∀ q : retainedFace (cuttingCollarWidth (precision b.1)), ∀ t : ℝ, ∀ v : FiniteCap.OrientedFiniteCutCapGeometry.FiniteCapIntrinsicBoundaryOrientation.E2,
            let D : FiniteCap.OrientedFiniteCutCapGeometry.FiniteCapIntrinsicBoundaryOrientation.E2 →L[ℝ] DifferentialGeometry.Manifold.ProdSpace := mfderiv (𝓡 2) FiniteCap.OrientedFiniteCutCapGeometry.FiniteCapIntrinsicBoundaryOrientation.halfSpaceProdModel (boundaryInclusion FiniteCap.OrientedFiniteCutCapGeometry.FiniteCapIntrinsicBoundaryOrientation.halfSpaceProdModel (cutCore f)) (nativeCoreFaceDiffeomorph I hdim hδ f hf hdisj hs b q).val
            let K := differentialEquivOfBijective FiniteCap.OrientedFiniteCutCapGeometry.FiniteCapIntrinsicBoundaryOrientation.halfSpaceProdModel FiniteCap.OrientedFiniteCutCapGeometry.FiniteCapIntrinsicBoundaryOrientation.halfSpaceProdModel (cuttingCollarMap hδ f (fun i => (hf i).injective) hdisj b)
              (cuttingCollarMap_mfderiv_bijective I hdim hδ f hf hdisj hs b) q.val
            let T := differentialEquivOfBijective FiniteCap.OrientedFiniteCutCapGeometry.FiniteCapIntrinsicBoundaryOrientation.halfSpaceProdModel (𝓡 3) (radialCollarOrientationMap L (cuttingCollarWidth (precision b.1)))
              (radialCollarOrientationMap_mfderiv_bijective hL hB) q.val
            nativeCoreBoundaryIntrinsicFrame I hdim hδ f hf hdisj hs hL b q (t, v) =
              t • K (T.symm (retainedFaceOutwardNormal (cuttingCollarWidth (precision b.1)) q)) + D v) ∧
        (∀ (b : ι × Bool) (x : BoundaryManifold (𝓡∂ 3) (FiniteCap.OrientedFiniteCutCapGeometry.FiniteCapIntrinsicBoundaryOrientation.Ball L)),
          let φ := nativeCoreBoundaryAttachingDiffeomorph I hdim hδ f hf hdisj hs hL b
          tangentOrientationEquiv (φ.mfderivToContinuousLinearEquiv (by simp) x).toLinearEquiv
            ((closedBallBoundarySmoothOrientation hL (Orientation.reindex ℝ FiniteCap.OrientedFiniteCutCapGeometry.FiniteCapIntrinsicBoundaryOrientation.E3 FiniteCap.OrientedFiniteCutCapGeometry.FiniteCapIntrinsicBoundaryOrientation.i3.symm (oE b))).val x) = -oN.val (φ x).val ∧
          (φ x).val.val = cuttingSphereAttachment hδ f (fun i => (hf i).injective) hdisj ⟨b, closedBallBoundaryDiffeomorph hL x⟩ ∧
          finiteCapInclusion hL hδ f (fun i => (hf i).injective) hdisj ⟨b, x.val⟩ =
            finiteCoreInclusion hL hδ f (fun i => (hf i).injective) hdisj (φ x).val.val) := by
  let : LocallyPathConnectedSpace M := originalModel_locallyPathConnected I hdim
  let := closedBallChartedSpace hL
  let := closedBall_isManifold hL
  let : ChartedSpace DifferentialGeometry.Manifold.ProdModel (cutCore f) := cutCoreBoundaryChartedSpace I hdim hδ f hf hdisj
  let : IsManifold FiniteCap.OrientedFiniteCutCapGeometry.FiniteCapIntrinsicBoundaryOrientation.halfSpaceProdModel ∞ (cutCore f) := cutCore_isManifold I hdim hδ f hf hdisj hs
  let : ChartedSpace DifferentialGeometry.Manifold.ProdModel (retainedCore f R) := retainedCoreChartedSpace I hdim hδ f hf hdisj R
  let : IsManifold FiniteCap.OrientedFiniteCutCapGeometry.FiniteCapIntrinsicBoundaryOrientation.halfSpaceProdModel ∞ (retainedCore f R) := retainedCore_isManifold I hdim hδ f hf hdisj R hs
  let : ChartedSpace DifferentialGeometry.Manifold.ProdModel (retainedCore f Rᶜ) := retainedCoreChartedSpace I hdim hδ f hf hdisj Rᶜ
  let : IsManifold FiniteCap.OrientedFiniteCutCapGeometry.FiniteCapIntrinsicBoundaryOrientation.halfSpaceProdModel ∞ (retainedCore f Rᶜ) := retainedCore_isManifold I hdim hδ f hf hdisj Rᶜ hs
  let : ChartedSpace FiniteCap.OrientedFiniteCutCapGeometry.FiniteCapIntrinsicBoundaryOrientation.E3 OrientedQ := finiteCapChartedSpace I hdim hL hδ f hf hdisj
  let : IsManifold (𝓡 3) ∞ OrientedQ := finiteCapQuotient_isManifold hdim hL hδ f hf hdisj hs
  let F := finiteCapSelectedDiffeomorph I hdim hL hδ f hf hdisj R
  have hSource := exists_finiteCapSelectedSmoothOrientations_preserving_inclusions I hdim hL hδ f hf hdisj hs R o
  dsimp only at hSource
  dsimp only
  obtain ⟨oE, oQ, oRet, oDisc, oSum, hData⟩ := hSource
  let O3 := fun b => Orientation.reindex ℝ FiniteCap.OrientedFiniteCutCapGeometry.FiniteCapIntrinsicBoundaryOrientation.E3 FiniteCap.OrientedFiniteCutCapGeometry.FiniteCapIntrinsicBoundaryOrientation.i3.symm (oE b)
  have hc (b : ι × Bool) : Orientation.reindex ℝ FiniteCap.OrientedFiniteCutCapGeometry.FiniteCapIntrinsicBoundaryOrientation.E3 FiniteCap.OrientedFiniteCutCapGeometry.FiniteCapIntrinsicBoundaryOrientation.i3 (O3 b) = oE b :=
    (Orientation.reindex ℝ FiniteCap.OrientedFiniteCutCapGeometry.FiniteCapIntrinsicBoundaryOrientation.E3 FiniteCap.OrientedFiniteCutCapGeometry.FiniteCapIntrinsicBoundaryOrientation.i3).apply_symm_apply (oE b)
  refine ⟨oE, oQ, oRet, oDisc, oSum,
    nativeCoreBoundarySmoothOrientation I hdim hδ f hf hdisj hs hL O3,
    hData, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · intro b x
    exact (closedBallTangentOrientationThree_eq hL (O3 b) x).trans
      (congrArg (fun u : Orientation ℝ FiniteCap.OrientedFiniteCutCapGeometry.FiniteCapIntrinsicBoundaryOrientation.E3 (Fin (Module.finrank ℝ FiniteCap.OrientedFiniteCutCapGeometry.FiniteCapIntrinsicBoundaryOrientation.E3)) => (closedBallSmoothOrientation hL u).val x) (hc b))
  · intro b x
    exact closedBallBoundarySmoothOrientation_induced hL (O3 b) x
  · intro b
    let hB := cuttingCollarWidth_pos (hδ b.1)
    let := halfClosedIntervalChartedSpace hB
    let := halfClosedInterval_isManifold hB
    let := retainedFaceChartedSpace hB
    let := retainedFace_isManifold hB
    have hm : ∀ q : FiniteCap.OrientedFiniteCutCapGeometry.FiniteCapIntrinsicBoundaryOrientation.S2 × Ico (0 : ℝ) (cuttingCollarWidth (precision b.1)),
        (radialCollarSmoothOrientation hL hB (Orientation.reindex ℝ FiniteCap.OrientedFiniteCutCapGeometry.FiniteCapIntrinsicBoundaryOrientation.E3 FiniteCap.OrientedFiniteCutCapGeometry.FiniteCapIntrinsicBoundaryOrientation.i3 (O3 b))).val q =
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
end
end


noncomputable section
open Set Function Module TopologicalSpace Manifold
open DifferentialGeometry.Geometry.Boundary.Manifold
open DifferentialGeometry.Geometry.Neck DifferentialGeometry.Topology.Manifold DifferentialGeometry.Topology.Manifold.Attachment
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Topology.ThreeManifold.Surgery
abbrev OrientedFiniteCutCapGeometry.E3 := EuclideanSpace ℝ (Fin 3)
abbrev OrientedFiniteCutCapGeometry.Ball (L : ℝ) := {x : OrientedFiniteCutCapGeometry.E3 // ‖x‖ ≤ L}
abbrev OrientedFiniteCutCapGeometry.E2 := EuclideanSpace ℝ (Fin 2)
abbrev OrientedFiniteCutCapGeometry.halfSpaceProdModel := (𝓡 2).prod (𝓡∂ 1)
abbrev OrientedFiniteCutCapGeometry.S2 := Metric.sphere (0 : OrientedFiniteCutCapGeometry.E3) 1
local instance OrientedFiniteCutCapGeometry.instHasSmoothBoundary : DifferentialGeometry.Geometry.Boundary.Model.HasSmoothBoundary DifferentialGeometry.Manifold.ProdSpace DifferentialGeometry.Manifold.ProdModel OrientedFiniteCutCapGeometry.halfSpaceProdModel := productHalfSpaceBoundaryModel
private local instance : Nonempty (DifferentialGeometry.Geometry.Boundary.Model.HasSmoothBoundary.boundaryH OrientedFiniteCutCapGeometry.halfSpaceProdModel) := show Nonempty OrientedFiniteCutCapGeometry.E2 from inferInstance
local instance OrientedFiniteCutCapGeometry.instChartedSpaceE2BoundaryManifoldProdEuclideanSpaceRealFinOfNatNatModelProdEuclideanHalfSpaceIROfIsManifoldSomeENatTop {X : Type*} [TopologicalSpace X] [ChartedSpace DifferentialGeometry.Manifold.ProdModel X] [IsManifold OrientedFiniteCutCapGeometry.halfSpaceProdModel ∞ X] :
    ChartedSpace OrientedFiniteCutCapGeometry.E2 (BoundaryManifold OrientedFiniteCutCapGeometry.halfSpaceProdModel X) := BoundaryManifold.chartedSpace (I := OrientedFiniteCutCapGeometry.halfSpaceProdModel)
local instance OrientedFiniteCutCapGeometry.instIsManifoldBoundaryManifoldIR {X : Type*} [TopologicalSpace X] [ChartedSpace DifferentialGeometry.Manifold.ProdModel X] [IsManifold OrientedFiniteCutCapGeometry.halfSpaceProdModel ∞ X] :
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
variable (hs : ∀ i, IsLocalDiffeomorph SphereCylinderModel I ∞ (f i))
local notation "OrientedQ" => FiniteCapQuotient hL hδ f (fun i => _root_.Topology.IsEmbedding.injective (_root_.Topology.IsOpenEmbedding.toIsEmbedding (hf i))) hdisj

def OrientedFiniteCutCapGeometry (hδ1 : ∀ i, precision i < 1)
    (R : Set (ConnectedComponents (cutCore f))) (o : SmoothOrientation I M) : Prop :=
    let : LocallyPathConnectedSpace M := originalModel_locallyPathConnected I hdim
    letI := closedBallChartedSpace hL
    letI := closedBall_isManifold hL
    let : ChartedSpace DifferentialGeometry.Manifold.ProdModel (cutCore f) := cutCoreBoundaryChartedSpace I hdim hδ f hf hdisj
    let : IsManifold OrientedFiniteCutCapGeometry.halfSpaceProdModel ∞ (cutCore f) := cutCore_isManifold I hdim hδ f hf hdisj hs
    let : ChartedSpace DifferentialGeometry.Manifold.ProdModel (retainedCore f R) := retainedCoreChartedSpace I hdim hδ f hf hdisj R
    let : IsManifold OrientedFiniteCutCapGeometry.halfSpaceProdModel ∞ (retainedCore f R) := retainedCore_isManifold I hdim hδ f hf hdisj R hs
    let : ChartedSpace DifferentialGeometry.Manifold.ProdModel (retainedCore f Rᶜ) := retainedCoreChartedSpace I hdim hδ f hf hdisj Rᶜ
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
            let D : OrientedFiniteCutCapGeometry.E2 →L[ℝ] DifferentialGeometry.Manifold.ProdSpace := mfderiv (𝓡 2) OrientedFiniteCutCapGeometry.halfSpaceProdModel (boundaryInclusion OrientedFiniteCutCapGeometry.halfSpaceProdModel (cutCore f)) (nativeCoreFaceDiffeomorph I hdim hδ f hf hdisj hs b q).val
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
  let : ChartedSpace DifferentialGeometry.Manifold.ProdModel (cutCore f) := cutCoreBoundaryChartedSpace I hdim hδ f hf hdisj
  let : IsManifold OrientedFiniteCutCapGeometry.halfSpaceProdModel ∞ (cutCore f) := cutCore_isManifold I hdim hδ f hf hdisj hs
  let : ChartedSpace DifferentialGeometry.Manifold.ProdModel (retainedCore f R) := retainedCoreChartedSpace I hdim hδ f hf hdisj R
  let : IsManifold OrientedFiniteCutCapGeometry.halfSpaceProdModel ∞ (retainedCore f R) := retainedCore_isManifold I hdim hδ f hf hdisj R hs
  let : ChartedSpace DifferentialGeometry.Manifold.ProdModel (retainedCore f Rᶜ) := retainedCoreChartedSpace I hdim hδ f hf hdisj Rᶜ
  let : IsManifold OrientedFiniteCutCapGeometry.halfSpaceProdModel ∞ (retainedCore f Rᶜ) := retainedCore_isManifold I hdim hδ f hf hdisj Rᶜ hs
  let : ChartedSpace OrientedFiniteCutCapGeometry.E3 OrientedQ := finiteCapChartedSpace I hdim hL hδ f hf hdisj
  let : IsManifold (𝓡 3) ∞ OrientedQ := finiteCapQuotient_isManifold hdim hL hδ f hf hdisj hs
  let F := finiteCapSelectedDiffeomorph I hdim hL hδ f hf hdisj R
  obtain ⟨oE, oQ, oRet, oDisc, oSum, oN, hOri⟩ :=
    exists_finiteCapSelectedSmoothOrientations_with_intrinsic_boundary I hdim hL hδ f hf hdisj hs R o
  exact ⟨oE, oQ, oRet, oDisc, oSum, oN,
    finiteCutCapGeometry I hdim hL hδ f hf hdisj hs hδ1 R hnontrivial, hOri⟩
end DifferentialGeometry.Topology.ThreeManifold.Surgery
