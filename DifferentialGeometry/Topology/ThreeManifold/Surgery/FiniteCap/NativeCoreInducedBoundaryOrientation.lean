module

public import DifferentialGeometry.Topology.Manifold.EuclideanHalfSpaceProd
public import DifferentialGeometry.Topology.Manifold.CylinderCollar.Coordinates

public import DifferentialGeometry.Topology.Manifold.OpenSubtypeDifferential
public import DifferentialGeometry.Topology.ThreeManifold.Surgery.FiniteCap.CuttingCollarOrientation
public import DifferentialGeometry.Topology.ThreeManifold.Surgery.FiniteCap.NativeCoreBoundaryOrientation
import all DifferentialGeometry.Topology.Manifold.Attachment.RadialCollarOrientation
import all DifferentialGeometry.Topology.ThreeManifold.Surgery.FiniteCap.CuttingCollarOrientation
import all DifferentialGeometry.Topology.ThreeManifold.Surgery.FiniteCap.NativeCoreBoundaryOrientation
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

set_option autoImplicit false
noncomputable section
open Set Function Module Manifold TopologicalSpace
open DifferentialGeometry.Topology.Manifold DifferentialGeometry.Topology.Manifold.Attachment DifferentialGeometry.Geometry.Neck
open DifferentialGeometry.Integral.DivergenceTheorem.WithBoundary
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Topology.ThreeManifold.Surgery
abbrev NativeCoreInducedBoundaryOrientation.E3 := EuclideanSpace ℝ (Fin 3)
abbrev NativeCoreInducedBoundaryOrientation.E2 := EuclideanSpace ℝ (Fin 2)
abbrev NativeCoreInducedBoundaryOrientation.halfSpaceProdModel := (𝓡 2).prod (𝓡∂ 1)
abbrev NativeCoreInducedBoundaryOrientation.S2 := Metric.sphere (0 : NativeCoreInducedBoundaryOrientation.E3) 1
abbrev NativeCoreInducedBoundaryOrientation.Collar (B : ℝ) := NativeCoreInducedBoundaryOrientation.S2 × Ico (0 : ℝ) B
local instance NativeCoreInducedBoundaryOrientation.instHasSmoothBoundary : HasSmoothBoundary DifferentialGeometry.Manifold.ProdSpace DifferentialGeometry.Manifold.ProdModel NativeCoreInducedBoundaryOrientation.halfSpaceProdModel := productHalfSpaceBoundaryModel
private local instance : Nonempty (HasSmoothBoundary.boundaryH NativeCoreInducedBoundaryOrientation.halfSpaceProdModel) := show Nonempty NativeCoreInducedBoundaryOrientation.E2 from inferInstance
local instance NativeCoreInducedBoundaryOrientation.instChartedSpaceE2BoundaryManifoldProdEuclideanSpaceRealFinOfNatNatModelProdEuclideanHalfSpaceIROfIsManifoldSomeENatTop {X : Type*} [TopologicalSpace X] [ChartedSpace DifferentialGeometry.Manifold.ProdModel X] [IsManifold NativeCoreInducedBoundaryOrientation.halfSpaceProdModel ∞ X] :
    ChartedSpace NativeCoreInducedBoundaryOrientation.E2 (BoundaryManifold NativeCoreInducedBoundaryOrientation.halfSpaceProdModel X) := BoundaryManifold.chartedSpace (I := NativeCoreInducedBoundaryOrientation.halfSpaceProdModel)
private local instance {X : Type*} [TopologicalSpace X] [ChartedSpace DifferentialGeometry.Manifold.ProdModel X] [IsManifold NativeCoreInducedBoundaryOrientation.halfSpaceProdModel ∞ X] :
    IsManifold (𝓡 2) ∞ (BoundaryManifold NativeCoreInducedBoundaryOrientation.halfSpaceProdModel X) := BoundaryManifold.isManifold (I := NativeCoreInducedBoundaryOrientation.halfSpaceProdModel)
def NativeCoreInducedBoundaryOrientation.b2 : Basis (Fin 2) ℝ NativeCoreInducedBoundaryOrientation.E2 := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
def NativeCoreInducedBoundaryOrientation.i2 : Fin 2 ≃ Fin (Module.finrank ℝ NativeCoreInducedBoundaryOrientation.E2) := finCongr (by simp)
def NativeCoreInducedBoundaryOrientation.i3 : Fin 3 ≃ Fin (Module.finrank ℝ NativeCoreInducedBoundaryOrientation.E3) := finCongr (by simp)
def iR : Fin 3 ≃ Fin (Module.finrank ℝ DifferentialGeometry.Manifold.ProdSpace) := finCongr (by simp [DifferentialGeometry.Manifold.ProdSpace])
private theorem map_reindex (A : NativeCoreInducedBoundaryOrientation.E2 ≃ₗ[ℝ] NativeCoreInducedBoundaryOrientation.E2) (o : Orientation ℝ NativeCoreInducedBoundaryOrientation.E2 (Fin 2)) :
    Orientation.reindex ℝ NativeCoreInducedBoundaryOrientation.E2 NativeCoreInducedBoundaryOrientation.i2 (Orientation.map (Fin 2) A o) =
      tangentOrientationEquiv A (Orientation.reindex ℝ NativeCoreInducedBoundaryOrientation.E2 NativeCoreInducedBoundaryOrientation.i2 o) := by
  induction o using Module.Ray.ind
  rfl
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
variable [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
variable {ι : Type*} [Finite ι] {precision : ι → ℝ}
variable (hdim : Module.finrank ℝ E = 3) (hδ : ∀ i, 0 < precision i)
variable (f : ∀ i : ι, bufferedCylinder (precision i) → M)
variable (hf : ∀ i, _root_.Topology.IsOpenEmbedding (f i))
variable (hdisj : Pairwise (fun i j => Disjoint (range (f i)) (range (f j))))
variable (hs : ∀ i, IsLocalDiffeomorph SphereCylinderModel I ∞ (f i))

def nativeCoreFaceDiffeomorph (b : ι × Bool) :
    let : ChartedSpace DifferentialGeometry.Manifold.ProdModel (cutCore f) := cutCoreBoundaryChartedSpace I hdim hδ f hf hdisj
    let : IsManifold NativeCoreInducedBoundaryOrientation.halfSpaceProdModel ∞ (cutCore f) := cutCore_isManifold I hdim hδ f hf hdisj hs
    let hB := cuttingCollarWidth_pos (hδ b.1)
    letI := halfClosedIntervalChartedSpace hB
    letI := halfClosedInterval_isManifold hB
    letI := retainedFaceChartedSpace hB
    letI := retainedFace_isManifold hB
    retainedFace (cuttingCollarWidth (precision b.1)) ≃ₘ⟮𝓡 2, 𝓡 2⟯ nativeCuttingSphereOpens I hdim hδ f hf hdisj hs b := by
  let : ChartedSpace DifferentialGeometry.Manifold.ProdModel (cutCore f) := cutCoreBoundaryChartedSpace I hdim hδ f hf hdisj
  let : IsManifold NativeCoreInducedBoundaryOrientation.halfSpaceProdModel ∞ (cutCore f) := cutCore_isManifold I hdim hδ f hf hdisj hs
  let hB := cuttingCollarWidth_pos (hδ b.1)
  let := halfClosedIntervalChartedSpace hB
  let := halfClosedInterval_isManifold hB
  let := retainedFaceChartedSpace hB
  let := retainedFace_isManifold hB
  exact (retainedFaceDiffeomorph hB).symm.trans (nativeCuttingSphereDiffeomorph I hdim hδ f hf hdisj hs b)

theorem nativeCoreFaceDiffeomorph_apply (b : ι × Bool) :
    let : ChartedSpace DifferentialGeometry.Manifold.ProdModel (cutCore f) := cutCoreBoundaryChartedSpace I hdim hδ f hf hdisj
    let : IsManifold NativeCoreInducedBoundaryOrientation.halfSpaceProdModel ∞ (cutCore f) := cutCore_isManifold I hdim hδ f hf hdisj hs
    let hB := cuttingCollarWidth_pos (hδ b.1)
    letI := halfClosedIntervalChartedSpace hB
    letI := halfClosedInterval_isManifold hB
    letI := retainedFaceChartedSpace hB
    letI := retainedFace_isManifold hB
    ∀ q : retainedFace (cuttingCollarWidth (precision b.1)),
      (nativeCoreFaceDiffeomorph I hdim hδ f hf hdisj hs b q).val.val =
        cuttingCollarMap hδ f (fun i => (hf i).injective) hdisj b q.val := by
  let : ChartedSpace DifferentialGeometry.Manifold.ProdModel (cutCore f) := cutCoreBoundaryChartedSpace I hdim hδ f hf hdisj
  let : IsManifold NativeCoreInducedBoundaryOrientation.halfSpaceProdModel ∞ (cutCore f) := cutCore_isManifold I hdim hδ f hf hdisj hs
  let hB := cuttingCollarWidth_pos (hδ b.1)
  let := halfClosedIntervalChartedSpace hB
  let := halfClosedInterval_isManifold hB
  let := retainedFaceChartedSpace hB
  let := retainedFace_isManifold hB
  dsimp only
  intro q
  have hq : q.val = ((retainedFaceDiffeomorph hB).symm q, ⟨0, le_rfl, hB⟩) := by
    apply Prod.ext
    · rfl
    · exact Subtype.ext q.property
  exact (nativeCuttingSphereDiffeomorph_apply I hdim hδ f hf hdisj hs b ((retainedFaceDiffeomorph hB).symm q)).trans
    ((cuttingCollarMap_zero hδ f (fun i => (hf i).injective) hdisj b ((retainedFaceDiffeomorph hB).symm q)).symm.trans
      (congrArg (cuttingCollarMap hδ f (fun i => (hf i).injective) hdisj b) hq.symm))

variable {L : ℝ} (hL : 0 < L) (oE : (ι × Bool) → Orientation ℝ NativeCoreInducedBoundaryOrientation.E3 (Fin 3))

theorem nativeCoreFaceDiffeomorph_preserves_orientation (b : ι × Bool) :
    let : ChartedSpace DifferentialGeometry.Manifold.ProdModel (cutCore f) := cutCoreBoundaryChartedSpace I hdim hδ f hf hdisj
    let : IsManifold NativeCoreInducedBoundaryOrientation.halfSpaceProdModel ∞ (cutCore f) := cutCore_isManifold I hdim hδ f hf hdisj hs
    let hB := cuttingCollarWidth_pos (hδ b.1)
    letI := halfClosedIntervalChartedSpace hB
    letI := halfClosedInterval_isManifold hB
    letI := retainedFaceChartedSpace hB
    letI := retainedFace_isManifold hB
    ∀ q : retainedFace (cuttingCollarWidth (precision b.1)),
      tangentOrientationEquiv ((nativeCoreFaceDiffeomorph I hdim hδ f hf hdisj hs b).mfderivToContinuousLinearEquiv (by simp) q).toLinearEquiv
        ((retainedFaceSmoothOrientation hL hB (oE b)).val q) =
          (nativeCoreBoundarySmoothOrientation I hdim hδ f hf hdisj hs hL oE).val (nativeCoreFaceDiffeomorph I hdim hδ f hf hdisj hs b q).val := by
  let : ChartedSpace DifferentialGeometry.Manifold.ProdModel (cutCore f) := cutCoreBoundaryChartedSpace I hdim hδ f hf hdisj
  let : IsManifold NativeCoreInducedBoundaryOrientation.halfSpaceProdModel ∞ (cutCore f) := cutCore_isManifold I hdim hδ f hf hdisj hs
  let hB := cuttingCollarWidth_pos (hδ b.1)
  let := halfClosedIntervalChartedSpace hB
  let := halfClosedInterval_isManifold hB
  let := retainedFaceChartedSpace hB
  let := retainedFace_isManifold hB
  dsimp only
  intro q
  let ψ := (retainedFaceDiffeomorph hB).symm
  let β := nativeCuttingSphereDiffeomorph I hdim hδ f hf hdisj hs b
  let γ := nativeCoreFaceDiffeomorph I hdim hδ f hf hdisj hs b
  let A : NativeCoreInducedBoundaryOrientation.E2 ≃L[ℝ] NativeCoreInducedBoundaryOrientation.E2 := ψ.mfderivToContinuousLinearEquiv (by simp) q
  let B : NativeCoreInducedBoundaryOrientation.E2 ≃L[ℝ] NativeCoreInducedBoundaryOrientation.E2 := β.mfderivToContinuousLinearEquiv (by simp) (ψ q)
  let C : NativeCoreInducedBoundaryOrientation.E2 ≃L[ℝ] NativeCoreInducedBoundaryOrientation.E2 := γ.mfderivToContinuousLinearEquiv (by simp) q
  have he : C = A.trans B := by
    apply ContinuousLinearEquiv.ext
    funext v
    exact congrArg (fun D : NativeCoreInducedBoundaryOrientation.E2 →L[ℝ] NativeCoreInducedBoundaryOrientation.E2 => D v)
      (mfderiv_comp q (β.contMDiff.mdifferentiableAt (by simp)) (ψ.contMDiff.mdifferentiableAt (by simp)))
  let O := (retainedFaceSmoothOrientation hL hB (oE b)).val q
  have hA : tangentOrientationEquiv A.toLinearEquiv O =
      -(radialSphereSmoothOrientation hL (oE b)).val (ψ q) :=
    retainedFaceSmoothOrientation_normalization_neg hL hB (oE b) q
  change tangentOrientationEquiv C.toLinearEquiv O = _
  calc
    tangentOrientationEquiv C.toLinearEquiv O =
        tangentOrientationEquiv B.toLinearEquiv (tangentOrientationEquiv A.toLinearEquiv O) := by
      rw [he]
      exact tangentOrientationEquiv_trans A.toLinearEquiv B.toLinearEquiv O
    _ = tangentOrientationEquiv B.toLinearEquiv (-(radialSphereSmoothOrientation hL (oE b)).val (ψ q)) :=
      congrArg (tangentOrientationEquiv B.toLinearEquiv) hA
    _ = (nativeCoreBoundarySmoothOrientation I hdim hδ f hf hdisj hs hL oE).val (γ q).val :=
      (nativeCoreBoundarySmoothOrientation_apply I hdim hδ f hf hdisj hs hL oE b (ψ q)).symm

def nativeCoreTangentOrientationThree (o : SmoothOrientation I M) :
    let : ChartedSpace DifferentialGeometry.Manifold.ProdModel (cutCore f) := cutCoreBoundaryChartedSpace I hdim hδ f hf hdisj
    let : IsManifold NativeCoreInducedBoundaryOrientation.halfSpaceProdModel ∞ (cutCore f) := cutCore_isManifold I hdim hδ f hf hdisj hs
    cutCore f → Orientation ℝ DifferentialGeometry.Manifold.ProdSpace (Fin 3) := by
  let : ChartedSpace DifferentialGeometry.Manifold.ProdModel (cutCore f) := cutCoreBoundaryChartedSpace I hdim hδ f hf hdisj
  let : IsManifold NativeCoreInducedBoundaryOrientation.halfSpaceProdModel ∞ (cutCore f) := cutCore_isManifold I hdim hδ f hf hdisj hs
  exact fun p => Orientation.reindex ℝ DifferentialGeometry.Manifold.ProdSpace iR.symm ((cutCoreSmoothOrientation I hdim hδ f hf hdisj hs o).val p)

def collarDifferential (b : ι × Bool) :
    let : ChartedSpace DifferentialGeometry.Manifold.ProdModel (cutCore f) := cutCoreBoundaryChartedSpace I hdim hδ f hf hdisj
    let : IsManifold NativeCoreInducedBoundaryOrientation.halfSpaceProdModel ∞ (cutCore f) := cutCore_isManifold I hdim hδ f hf hdisj hs
    let hB := cuttingCollarWidth_pos (hδ b.1)
    letI := halfClosedIntervalChartedSpace hB
    letI := halfClosedInterval_isManifold hB
    letI := retainedFaceChartedSpace hB
    letI := retainedFace_isManifold hB
    NativeCoreInducedBoundaryOrientation.Collar (cuttingCollarWidth (precision b.1)) → DifferentialGeometry.Manifold.ProdSpace ≃L[ℝ] DifferentialGeometry.Manifold.ProdSpace := by
  let : ChartedSpace DifferentialGeometry.Manifold.ProdModel (cutCore f) := cutCoreBoundaryChartedSpace I hdim hδ f hf hdisj
  let : IsManifold NativeCoreInducedBoundaryOrientation.halfSpaceProdModel ∞ (cutCore f) := cutCore_isManifold I hdim hδ f hf hdisj hs
  let hB := cuttingCollarWidth_pos (hδ b.1)
  let := halfClosedIntervalChartedSpace hB
  let := halfClosedInterval_isManifold hB
  let := retainedFaceChartedSpace hB
  let := retainedFace_isManifold hB
  exact differentialEquivOfBijective NativeCoreInducedBoundaryOrientation.halfSpaceProdModel NativeCoreInducedBoundaryOrientation.halfSpaceProdModel (cuttingCollarMap hδ f (fun i => (hf i).injective) hdisj b)
    (cuttingCollarMap_mfderiv_bijective I hdim hδ f hf hdisj hs b)
def faceDifferential (b : ι × Bool) :
    let : ChartedSpace DifferentialGeometry.Manifold.ProdModel (cutCore f) := cutCoreBoundaryChartedSpace I hdim hδ f hf hdisj
    let : IsManifold NativeCoreInducedBoundaryOrientation.halfSpaceProdModel ∞ (cutCore f) := cutCore_isManifold I hdim hδ f hf hdisj hs
    let hB := cuttingCollarWidth_pos (hδ b.1)
    letI := halfClosedIntervalChartedSpace hB
    letI := halfClosedInterval_isManifold hB
    letI := retainedFaceChartedSpace hB
    letI := retainedFace_isManifold hB
    retainedFace (cuttingCollarWidth (precision b.1)) → NativeCoreInducedBoundaryOrientation.E2 ≃L[ℝ] NativeCoreInducedBoundaryOrientation.E2 := by
  let : ChartedSpace DifferentialGeometry.Manifold.ProdModel (cutCore f) := cutCoreBoundaryChartedSpace I hdim hδ f hf hdisj
  let : IsManifold NativeCoreInducedBoundaryOrientation.halfSpaceProdModel ∞ (cutCore f) := cutCore_isManifold I hdim hδ f hf hdisj hs
  let hB := cuttingCollarWidth_pos (hδ b.1)
  let := halfClosedIntervalChartedSpace hB
  let := halfClosedInterval_isManifold hB
  let := retainedFaceChartedSpace hB
  let := retainedFace_isManifold hB
  exact fun q => (nativeCoreFaceDiffeomorph I hdim hδ f hf hdisj hs b).mfderivToContinuousLinearEquiv (by simp) q

def nativeCoreBoundaryIntrinsicFrame (b : ι × Bool) :
    let : ChartedSpace DifferentialGeometry.Manifold.ProdModel (cutCore f) := cutCoreBoundaryChartedSpace I hdim hδ f hf hdisj
    let : IsManifold NativeCoreInducedBoundaryOrientation.halfSpaceProdModel ∞ (cutCore f) := cutCore_isManifold I hdim hδ f hf hdisj hs
    let hB := cuttingCollarWidth_pos (hδ b.1)
    letI := halfClosedIntervalChartedSpace hB
    letI := halfClosedInterval_isManifold hB
    letI := retainedFaceChartedSpace hB
    letI := retainedFace_isManifold hB
    retainedFace (cuttingCollarWidth (precision b.1)) → (ℝ × NativeCoreInducedBoundaryOrientation.E2) ≃ₗ[ℝ] DifferentialGeometry.Manifold.ProdSpace := by
  let : ChartedSpace DifferentialGeometry.Manifold.ProdModel (cutCore f) := cutCoreBoundaryChartedSpace I hdim hδ f hf hdisj
  let : IsManifold NativeCoreInducedBoundaryOrientation.halfSpaceProdModel ∞ (cutCore f) := cutCore_isManifold I hdim hδ f hf hdisj hs
  let hB := cuttingCollarWidth_pos (hδ b.1)
  let := halfClosedIntervalChartedSpace hB
  let := halfClosedInterval_isManifold hB
  let := retainedFaceChartedSpace hB
  let := retainedFace_isManifold hB
  exact fun q => ((LinearEquiv.refl ℝ ℝ).prodCongr (faceDifferential I hdim hδ f hf hdisj hs b q).symm.toLinearEquiv).trans
    ((retainedFaceIntrinsicFrame hL hB q).trans (collarDifferential I hdim hδ f hf hdisj hs b q.val).toLinearEquiv)

private theorem native_face_inclusion_chain (b : ι × Bool) :
    let : ChartedSpace DifferentialGeometry.Manifold.ProdModel (cutCore f) := cutCoreBoundaryChartedSpace I hdim hδ f hf hdisj
    let : IsManifold NativeCoreInducedBoundaryOrientation.halfSpaceProdModel ∞ (cutCore f) := cutCore_isManifold I hdim hδ f hf hdisj hs
    let hB := cuttingCollarWidth_pos (hδ b.1)
    letI := halfClosedIntervalChartedSpace hB
    letI := halfClosedInterval_isManifold hB
    letI := retainedFaceChartedSpace hB
    letI := retainedFace_isManifold hB
    ∀ q : retainedFace (cuttingCollarWidth (precision b.1)),
      (mfderiv (𝓡 2) NativeCoreInducedBoundaryOrientation.halfSpaceProdModel (boundaryInclusion NativeCoreInducedBoundaryOrientation.halfSpaceProdModel (cutCore f)) (nativeCoreFaceDiffeomorph I hdim hδ f hf hdisj hs b q).val : NativeCoreInducedBoundaryOrientation.E2 →L[ℝ] DifferentialGeometry.Manifold.ProdSpace).comp
        (faceDifferential I hdim hδ f hf hdisj hs b q : NativeCoreInducedBoundaryOrientation.E2 →L[ℝ] NativeCoreInducedBoundaryOrientation.E2) =
          (collarDifferential I hdim hδ f hf hdisj hs b q.val : DifferentialGeometry.Manifold.ProdSpace →L[ℝ] DifferentialGeometry.Manifold.ProdSpace).comp
            (mfderiv (𝓡 2) NativeCoreInducedBoundaryOrientation.halfSpaceProdModel (Subtype.val : retainedFace (cuttingCollarWidth (precision b.1)) → NativeCoreInducedBoundaryOrientation.Collar (cuttingCollarWidth (precision b.1))) q) := by
  let : ChartedSpace DifferentialGeometry.Manifold.ProdModel (cutCore f) := cutCoreBoundaryChartedSpace I hdim hδ f hf hdisj
  let : IsManifold NativeCoreInducedBoundaryOrientation.halfSpaceProdModel ∞ (cutCore f) := cutCore_isManifold I hdim hδ f hf hdisj hs
  let hB := cuttingCollarWidth_pos (hδ b.1)
  let := halfClosedIntervalChartedSpace hB
  let := halfClosedInterval_isManifold hB
  let := retainedFaceChartedSpace hB
  let := retainedFace_isManifold hB
  dsimp only
  intro q
  let U := nativeCuttingSphereOpens I hdim hδ f hf hdisj hs b
  let γ := nativeCoreFaceDiffeomorph I hdim hδ f hf hdisj hs b
  let g : retainedFace (cuttingCollarWidth (precision b.1)) → BoundaryManifold NativeCoreInducedBoundaryOrientation.halfSpaceProdModel (cutCore f) := Subtype.val ∘ γ
  let j := boundaryInclusion NativeCoreInducedBoundaryOrientation.halfSpaceProdModel (cutCore f)
  let κ := cuttingCollarMap hδ f (fun i => (hf i).injective) hdisj b
  let inc : retainedFace (cuttingCollarWidth (precision b.1)) → NativeCoreInducedBoundaryOrientation.Collar (cuttingCollarWidth (precision b.1)) := Subtype.val
  have hg : ContMDiff (𝓡 2) (𝓡 2) ∞ g :=
    (contMDiff_subtype_val (I := 𝓡 2) (U := U)).comp γ.contMDiff
  have he : j ∘ g = κ ∘ inc := by
    funext z
    exact nativeCoreFaceDiffeomorph_apply I hdim hδ f hf hdisj hs b z
  let T : (retainedFace (cuttingCollarWidth (precision b.1)) → cutCore f) → (NativeCoreInducedBoundaryOrientation.E2 →L[ℝ] DifferentialGeometry.Manifold.ProdSpace) :=
    fun u => mfderiv (𝓡 2) NativeCoreInducedBoundaryOrientation.halfSpaceProdModel u q
  let DJ : NativeCoreInducedBoundaryOrientation.E2 →L[ℝ] DifferentialGeometry.Manifold.ProdSpace := mfderiv (𝓡 2) NativeCoreInducedBoundaryOrientation.halfSpaceProdModel j (g q)
  let DG : NativeCoreInducedBoundaryOrientation.E2 →L[ℝ] NativeCoreInducedBoundaryOrientation.E2 := mfderiv (𝓡 2) (𝓡 2) g q
  let DF : NativeCoreInducedBoundaryOrientation.E2 →L[ℝ] NativeCoreInducedBoundaryOrientation.E2 := faceDifferential I hdim hδ f hf hdisj hs b q
  have h₁ : T (j ∘ g) = DJ.comp DG := mfderiv_comp q
    ((boundaryInclusion_contMDiff (I := NativeCoreInducedBoundaryOrientation.halfSpaceProdModel) (M := cutCore f)).mdifferentiableAt (by simp))
    (hg.mdifferentiableAt (by simp))
  have h₂ : T (κ ∘ inc) = (collarDifferential I hdim hδ f hf hdisj hs b q.val : DifferentialGeometry.Manifold.ProdSpace →L[ℝ] DifferentialGeometry.Manifold.ProdSpace).comp
      (mfderiv (𝓡 2) NativeCoreInducedBoundaryOrientation.halfSpaceProdModel inc q) := mfderiv_comp q
    ((cuttingCollarMap_isLocalDiffeomorph I hdim hδ f hf hdisj hs b).contMDiff.mdifferentiableAt (by simp))
    ((retainedFaceInclusion_contMDiff hB).mdifferentiableAt (by simp))
  have hD : DG = DF := mfderiv_comp_open_val (𝓡 2) (𝓡 2) U γ γ.contMDiff q
  exact (congrArg (fun D : NativeCoreInducedBoundaryOrientation.E2 →L[ℝ] NativeCoreInducedBoundaryOrientation.E2 => DJ.comp D) hD.symm).trans
    (h₁.symm.trans ((congrArg T he).trans h₂))

theorem nativeCoreBoundaryIntrinsicFrame_apply (b : ι × Bool) :
    let : ChartedSpace DifferentialGeometry.Manifold.ProdModel (cutCore f) := cutCoreBoundaryChartedSpace I hdim hδ f hf hdisj
    let : IsManifold NativeCoreInducedBoundaryOrientation.halfSpaceProdModel ∞ (cutCore f) := cutCore_isManifold I hdim hδ f hf hdisj hs
    let hB := cuttingCollarWidth_pos (hδ b.1)
    letI := halfClosedIntervalChartedSpace hB
    letI := halfClosedInterval_isManifold hB
    letI := retainedFaceChartedSpace hB
    letI := retainedFace_isManifold hB
    ∀ q : retainedFace (cuttingCollarWidth (precision b.1)), ∀ t : ℝ, ∀ v : NativeCoreInducedBoundaryOrientation.E2,
      let D : NativeCoreInducedBoundaryOrientation.E2 →L[ℝ] DifferentialGeometry.Manifold.ProdSpace := mfderiv (𝓡 2) NativeCoreInducedBoundaryOrientation.halfSpaceProdModel (boundaryInclusion NativeCoreInducedBoundaryOrientation.halfSpaceProdModel (cutCore f)) (nativeCoreFaceDiffeomorph I hdim hδ f hf hdisj hs b q).val
      let K := differentialEquivOfBijective NativeCoreInducedBoundaryOrientation.halfSpaceProdModel NativeCoreInducedBoundaryOrientation.halfSpaceProdModel (cuttingCollarMap hδ f (fun i => (hf i).injective) hdisj b)
        (cuttingCollarMap_mfderiv_bijective I hdim hδ f hf hdisj hs b) q.val
      let R := differentialEquivOfBijective NativeCoreInducedBoundaryOrientation.halfSpaceProdModel (𝓡 3) (radialCollarOrientationMap L (cuttingCollarWidth (precision b.1)))
        (radialCollarOrientationMap_mfderiv_bijective hL hB) q.val
      nativeCoreBoundaryIntrinsicFrame I hdim hδ f hf hdisj hs hL b q (t, v) =
        t • K (R.symm (retainedFaceOutwardNormal (cuttingCollarWidth (precision b.1)) q)) + D v := by
  let : ChartedSpace DifferentialGeometry.Manifold.ProdModel (cutCore f) := cutCoreBoundaryChartedSpace I hdim hδ f hf hdisj
  let : IsManifold NativeCoreInducedBoundaryOrientation.halfSpaceProdModel ∞ (cutCore f) := cutCore_isManifold I hdim hδ f hf hdisj hs
  let hB := cuttingCollarWidth_pos (hδ b.1)
  let := halfClosedIntervalChartedSpace hB
  let := halfClosedInterval_isManifold hB
  let := retainedFaceChartedSpace hB
  let := retainedFace_isManifold hB
  dsimp only
  intro q t v
  let A := collarDifferential I hdim hδ f hf hdisj hs b q.val
  let F := faceDifferential I hdim hδ f hf hdisj hs b q
  let D : NativeCoreInducedBoundaryOrientation.E2 →L[ℝ] DifferentialGeometry.Manifold.ProdSpace := mfderiv (𝓡 2) NativeCoreInducedBoundaryOrientation.halfSpaceProdModel (boundaryInclusion NativeCoreInducedBoundaryOrientation.halfSpaceProdModel (cutCore f)) (nativeCoreFaceDiffeomorph I hdim hδ f hf hdisj hs b q).val
  change A (retainedFaceIntrinsicFrame hL hB q (t, F.symm v)) = _
  rw [retainedFaceIntrinsicFrame_apply, map_add, map_smul]
  congr 1
  have hv := congrArg (fun T : NativeCoreInducedBoundaryOrientation.E2 →L[ℝ] DifferentialGeometry.Manifold.ProdSpace => T (F.symm v)) (native_face_inclusion_chain I hdim hδ f hf hdisj hs b q)
  change D (F (F.symm v)) = A (mfderiv (𝓡 2) NativeCoreInducedBoundaryOrientation.halfSpaceProdModel (Subtype.val : retainedFace (cuttingCollarWidth (precision b.1)) → NativeCoreInducedBoundaryOrientation.Collar (cuttingCollarWidth (precision b.1))) q (F.symm v)) at hv
  rw [F.apply_symm_apply] at hv
  exact hv.symm

private theorem collar_three_push (b : ι × Bool) (o : SmoothOrientation I M)
    (hmatch :
      let hB := cuttingCollarWidth_pos (hδ b.1)
      letI := halfClosedIntervalChartedSpace hB
      letI := halfClosedInterval_isManifold hB
      ∀ q : NativeCoreInducedBoundaryOrientation.Collar (cuttingCollarWidth (precision b.1)),
        (radialCollarSmoothOrientation hL hB (Orientation.reindex ℝ NativeCoreInducedBoundaryOrientation.E3 i3 (oE b))).val q =
          (cuttingCollarSmoothOrientation I hdim hδ f hf hdisj hs b o).val q) :
    let : ChartedSpace DifferentialGeometry.Manifold.ProdModel (cutCore f) := cutCoreBoundaryChartedSpace I hdim hδ f hf hdisj
    let : IsManifold NativeCoreInducedBoundaryOrientation.halfSpaceProdModel ∞ (cutCore f) := cutCore_isManifold I hdim hδ f hf hdisj hs
    let hB := cuttingCollarWidth_pos (hδ b.1)
    letI := halfClosedIntervalChartedSpace hB
    letI := halfClosedInterval_isManifold hB
    letI := retainedFaceChartedSpace hB
    letI := retainedFace_isManifold hB
    ∀ q : NativeCoreInducedBoundaryOrientation.Collar (cuttingCollarWidth (precision b.1)),
      Orientation.map (Fin 3) (collarDifferential I hdim hδ f hf hdisj hs b q).toLinearEquiv
        (radialCollarTangentOrientationThree hL hB (oE b) q) =
          nativeCoreTangentOrientationThree I hdim hδ f hf hdisj hs o (cuttingCollarMap hδ f (fun i => (hf i).injective) hdisj b q) := by
  let : ChartedSpace DifferentialGeometry.Manifold.ProdModel (cutCore f) := cutCoreBoundaryChartedSpace I hdim hδ f hf hdisj
  let : IsManifold NativeCoreInducedBoundaryOrientation.halfSpaceProdModel ∞ (cutCore f) := cutCore_isManifold I hdim hδ f hf hdisj hs
  let hB := cuttingCollarWidth_pos (hδ b.1)
  let := halfClosedIntervalChartedSpace hB
  let := halfClosedInterval_isManifold hB
  let := retainedFaceChartedSpace hB
  let := retainedFace_isManifold hB
  dsimp only
  intro q
  let A := collarDifferential I hdim hδ f hf hdisj hs b q
  let oc := radialCollarTangentOrientationThree hL hB (oE b) q
  have he : Orientation.reindex ℝ DifferentialGeometry.Manifold.ProdSpace iR (Orientation.map (Fin 3) A.toLinearEquiv oc) =
      tangentOrientationEquiv A.toLinearEquiv (Orientation.reindex ℝ DifferentialGeometry.Manifold.ProdSpace iR oc) := by
    induction oc using Module.Ray.ind
    rfl
  apply (Orientation.reindex ℝ DifferentialGeometry.Manifold.ProdSpace iR).injective
  rw [he]
  rw [show (Orientation.reindex ℝ DifferentialGeometry.Manifold.ProdSpace iR)
      (nativeCoreTangentOrientationThree I hdim hδ f hf hdisj hs o
        (cuttingCollarMap hδ f (fun i => (hf i).injective) hdisj b q)) =
      (cutCoreSmoothOrientation I hdim hδ f hf hdisj hs o).val
        (cuttingCollarMap hδ f (fun i => (hf i).injective) hdisj b q) from
    Equiv.apply_symm_apply (Orientation.reindex ℝ DifferentialGeometry.Manifold.ProdSpace iR) _]
  have hc : Orientation.reindex ℝ DifferentialGeometry.Manifold.ProdSpace iR oc = (cuttingCollarSmoothOrientation I hdim hδ f hf hdisj hs b o).val q :=
    (radialCollarTangentOrientationThree_eq hL hB (oE b) q).trans (hmatch q)
  rw [hc]
  exact pullbackSmoothOrientation_pushforward NativeCoreInducedBoundaryOrientation.halfSpaceProdModel NativeCoreInducedBoundaryOrientation.halfSpaceProdModel (cuttingCollarMap hδ f (fun i => (hf i).injective) hdisj b)
    (cuttingCollarMap_isLocalDiffeomorph I hdim hδ f hf hdisj hs b).contMDiff
    (cuttingCollarMap_mfderiv_bijective I hdim hδ f hf hdisj hs b) (cutCoreSmoothOrientation I hdim hδ f hf hdisj hs o) q

theorem nativeCoreBoundarySmoothOrientation_induced (b : ι × Bool) (o : SmoothOrientation I M)
    (hmatch :
      let hB := cuttingCollarWidth_pos (hδ b.1)
      letI := halfClosedIntervalChartedSpace hB
      letI := halfClosedInterval_isManifold hB
      ∀ q : NativeCoreInducedBoundaryOrientation.Collar (cuttingCollarWidth (precision b.1)),
        (radialCollarSmoothOrientation hL hB (Orientation.reindex ℝ NativeCoreInducedBoundaryOrientation.E3 i3 (oE b))).val q =
          (cuttingCollarSmoothOrientation I hdim hδ f hf hdisj hs b o).val q) :
    let : ChartedSpace DifferentialGeometry.Manifold.ProdModel (cutCore f) := cutCoreBoundaryChartedSpace I hdim hδ f hf hdisj
    let : IsManifold NativeCoreInducedBoundaryOrientation.halfSpaceProdModel ∞ (cutCore f) := cutCore_isManifold I hdim hδ f hf hdisj hs
    let hB := cuttingCollarWidth_pos (hδ b.1)
    letI := halfClosedIntervalChartedSpace hB
    letI := halfClosedInterval_isManifold hB
    letI := retainedFaceChartedSpace hB
    letI := retainedFace_isManifold hB
    ∀ q : retainedFace (cuttingCollarWidth (precision b.1)),
      (nativeCoreBoundarySmoothOrientation I hdim hδ f hf hdisj hs hL oE).val (nativeCoreFaceDiffeomorph I hdim hδ f hf hdisj hs b q).val =
        Orientation.reindex ℝ NativeCoreInducedBoundaryOrientation.E2 NativeCoreInducedBoundaryOrientation.i2 (normalFirstOrientation (nativeCoreBoundaryIntrinsicFrame I hdim hδ f hf hdisj hs hL b q) NativeCoreInducedBoundaryOrientation.b2
          (nativeCoreTangentOrientationThree I hdim hδ f hf hdisj hs o (nativeCoreFaceDiffeomorph I hdim hδ f hf hdisj hs b q).val.val)) := by
  let : ChartedSpace DifferentialGeometry.Manifold.ProdModel (cutCore f) := cutCoreBoundaryChartedSpace I hdim hδ f hf hdisj
  let : IsManifold NativeCoreInducedBoundaryOrientation.halfSpaceProdModel ∞ (cutCore f) := cutCore_isManifold I hdim hδ f hf hdisj hs
  let hB := cuttingCollarWidth_pos (hδ b.1)
  let := halfClosedIntervalChartedSpace hB
  let := halfClosedInterval_isManifold hB
  let := retainedFaceChartedSpace hB
  let := retainedFace_isManifold hB
  dsimp only
  intro q
  let A := collarDifferential I hdim hδ f hf hdisj hs b q.val
  let F := faceDifferential I hdim hδ f hf hdisj hs b q
  let e := retainedFaceIntrinsicFrame hL hB q
  let oc := radialCollarTangentOrientationThree hL hB (oE b) q.val
  have hc : nativeCoreTangentOrientationThree I hdim hδ f hf hdisj hs o (nativeCoreFaceDiffeomorph I hdim hδ f hf hdisj hs b q).val.val =
      Orientation.map (Fin 3) A.toLinearEquiv oc := by
    rw [nativeCoreFaceDiffeomorph_apply]
    exact (collar_three_push I hdim hδ f hf hdisj hs hL oE b o hmatch q.val).symm
  have hN := normalFirstOrientation_change_boundary (e.trans A.toLinearEquiv) F.symm.toLinearEquiv NativeCoreInducedBoundaryOrientation.b2 NativeCoreInducedBoundaryOrientation.b2
    (Orientation.map (Fin 3) A.toLinearEquiv oc)
  have hA := normalFirstOrientation_map e A.toLinearEquiv NativeCoreInducedBoundaryOrientation.b2 oc
  have hface : (retainedFaceSmoothOrientation hL hB (oE b)).val q =
      Orientation.reindex ℝ NativeCoreInducedBoundaryOrientation.E2 NativeCoreInducedBoundaryOrientation.i2 (normalFirstOrientation e NativeCoreInducedBoundaryOrientation.b2 oc) :=
    retainedFaceSmoothOrientation_induced hL hB (oE b) q
  have hpush := nativeCoreFaceDiffeomorph_preserves_orientation I hdim hδ f hf hdisj hs hL oE b q
  calc
    (nativeCoreBoundarySmoothOrientation I hdim hδ f hf hdisj hs hL oE).val (nativeCoreFaceDiffeomorph I hdim hδ f hf hdisj hs b q).val =
        tangentOrientationEquiv F.toLinearEquiv ((retainedFaceSmoothOrientation hL hB (oE b)).val q) := hpush.symm
    _ = Orientation.reindex ℝ NativeCoreInducedBoundaryOrientation.E2 NativeCoreInducedBoundaryOrientation.i2 (Orientation.map (Fin 2) F.toLinearEquiv (normalFirstOrientation e NativeCoreInducedBoundaryOrientation.b2 oc)) := by
      rw [hface]
      exact (map_reindex F.toLinearEquiv _).symm
    _ = Orientation.reindex ℝ NativeCoreInducedBoundaryOrientation.E2 NativeCoreInducedBoundaryOrientation.i2 (normalFirstOrientation (nativeCoreBoundaryIntrinsicFrame I hdim hδ f hf hdisj hs hL b q) NativeCoreInducedBoundaryOrientation.b2
          (nativeCoreTangentOrientationThree I hdim hδ f hf hdisj hs o (nativeCoreFaceDiffeomorph I hdim hδ f hf hdisj hs b q).val.val)) := by
      rw [hc]
      exact congrArg (Orientation.reindex ℝ NativeCoreInducedBoundaryOrientation.E2 NativeCoreInducedBoundaryOrientation.i2) ((hN.trans (congrArg (Orientation.map (Fin 2) F.toLinearEquiv) hA)).symm)
end DifferentialGeometry.Topology.ThreeManifold.Surgery
