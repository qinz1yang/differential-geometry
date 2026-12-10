module

public import DifferentialGeometry.Analysis.LinearAlgebra.FinrankIdentities
public import DifferentialGeometry.Topology.Manifold.Attachment.RadialCollarOrientation
public import DifferentialGeometry.Topology.Manifold.ClopenOrientation
public import DifferentialGeometry.Topology.Manifold.ClosedBallOrientation
public import DifferentialGeometry.Topology.Manifold.CylinderCollar.Coordinates
public import DifferentialGeometry.Topology.Manifold.EuclideanHalfSpaceProd
public import DifferentialGeometry.Topology.Manifold.HalfClosedIntervalSmoothMaps
public import DifferentialGeometry.Topology.Manifold.OpenSubtypeDifferential
public import DifferentialGeometry.Topology.Manifold.SmoothOrientationComposition
public import DifferentialGeometry.Topology.Manifold.SmoothOrientationOpen
public import DifferentialGeometry.Topology.ThreeManifold.Surgery.FiniteCap.CuttingAnnulusCoordinates
public import DifferentialGeometry.Topology.ThreeManifold.Surgery.FiniteCap.CuttingCollarOrientation
public import DifferentialGeometry.Topology.ThreeManifold.Surgery.FiniteCap.FiniteCapDecomposition
public import DifferentialGeometry.Topology.ThreeManifold.Surgery.FiniteCap.FiniteCapLocalOrientations
public import DifferentialGeometry.Topology.ThreeManifold.Surgery.FiniteCap.FiniteCoreSmoothEmbedding
import all DifferentialGeometry.Topology.Manifold.Attachment.RadialCap
import all DifferentialGeometry.Topology.Manifold.Attachment.RadialCollarOrientation
import all DifferentialGeometry.Topology.ThreeManifold.Surgery.FiniteCap.CoreInclusionDifferential
import all DifferentialGeometry.Topology.ThreeManifold.Surgery.FiniteCap.CutCoreOrientation
import all DifferentialGeometry.Topology.ThreeManifold.Surgery.FiniteCap.CuttingCollarOrientation
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Module.Prod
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

@[expose] public section

noncomputable section

section
set_option autoImplicit false
open Set Function TopologicalSpace Manifold
open DifferentialGeometry.Geometry.Neck DifferentialGeometry.Topology.Manifold DifferentialGeometry.Topology.Manifold.Attachment
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Topology.ThreeManifold.Surgery
abbrev FiniteCap.FiniteCapSelectedOrientation.FiniteCoreOrientationCoordinates.E3 := EuclideanSpace ℝ (Fin 3)
abbrev FiniteCap.FiniteCapSelectedOrientation.FiniteCoreOrientationCoordinates.E2 := EuclideanSpace ℝ (Fin 2)
private abbrev finiteCoreOrientationCoordinatesER := FiniteCap.FiniteCapSelectedOrientation.FiniteCoreOrientationCoordinates.E2 × EuclideanSpace ℝ (Fin 1)
abbrev FiniteCap.FiniteCapSelectedOrientation.FiniteCoreOrientationCoordinates.S2 := Metric.sphere (0 : FiniteCoreOrientationCoordinates.E3) 1
abbrev FiniteCap.FiniteCapSelectedOrientation.FiniteCoreOrientationCoordinates.halfSpaceProdModel := (𝓡 2).prod (𝓡∂ 1)
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
variable [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
variable {ι : Type*} [Finite ι] {precision : ι → ℝ} {L : ℝ}
variable (hdim : Module.finrank ℝ E = 3) (hL : 0 < L) (hδ : ∀ i, 0 < precision i)
variable (f : ∀ i : ι, bufferedCylinder (precision i) → M)
variable (hf : ∀ i, _root_.Topology.IsOpenEmbedding (f i))
variable (hdisj : Pairwise (fun i j => Disjoint (range (f i)) (range (f j))))
variable (hs : ∀ i, IsLocalDiffeomorph SphereCylinderModel I ∞ (f i))
local notation "CoreCoordinateQ" => FiniteCapQuotient hL hδ f (fun i => _root_.Topology.IsEmbedding.injective (_root_.Topology.IsOpenEmbedding.toIsEmbedding (hf i))) hdisj

def finiteCoreOldDomainOpens : Opens (cutCore f) :=
  ⟨(Subtype.val : cutCore f → M) ⁻¹' interior (cutCore f),
    isOpen_interior.preimage continuous_subtype_val⟩

def finiteCoreOldLift : finiteCoreOldDomainOpens f → finiteCoreInteriorOpens hL hδ f hf hdisj :=
  fun p => ⟨finiteCoreInclusion hL hδ f (fun i => (hf i).injective) hdisj p.val,
    ⟨p.val, p.property, rfl⟩⟩

include hs in
theorem finiteCoreOldLift_contMDiff :
    let : ChartedSpace DifferentialGeometry.Manifold.ProdModel (cutCore f) := cutCoreBoundaryChartedSpace I hdim hδ f hf hdisj
    let : ChartedSpace FiniteCap.FiniteCapSelectedOrientation.FiniteCoreOrientationCoordinates.E3 CoreCoordinateQ := finiteCapChartedSpace I hdim hL hδ f hf hdisj
    ContMDiff FiniteCap.FiniteCapSelectedOrientation.FiniteCoreOrientationCoordinates.halfSpaceProdModel (𝓡 3) ∞ (finiteCoreOldLift hL hδ f hf hdisj) := by
  let : ChartedSpace DifferentialGeometry.Manifold.ProdModel (cutCore f) := cutCoreBoundaryChartedSpace I hdim hδ f hf hdisj
  let : ChartedSpace FiniteCap.FiniteCapSelectedOrientation.FiniteCoreOrientationCoordinates.E3 CoreCoordinateQ := finiteCapChartedSpace I hdim hL hδ f hf hdisj
  apply (ContMDiff.subtypeVal_comp_iff (finiteCoreInteriorOpens hL hδ f hf hdisj)
    (finiteCoreOldLift hL hδ f hf hdisj)).mp
  exact (finiteCoreInclusion_isSmoothEmbedding I hdim hL hδ f hf hdisj hs).contMDiff.comp
    (contMDiff_subtype_val (I := FiniteCap.FiniteCapSelectedOrientation.FiniteCoreOrientationCoordinates.halfSpaceProdModel) (U := finiteCoreOldDomainOpens f))

theorem finiteCoreOldLift_ambient_coordinate :
    let : ChartedSpace FiniteCap.FiniteCapSelectedOrientation.FiniteCoreOrientationCoordinates.E3 CoreCoordinateQ := finiteCapChartedSpace I hdim hL hδ f hf hdisj
    finiteOldAmbientCoordinateMap I hdim hL hδ f hf hdisj hs ∘ finiteCoreOldLift hL hδ f hf hdisj =
      (Subtype.val : cutCore f → M) ∘ (Subtype.val : finiteCoreOldDomainOpens f → cutCore f) := by
  let : ChartedSpace FiniteCap.FiniteCapSelectedOrientation.FiniteCoreOrientationCoordinates.E3 CoreCoordinateQ := finiteCapChartedSpace I hdim hL hδ f hf hdisj
  funext p
  let q := finiteCoreOldLift hL hδ f hf hdisj p
  let x := (finiteCoreInteriorDiffeomorph I hdim hL hδ f hf hdisj hs).symm q
  have hx : (⟨x.val, interior_subset x.property⟩ : cutCore f) = p.val :=
    (injective_finiteCoreInclusion hL hδ f (fun i => (hf i).injective) hdisj)
      (finiteCoreInteriorDiffeomorph_symm_original I hdim hL hδ f hf hdisj hs q)
  exact congrArg Subtype.val hx

theorem finiteCoreOldLift_ambient_mfderiv (p : finiteCoreOldDomainOpens f) :
    let : ChartedSpace DifferentialGeometry.Manifold.ProdModel (cutCore f) := cutCoreBoundaryChartedSpace I hdim hδ f hf hdisj
    let : ChartedSpace FiniteCap.FiniteCapSelectedOrientation.FiniteCoreOrientationCoordinates.E3 CoreCoordinateQ := finiteCapChartedSpace I hdim hL hδ f hf hdisj
    mfderiv FiniteCap.FiniteCapSelectedOrientation.FiniteCoreOrientationCoordinates.halfSpaceProdModel I (Subtype.val : cutCore f → M) p.val =
      (mfderiv (𝓡 3) I (finiteOldAmbientCoordinateMap I hdim hL hδ f hf hdisj hs)
        (finiteCoreOldLift hL hδ f hf hdisj p)).comp
      (mfderiv FiniteCap.FiniteCapSelectedOrientation.FiniteCoreOrientationCoordinates.halfSpaceProdModel (𝓡 3) (finiteCoreInclusion hL hδ f (fun i => (hf i).injective) hdisj) p.val) := by
  let : ChartedSpace DifferentialGeometry.Manifold.ProdModel (cutCore f) := cutCoreBoundaryChartedSpace I hdim hδ f hf hdisj
  let : ChartedSpace FiniteCap.FiniteCapSelectedOrientation.FiniteCoreOrientationCoordinates.E3 CoreCoordinateQ := finiteCapChartedSpace I hdim hL hδ f hf hdisj
  let K := finiteCoreOldDomainOpens f
  let O := finiteCoreInteriorOpens hL hδ f hf hdisj
  let j := finiteCoreInclusion hL hδ f (fun i => (hf i).injective) hdisj
  let a := (Subtype.val : cutCore f → M)
  let σ := finiteOldAmbientCoordinateMap I hdim hL hδ f hf hdisj hs
  let jO := finiteCoreOldLift hL hδ f hf hdisj
  have hj := (finiteCoreInclusion_isSmoothEmbedding I hdim hL hδ f hf hdisj hs).contMDiff
  have ha := (cutCore_ambientInclusion_isSmoothEmbedding I hdim hδ f hf hdisj hs).contMDiff
  have hσ := finiteOldAmbientCoordinateMap_contMDiff I hdim hL hδ f hf hdisj hs
  have hjO := finiteCoreOldLift_contMDiff I hdim hL hδ f hf hdisj hs
  have hDj : (mfderiv FiniteCap.FiniteCapSelectedOrientation.FiniteCoreOrientationCoordinates.halfSpaceProdModel (𝓡 3) jO p : finiteCoreOrientationCoordinatesER →L[ℝ] FiniteCap.FiniteCapSelectedOrientation.FiniteCoreOrientationCoordinates.E3) = mfderiv FiniteCap.FiniteCapSelectedOrientation.FiniteCoreOrientationCoordinates.halfSpaceProdModel (𝓡 3) j p.val :=
    (mfderiv_comp_open_val FiniteCap.FiniteCapSelectedOrientation.FiniteCoreOrientationCoordinates.halfSpaceProdModel (𝓡 3) O jO hjO p).symm.trans
      (DifferentialGeometry.mfderiv_restrict_open (I := FiniteCap.FiniteCapSelectedOrientation.FiniteCoreOrientationCoordinates.halfSpaceProdModel) (J := 𝓡 3) j K p)
  have hcomp : (mfderiv FiniteCap.FiniteCapSelectedOrientation.FiniteCoreOrientationCoordinates.halfSpaceProdModel I (σ ∘ jO) p : finiteCoreOrientationCoordinatesER →L[ℝ] E) =
      (mfderiv (𝓡 3) I σ (jO p)).comp (mfderiv FiniteCap.FiniteCapSelectedOrientation.FiniteCoreOrientationCoordinates.halfSpaceProdModel (𝓡 3) jO p) :=
    mfderiv_comp (f := jO) (g := σ) p (hσ.mdifferentiableAt (by simp)) (hjO.mdifferentiableAt (by simp))
  let D : (K → M) → (finiteCoreOrientationCoordinatesER →L[ℝ] E) := fun g => mfderiv FiniteCap.FiniteCapSelectedOrientation.FiniteCoreOrientationCoordinates.halfSpaceProdModel I g p
  have hd : (mfderiv FiniteCap.FiniteCapSelectedOrientation.FiniteCoreOrientationCoordinates.halfSpaceProdModel I (σ ∘ jO) p : finiteCoreOrientationCoordinatesER →L[ℝ] E) =
      mfderiv FiniteCap.FiniteCapSelectedOrientation.FiniteCoreOrientationCoordinates.halfSpaceProdModel I (a ∘ (Subtype.val : K → cutCore f)) p :=
    congrArg D (finiteCoreOldLift_ambient_coordinate I hdim hL hδ f hf hdisj hs)
  have hrestrict : (mfderiv FiniteCap.FiniteCapSelectedOrientation.FiniteCoreOrientationCoordinates.halfSpaceProdModel I a p.val : finiteCoreOrientationCoordinatesER →L[ℝ] E) =
      mfderiv FiniteCap.FiniteCapSelectedOrientation.FiniteCoreOrientationCoordinates.halfSpaceProdModel I (a ∘ (Subtype.val : K → cutCore f)) p :=
    (DifferentialGeometry.mfderiv_restrict_open (I := FiniteCap.FiniteCapSelectedOrientation.FiniteCoreOrientationCoordinates.halfSpaceProdModel) (J := I) a K p).symm
  have hlast : (mfderiv (𝓡 3) I σ (jO p)).comp (mfderiv FiniteCap.FiniteCapSelectedOrientation.FiniteCoreOrientationCoordinates.halfSpaceProdModel (𝓡 3) jO p) =
      ((mfderiv (𝓡 3) I σ (jO p)).comp (mfderiv FiniteCap.FiniteCapSelectedOrientation.FiniteCoreOrientationCoordinates.halfSpaceProdModel (𝓡 3) j p.val) : finiteCoreOrientationCoordinatesER →L[ℝ] E) :=
    congrArg (fun A : finiteCoreOrientationCoordinatesER →L[ℝ] FiniteCap.FiniteCapSelectedOrientation.FiniteCoreOrientationCoordinates.E3 => (mfderiv (𝓡 3) I σ (jO p)).comp A) hDj
  exact hrestrict.trans (hd.symm.trans (hcomp.trans hlast))

def finiteCoreCollarLift (b : ι × Bool) :
    FiniteCap.FiniteCapSelectedOrientation.FiniteCoreOrientationCoordinates.S2 × Ico (0 : ℝ) (cuttingCollarWidth (precision b.1)) → finiteCapNeighborhoodOpens hL hδ f hf hdisj b :=
  fun q => ⟨finiteCoreInclusion hL hδ f (fun i => (hf i).injective) hdisj
    (cuttingCollarMap hδ f (fun i => (hf i).injective) hdisj b q), Or.inr ⟨q, rfl⟩⟩

include hs in
theorem finiteCoreCollarLift_contMDiff (b : ι × Bool) :
    letI := halfClosedIntervalChartedSpace (cuttingCollarWidth_pos (hδ b.1))
    let : ChartedSpace FiniteCap.FiniteCapSelectedOrientation.FiniteCoreOrientationCoordinates.E3 CoreCoordinateQ := finiteCapChartedSpace I hdim hL hδ f hf hdisj
    ContMDiff FiniteCap.FiniteCapSelectedOrientation.FiniteCoreOrientationCoordinates.halfSpaceProdModel (𝓡 3) ∞ (finiteCoreCollarLift hL hδ f hf hdisj b) := by
  let := halfClosedIntervalChartedSpace (cuttingCollarWidth_pos (hδ b.1))
  let : ChartedSpace DifferentialGeometry.Manifold.ProdModel (cutCore f) := cutCoreBoundaryChartedSpace I hdim hδ f hf hdisj
  let : ChartedSpace FiniteCap.FiniteCapSelectedOrientation.FiniteCoreOrientationCoordinates.E3 CoreCoordinateQ := finiteCapChartedSpace I hdim hL hδ f hf hdisj
  apply (ContMDiff.subtypeVal_comp_iff (finiteCapNeighborhoodOpens hL hδ f hf hdisj b)
    (finiteCoreCollarLift hL hδ f hf hdisj b)).mp
  exact (finiteCoreInclusion_isSmoothEmbedding I hdim hL hδ f hf hdisj hs).contMDiff.comp
    (cuttingCollarMap_isLocalDiffeomorph I hdim hδ f hf hdisj hs b).contMDiff

theorem finiteCoreCollarLift_radial_coordinate (b : ι × Bool) :
    let : ChartedSpace FiniteCap.FiniteCapSelectedOrientation.FiniteCoreOrientationCoordinates.E3 CoreCoordinateQ := finiteCapChartedSpace I hdim hL hδ f hf hdisj
    finiteCapRadialCoordinateMap I hdim hL hδ f hf hdisj hs b ∘ finiteCoreCollarLift hL hδ f hf hdisj b =
      radialCollarOrientationMap L (cuttingCollarWidth (precision b.1)) := by
  let : ChartedSpace FiniteCap.FiniteCapSelectedOrientation.FiniteCoreOrientationCoordinates.E3 CoreCoordinateQ := finiteCapChartedSpace I hdim hL hδ f hf hdisj
  funext q
  exact finiteCapNeighborhoodHomeomorph_collar hL hδ f hf hdisj b q

theorem finiteCoreCollarLift_radial_mfderiv (b : ι × Bool)
    (q : FiniteCap.FiniteCapSelectedOrientation.FiniteCoreOrientationCoordinates.S2 × Ico (0 : ℝ) (cuttingCollarWidth (precision b.1))) :
    letI := halfClosedIntervalChartedSpace (cuttingCollarWidth_pos (hδ b.1))
    let : ChartedSpace DifferentialGeometry.Manifold.ProdModel (cutCore f) := cutCoreBoundaryChartedSpace I hdim hδ f hf hdisj
    let : ChartedSpace FiniteCap.FiniteCapSelectedOrientation.FiniteCoreOrientationCoordinates.E3 CoreCoordinateQ := finiteCapChartedSpace I hdim hL hδ f hf hdisj
    mfderiv FiniteCap.FiniteCapSelectedOrientation.FiniteCoreOrientationCoordinates.halfSpaceProdModel (𝓡 3) (radialCollarOrientationMap L (cuttingCollarWidth (precision b.1))) q =
      (mfderiv (𝓡 3) (𝓡 3) (finiteCapRadialCoordinateMap I hdim hL hδ f hf hdisj hs b)
        (finiteCoreCollarLift hL hδ f hf hdisj b q)).comp
      ((mfderiv FiniteCap.FiniteCapSelectedOrientation.FiniteCoreOrientationCoordinates.halfSpaceProdModel (𝓡 3) (finiteCoreInclusion hL hδ f (fun i => (hf i).injective) hdisj)
        (cuttingCollarMap hδ f (fun i => (hf i).injective) hdisj b q)).comp
       (mfderiv FiniteCap.FiniteCapSelectedOrientation.FiniteCoreOrientationCoordinates.halfSpaceProdModel FiniteCap.FiniteCapSelectedOrientation.FiniteCoreOrientationCoordinates.halfSpaceProdModel (cuttingCollarMap hδ f (fun i => (hf i).injective) hdisj b) q)) := by
  let := halfClosedIntervalChartedSpace (cuttingCollarWidth_pos (hδ b.1))
  let : ChartedSpace DifferentialGeometry.Manifold.ProdModel (cutCore f) := cutCoreBoundaryChartedSpace I hdim hδ f hf hdisj
  let : ChartedSpace FiniteCap.FiniteCapSelectedOrientation.FiniteCoreOrientationCoordinates.E3 CoreCoordinateQ := finiteCapChartedSpace I hdim hL hδ f hf hdisj
  let N := finiteCapNeighborhoodOpens hL hδ f hf hdisj b
  let j := finiteCoreInclusion hL hδ f (fun i => (hf i).injective) hdisj
  let κ := cuttingCollarMap hδ f (fun i => (hf i).injective) hdisj b
  let jN := finiteCoreCollarLift hL hδ f hf hdisj b
  let C := finiteCapRadialCoordinateMap I hdim hL hδ f hf hdisj hs b
  let ρ := radialCollarOrientationMap L (cuttingCollarWidth (precision b.1))
  have hj := (finiteCoreInclusion_isSmoothEmbedding I hdim hL hδ f hf hdisj hs).contMDiff
  have hκ := (cuttingCollarMap_isLocalDiffeomorph I hdim hδ f hf hdisj hs b).contMDiff
  have hjN := finiteCoreCollarLift_contMDiff I hdim hL hδ f hf hdisj hs b
  have hC := finiteCapRadialCoordinateMap_contMDiff I hdim hL hδ f hf hdisj hs b
  have hN : (mfderiv FiniteCap.FiniteCapSelectedOrientation.FiniteCoreOrientationCoordinates.halfSpaceProdModel (𝓡 3) jN q : finiteCoreOrientationCoordinatesER →L[ℝ] FiniteCap.FiniteCapSelectedOrientation.FiniteCoreOrientationCoordinates.E3) =
      mfderiv FiniteCap.FiniteCapSelectedOrientation.FiniteCoreOrientationCoordinates.halfSpaceProdModel (𝓡 3) (j ∘ κ) q := (mfderiv_comp_open_val FiniteCap.FiniteCapSelectedOrientation.FiniteCoreOrientationCoordinates.halfSpaceProdModel (𝓡 3) N jN hjN q).symm
  have hjκ : (mfderiv FiniteCap.FiniteCapSelectedOrientation.FiniteCoreOrientationCoordinates.halfSpaceProdModel (𝓡 3) (j ∘ κ) q : finiteCoreOrientationCoordinatesER →L[ℝ] FiniteCap.FiniteCapSelectedOrientation.FiniteCoreOrientationCoordinates.E3) =
      (mfderiv FiniteCap.FiniteCapSelectedOrientation.FiniteCoreOrientationCoordinates.halfSpaceProdModel (𝓡 3) j (κ q)).comp (mfderiv FiniteCap.FiniteCapSelectedOrientation.FiniteCoreOrientationCoordinates.halfSpaceProdModel FiniteCap.FiniteCapSelectedOrientation.FiniteCoreOrientationCoordinates.halfSpaceProdModel κ q) :=
    mfderiv_comp (f := κ) (g := j) q (hj.mdifferentiableAt (by simp)) (hκ.mdifferentiableAt (by simp))
  have hcomp : (mfderiv FiniteCap.FiniteCapSelectedOrientation.FiniteCoreOrientationCoordinates.halfSpaceProdModel (𝓡 3) (C ∘ jN) q : finiteCoreOrientationCoordinatesER →L[ℝ] FiniteCap.FiniteCapSelectedOrientation.FiniteCoreOrientationCoordinates.E3) =
      (mfderiv (𝓡 3) (𝓡 3) C (jN q)).comp (mfderiv FiniteCap.FiniteCapSelectedOrientation.FiniteCoreOrientationCoordinates.halfSpaceProdModel (𝓡 3) jN q) :=
    mfderiv_comp (f := jN) (g := C) q (hC.mdifferentiableAt (by simp)) (hjN.mdifferentiableAt (by simp))
  let D : (FiniteCap.FiniteCapSelectedOrientation.FiniteCoreOrientationCoordinates.S2 × Ico (0 : ℝ) (cuttingCollarWidth (precision b.1)) → FiniteCap.FiniteCapSelectedOrientation.FiniteCoreOrientationCoordinates.E3) → (finiteCoreOrientationCoordinatesER →L[ℝ] FiniteCap.FiniteCapSelectedOrientation.FiniteCoreOrientationCoordinates.E3) :=
    fun g => mfderiv FiniteCap.FiniteCapSelectedOrientation.FiniteCoreOrientationCoordinates.halfSpaceProdModel (𝓡 3) g q
  have hd : (mfderiv FiniteCap.FiniteCapSelectedOrientation.FiniteCoreOrientationCoordinates.halfSpaceProdModel (𝓡 3) (C ∘ jN) q : finiteCoreOrientationCoordinatesER →L[ℝ] FiniteCap.FiniteCapSelectedOrientation.FiniteCoreOrientationCoordinates.E3) = mfderiv FiniteCap.FiniteCapSelectedOrientation.FiniteCoreOrientationCoordinates.halfSpaceProdModel (𝓡 3) ρ q :=
    congrArg D (finiteCoreCollarLift_radial_coordinate I hdim hL hδ f hf hdisj hs b)
  exact hd.symm.trans (hcomp.trans
    (congrArg (fun A : finiteCoreOrientationCoordinatesER →L[ℝ] FiniteCap.FiniteCapSelectedOrientation.FiniteCoreOrientationCoordinates.E3 => (mfderiv (𝓡 3) (𝓡 3) C (jN q)).comp A) (hN.trans hjκ)))
end DifferentialGeometry.Topology.ThreeManifold.Surgery
end

section
set_option autoImplicit false
open Set Function TopologicalSpace Manifold
open DifferentialGeometry.Geometry.Neck DifferentialGeometry.Topology.Manifold
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Topology.ThreeManifold.Surgery
abbrev FiniteCap.FiniteCapSelectedOrientation.FiniteCapOverlapCoordinates.E3 := EuclideanSpace ℝ (Fin 3)
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
variable [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
variable {ι : Type*} [Finite ι] {precision : ι → ℝ} {L : ℝ}
variable (hdim : Module.finrank ℝ E = 3) (hL : 0 < L) (hδ : ∀ i, 0 < precision i)
variable (f : ∀ i : ι, bufferedCylinder (precision i) → M)
variable (hf : ∀ i, _root_.Topology.IsOpenEmbedding (f i))
variable (hdisj : Pairwise (fun i j => Disjoint (range (f i)) (range (f j))))
variable (hs : ∀ i, IsLocalDiffeomorph DifferentialGeometry.Topology.Manifold.SphereCylinderModel I ∞ (f i))
local notation "OverlapOrientationQ" => FiniteCapQuotient hL hδ f (fun i => _root_.Topology.IsEmbedding.injective (_root_.Topology.IsOpenEmbedding.toIsEmbedding (hf i))) hdisj

def finiteCapOldOverlapOpens (b : ι × Bool) : Opens OverlapOrientationQ :=
  finiteCapNeighborhoodOpens hL hδ f hf hdisj b ⊓ finiteCoreInteriorOpens hL hδ f hf hdisj

theorem overlap_radial_mem (b : ι × Bool)
    (p : finiteCapOldOverlapOpens hL hδ f hf hdisj b) :
    let : ChartedSpace FiniteCap.FiniteCapSelectedOrientation.FiniteCapOverlapCoordinates.E3 OverlapOrientationQ := finiteCapChartedSpace I hdim hL hδ f hf hdisj
    finiteCapRadialCoordinateMap I hdim hL hδ f hf hdisj hs b ⟨p.val, p.property.1⟩ ∈
      cuttingAnnulus L (precision b.1) := by
  let : ChartedSpace FiniteCap.FiniteCapSelectedOrientation.FiniteCapOverlapCoordinates.E3 OverlapOrientationQ := finiteCapChartedSpace I hdim hL hδ f hf hdisj
  have hp : p.val ∈ (finiteCapOpenChart hL hδ f hf hdisj b).source := by
    rw [finiteCapOpenChart_source]
    exact p.property.1
  have hx : finiteCapOpenChart hL hδ f hf hdisj b p.val ∈
      finiteCapOpenChart hL hδ f hf hdisj b ''
        ((finiteCapOpenChart hL hδ f hf hdisj b).source ∩
          finiteCoreInterior hL hδ f (fun i => (hf i).injective) hdisj) :=
    ⟨p.val, ⟨hp, p.property.2⟩, rfl⟩
  rw [finiteCapOpenChart_interior_overlap_image hL hδ f hf hdisj b] at hx
  rw [finiteCapRadialCoordinateMap_eq_openChart]
  exact hx

def finiteCapOldOverlapRadialMap (b : ι × Bool) :
    let : ChartedSpace FiniteCap.FiniteCapSelectedOrientation.FiniteCapOverlapCoordinates.E3 OverlapOrientationQ := finiteCapChartedSpace I hdim hL hδ f hf hdisj
    finiteCapOldOverlapOpens hL hδ f hf hdisj b → cuttingAnnulus L (precision b.1) := by
  let : ChartedSpace FiniteCap.FiniteCapSelectedOrientation.FiniteCapOverlapCoordinates.E3 OverlapOrientationQ := finiteCapChartedSpace I hdim hL hδ f hf hdisj
  exact fun p => ⟨finiteCapRadialCoordinateMap I hdim hL hδ f hf hdisj hs b ⟨p.val, p.property.1⟩,
    overlap_radial_mem I hdim hL hδ f hf hdisj hs b p⟩

theorem finiteCapOldOverlapRadialMap_contMDiff (b : ι × Bool) :
    let : ChartedSpace FiniteCap.FiniteCapSelectedOrientation.FiniteCapOverlapCoordinates.E3 OverlapOrientationQ := finiteCapChartedSpace I hdim hL hδ f hf hdisj
    ContMDiff (𝓡 3) (𝓡 3) ∞ (finiteCapOldOverlapRadialMap I hdim hL hδ f hf hdisj hs b) := by
  let : ChartedSpace FiniteCap.FiniteCapSelectedOrientation.FiniteCapOverlapCoordinates.E3 OverlapOrientationQ := finiteCapChartedSpace I hdim hL hδ f hf hdisj
  apply (ContMDiff.subtypeVal_comp_iff (cuttingAnnulus L (precision b.1))
    (finiteCapOldOverlapRadialMap I hdim hL hδ f hf hdisj hs b)).mp
  exact (finiteCapRadialCoordinateMap_contMDiff I hdim hL hδ f hf hdisj hs b).comp
    (contMDiff_inclusion (I := 𝓡 3)
      (show finiteCapOldOverlapOpens hL hδ f hf hdisj b ≤ finiteCapNeighborhoodOpens hL hδ f hf hdisj b from inf_le_left))

theorem finiteCapOldOverlapRadialMap_mfderiv_bijective (b : ι × Bool)
    (p : finiteCapOldOverlapOpens hL hδ f hf hdisj b) :
    let : ChartedSpace FiniteCap.FiniteCapSelectedOrientation.FiniteCapOverlapCoordinates.E3 OverlapOrientationQ := finiteCapChartedSpace I hdim hL hδ f hf hdisj
    Bijective (mfderiv (𝓡 3) (𝓡 3) (finiteCapOldOverlapRadialMap I hdim hL hδ f hf hdisj hs b) p) := by
  let : ChartedSpace FiniteCap.FiniteCapSelectedOrientation.FiniteCapOverlapCoordinates.E3 OverlapOrientationQ := finiteCapChartedSpace I hdim hL hδ f hf hdisj
  let A := cuttingAnnulus L (precision b.1)
  let F := finiteCapOldOverlapRadialMap I hdim hL hδ f hf hdisj hs b
  have hinc : finiteCapOldOverlapOpens hL hδ f hf hdisj b ≤ finiteCapNeighborhoodOpens hL hδ f hf hdisj b := inf_le_left
  let j := Opens.inclusion hinc
  have hj : ContMDiff (𝓡 3) (𝓡 3) ∞ j := contMDiff_inclusion hinc
  have hbj : ∀ q, Bijective (mfderiv (𝓡 3) (𝓡 3) j q) := by
    intro q
    rw [DifferentialGeometry.mfderiv_opens_incl]
    exact Function.bijective_id
  have hb : Bijective (mfderiv (𝓡 3) (𝓡 3) ((Subtype.val : A → FiniteCap.FiniteCapSelectedOrientation.FiniteCapOverlapCoordinates.E3) ∘ F) p) :=
    bijective_mfderiv_comp (𝓡 3) (𝓡 3) (𝓡 3) j
      (finiteCapRadialCoordinateMap I hdim hL hδ f hf hdisj hs b) hj
      (finiteCapRadialCoordinateMap_contMDiff I hdim hL hδ f hf hdisj hs b) hbj
      (finiteCapRadialCoordinateMap_mfderiv_bijective I hdim hL hδ f hf hdisj hs b) p
  rw [mfderiv_comp_open_val (𝓡 3) (𝓡 3) A F
    (finiteCapOldOverlapRadialMap_contMDiff I hdim hL hδ f hf hdisj hs b) p] at hb
  exact hb

theorem finiteCapOldOverlap_old_coordinate (b : ι × Bool) :
    let : ChartedSpace FiniteCap.FiniteCapSelectedOrientation.FiniteCapOverlapCoordinates.E3 OverlapOrientationQ := finiteCapChartedSpace I hdim hL hδ f hf hdisj
    (finiteOldAmbientCoordinateMap I hdim hL hδ f hf hdisj hs ∘
      Opens.inclusion (show finiteCapOldOverlapOpens hL hδ f hf hdisj b ≤
        finiteCoreInteriorOpens hL hδ f hf hdisj from inf_le_right)) =
      (f b.1 ∘ cuttingAnnulusCylinderMap hL (hδ b.1) b.2) ∘
        finiteCapOldOverlapRadialMap I hdim hL hδ f hf hdisj hs b := by
  let : ChartedSpace FiniteCap.FiniteCapSelectedOrientation.FiniteCapOverlapCoordinates.E3 OverlapOrientationQ := finiteCapChartedSpace I hdim hL hδ f hf hdisj
  funext p
  let x := finiteCapOldOverlapRadialMap I hdim hL hδ f hf hdisj hs b p
  let c := finiteCapOpenChart hL hδ f hf hdisj b
  let pOld : finiteCoreInteriorOpens hL hδ f hf hdisj := ⟨p.val, p.property.2⟩
  have hp : p.val ∈ c.source := by
    rw [finiteCapOpenChart_source]
    exact p.property.1
  have hx : x.val = c p.val := finiteCapRadialCoordinateMap_eq_openChart I hdim hL hδ f hf hdisj hs b ⟨p.val, p.property.1⟩
  have hc : c.symm x.val = p.val := by
    rw [hx]
    exact c.left_inv hp
  have hAnn : finiteCoreInteriorMap hL hδ f (fun i => (hf i).injective) hdisj
      (finiteCapAnnulusOldMap hL hδ f hf hdisj b x) = p.val :=
    (finiteCapOpenChart_symm_annulus hL hδ f hf hdisj b x).symm.trans hc
  have hOld := finiteCoreInteriorDiffeomorph_symm_original I hdim hL hδ f hf hdisj hs pOld
  have he : (finiteCoreInteriorDiffeomorph I hdim hL hδ f hf hdisj hs).symm pOld =
      finiteCapAnnulusOldMap hL hδ f hf hdisj b x :=
    (isOpenEmbedding_finiteCoreInteriorMap hL hδ f hf hdisj).injective (hOld.trans hAnn.symm)
  exact congrArg Subtype.val he

theorem finiteCapOldOverlap_radial_mfderiv (b : ι × Bool)
    (p : finiteCapOldOverlapOpens hL hδ f hf hdisj b) :
    let : ChartedSpace FiniteCap.FiniteCapSelectedOrientation.FiniteCapOverlapCoordinates.E3 OverlapOrientationQ := finiteCapChartedSpace I hdim hL hδ f hf hdisj
    mfderiv (𝓡 3) (𝓡 3) (finiteCapRadialCoordinateMap I hdim hL hδ f hf hdisj hs b)
      ⟨p.val, p.property.1⟩ =
    mfderiv (𝓡 3) (𝓡 3) (finiteCapOldOverlapRadialMap I hdim hL hδ f hf hdisj hs b) p := by
  let : ChartedSpace FiniteCap.FiniteCapSelectedOrientation.FiniteCapOverlapCoordinates.E3 OverlapOrientationQ := finiteCapChartedSpace I hdim hL hδ f hf hdisj
  let A := cuttingAnnulus L (precision b.1)
  let C := finiteCapRadialCoordinateMap I hdim hL hδ f hf hdisj hs b
  let r := finiteCapOldOverlapRadialMap I hdim hL hδ f hf hdisj hs b
  have hinc : finiteCapOldOverlapOpens hL hδ f hf hdisj b ≤
      finiteCapNeighborhoodOpens hL hδ f hf hdisj b := inf_le_left
  let j := Opens.inclusion hinc
  have hj : ContMDiff (𝓡 3) (𝓡 3) ∞ j := contMDiff_inclusion hinc
  have hC := finiteCapRadialCoordinateMap_contMDiff I hdim hL hδ f hf hdisj hs b
  have hr := finiteCapOldOverlapRadialMap_contMDiff I hdim hL hδ f hf hdisj hs b
  have h₁ := mfderiv_comp (f := j) (g := C) p
    (hC.mdifferentiable (by simp) (j p)) (hj.mdifferentiable (by simp) p)
  rw [DifferentialGeometry.mfderiv_opens_incl] at h₁
  have h₁' : (mfderiv (𝓡 3) (𝓡 3) (C ∘ j) p : FiniteCap.FiniteCapSelectedOrientation.FiniteCapOverlapCoordinates.E3 →L[ℝ] FiniteCap.FiniteCapSelectedOrientation.FiniteCapOverlapCoordinates.E3) =
      mfderiv (𝓡 3) (𝓡 3) C ⟨p.val, p.property.1⟩ := h₁
  have h₂ := mfderiv_comp_open_val (𝓡 3) (𝓡 3) A r hr p
  have h₂' : (mfderiv (𝓡 3) (𝓡 3) (C ∘ j) p : FiniteCap.FiniteCapSelectedOrientation.FiniteCapOverlapCoordinates.E3 →L[ℝ] FiniteCap.FiniteCapSelectedOrientation.FiniteCapOverlapCoordinates.E3) =
      mfderiv (𝓡 3) (𝓡 3) r p := h₂
  exact h₁'.symm.trans h₂'

theorem finiteCapOldOverlap_old_mfderiv (b : ι × Bool)
    (p : finiteCapOldOverlapOpens hL hδ f hf hdisj b) :
    let : ChartedSpace FiniteCap.FiniteCapSelectedOrientation.FiniteCapOverlapCoordinates.E3 OverlapOrientationQ := finiteCapChartedSpace I hdim hL hδ f hf hdisj
    mfderiv (𝓡 3) I (finiteOldAmbientCoordinateMap I hdim hL hδ f hf hdisj hs)
      ⟨p.val, p.property.2⟩ =
      (mfderiv (𝓡 3) I (f b.1 ∘ cuttingAnnulusCylinderMap hL (hδ b.1) b.2)
        (finiteCapOldOverlapRadialMap I hdim hL hδ f hf hdisj hs b p)).comp
      (mfderiv (𝓡 3) (𝓡 3) (finiteCapOldOverlapRadialMap I hdim hL hδ f hf hdisj hs b) p) := by
  let : ChartedSpace FiniteCap.FiniteCapSelectedOrientation.FiniteCapOverlapCoordinates.E3 OverlapOrientationQ := finiteCapChartedSpace I hdim hL hδ f hf hdisj
  let σ := finiteOldAmbientCoordinateMap I hdim hL hδ f hf hdisj hs
  let F := f b.1 ∘ cuttingAnnulusCylinderMap hL (hδ b.1) b.2
  let r := finiteCapOldOverlapRadialMap I hdim hL hδ f hf hdisj hs b
  have hinc : finiteCapOldOverlapOpens hL hδ f hf hdisj b ≤
      finiteCoreInteriorOpens hL hδ f hf hdisj := inf_le_right
  let j := Opens.inclusion hinc
  have hj : ContMDiff (𝓡 3) (𝓡 3) ∞ j := contMDiff_inclusion hinc
  have hσ := finiteOldAmbientCoordinateMap_contMDiff I hdim hL hδ f hf hdisj hs
  have hr := finiteCapOldOverlapRadialMap_contMDiff I hdim hL hδ f hf hdisj hs b
  have hF : ContMDiff (𝓡 3) I ∞ F :=
    (finiteCapAnnulusAmbient_isLocalDiffeomorph (I := I) hL hδ f hs b).contMDiff
  have h₁ := mfderiv_comp (f := j) (g := σ) p
    (hσ.mdifferentiable (by simp) (j p)) (hj.mdifferentiable (by simp) p)
  rw [DifferentialGeometry.mfderiv_opens_incl] at h₁
  have h₁' : (mfderiv (𝓡 3) I (σ ∘ j) p : FiniteCap.FiniteCapSelectedOrientation.FiniteCapOverlapCoordinates.E3 →L[ℝ] E) =
      mfderiv (𝓡 3) I σ ⟨p.val, p.property.2⟩ := h₁
  have h₂ := mfderiv_comp (f := r) (g := F) p
    (hF.mdifferentiable (by simp) (r p)) (hr.mdifferentiable (by simp) p)
  have h₂' : (mfderiv (𝓡 3) I (F ∘ r) p : FiniteCap.FiniteCapSelectedOrientation.FiniteCapOverlapCoordinates.E3 →L[ℝ] E) =
      (mfderiv (𝓡 3) I F (r p)).comp (mfderiv (𝓡 3) (𝓡 3) r p) := h₂
  let D : (finiteCapOldOverlapOpens hL hδ f hf hdisj b → M) → (FiniteCap.FiniteCapSelectedOrientation.FiniteCapOverlapCoordinates.E3 →L[ℝ] E) :=
    fun g => mfderiv (𝓡 3) I g p
  have hd : (mfderiv (𝓡 3) I (σ ∘ j) p : FiniteCap.FiniteCapSelectedOrientation.FiniteCapOverlapCoordinates.E3 →L[ℝ] E) =
      mfderiv (𝓡 3) I (F ∘ r) p :=
    congrArg D (finiteCapOldOverlap_old_coordinate I hdim hL hδ f hf hdisj hs b)
  exact h₁'.symm.trans (hd.trans h₂')
end DifferentialGeometry.Topology.ThreeManifold.Surgery
end

section
set_option autoImplicit false
open Set Function TopologicalSpace Manifold
open DifferentialGeometry.Topology.Manifold DifferentialGeometry.Topology.Manifold.Attachment
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Topology.ThreeManifold.Surgery
abbrev FiniteCap.FiniteCapSelectedOrientation.RadialAnnulusOrientation.E3 := EuclideanSpace ℝ (Fin 3)
private abbrev S2 := Metric.sphere (0 : FiniteCap.FiniteCapSelectedOrientation.RadialAnnulusOrientation.E3) 1
abbrev FiniteCap.FiniteCapSelectedOrientation.RadialAnnulusOrientation.halfSpaceProdModel := (𝓡 2).prod (𝓡∂ 1)

theorem cuttingAnnulusCollar_contMDiff {L δ : ℝ} (hL : 0 < L) (hδ : 0 < δ) :
    letI := halfClosedIntervalChartedSpace (cuttingCollarWidth_pos hδ)
    ContMDiff (𝓡 3) FiniteCap.FiniteCapSelectedOrientation.RadialAnnulusOrientation.halfSpaceProdModel ∞ (cuttingAnnulusCollar (δ := δ) hL) := by
  let := halfClosedIntervalChartedSpace (cuttingCollarWidth_pos hδ)
  have hn : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ (fun x : cuttingAnnulus L δ => ‖x.val‖) := by
    intro x
    apply (contMDiffAt_subtype_iff (U := cuttingAnnulus L δ)).mpr
    exact (contDiffAt_norm ℝ (norm_pos_iff.mp (hL.trans x.property.1))).contMDiffAt
  have hang : ContMDiff (𝓡 3) (𝓡 2) ∞
      (fun x : cuttingAnnulus L δ => (cuttingAnnulusCollar hL x).1) := by
    have hv : ContMDiff (𝓡 3) (𝓡 3) ∞
        (fun x : cuttingAnnulus L δ => (cuttingAnnulusCollar hL x).1.val) := by
      simp_rw [cuttingAnnulusCollar_direction]
      exact (hn.inv₀ (fun x => (hL.trans x.property.1).ne')).smul (contMDiff_subtype_val (U := cuttingAnnulus L δ))
    exact ContMDiff.codRestrict_sphere hv (fun x => (cuttingAnnulusCollar hL x).1.property)
  have ht : ContMDiff (𝓡 3) (𝓡∂ 1) ∞
      (fun x : cuttingAnnulus L δ => (cuttingAnnulusCollar hL x).2) :=
    contMDiff_halfClosedInterval_of_val (𝓡 3) (cuttingCollarWidth_pos hδ) _
      (by simpa only [cuttingAnnulusCollar_radius] using hn.sub contMDiff_const)
  exact hang.prodMk ht

theorem cuttingAnnulusCollar_mfderiv_bijective {L δ : ℝ} (hL : 0 < L) (hδ : 0 < δ)
    (x : cuttingAnnulus L δ) :
    letI := halfClosedIntervalChartedSpace (cuttingCollarWidth_pos hδ)
    Bijective (mfderiv (𝓡 3) FiniteCap.FiniteCapSelectedOrientation.RadialAnnulusOrientation.halfSpaceProdModel (cuttingAnnulusCollar hL) x) := by
  let := halfClosedIntervalChartedSpace (cuttingCollarWidth_pos hδ)
  let a := cuttingAnnulusCollar (δ := δ) hL
  let ρ := radialCollarOrientationMap L (cuttingCollarWidth δ)
  have hρ := (radialCollarOrientationMap_isSmoothEmbedding hL (cuttingCollarWidth_pos hδ)).contMDiff
  have ha := cuttingAnnulusCollar_contMDiff hL hδ
  have he : ρ ∘ a = (Subtype.val : cuttingAnnulus L δ → FiniteCap.FiniteCapSelectedOrientation.RadialAnnulusOrientation.E3) :=
    funext (cuttingAnnulusCollar_radial hL)
  have hc := mfderiv_comp (f := a) (g := ρ) x (hρ.mdifferentiableAt (by simp)) (ha.mdifferentiableAt (by simp))
  rw [he, DifferentialGeometry.mfderiv_subtype_val] at hc
  have hb : Bijective ((mfderiv FiniteCap.FiniteCapSelectedOrientation.RadialAnnulusOrientation.halfSpaceProdModel (𝓡 3) ρ (a x)) ∘ (mfderiv (𝓡 3) FiniteCap.FiniteCapSelectedOrientation.RadialAnnulusOrientation.halfSpaceProdModel a x)) := by
    change Bijective ((mfderiv FiniteCap.FiniteCapSelectedOrientation.RadialAnnulusOrientation.halfSpaceProdModel (𝓡 3) ρ (a x)).comp (mfderiv (𝓡 3) FiniteCap.FiniteCapSelectedOrientation.RadialAnnulusOrientation.halfSpaceProdModel a x))
    rw [← hc]
    exact Function.bijective_id
  exact hb.of_comp_left (radialCollarOrientationMap_mfderiv_bijective hL (cuttingCollarWidth_pos hδ) (a x)).injective

theorem cuttingAnnulusCollar_pullback_radialOrientation {L δ : ℝ} (hL : 0 < L) (hδ : 0 < δ)
    (o : Orientation ℝ FiniteCap.FiniteCapSelectedOrientation.RadialAnnulusOrientation.E3 (Fin (Module.finrank ℝ FiniteCap.FiniteCapSelectedOrientation.RadialAnnulusOrientation.E3))) (x : cuttingAnnulus L δ) :
    letI := halfClosedIntervalChartedSpace (cuttingCollarWidth_pos hδ)
    letI := halfClosedInterval_isManifold (cuttingCollarWidth_pos hδ)
    (pullbackSmoothOrientation (𝓡 3) FiniteCap.FiniteCapSelectedOrientation.RadialAnnulusOrientation.halfSpaceProdModel (cuttingAnnulusCollar hL)
      (cuttingAnnulusCollar_contMDiff hL hδ) (cuttingAnnulusCollar_mfderiv_bijective hL hδ)
      (radialCollarSmoothOrientation hL (cuttingCollarWidth_pos hδ) o)).val x = o := by
  let := halfClosedIntervalChartedSpace (cuttingCollarWidth_pos hδ)
  let := halfClosedInterval_isManifold (cuttingCollarWidth_pos hδ)
  let a := cuttingAnnulusCollar (δ := δ) hL
  let ρ := radialCollarOrientationMap L (cuttingCollarWidth δ)
  have hρ := (radialCollarOrientationMap_isSmoothEmbedding hL (cuttingCollarWidth_pos hδ)).contMDiff
  have ha := cuttingAnnulusCollar_contMDiff hL hδ
  have hba := cuttingAnnulusCollar_mfderiv_bijective hL hδ
  have hbρ := radialCollarOrientationMap_mfderiv_bijective hL (cuttingCollarWidth_pos hδ)
  have hb := bijective_mfderiv_comp (𝓡 3) FiniteCap.FiniteCapSelectedOrientation.RadialAnnulusOrientation.halfSpaceProdModel (𝓡 3) a ρ ha hρ hba hbρ
  have hcomp := pullbackSmoothOrientation_comp_apply (𝓡 3) FiniteCap.FiniteCapSelectedOrientation.RadialAnnulusOrientation.halfSpaceProdModel (𝓡 3)
    a ρ ha hρ hba hbρ hb (euclideanSmoothOrientation FiniteCap.FiniteCapSelectedOrientation.RadialAnnulusOrientation.E3 o) x
  have he : ρ ∘ a = (Subtype.val : cuttingAnnulus L δ → FiniteCap.FiniteCapSelectedOrientation.RadialAnnulusOrientation.E3) :=
    funext (cuttingAnnulusCollar_radial hL)
  have hd : differentialEquivOfBijective (𝓡 3) (𝓡 3) (ρ ∘ a) hb x =
      ContinuousLinearEquiv.refl ℝ FiniteCap.FiniteCapSelectedOrientation.RadialAnnulusOrientation.E3 := by
    apply ContinuousLinearEquiv.ext
    funext v
    change mfderiv (𝓡 3) (𝓡 3) (ρ ∘ a) x v = v
    rw [he, DifferentialGeometry.mfderiv_subtype_val]
    rfl
  refine hcomp.symm.trans ?_
  change tangentOrientationEquiv
    (differentialEquivOfBijective (𝓡 3) (𝓡 3) (ρ ∘ a) hb x).symm.toLinearEquiv o = o
  rw [hd]
  exact tangentOrientationEquiv_refl o
end DifferentialGeometry.Topology.ThreeManifold.Surgery
end

section
set_option autoImplicit false
open Set Function Manifold
open DifferentialGeometry.Topology.Manifold DifferentialGeometry.Topology.Manifold.Attachment DifferentialGeometry.Geometry.Neck
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Topology.ThreeManifold.Surgery
abbrev FiniteCap.FiniteCapSelectedOrientation.CuttingAnnulusOrientation.E3 := EuclideanSpace ℝ (Fin 3)
private abbrev E2 := EuclideanSpace ℝ (Fin 2)
abbrev FiniteCap.FiniteCapSelectedOrientation.CuttingAnnulusOrientation.S2 := Metric.sphere (0 : CuttingAnnulusOrientation.E3) 1
abbrev FiniteCap.FiniteCapSelectedOrientation.CuttingAnnulusOrientation.halfSpaceProdModel := (𝓡 2).prod (𝓡∂ 1)
private abbrev IH := ModelProd E2 (EuclideanHalfSpace 1)
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
variable [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
variable {ι : Type*} [Finite ι] {precision : ι → ℝ}
variable (hdim : Module.finrank ℝ E = 3) (hδ : ∀ i, 0 < precision i)
variable (f : ∀ i : ι, bufferedCylinder (precision i) → M)
variable (hf : ∀ i, _root_.Topology.IsOpenEmbedding (f i))
variable (hdisj : Pairwise (fun i j => Disjoint (range (f i)) (range (f j))))
variable (hs : ∀ i, IsLocalDiffeomorph DifferentialGeometry.Topology.Manifold.SphereCylinderModel I ∞ (f i))

include hdim hs in
theorem cuttingCollarAmbient_mfderiv_bijective (b : ι × Bool)
    (q : FiniteCap.FiniteCapSelectedOrientation.CuttingAnnulusOrientation.S2 × Ico (0 : ℝ) (cuttingCollarWidth (precision b.1))) :
    letI := halfClosedIntervalChartedSpace (cuttingCollarWidth_pos (hδ b.1))
    Bijective (mfderiv FiniteCap.FiniteCapSelectedOrientation.CuttingAnnulusOrientation.halfSpaceProdModel I
      (Subtype.val ∘ cuttingCollarMap hδ f (fun i => (hf i).injective) hdisj b) q) := by
  let := halfClosedIntervalChartedSpace (cuttingCollarWidth_pos (hδ b.1))
  let : ChartedSpace IH (cutCore f) := cutCoreBoundaryChartedSpace I hdim hδ f hf hdisj
  exact bijective_mfderiv_comp FiniteCap.FiniteCapSelectedOrientation.CuttingAnnulusOrientation.halfSpaceProdModel FiniteCap.FiniteCapSelectedOrientation.CuttingAnnulusOrientation.halfSpaceProdModel I
    (cuttingCollarMap hδ f (fun i => (hf i).injective) hdisj b) (Subtype.val : cutCore f → M)
    (cuttingCollarMap_isLocalDiffeomorph I hdim hδ f hf hdisj hs b).contMDiff
    (cutCore_ambientInclusion_isSmoothEmbedding I hdim hδ f hf hdisj hs).contMDiff
    (cuttingCollarMap_mfderiv_bijective I hdim hδ f hf hdisj hs b)
    (cutCore_ambientInclusion_mfderiv_bijective I hdim hδ f hf hdisj hs) q

theorem cuttingCollarSmoothOrientation_ambient_apply (b : ι × Bool) (o : SmoothOrientation I M)
    (q : FiniteCap.FiniteCapSelectedOrientation.CuttingAnnulusOrientation.S2 × Ico (0 : ℝ) (cuttingCollarWidth (precision b.1))) :
    letI := halfClosedIntervalChartedSpace (cuttingCollarWidth_pos (hδ b.1))
    letI := halfClosedInterval_isManifold (cuttingCollarWidth_pos (hδ b.1))
    (cuttingCollarSmoothOrientation I hdim hδ f hf hdisj hs b o).val q =
      (pullbackSmoothOrientation FiniteCap.FiniteCapSelectedOrientation.CuttingAnnulusOrientation.halfSpaceProdModel I
        (Subtype.val ∘ cuttingCollarMap hδ f (fun i => (hf i).injective) hdisj b)
        (cuttingCollarAmbient_contMDiff I hδ f (fun i => (hf i).injective) hdisj (fun i => (hs i).contMDiff) b)
        (cuttingCollarAmbient_mfderiv_bijective I hdim hδ f hf hdisj hs b) o).val q := by
  let := halfClosedIntervalChartedSpace (cuttingCollarWidth_pos (hδ b.1))
  let := halfClosedInterval_isManifold (cuttingCollarWidth_pos (hδ b.1))
  let : ChartedSpace IH (cutCore f) := cutCoreBoundaryChartedSpace I hdim hδ f hf hdisj
  let : IsManifold FiniteCap.FiniteCapSelectedOrientation.CuttingAnnulusOrientation.halfSpaceProdModel ∞ (cutCore f) := cutCore_isManifold I hdim hδ f hf hdisj hs
  exact (pullbackSmoothOrientation_comp_apply FiniteCap.FiniteCapSelectedOrientation.CuttingAnnulusOrientation.halfSpaceProdModel FiniteCap.FiniteCapSelectedOrientation.CuttingAnnulusOrientation.halfSpaceProdModel I
    (cuttingCollarMap hδ f (fun i => (hf i).injective) hdisj b) (Subtype.val : cutCore f → M)
    (cuttingCollarMap_isLocalDiffeomorph I hdim hδ f hf hdisj hs b).contMDiff
    (cutCore_ambientInclusion_isSmoothEmbedding I hdim hδ f hf hdisj hs).contMDiff
    (cuttingCollarMap_mfderiv_bijective I hdim hδ f hf hdisj hs b)
    (cutCore_ambientInclusion_mfderiv_bijective I hdim hδ f hf hdisj hs)
    (cuttingCollarAmbient_mfderiv_bijective I hdim hδ f hf hdisj hs b) o q).symm

include hs in
omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] [T2Space M] [Finite ι] in
theorem cuttingAnnulusAmbient_mfderiv_bijective {L : ℝ} (hL : 0 < L) (b : ι × Bool)
    (x : cuttingAnnulus L (precision b.1)) :
    Bijective (mfderiv (𝓡 3) I
      (f b.1 ∘ cuttingAnnulusCylinderMap hL (hδ b.1) b.2) x) :=
  ((finiteCapAnnulusAmbient_isLocalDiffeomorph (I := I) hL hδ f hs b x).mfderivToContinuousLinearEquiv (by simp)).bijective

theorem exists_radialOrientation_matching_collar_and_annulus {L : ℝ} (hL : 0 < L)
    (b : ι × Bool) (o : SmoothOrientation I M) :
    letI := halfClosedIntervalChartedSpace (cuttingCollarWidth_pos (hδ b.1))
    letI := halfClosedInterval_isManifold (cuttingCollarWidth_pos (hδ b.1))
    ∃ oE : Orientation ℝ FiniteCap.FiniteCapSelectedOrientation.CuttingAnnulusOrientation.E3 (Fin (Module.finrank ℝ FiniteCap.FiniteCapSelectedOrientation.CuttingAnnulusOrientation.E3)),
      (oE = (Module.finBasis ℝ FiniteCap.FiniteCapSelectedOrientation.CuttingAnnulusOrientation.E3).orientation ∨ oE = -(Module.finBasis ℝ FiniteCap.FiniteCapSelectedOrientation.CuttingAnnulusOrientation.E3).orientation) ∧
      (∀ q : FiniteCap.FiniteCapSelectedOrientation.CuttingAnnulusOrientation.S2 × Ico (0 : ℝ) (cuttingCollarWidth (precision b.1)),
        (radialCollarSmoothOrientation hL (cuttingCollarWidth_pos (hδ b.1)) oE).val q =
          (cuttingCollarSmoothOrientation I hdim hδ f hf hdisj hs b o).val q) ∧
      ∀ x : cuttingAnnulus L (precision b.1),
        tangentOrientationEquiv (differentialEquivOfBijective (𝓡 3) I
          (f b.1 ∘ cuttingAnnulusCylinderMap hL (hδ b.1) b.2)
          (cuttingAnnulusAmbient_mfderiv_bijective I hδ f hs hL b) x).toLinearEquiv oE =
            o.val (f b.1 (cuttingAnnulusCylinderMap hL (hδ b.1) b.2 x)) := by
  let := halfClosedIntervalChartedSpace (cuttingCollarWidth_pos (hδ b.1))
  let := halfClosedInterval_isManifold (cuttingCollarWidth_pos (hδ b.1))
  obtain ⟨oE, hsign, hmatch⟩ := exists_radialOrientation_matching_cuttingCollar I hdim hδ f hf hdisj hs hL b o
  refine ⟨oE, hsign, hmatch, ?_⟩
  intro x
  let a := cuttingAnnulusCollar (δ := precision b.1) hL
  let A := (Subtype.val : cutCore f → M) ∘ cuttingCollarMap hδ f (fun i => (hf i).injective) hdisj b
  let F := f b.1 ∘ cuttingAnnulusCylinderMap hL (hδ b.1) b.2
  have ha := cuttingAnnulusCollar_contMDiff hL (hδ b.1)
  have hba := cuttingAnnulusCollar_mfderiv_bijective hL (hδ b.1)
  have hA := cuttingCollarAmbient_contMDiff I hδ f (fun i => (hf i).injective) hdisj (fun i => (hs i).contMDiff) b
  have hbA := cuttingCollarAmbient_mfderiv_bijective I hdim hδ f hf hdisj hs b
  have hF := (finiteCapAnnulusAmbient_isLocalDiffeomorph (I := I) hL hδ f hs b).contMDiff
  have hbF := cuttingAnnulusAmbient_mfderiv_bijective I hδ f hs hL b
  let OCollar := cuttingCollarSmoothOrientation I hdim hδ f hf hdisj hs b o
  let ORadial := radialCollarSmoothOrientation hL (cuttingCollarWidth_pos (hδ b.1)) oE
  have hcomp : (pullbackSmoothOrientation (𝓡 3) I F hF hbF o).val x =
      (pullbackSmoothOrientation (𝓡 3) FiniteCap.FiniteCapSelectedOrientation.CuttingAnnulusOrientation.halfSpaceProdModel a ha hba (pullbackSmoothOrientation FiniteCap.FiniteCapSelectedOrientation.CuttingAnnulusOrientation.halfSpaceProdModel I A hA hbA o)).val x :=
    pullbackSmoothOrientation_comp_apply (𝓡 3) FiniteCap.FiniteCapSelectedOrientation.CuttingAnnulusOrientation.halfSpaceProdModel I a A ha hA hba hbA hbF o x
  have hc : (pullbackSmoothOrientation (𝓡 3) FiniteCap.FiniteCapSelectedOrientation.CuttingAnnulusOrientation.halfSpaceProdModel a ha hba (pullbackSmoothOrientation FiniteCap.FiniteCapSelectedOrientation.CuttingAnnulusOrientation.halfSpaceProdModel I A hA hbA o)).val x =
      (pullbackSmoothOrientation (𝓡 3) FiniteCap.FiniteCapSelectedOrientation.CuttingAnnulusOrientation.halfSpaceProdModel a ha hba OCollar).val x :=
    congrArg (tangentOrientationEquiv (differentialEquivOfBijective (𝓡 3) FiniteCap.FiniteCapSelectedOrientation.CuttingAnnulusOrientation.halfSpaceProdModel a hba x).symm.toLinearEquiv)
      (cuttingCollarSmoothOrientation_ambient_apply I hdim hδ f hf hdisj hs b o (a x)).symm
  have hr : (pullbackSmoothOrientation (𝓡 3) FiniteCap.FiniteCapSelectedOrientation.CuttingAnnulusOrientation.halfSpaceProdModel a ha hba ORadial).val x =
      (pullbackSmoothOrientation (𝓡 3) FiniteCap.FiniteCapSelectedOrientation.CuttingAnnulusOrientation.halfSpaceProdModel a ha hba OCollar).val x :=
    congrArg (tangentOrientationEquiv (differentialEquivOfBijective (𝓡 3) FiniteCap.FiniteCapSelectedOrientation.CuttingAnnulusOrientation.halfSpaceProdModel a hba x).symm.toLinearEquiv) (hmatch (a x))
  have he : (pullbackSmoothOrientation (𝓡 3) I F hF hbF o).val x = oE :=
    hcomp.trans (hc.trans (hr.symm.trans
      (cuttingAnnulusCollar_pullback_radialOrientation hL (hδ b.1) oE x)))
  rw [← he]
  exact pullbackSmoothOrientation_pushforward (𝓡 3) I F hF hbF o x
end DifferentialGeometry.Topology.ThreeManifold.Surgery
end

section
set_option autoImplicit false
open Set Function TopologicalSpace Manifold
open DifferentialGeometry.Geometry.Neck DifferentialGeometry.Topology.Manifold DifferentialGeometry.Topology.Manifold.Attachment
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Topology.ThreeManifold.Surgery
abbrev FiniteCap.FiniteCapSelectedOrientation.FiniteCapGlobalOrientation.E3 := EuclideanSpace ℝ (Fin 3)
abbrev FiniteCap.FiniteCapSelectedOrientation.FiniteCapGlobalOrientation.S2 := Metric.sphere (0 : FiniteCapGlobalOrientation.E3) 1
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
variable [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
variable {ι : Type*} [Finite ι] {precision : ι → ℝ} {L : ℝ}
variable (hdim : Module.finrank ℝ E = 3) (hL : 0 < L) (hδ : ∀ i, 0 < precision i)
variable (f : ∀ i : ι, bufferedCylinder (precision i) → M)
variable (hf : ∀ i, _root_.Topology.IsOpenEmbedding (f i))
variable (hdisj : Pairwise (fun i j => Disjoint (range (f i)) (range (f j))))
variable (hs : ∀ i, IsLocalDiffeomorph DifferentialGeometry.Topology.Manifold.SphereCylinderModel I ∞ (f i))
local notation "OrientedQ" => FiniteCapQuotient hL hδ f (fun i => _root_.Topology.IsEmbedding.injective (_root_.Topology.IsOpenEmbedding.toIsEmbedding (hf i))) hdisj

private theorem cap_old_orientation_eq (b : ι × Bool) (o : SmoothOrientation I M)
    (oE : Orientation ℝ FiniteCap.FiniteCapSelectedOrientation.FiniteCapGlobalOrientation.E3 (Fin (Module.finrank ℝ FiniteCap.FiniteCapSelectedOrientation.FiniteCapGlobalOrientation.E3)))
    (hAnn : ∀ x : cuttingAnnulus L (precision b.1),
      tangentOrientationEquiv (differentialEquivOfBijective (𝓡 3) I
        (f b.1 ∘ cuttingAnnulusCylinderMap hL (hδ b.1) b.2)
        (cuttingAnnulusAmbient_mfderiv_bijective I hδ f hs hL b) x).toLinearEquiv oE =
          o.val (f b.1 (cuttingAnnulusCylinderMap hL (hδ b.1) b.2 x)))
    (p : finiteCapOldOverlapOpens hL hδ f hf hdisj b) :
    let : ChartedSpace FiniteCap.FiniteCapSelectedOrientation.FiniteCapGlobalOrientation.E3 OrientedQ := finiteCapChartedSpace I hdim hL hδ f hf hdisj
    let : IsManifold (𝓡 3) ∞ OrientedQ := finiteCapQuotient_isManifold hdim hL hδ f hf hdisj hs
    (finiteCapNeighborhoodSmoothOrientation I hdim hL hδ f hf hdisj hs b oE).val ⟨p.val, p.property.1⟩ =
      (finiteOldSmoothOrientation I hdim hL hδ f hf hdisj hs o).val ⟨p.val, p.property.2⟩ := by
  let : ChartedSpace FiniteCap.FiniteCapSelectedOrientation.FiniteCapGlobalOrientation.E3 OrientedQ := finiteCapChartedSpace I hdim hL hδ f hf hdisj
  let : IsManifold (𝓡 3) ∞ OrientedQ := finiteCapQuotient_isManifold hdim hL hδ f hf hdisj hs
  let pC : finiteCapNeighborhoodOpens hL hδ f hf hdisj b := ⟨p.val, p.property.1⟩
  let pO : finiteCoreInteriorOpens hL hδ f hf hdisj := ⟨p.val, p.property.2⟩
  let C := finiteCapRadialCoordinateMap I hdim hL hδ f hf hdisj hs b
  let σ := finiteOldAmbientCoordinateMap I hdim hL hδ f hf hdisj hs
  let F := f b.1 ∘ cuttingAnnulusCylinderMap hL (hδ b.1) b.2
  let x := finiteCapOldOverlapRadialMap I hdim hL hδ f hf hdisj hs b p
  let eC : FiniteCap.FiniteCapSelectedOrientation.FiniteCapGlobalOrientation.E3 ≃L[ℝ] FiniteCap.FiniteCapSelectedOrientation.FiniteCapGlobalOrientation.E3 := differentialEquivOfBijective (𝓡 3) (𝓡 3) C
    (finiteCapRadialCoordinateMap_mfderiv_bijective I hdim hL hδ f hf hdisj hs b) pC
  let eO : FiniteCap.FiniteCapSelectedOrientation.FiniteCapGlobalOrientation.E3 ≃L[ℝ] E := differentialEquivOfBijective (𝓡 3) I σ
    (finiteOldAmbientCoordinateMap_mfderiv_bijective I hdim hL hδ f hf hdisj hs) pO
  let eF : FiniteCap.FiniteCapSelectedOrientation.FiniteCapGlobalOrientation.E3 ≃L[ℝ] E := differentialEquivOfBijective (𝓡 3) I F
    (cuttingAnnulusAmbient_mfderiv_bijective I hδ f hs hL b) x
  have hD : eO = eC.trans eF := by
    apply ContinuousLinearEquiv.ext
    funext v
    have hO := congrArg (fun D : FiniteCap.FiniteCapSelectedOrientation.FiniteCapGlobalOrientation.E3 →L[ℝ] E => D v)
      (finiteCapOldOverlap_old_mfderiv I hdim hL hδ f hf hdisj hs b p)
    have hC := congrArg (fun D : FiniteCap.FiniteCapSelectedOrientation.FiniteCapGlobalOrientation.E3 →L[ℝ] FiniteCap.FiniteCapSelectedOrientation.FiniteCapGlobalOrientation.E3 => D v)
      (finiteCapOldOverlap_radial_mfderiv I hdim hL hδ f hf hdisj hs b p)
    exact hO.trans (congrArg (mfderiv (𝓡 3) I F x) hC.symm)
  let OC := (finiteCapNeighborhoodSmoothOrientation I hdim hL hδ f hf hdisj hs b oE).val pC
  let OO := (finiteOldSmoothOrientation I hdim hL hδ f hf hdisj hs o).val pO
  have hC : tangentOrientationEquiv eC.toLinearEquiv OC = oE :=
    finiteCapNeighborhoodSmoothOrientation_pushforward I hdim hL hδ f hf hdisj hs b oE pC
  have hO : tangentOrientationEquiv eO.toLinearEquiv OO = o.val (σ pO) :=
    finiteOldSmoothOrientation_pushforward I hdim hL hδ f hf hdisj hs o pO
  have hPoint : σ pO = F x :=
    congrFun (finiteCapOldOverlap_old_coordinate I hdim hL hδ f hf hdisj hs b) p
  apply (tangentOrientationEquiv eO.toLinearEquiv).injective
  calc
    tangentOrientationEquiv eO.toLinearEquiv OC =
        tangentOrientationEquiv eF.toLinearEquiv (tangentOrientationEquiv eC.toLinearEquiv OC) := by
          rw [hD]
          exact tangentOrientationEquiv_trans eC.toLinearEquiv eF.toLinearEquiv OC
    _ = tangentOrientationEquiv eF.toLinearEquiv oE := congrArg _ hC
    _ = o.val (F x) := hAnn x
    _ = o.val (σ pO) := congrArg o.val hPoint.symm
    _ = tangentOrientationEquiv eO.toLinearEquiv OO := hO.symm

theorem exists_finiteCapSmoothOrientation (o : SmoothOrientation I M) :
    let : ChartedSpace FiniteCap.FiniteCapSelectedOrientation.FiniteCapGlobalOrientation.E3 OrientedQ := finiteCapChartedSpace I hdim hL hδ f hf hdisj
    let : IsManifold (𝓡 3) ∞ OrientedQ := finiteCapQuotient_isManifold hdim hL hδ f hf hdisj hs
    ∃ oE : (ι × Bool) → Orientation ℝ FiniteCap.FiniteCapSelectedOrientation.FiniteCapGlobalOrientation.E3 (Fin (Module.finrank ℝ FiniteCap.FiniteCapSelectedOrientation.FiniteCapGlobalOrientation.E3)),
      ∃ oQ : SmoothOrientation (𝓡 3) OrientedQ,
        (∀ b, oE b = (Module.finBasis ℝ FiniteCap.FiniteCapSelectedOrientation.FiniteCapGlobalOrientation.E3).orientation ∨ oE b = -(Module.finBasis ℝ FiniteCap.FiniteCapSelectedOrientation.FiniteCapGlobalOrientation.E3).orientation) ∧
        (∀ b : ι × Bool,
          letI := halfClosedIntervalChartedSpace (cuttingCollarWidth_pos (hδ b.1))
          letI := halfClosedInterval_isManifold (cuttingCollarWidth_pos (hδ b.1))
          ∀ q : FiniteCap.FiniteCapSelectedOrientation.FiniteCapGlobalOrientation.S2 × Ico (0 : ℝ) (cuttingCollarWidth (precision b.1)),
            (radialCollarSmoothOrientation hL (cuttingCollarWidth_pos (hδ b.1)) (oE b)).val q =
              (cuttingCollarSmoothOrientation I hdim hδ f hf hdisj hs b o).val q) ∧
        (∀ p : finiteCoreInteriorOpens hL hδ f hf hdisj,
          oQ.val p.val = (finiteOldSmoothOrientation I hdim hL hδ f hf hdisj hs o).val p) ∧
        ∀ (b : ι × Bool) (p : finiteCapNeighborhoodOpens hL hδ f hf hdisj b),
          oQ.val p.val = (finiteCapNeighborhoodSmoothOrientation I hdim hL hδ f hf hdisj hs b (oE b)).val p := by
  classical
  let : ChartedSpace FiniteCap.FiniteCapSelectedOrientation.FiniteCapGlobalOrientation.E3 OrientedQ := finiteCapChartedSpace I hdim hL hδ f hf hdisj
  let : IsManifold (𝓡 3) ∞ OrientedQ := finiteCapQuotient_isManifold hdim hL hδ f hf hdisj hs
  have hex : ∀ b : ι × Bool, ∃ oE : Orientation ℝ FiniteCap.FiniteCapSelectedOrientation.FiniteCapGlobalOrientation.E3 (Fin (Module.finrank ℝ FiniteCap.FiniteCapSelectedOrientation.FiniteCapGlobalOrientation.E3)),
      (oE = (Module.finBasis ℝ FiniteCap.FiniteCapSelectedOrientation.FiniteCapGlobalOrientation.E3).orientation ∨ oE = -(Module.finBasis ℝ FiniteCap.FiniteCapSelectedOrientation.FiniteCapGlobalOrientation.E3).orientation) ∧
      (letI := halfClosedIntervalChartedSpace (cuttingCollarWidth_pos (hδ b.1))
       letI := halfClosedInterval_isManifold (cuttingCollarWidth_pos (hδ b.1))
       ∀ q : FiniteCap.FiniteCapSelectedOrientation.FiniteCapGlobalOrientation.S2 × Ico (0 : ℝ) (cuttingCollarWidth (precision b.1)),
         (radialCollarSmoothOrientation hL (cuttingCollarWidth_pos (hδ b.1)) oE).val q =
           (cuttingCollarSmoothOrientation I hdim hδ f hf hdisj hs b o).val q) ∧
      ∀ p : finiteCapOldOverlapOpens hL hδ f hf hdisj b,
        (finiteCapNeighborhoodSmoothOrientation I hdim hL hδ f hf hdisj hs b oE).val ⟨p.val, p.property.1⟩ =
          (finiteOldSmoothOrientation I hdim hL hδ f hf hdisj hs o).val ⟨p.val, p.property.2⟩ := by
    intro b
    let := halfClosedIntervalChartedSpace (cuttingCollarWidth_pos (hδ b.1))
    let := halfClosedInterval_isManifold (cuttingCollarWidth_pos (hδ b.1))
    obtain ⟨oE, hsign, hcollar, hAnn⟩ :=
      exists_radialOrientation_matching_collar_and_annulus I hdim hδ f hf hdisj hs hL b o
    exact ⟨oE, hsign, hcollar, fun p => cap_old_orientation_eq I hdim hL hδ f hf hdisj hs b o oE hAnn p⟩
  choose oE hsign hcollar hover using hex
  let U : Option (ι × Bool) → Opens OrientedQ := fun i => match i with
    | none => finiteCoreInteriorOpens hL hδ f hf hdisj
    | some b => finiteCapNeighborhoodOpens hL hδ f hf hdisj b
  let O : ∀ i, SmoothOrientation (𝓡 3) (U i) := fun i => match i with
    | none => finiteOldSmoothOrientation I hdim hL hδ f hf hdisj hs o
    | some b => finiteCapNeighborhoodSmoothOrientation I hdim hL hδ f hf hdisj hs b (oE b)
  have hcover : ∀ p : OrientedQ, ∃ i, p ∈ U i := by
    intro p
    rcases eq_univ_iff_forall.mp (finiteCapNeighborhood_cover hL hδ f hf hdisj) p with hp | hp
    · exact ⟨none, hp⟩
    · obtain ⟨b, hb⟩ := mem_iUnion.mp hp
      exact ⟨some b, hb⟩
  have heq : ∀ (i j : Option (ι × Bool)) (p : OrientedQ) (hi : p ∈ U i) (hj : p ∈ U j),
      (O i).val ⟨p, hi⟩ = (O j).val ⟨p, hj⟩ := by
    intro i j p hi hj
    cases i with
    | none =>
      cases j with
      | none => rfl
      | some b => exact (hover b ⟨p, hj, hi⟩).symm
    | some b =>
      cases j with
      | none => exact hover b ⟨p, hi, hj⟩
      | some c =>
        by_cases hbc : b = c
        · subst c
          rfl
        · exact False.elim (disjoint_left.mp
            (pairwise_disjoint_finiteCapNeighborhoods hL hδ f (fun i => (hf i).injective) hdisj hbc) hi hj)
  exact ⟨oE, glueSmoothOrientations (𝓡 3) U O hcover heq, hsign, hcollar,
    fun p => glueSmoothOrientations_apply (𝓡 3) U O hcover heq none p,
    fun b p => glueSmoothOrientations_apply (𝓡 3) U O hcover heq (some b) p⟩
end DifferentialGeometry.Topology.ThreeManifold.Surgery
end

section
set_option autoImplicit false
open Set Function TopologicalSpace Manifold
open DifferentialGeometry.Geometry.Neck DifferentialGeometry.Topology.Manifold DifferentialGeometry.Topology.Manifold.Attachment
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Topology.ThreeManifold.Surgery
abbrev FiniteCap.FiniteCapSelectedOrientation.FiniteCoreOrientation.E3 := EuclideanSpace ℝ (Fin 3)
abbrev FiniteCap.FiniteCapSelectedOrientation.FiniteCoreOrientation.E2 := EuclideanSpace ℝ (Fin 2)
private abbrev finiteCoreOrientationER := FiniteCap.FiniteCapSelectedOrientation.FiniteCoreOrientation.E2 × EuclideanSpace ℝ (Fin 1)
abbrev FiniteCap.FiniteCapSelectedOrientation.FiniteCoreOrientation.halfSpaceProdModel := (𝓡 2).prod (𝓡∂ 1)
abbrev FiniteCap.FiniteCapSelectedOrientation.FiniteCoreOrientation.S2 := Metric.sphere (0 : FiniteCoreOrientation.E3) 1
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

theorem exists_finiteCapSmoothOrientation_preserving_core (o : SmoothOrientation I M) :
    let : ChartedSpace DifferentialGeometry.Manifold.ProdModel (cutCore f) := cutCoreBoundaryChartedSpace I hdim hδ f hf hdisj
    let : IsManifold FiniteCap.FiniteCapSelectedOrientation.FiniteCoreOrientation.halfSpaceProdModel ∞ (cutCore f) := cutCore_isManifold I hdim hδ f hf hdisj hs
    let : ChartedSpace FiniteCap.FiniteCapSelectedOrientation.FiniteCoreOrientation.E3 OrientedQ := finiteCapChartedSpace I hdim hL hδ f hf hdisj
    let : IsManifold (𝓡 3) ∞ OrientedQ := finiteCapQuotient_isManifold hdim hL hδ f hf hdisj hs
    ∃ oE : (ι × Bool) → Orientation ℝ FiniteCap.FiniteCapSelectedOrientation.FiniteCoreOrientation.E3 (Fin (Module.finrank ℝ FiniteCap.FiniteCapSelectedOrientation.FiniteCoreOrientation.E3)),
      ∃ oQ : SmoothOrientation (𝓡 3) OrientedQ,
        (∀ b, oE b = (Module.finBasis ℝ FiniteCap.FiniteCapSelectedOrientation.FiniteCoreOrientation.E3).orientation ∨ oE b = -(Module.finBasis ℝ FiniteCap.FiniteCapSelectedOrientation.FiniteCoreOrientation.E3).orientation) ∧
        (∀ b : ι × Bool,
          letI := halfClosedIntervalChartedSpace (cuttingCollarWidth_pos (hδ b.1))
          letI := halfClosedInterval_isManifold (cuttingCollarWidth_pos (hδ b.1))
          ∀ q : FiniteCap.FiniteCapSelectedOrientation.FiniteCoreOrientation.S2 × Ico (0 : ℝ) (cuttingCollarWidth (precision b.1)),
            (radialCollarSmoothOrientation hL (cuttingCollarWidth_pos (hδ b.1)) (oE b)).val q =
              (cuttingCollarSmoothOrientation I hdim hδ f hf hdisj hs b o).val q) ∧
        (∀ p : finiteCoreInteriorOpens hL hδ f hf hdisj,
          oQ.val p.val = (finiteOldSmoothOrientation I hdim hL hδ f hf hdisj hs o).val p) ∧
        (∀ (b : ι × Bool) (p : finiteCapNeighborhoodOpens hL hδ f hf hdisj b),
          oQ.val p.val = (finiteCapNeighborhoodSmoothOrientation I hdim hL hδ f hf hdisj hs b (oE b)).val p) ∧
        ∀ p : cutCore f,
          tangentOrientationEquiv (differentialEquivOfBijective FiniteCap.FiniteCapSelectedOrientation.FiniteCoreOrientation.halfSpaceProdModel (𝓡 3)
            (finiteCoreInclusion hL hδ f (fun i => (hf i).injective) hdisj)
            (finiteCoreInclusion_mfderiv_bijective I hdim hL hδ f hf hdisj hs) p).toLinearEquiv
              ((cutCoreSmoothOrientation I hdim hδ f hf hdisj hs o).val p) =
                oQ.val (finiteCoreInclusion hL hδ f (fun i => (hf i).injective) hdisj p) := by
  let : ChartedSpace DifferentialGeometry.Manifold.ProdModel (cutCore f) := cutCoreBoundaryChartedSpace I hdim hδ f hf hdisj
  let : IsManifold FiniteCap.FiniteCapSelectedOrientation.FiniteCoreOrientation.halfSpaceProdModel ∞ (cutCore f) := cutCore_isManifold I hdim hδ f hf hdisj hs
  let : ChartedSpace FiniteCap.FiniteCapSelectedOrientation.FiniteCoreOrientation.E3 OrientedQ := finiteCapChartedSpace I hdim hL hδ f hf hdisj
  let : IsManifold (𝓡 3) ∞ OrientedQ := finiteCapQuotient_isManifold hdim hL hδ f hf hdisj hs
  obtain ⟨oE, oQ, hsign, hcollar, hOld, hCap⟩ := exists_finiteCapSmoothOrientation I hdim hL hδ f hf hdisj hs o
  refine ⟨oE, oQ, hsign, hcollar, hOld, hCap, ?_⟩
  let j := finiteCoreInclusion hL hδ f (fun i => (hf i).injective) hdisj
  let hbj := finiteCoreInclusion_mfderiv_bijective I hdim hL hδ f hf hdisj hs
  let OCore := cutCoreSmoothOrientation I hdim hδ f hf hdisj hs o
  have hPresCollar : ∀ (b : ι × Bool) (q : FiniteCap.FiniteCapSelectedOrientation.FiniteCoreOrientation.S2 × Ico (0 : ℝ) (cuttingCollarWidth (precision b.1))),
      tangentOrientationEquiv (differentialEquivOfBijective FiniteCap.FiniteCapSelectedOrientation.FiniteCoreOrientation.halfSpaceProdModel (𝓡 3) j hbj
        (cuttingCollarMap hδ f (fun i => (hf i).injective) hdisj b q)).toLinearEquiv
          (OCore.val (cuttingCollarMap hδ f (fun i => (hf i).injective) hdisj b q)) =
            oQ.val (j (cuttingCollarMap hδ f (fun i => (hf i).injective) hdisj b q)) := by
    intro b q
    let := halfClosedIntervalChartedSpace (cuttingCollarWidth_pos (hδ b.1))
    let := halfClosedInterval_isManifold (cuttingCollarWidth_pos (hδ b.1))
    let κ := cuttingCollarMap hδ f (fun i => (hf i).injective) hdisj b
    let ρ := radialCollarOrientationMap L (cuttingCollarWidth (precision b.1))
    let pN := finiteCoreCollarLift hL hδ f hf hdisj b q
    let C := finiteCapRadialCoordinateMap I hdim hL hδ f hf hdisj hs b
    let eK : finiteCoreOrientationER ≃L[ℝ] finiteCoreOrientationER := differentialEquivOfBijective FiniteCap.FiniteCapSelectedOrientation.FiniteCoreOrientation.halfSpaceProdModel FiniteCap.FiniteCapSelectedOrientation.FiniteCoreOrientation.halfSpaceProdModel κ
      (cuttingCollarMap_mfderiv_bijective I hdim hδ f hf hdisj hs b) q
    let eJ : finiteCoreOrientationER ≃L[ℝ] FiniteCap.FiniteCapSelectedOrientation.FiniteCoreOrientation.E3 := differentialEquivOfBijective FiniteCap.FiniteCapSelectedOrientation.FiniteCoreOrientation.halfSpaceProdModel (𝓡 3) j hbj (κ q)
    let eC : FiniteCap.FiniteCapSelectedOrientation.FiniteCoreOrientation.E3 ≃L[ℝ] FiniteCap.FiniteCapSelectedOrientation.FiniteCoreOrientation.E3 := differentialEquivOfBijective (𝓡 3) (𝓡 3) C
      (finiteCapRadialCoordinateMap_mfderiv_bijective I hdim hL hδ f hf hdisj hs b) pN
    let eR : finiteCoreOrientationER ≃L[ℝ] FiniteCap.FiniteCapSelectedOrientation.FiniteCoreOrientation.E3 := differentialEquivOfBijective FiniteCap.FiniteCapSelectedOrientation.FiniteCoreOrientation.halfSpaceProdModel (𝓡 3) ρ
      (radialCollarOrientationMap_mfderiv_bijective hL (cuttingCollarWidth_pos (hδ b.1))) q
    let OK := (cuttingCollarSmoothOrientation I hdim hδ f hf hdisj hs b o).val q
    let OR := (radialCollarSmoothOrientation hL (cuttingCollarWidth_pos (hδ b.1)) (oE b)).val q
    have hD : eR = (eK.trans eJ).trans eC := by
      apply ContinuousLinearEquiv.ext
      funext v
      exact congrArg (fun D : finiteCoreOrientationER →L[ℝ] FiniteCap.FiniteCapSelectedOrientation.FiniteCoreOrientation.E3 => D v)
        (finiteCoreCollarLift_radial_mfderiv I hdim hL hδ f hf hdisj hs b q)
    have hK : tangentOrientationEquiv eK.toLinearEquiv OK = OCore.val (κ q) :=
      pullbackSmoothOrientation_pushforward FiniteCap.FiniteCapSelectedOrientation.FiniteCoreOrientation.halfSpaceProdModel FiniteCap.FiniteCapSelectedOrientation.FiniteCoreOrientation.halfSpaceProdModel κ
        (cuttingCollarMap_isLocalDiffeomorph I hdim hδ f hf hdisj hs b).contMDiff
        (cuttingCollarMap_mfderiv_bijective I hdim hδ f hf hdisj hs b) OCore q
    have hR : tangentOrientationEquiv eR.toLinearEquiv OR = oE b :=
      pullbackSmoothOrientation_pushforward FiniteCap.FiniteCapSelectedOrientation.FiniteCoreOrientation.halfSpaceProdModel (𝓡 3) ρ
        (radialCollarOrientationMap_isSmoothEmbedding hL (cuttingCollarWidth_pos (hδ b.1))).contMDiff
        (radialCollarOrientationMap_mfderiv_bijective hL (cuttingCollarWidth_pos (hδ b.1)))
        (euclideanSmoothOrientation FiniteCap.FiniteCapSelectedOrientation.FiniteCoreOrientation.E3 (oE b)) q
    have hQ : tangentOrientationEquiv eC.toLinearEquiv (oQ.val (j (κ q))) = oE b :=
      (congrArg (tangentOrientationEquiv eC.toLinearEquiv) (hCap b pN)).trans
        (finiteCapNeighborhoodSmoothOrientation_pushforward I hdim hL hδ f hf hdisj hs b (oE b) pN)
    have hT : tangentOrientationEquiv eR.toLinearEquiv OK =
        tangentOrientationEquiv eC.toLinearEquiv
          (tangentOrientationEquiv eJ.toLinearEquiv (tangentOrientationEquiv eK.toLinearEquiv OK)) := by
      rw [hD]
      exact (tangentOrientationEquiv_trans (eK.trans eJ).toLinearEquiv eC.toLinearEquiv OK).trans
        (congrArg (tangentOrientationEquiv eC.toLinearEquiv)
          (tangentOrientationEquiv_trans eK.toLinearEquiv eJ.toLinearEquiv OK))
    apply (tangentOrientationEquiv eC.toLinearEquiv).injective
    calc
      tangentOrientationEquiv eC.toLinearEquiv (tangentOrientationEquiv eJ.toLinearEquiv (OCore.val (κ q))) =
          tangentOrientationEquiv eC.toLinearEquiv
            (tangentOrientationEquiv eJ.toLinearEquiv (tangentOrientationEquiv eK.toLinearEquiv OK)) :=
        congrArg (fun z => tangentOrientationEquiv eC.toLinearEquiv (tangentOrientationEquiv eJ.toLinearEquiv z)) hK.symm
      _ = tangentOrientationEquiv eR.toLinearEquiv OK := hT.symm
      _ = tangentOrientationEquiv eR.toLinearEquiv OR :=
        congrArg (tangentOrientationEquiv eR.toLinearEquiv) (hcollar b q).symm
      _ = oE b := hR
      _ = tangentOrientationEquiv eC.toLinearEquiv (oQ.val (j (κ q))) := hQ.symm
  intro p
  rcases eq_univ_iff_forall.mp (finiteCapNeighborhood_cover hL hδ f hf hdisj) (j p) with hpOld | hpCap
  · have hpK : p.val ∈ interior (cutCore f) := by
      have hp' : p ∈ finiteCoreInclusion hL hδ f (fun i => (hf i).injective) hdisj ⁻¹'
          finiteCoreInterior hL hδ f (fun i => (hf i).injective) hdisj := hpOld
      rw [finiteCoreInterior_core_preimage] at hp'
      exact hp'
    let pK : finiteCoreOldDomainOpens f := ⟨p, hpK⟩
    let qO := finiteCoreOldLift hL hδ f hf hdisj pK
    let σ := finiteOldAmbientCoordinateMap I hdim hL hδ f hf hdisj hs
    let eJ : finiteCoreOrientationER ≃L[ℝ] FiniteCap.FiniteCapSelectedOrientation.FiniteCoreOrientation.E3 := differentialEquivOfBijective FiniteCap.FiniteCapSelectedOrientation.FiniteCoreOrientation.halfSpaceProdModel (𝓡 3) j hbj p
    let eA : finiteCoreOrientationER ≃L[ℝ] E := differentialEquivOfBijective FiniteCap.FiniteCapSelectedOrientation.FiniteCoreOrientation.halfSpaceProdModel I (Subtype.val : cutCore f → M)
      (cutCore_ambientInclusion_mfderiv_bijective I hdim hδ f hf hdisj hs) p
    let eO : FiniteCap.FiniteCapSelectedOrientation.FiniteCoreOrientation.E3 ≃L[ℝ] E := differentialEquivOfBijective (𝓡 3) I σ
      (finiteOldAmbientCoordinateMap_mfderiv_bijective I hdim hL hδ f hf hdisj hs) qO
    have hD : eA = eJ.trans eO := by
      apply ContinuousLinearEquiv.ext
      funext v
      exact congrArg (fun D : finiteCoreOrientationER →L[ℝ] E => D v)
        (finiteCoreOldLift_ambient_mfderiv I hdim hL hδ f hf hdisj hs pK)
    have hPoint : σ qO = p.val :=
      congrFun (finiteCoreOldLift_ambient_coordinate I hdim hL hδ f hf hdisj hs) pK
    have hQ : tangentOrientationEquiv eO.toLinearEquiv (oQ.val (j p)) = o.val p.val :=
      (congrArg (tangentOrientationEquiv eO.toLinearEquiv) (hOld qO)).trans
        ((finiteOldSmoothOrientation_pushforward I hdim hL hδ f hf hdisj hs o qO).trans (congrArg o.val hPoint))
    apply (tangentOrientationEquiv eO.toLinearEquiv).injective
    calc
      tangentOrientationEquiv eO.toLinearEquiv (tangentOrientationEquiv eJ.toLinearEquiv (OCore.val p)) =
          tangentOrientationEquiv eA.toLinearEquiv (OCore.val p) := by
        rw [hD]
        exact (tangentOrientationEquiv_trans eJ.toLinearEquiv eO.toLinearEquiv (OCore.val p)).symm
      _ = o.val p.val := cutCoreSmoothOrientation_pushforward I hdim hδ f hf hdisj hs o p
      _ = tangentOrientationEquiv eO.toLinearEquiv (oQ.val (j p)) := hQ.symm
  · obtain ⟨b, hb⟩ := mem_iUnion.mp hpCap
    have hp : p ∈ range (cuttingCollarMap hδ f (fun i => (hf i).injective) hdisj b) := by
      rw [← finiteCapNeighborhood_core_preimage hL hδ f (fun i => (hf i).injective) hdisj b]
      exact hb
    obtain ⟨q, hq⟩ := hp
    exact hq ▸ hPresCollar b q

end DifferentialGeometry.Topology.ThreeManifold.Surgery
end

section
set_option autoImplicit false
open Set Function TopologicalSpace Manifold
open DifferentialGeometry.Geometry.Neck DifferentialGeometry.Topology.Manifold DifferentialGeometry.Topology.Manifold.Attachment
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Topology.ThreeManifold.Surgery
abbrev FiniteCap.FiniteCapSelectedOrientation.FiniteCapBallOrientation.E3 := EuclideanSpace ℝ (Fin 3)
abbrev FiniteCap.FiniteCapSelectedOrientation.FiniteCapBallOrientation.Ball (L : ℝ) := {x : FiniteCapBallOrientation.E3 // ‖x‖ ≤ L}
abbrev FiniteCap.FiniteCapSelectedOrientation.FiniteCapBallOrientation.E2 := EuclideanSpace ℝ (Fin 2)
abbrev FiniteCap.FiniteCapSelectedOrientation.FiniteCapBallOrientation.halfSpaceProdModel := (𝓡 2).prod (𝓡∂ 1)
abbrev FiniteCap.FiniteCapSelectedOrientation.FiniteCapBallOrientation.S2 := Metric.sphere (0 : FiniteCapBallOrientation.E3) 1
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

private theorem cap_radial_mfderiv (b : ι × Bool) (x : FiniteCap.FiniteCapSelectedOrientation.FiniteCapBallOrientation.Ball L) :
    letI := closedBallChartedSpace hL
    let : ChartedSpace FiniteCap.FiniteCapSelectedOrientation.FiniteCapBallOrientation.E3 OrientedQ := finiteCapChartedSpace I hdim hL hδ f hf hdisj
    mfderiv (𝓡∂ 3) (𝓡 3) (Subtype.val : FiniteCap.FiniteCapSelectedOrientation.FiniteCapBallOrientation.Ball L → FiniteCap.FiniteCapSelectedOrientation.FiniteCapBallOrientation.E3) x =
      (mfderiv (𝓡 3) (𝓡 3) (finiteCapRadialCoordinateMap I hdim hL hδ f hf hdisj hs b)
        (⟨finiteCapInclusion hL hδ f (fun i => (hf i).injective) hdisj ⟨b, x⟩, Or.inl ⟨x, rfl⟩⟩ :
          finiteCapNeighborhoodOpens hL hδ f hf hdisj b)).comp
      (mfderiv (𝓡∂ 3) (𝓡 3)
        (fun y : FiniteCap.FiniteCapSelectedOrientation.FiniteCapBallOrientation.Ball L => finiteCapInclusion hL hδ f (fun i => (hf i).injective) hdisj ⟨b, y⟩) x) := by
  let := closedBallChartedSpace hL
  let : ChartedSpace FiniteCap.FiniteCapSelectedOrientation.FiniteCapBallOrientation.E3 OrientedQ := finiteCapChartedSpace I hdim hL hδ f hf hdisj
  let N := finiteCapNeighborhoodOpens hL hδ f hf hdisj b
  let j : FiniteCap.FiniteCapSelectedOrientation.FiniteCapBallOrientation.Ball L → OrientedQ := fun y => finiteCapInclusion hL hδ f (fun i => (hf i).injective) hdisj ⟨b, y⟩
  let r : FiniteCap.FiniteCapSelectedOrientation.FiniteCapBallOrientation.Ball L → N := fun y => ⟨j y, Or.inl ⟨y, rfl⟩⟩
  let C := finiteCapRadialCoordinateMap I hdim hL hδ f hf hdisj hs b
  have hr : ContMDiff (𝓡∂ 3) (𝓡 3) ∞ r :=
    (ContMDiff.subtypeVal_comp_iff N r).mp
      (finiteCapInclusion_ball_isSmoothEmbedding I hdim hL hδ f hf hdisj hs b).contMDiff
  have hC := finiteCapRadialCoordinateMap_contMDiff I hdim hL hδ f hf hdisj hs b
  have hmap : C ∘ r = (Subtype.val : FiniteCap.FiniteCapSelectedOrientation.FiniteCapBallOrientation.Ball L → FiniteCap.FiniteCapSelectedOrientation.FiniteCapBallOrientation.E3) := by
    funext y
    exact finiteCapNeighborhoodHomeomorph_cap hL hδ f hf hdisj b y
  let D : (FiniteCap.FiniteCapSelectedOrientation.FiniteCapBallOrientation.Ball L → FiniteCap.FiniteCapSelectedOrientation.FiniteCapBallOrientation.E3) → (FiniteCap.FiniteCapSelectedOrientation.FiniteCapBallOrientation.E3 →L[ℝ] FiniteCap.FiniteCapSelectedOrientation.FiniteCapBallOrientation.E3) := fun g => mfderiv (𝓡∂ 3) (𝓡 3) g x
  have hd : (mfderiv (𝓡∂ 3) (𝓡 3) (C ∘ r) x : FiniteCap.FiniteCapSelectedOrientation.FiniteCapBallOrientation.E3 →L[ℝ] FiniteCap.FiniteCapSelectedOrientation.FiniteCapBallOrientation.E3) =
      mfderiv (𝓡∂ 3) (𝓡 3) (Subtype.val : FiniteCap.FiniteCapSelectedOrientation.FiniteCapBallOrientation.Ball L → FiniteCap.FiniteCapSelectedOrientation.FiniteCapBallOrientation.E3) x := congrArg D hmap
  have hc : (mfderiv (𝓡∂ 3) (𝓡 3) (C ∘ r) x : FiniteCap.FiniteCapSelectedOrientation.FiniteCapBallOrientation.E3 →L[ℝ] FiniteCap.FiniteCapSelectedOrientation.FiniteCapBallOrientation.E3) =
      (mfderiv (𝓡 3) (𝓡 3) C (r x)).comp (mfderiv (𝓡∂ 3) (𝓡 3) r x) :=
    mfderiv_comp (f := r) (g := C) x (hC.mdifferentiableAt (by simp)) (hr.mdifferentiableAt (by simp))
  have hj : (mfderiv (𝓡∂ 3) (𝓡 3) r x : FiniteCap.FiniteCapSelectedOrientation.FiniteCapBallOrientation.E3 →L[ℝ] FiniteCap.FiniteCapSelectedOrientation.FiniteCapBallOrientation.E3) = mfderiv (𝓡∂ 3) (𝓡 3) j x :=
    (mfderiv_comp_open_val (𝓡∂ 3) (𝓡 3) N r hr x).symm
  exact hd.symm.trans (hc.trans
    (congrArg (fun A : FiniteCap.FiniteCapSelectedOrientation.FiniteCapBallOrientation.E3 →L[ℝ] FiniteCap.FiniteCapSelectedOrientation.FiniteCapBallOrientation.E3 => (mfderiv (𝓡 3) (𝓡 3) C (r x)).comp A) hj))

theorem exists_finiteCapSmoothOrientation_preserving_core_and_caps (o : SmoothOrientation I M) :
    letI := closedBallChartedSpace hL
    letI := closedBall_isManifold hL
    let : ChartedSpace DifferentialGeometry.Manifold.ProdModel (cutCore f) := cutCoreBoundaryChartedSpace I hdim hδ f hf hdisj
    let : IsManifold FiniteCap.FiniteCapSelectedOrientation.FiniteCapBallOrientation.halfSpaceProdModel ∞ (cutCore f) := cutCore_isManifold I hdim hδ f hf hdisj hs
    let : ChartedSpace FiniteCap.FiniteCapSelectedOrientation.FiniteCapBallOrientation.E3 OrientedQ := finiteCapChartedSpace I hdim hL hδ f hf hdisj
    let : IsManifold (𝓡 3) ∞ OrientedQ := finiteCapQuotient_isManifold hdim hL hδ f hf hdisj hs
    ∃ oE : (ι × Bool) → Orientation ℝ FiniteCap.FiniteCapSelectedOrientation.FiniteCapBallOrientation.E3 (Fin (Module.finrank ℝ FiniteCap.FiniteCapSelectedOrientation.FiniteCapBallOrientation.E3)),
      ∃ oQ : SmoothOrientation (𝓡 3) OrientedQ,
        (∀ b, oE b = (Module.finBasis ℝ FiniteCap.FiniteCapSelectedOrientation.FiniteCapBallOrientation.E3).orientation ∨ oE b = -(Module.finBasis ℝ FiniteCap.FiniteCapSelectedOrientation.FiniteCapBallOrientation.E3).orientation) ∧
        (∀ b : ι × Bool,
          letI := halfClosedIntervalChartedSpace (cuttingCollarWidth_pos (hδ b.1))
          letI := halfClosedInterval_isManifold (cuttingCollarWidth_pos (hδ b.1))
          ∀ q : FiniteCap.FiniteCapSelectedOrientation.FiniteCapBallOrientation.S2 × Ico (0 : ℝ) (cuttingCollarWidth (precision b.1)),
            (radialCollarSmoothOrientation hL (cuttingCollarWidth_pos (hδ b.1)) (oE b)).val q =
              (cuttingCollarSmoothOrientation I hdim hδ f hf hdisj hs b o).val q) ∧
        (∀ p : finiteCoreInteriorOpens hL hδ f hf hdisj,
          oQ.val p.val = (finiteOldSmoothOrientation I hdim hL hδ f hf hdisj hs o).val p) ∧
        (∀ (b : ι × Bool) (p : finiteCapNeighborhoodOpens hL hδ f hf hdisj b),
          oQ.val p.val = (finiteCapNeighborhoodSmoothOrientation I hdim hL hδ f hf hdisj hs b (oE b)).val p) ∧
        (∀ p : cutCore f,
          tangentOrientationEquiv (differentialEquivOfBijective FiniteCap.FiniteCapSelectedOrientation.FiniteCapBallOrientation.halfSpaceProdModel (𝓡 3)
            (finiteCoreInclusion hL hδ f (fun i => (hf i).injective) hdisj)
            (finiteCoreInclusion_mfderiv_bijective I hdim hL hδ f hf hdisj hs) p).toLinearEquiv
              ((cutCoreSmoothOrientation I hdim hδ f hf hdisj hs o).val p) =
                oQ.val (finiteCoreInclusion hL hδ f (fun i => (hf i).injective) hdisj p) ) ∧
        ∀ (b : ι × Bool) (x : FiniteCap.FiniteCapSelectedOrientation.FiniteCapBallOrientation.Ball L),
          tangentOrientationEquiv (differentialEquivOfBijective (𝓡∂ 3) (𝓡 3)
            (fun y : FiniteCap.FiniteCapSelectedOrientation.FiniteCapBallOrientation.Ball L => finiteCapInclusion hL hδ f (fun i => (hf i).injective) hdisj ⟨b, y⟩)
            (finiteCapInclusion_ball_mfderiv_bijective I hdim hL hδ f hf hdisj hs b) x).toLinearEquiv
              ((closedBallSmoothOrientation hL (oE b)).val x) =
                oQ.val (finiteCapInclusion hL hδ f (fun i => (hf i).injective) hdisj ⟨b, x⟩) := by
  let := closedBallChartedSpace hL
  let := closedBall_isManifold hL
  let : ChartedSpace DifferentialGeometry.Manifold.ProdModel (cutCore f) := cutCoreBoundaryChartedSpace I hdim hδ f hf hdisj
  let : IsManifold FiniteCap.FiniteCapSelectedOrientation.FiniteCapBallOrientation.halfSpaceProdModel ∞ (cutCore f) := cutCore_isManifold I hdim hδ f hf hdisj hs
  let : ChartedSpace FiniteCap.FiniteCapSelectedOrientation.FiniteCapBallOrientation.E3 OrientedQ := finiteCapChartedSpace I hdim hL hδ f hf hdisj
  let : IsManifold (𝓡 3) ∞ OrientedQ := finiteCapQuotient_isManifold hdim hL hδ f hf hdisj hs
  obtain ⟨oE, oQ, hsign, hcollar, hOld, hCap, hCore⟩ :=
    exists_finiteCapSmoothOrientation_preserving_core I hdim hL hδ f hf hdisj hs o
  refine ⟨oE, oQ, hsign, hcollar, hOld, hCap, hCore, ?_⟩
  intro b x
  let j : FiniteCap.FiniteCapSelectedOrientation.FiniteCapBallOrientation.Ball L → OrientedQ := fun y => finiteCapInclusion hL hδ f (fun i => (hf i).injective) hdisj ⟨b, y⟩
  let pN : finiteCapNeighborhoodOpens hL hδ f hf hdisj b := ⟨j x, Or.inl ⟨x, rfl⟩⟩
  let C := finiteCapRadialCoordinateMap I hdim hL hδ f hf hdisj hs b
  let eJ : FiniteCap.FiniteCapSelectedOrientation.FiniteCapBallOrientation.E3 ≃L[ℝ] FiniteCap.FiniteCapSelectedOrientation.FiniteCapBallOrientation.E3 := differentialEquivOfBijective (𝓡∂ 3) (𝓡 3) j
    (finiteCapInclusion_ball_mfderiv_bijective I hdim hL hδ f hf hdisj hs b) x
  let eC : FiniteCap.FiniteCapSelectedOrientation.FiniteCapBallOrientation.E3 ≃L[ℝ] FiniteCap.FiniteCapSelectedOrientation.FiniteCapBallOrientation.E3 := differentialEquivOfBijective (𝓡 3) (𝓡 3) C
    (finiteCapRadialCoordinateMap_mfderiv_bijective I hdim hL hδ f hf hdisj hs b) pN
  let eA : FiniteCap.FiniteCapSelectedOrientation.FiniteCapBallOrientation.E3 ≃L[ℝ] FiniteCap.FiniteCapSelectedOrientation.FiniteCapBallOrientation.E3 := differentialEquivOfBijective (𝓡∂ 3) (𝓡 3) (Subtype.val : FiniteCap.FiniteCapSelectedOrientation.FiniteCapBallOrientation.Ball L → FiniteCap.FiniteCapSelectedOrientation.FiniteCapBallOrientation.E3)
    (closedBall_inclusion_mfderiv_bijective hL) x
  let OB := (closedBallSmoothOrientation hL (oE b)).val x
  have hD : eA = eJ.trans eC := by
    apply ContinuousLinearEquiv.ext
    funext v
    exact congrArg (fun D : FiniteCap.FiniteCapSelectedOrientation.FiniteCapBallOrientation.E3 →L[ℝ] FiniteCap.FiniteCapSelectedOrientation.FiniteCapBallOrientation.E3 => D v) (cap_radial_mfderiv I hdim hL hδ f hf hdisj hs b x)
  have hA : tangentOrientationEquiv eA.toLinearEquiv OB = oE b :=
    closedBallSmoothOrientation_pushforward hL (oE b) x
  have hQ : tangentOrientationEquiv eC.toLinearEquiv (oQ.val (j x)) = oE b :=
    (congrArg (tangentOrientationEquiv eC.toLinearEquiv) (hCap b pN)).trans
      (finiteCapNeighborhoodSmoothOrientation_pushforward I hdim hL hδ f hf hdisj hs b (oE b) pN)
  apply (tangentOrientationEquiv eC.toLinearEquiv).injective
  calc
    tangentOrientationEquiv eC.toLinearEquiv (tangentOrientationEquiv eJ.toLinearEquiv OB) =
        tangentOrientationEquiv eA.toLinearEquiv OB := by
      rw [hD]
      exact (tangentOrientationEquiv_trans eJ.toLinearEquiv eC.toLinearEquiv OB).symm
    _ = oE b := hA
    _ = tangentOrientationEquiv eC.toLinearEquiv (oQ.val (j x)) := hQ.symm

end DifferentialGeometry.Topology.ThreeManifold.Surgery
end

section
open Set Function TopologicalSpace Manifold
open DifferentialGeometry.Geometry.Neck DifferentialGeometry.Topology.Manifold DifferentialGeometry.Topology.Manifold.Attachment
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Topology.ThreeManifold.Surgery
abbrev FiniteCap.FiniteCapSelectedOrientation.E3 := EuclideanSpace ℝ (Fin 3)
abbrev FiniteCap.FiniteCapSelectedOrientation.Ball (L : ℝ) := {x : FiniteCapSelectedOrientation.E3 // ‖x‖ ≤ L}
abbrev FiniteCap.FiniteCapSelectedOrientation.E2 := EuclideanSpace ℝ (Fin 2)
private abbrev ER := FiniteCap.FiniteCapSelectedOrientation.E2 × EuclideanSpace ℝ (Fin 1)
abbrev FiniteCap.FiniteCapSelectedOrientation.halfSpaceProdModel := (𝓡 2).prod (𝓡∂ 1)
abbrev FiniteCap.FiniteCapSelectedOrientation.S2 := Metric.sphere (0 : FiniteCapSelectedOrientation.E3) 1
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

theorem exists_finiteCapSelectedSmoothOrientations
    (R : Set (ConnectedComponents (cutCore f))) (o : SmoothOrientation I M) :
    let : LocallyPathConnectedSpace M := originalModel_locallyPathConnected I hdim
    letI := closedBallChartedSpace hL
    letI := closedBall_isManifold hL
    let : ChartedSpace DifferentialGeometry.Manifold.ProdModel (cutCore f) := cutCoreBoundaryChartedSpace I hdim hδ f hf hdisj
    let : IsManifold FiniteCap.FiniteCapSelectedOrientation.halfSpaceProdModel ∞ (cutCore f) := cutCore_isManifold I hdim hδ f hf hdisj hs
    let : ChartedSpace FiniteCap.FiniteCapSelectedOrientation.E3 OrientedQ := finiteCapChartedSpace I hdim hL hδ f hf hdisj
    let : IsManifold (𝓡 3) ∞ OrientedQ := finiteCapQuotient_isManifold hdim hL hδ f hf hdisj hs
    let F := finiteCapSelectedDiffeomorph I hdim hL hδ f hf hdisj R
    ∃ oE : (ι × Bool) → Orientation ℝ FiniteCap.FiniteCapSelectedOrientation.E3 (Fin (Module.finrank ℝ FiniteCap.FiniteCapSelectedOrientation.E3)),
      ∃ oQ : SmoothOrientation (𝓡 3) OrientedQ,
      ∃ oRet : SmoothOrientation (𝓡 3) (finiteCapRetained hL hδ f hf hdisj R),
      ∃ oDisc : SmoothOrientation (𝓡 3) (finiteCapDiscarded hL hδ f hf hdisj R),
      ∃ oSum : SmoothOrientation (𝓡 3)
        (finiteCapRetained hL hδ f hf hdisj R ⊕ finiteCapDiscarded hL hδ f hf hdisj R),
        (∀ b, oE b = (Module.finBasis ℝ FiniteCap.FiniteCapSelectedOrientation.E3).orientation ∨ oE b = -(Module.finBasis ℝ FiniteCap.FiniteCapSelectedOrientation.E3).orientation) ∧
        (∀ b : ι × Bool,
          letI := halfClosedIntervalChartedSpace (cuttingCollarWidth_pos (hδ b.1))
          letI := halfClosedInterval_isManifold (cuttingCollarWidth_pos (hδ b.1))
          ∀ q : FiniteCap.FiniteCapSelectedOrientation.S2 × Ico (0 : ℝ) (cuttingCollarWidth (precision b.1)),
            (radialCollarSmoothOrientation hL (cuttingCollarWidth_pos (hδ b.1)) (oE b)).val q =
              (cuttingCollarSmoothOrientation I hdim hδ f hf hdisj hs b o).val q) ∧
        (∀ p : finiteCoreInteriorOpens hL hδ f hf hdisj,
          oQ.val p.val = (finiteOldSmoothOrientation I hdim hL hδ f hf hdisj hs o).val p) ∧
        (∀ (b : ι × Bool) (p : finiteCapNeighborhoodOpens hL hδ f hf hdisj b),
          oQ.val p.val = (finiteCapNeighborhoodSmoothOrientation I hdim hL hδ f hf hdisj hs b (oE b)).val p) ∧
        (∀ p : cutCore f,
          tangentOrientationEquiv (differentialEquivOfBijective FiniteCap.FiniteCapSelectedOrientation.halfSpaceProdModel (𝓡 3)
            (finiteCoreInclusion hL hδ f (fun i => (hf i).injective) hdisj)
            (finiteCoreInclusion_mfderiv_bijective I hdim hL hδ f hf hdisj hs) p).toLinearEquiv
              ((cutCoreSmoothOrientation I hdim hδ f hf hdisj hs o).val p) =
                oQ.val (finiteCoreInclusion hL hδ f (fun i => (hf i).injective) hdisj p) ) ∧
        (∀ (b : ι × Bool) (x : FiniteCap.FiniteCapSelectedOrientation.Ball L),
          tangentOrientationEquiv (differentialEquivOfBijective (𝓡∂ 3) (𝓡 3)
            (fun y : FiniteCap.FiniteCapSelectedOrientation.Ball L => finiteCapInclusion hL hδ f (fun i => (hf i).injective) hdisj ⟨b, y⟩)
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
              rw [← Diffeomorph.mfderivToContinuousLinearEquiv_coe F (by simp) (x := x)]
              exact (F.mfderivToContinuousLinearEquiv (by simp) x).bijective) p).toLinearEquiv
              (oSum.val p) = oQ.val (F p)) ∧
        ∀ p : OrientedQ,
          tangentOrientationEquiv (differentialEquivOfBijective (𝓡 3) (𝓡 3) F.symm
            (fun x => by
              rw [← Diffeomorph.mfderivToContinuousLinearEquiv_coe (Φ := F.symm) (by simp) (x := x)]
              exact (F.symm.mfderivToContinuousLinearEquiv (by simp) x).bijective) p).toLinearEquiv
              (oQ.val p) = oSum.val (F.symm p) := by
  let : LocallyPathConnectedSpace M := originalModel_locallyPathConnected I hdim
  let := closedBallChartedSpace hL
  let := closedBall_isManifold hL
  let : ChartedSpace DifferentialGeometry.Manifold.ProdModel (cutCore f) := cutCoreBoundaryChartedSpace I hdim hδ f hf hdisj
  let : IsManifold FiniteCap.FiniteCapSelectedOrientation.halfSpaceProdModel ∞ (cutCore f) := cutCore_isManifold I hdim hδ f hf hdisj hs
  let : ChartedSpace FiniteCap.FiniteCapSelectedOrientation.E3 OrientedQ := finiteCapChartedSpace I hdim hL hδ f hf hdisj
  let : IsManifold (𝓡 3) ∞ OrientedQ := finiteCapQuotient_isManifold hdim hL hδ f hf hdisj hs
  let F := finiteCapSelectedDiffeomorph I hdim hL hδ f hf hdisj R
  obtain ⟨oE, oQ, hsign, hcollar, hOld, hCap, hCore, hBall⟩ :=
    exists_finiteCapSmoothOrientation_preserving_core_and_caps I hdim hL hδ f hf hdisj hs o
  let Ret := finiteCapRetained hL hδ f hf hdisj R
  let Disc := finiteCapDiscarded hL hδ f hf hdisj R
  let hRet := (isClopen_finiteCapRetained_discarded hL hδ f hf hdisj R).1.isClosed
  let oRet := restrictSmoothOrientation (𝓡 3) Ret oQ
  let oDisc := restrictSmoothOrientation (𝓡 3) Disc oQ
  let oSum := clopenSumSmoothOrientation (𝓡 3) Ret hRet oQ
  exact ⟨oE, oQ, oRet, oDisc, oSum, hsign, hcollar, hOld, hCap, hCore, hBall,
    fun _ => rfl, fun _ => rfl,
    fun p => clopenSumSmoothOrientation_apply (𝓡 3) Ret hRet oQ (Sum.inl p),
    fun p => clopenSumSmoothOrientation_apply (𝓡 3) Ret hRet oQ (Sum.inr p),
    fun p => clopenSumSmoothOrientation_pushforward (𝓡 3) Ret hRet oQ p,
    fun p => clopenSumSmoothOrientation_symm_preserves (𝓡 3) Ret hRet oQ p⟩
end DifferentialGeometry.Topology.ThreeManifold.Surgery
end
