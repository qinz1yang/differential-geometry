module

public import DifferentialGeometry.Topology.Manifold.Attachment.RadialCollarOrientation
public import DifferentialGeometry.Topology.Manifold.OpenSubtypeDifferential
public import DifferentialGeometry.Topology.ThreeManifold.Surgery.FiniteCap.FiniteCapLocalOrientations
public import DifferentialGeometry.Topology.ThreeManifold.Surgery.FiniteCap.FiniteCoreSmoothEmbedding
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Module.Prod
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Analysis.Normed.Group.Constructions
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Data.FunLike.Basic
import all Mathlib.Data.FunLike.Equiv
import all Mathlib.Data.Set.BooleanAlgebra
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
import all Mathlib.Order.Notation
public import DifferentialGeometry.Analysis.LinearAlgebra.FinrankFacts

@[expose] public section

set_option autoImplicit false
noncomputable section
open Set Function TopologicalSpace Manifold
open DifferentialGeometry.Geometry.Neck DifferentialGeometry.Topology.Manifold DifferentialGeometry.Topology.Manifold.Attachment
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Topology.ThreeManifold.Surgery
abbrev FiniteCoreOrientationCoordinates.E3 := EuclideanSpace ℝ (Fin 3)
abbrev FiniteCoreOrientationCoordinates.E2 := EuclideanSpace ℝ (Fin 2)
private abbrev ER := FiniteCoreOrientationCoordinates.E2 × EuclideanSpace ℝ (Fin 1)
abbrev FiniteCoreOrientationCoordinates.S2 := Metric.sphere (0 : FiniteCoreOrientationCoordinates.E3) 1
abbrev FiniteCoreOrientationCoordinates.halfSpaceProdModel := (𝓡 2).prod (𝓡∂ 1)
abbrev FiniteCoreOrientationCoordinates.IH := ModelProd FiniteCoreOrientationCoordinates.E2 (EuclideanHalfSpace 1)
abbrev FiniteCoreOrientationCoordinates.IC := (𝓡 2).prod 𝓘(ℝ)
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
variable [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
variable {ι : Type*} [Finite ι] {precision : ι → ℝ} {L : ℝ}
variable (hdim : Module.finrank ℝ E = 3) (hL : 0 < L) (hδ : ∀ i, 0 < precision i)
variable (f : ∀ i : ι, bufferedCylinder (precision i) → M)
variable (hf : ∀ i, _root_.Topology.IsOpenEmbedding (f i))
variable (hdisj : Pairwise (fun i j => Disjoint (range (f i)) (range (f j))))
variable (hs : ∀ i, IsLocalDiffeomorph FiniteCoreOrientationCoordinates.IC I ∞ (f i))
local notation "CoreCoordinateQ" => FiniteCapQuotient hL hδ f (fun i => _root_.Topology.IsEmbedding.injective (_root_.Topology.IsOpenEmbedding.toIsEmbedding (hf i))) hdisj

def finiteCoreOldDomainOpens : Opens (cutCore f) :=
  ⟨(Subtype.val : cutCore f → M) ⁻¹' interior (cutCore f),
    isOpen_interior.preimage continuous_subtype_val⟩

def finiteCoreOldLift : finiteCoreOldDomainOpens f → finiteCoreInteriorOpens hL hδ f hf hdisj :=
  fun p => ⟨finiteCoreInclusion hL hδ f (fun i => (hf i).injective) hdisj p.val,
    ⟨p.val, p.property, rfl⟩⟩

include hs in
theorem finiteCoreOldLift_contMDiff :
    let : ChartedSpace FiniteCoreOrientationCoordinates.IH (cutCore f) := cutCoreBoundaryChartedSpace I hdim hδ f hf hdisj
    let : ChartedSpace FiniteCoreOrientationCoordinates.E3 CoreCoordinateQ := finiteCapChartedSpace I hdim hL hδ f hf hdisj
    ContMDiff FiniteCoreOrientationCoordinates.halfSpaceProdModel (𝓡 3) ∞ (finiteCoreOldLift hL hδ f hf hdisj) := by
  let : ChartedSpace FiniteCoreOrientationCoordinates.IH (cutCore f) := cutCoreBoundaryChartedSpace I hdim hδ f hf hdisj
  let : ChartedSpace FiniteCoreOrientationCoordinates.E3 CoreCoordinateQ := finiteCapChartedSpace I hdim hL hδ f hf hdisj
  apply (ContMDiff.subtypeVal_comp_iff (finiteCoreInteriorOpens hL hδ f hf hdisj)
    (finiteCoreOldLift hL hδ f hf hdisj)).mp
  exact (finiteCoreInclusion_isSmoothEmbedding I hdim hL hδ f hf hdisj hs).contMDiff.comp
    (contMDiff_subtype_val (I := FiniteCoreOrientationCoordinates.halfSpaceProdModel) (U := finiteCoreOldDomainOpens f))

theorem finiteCoreOldLift_ambient_coordinate :
    let : ChartedSpace FiniteCoreOrientationCoordinates.E3 CoreCoordinateQ := finiteCapChartedSpace I hdim hL hδ f hf hdisj
    finiteOldAmbientCoordinateMap I hdim hL hδ f hf hdisj hs ∘ finiteCoreOldLift hL hδ f hf hdisj =
      (Subtype.val : cutCore f → M) ∘ (Subtype.val : finiteCoreOldDomainOpens f → cutCore f) := by
  let : ChartedSpace FiniteCoreOrientationCoordinates.E3 CoreCoordinateQ := finiteCapChartedSpace I hdim hL hδ f hf hdisj
  funext p
  let q := finiteCoreOldLift hL hδ f hf hdisj p
  let x := (finiteCoreInteriorDiffeomorph I hdim hL hδ f hf hdisj hs).symm q
  have hx : (⟨x.val, interior_subset x.property⟩ : cutCore f) = p.val :=
    (injective_finiteCoreInclusion hL hδ f (fun i => (hf i).injective) hdisj)
      (finiteCoreInteriorDiffeomorph_symm_original I hdim hL hδ f hf hdisj hs q)
  exact congrArg Subtype.val hx

theorem finiteCoreOldLift_ambient_mfderiv (p : finiteCoreOldDomainOpens f) :
    let : ChartedSpace FiniteCoreOrientationCoordinates.IH (cutCore f) := cutCoreBoundaryChartedSpace I hdim hδ f hf hdisj
    let : ChartedSpace FiniteCoreOrientationCoordinates.E3 CoreCoordinateQ := finiteCapChartedSpace I hdim hL hδ f hf hdisj
    mfderiv FiniteCoreOrientationCoordinates.halfSpaceProdModel I (Subtype.val : cutCore f → M) p.val =
      (mfderiv (𝓡 3) I (finiteOldAmbientCoordinateMap I hdim hL hδ f hf hdisj hs)
        (finiteCoreOldLift hL hδ f hf hdisj p)).comp
      (mfderiv FiniteCoreOrientationCoordinates.halfSpaceProdModel (𝓡 3) (finiteCoreInclusion hL hδ f (fun i => (hf i).injective) hdisj) p.val) := by
  let : ChartedSpace FiniteCoreOrientationCoordinates.IH (cutCore f) := cutCoreBoundaryChartedSpace I hdim hδ f hf hdisj
  let : ChartedSpace FiniteCoreOrientationCoordinates.E3 CoreCoordinateQ := finiteCapChartedSpace I hdim hL hδ f hf hdisj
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
  have hDj : (mfderiv FiniteCoreOrientationCoordinates.halfSpaceProdModel (𝓡 3) jO p : ER →L[ℝ] FiniteCoreOrientationCoordinates.E3) = mfderiv FiniteCoreOrientationCoordinates.halfSpaceProdModel (𝓡 3) j p.val :=
    (mfderiv_comp_open_val FiniteCoreOrientationCoordinates.halfSpaceProdModel (𝓡 3) O jO hjO p).symm.trans
      (DifferentialGeometry.mfderiv_restrict_open (I := FiniteCoreOrientationCoordinates.halfSpaceProdModel) (J := 𝓡 3) j K p)
  have hcomp : (mfderiv FiniteCoreOrientationCoordinates.halfSpaceProdModel I (σ ∘ jO) p : ER →L[ℝ] E) =
      (mfderiv (𝓡 3) I σ (jO p)).comp (mfderiv FiniteCoreOrientationCoordinates.halfSpaceProdModel (𝓡 3) jO p) :=
    mfderiv_comp (f := jO) (g := σ) p (hσ.mdifferentiableAt (by simp)) (hjO.mdifferentiableAt (by simp))
  let D : (K → M) → (ER →L[ℝ] E) := fun g => mfderiv FiniteCoreOrientationCoordinates.halfSpaceProdModel I g p
  have hd : (mfderiv FiniteCoreOrientationCoordinates.halfSpaceProdModel I (σ ∘ jO) p : ER →L[ℝ] E) =
      mfderiv FiniteCoreOrientationCoordinates.halfSpaceProdModel I (a ∘ (Subtype.val : K → cutCore f)) p :=
    congrArg D (finiteCoreOldLift_ambient_coordinate I hdim hL hδ f hf hdisj hs)
  have hrestrict : (mfderiv FiniteCoreOrientationCoordinates.halfSpaceProdModel I a p.val : ER →L[ℝ] E) =
      mfderiv FiniteCoreOrientationCoordinates.halfSpaceProdModel I (a ∘ (Subtype.val : K → cutCore f)) p :=
    (DifferentialGeometry.mfderiv_restrict_open (I := FiniteCoreOrientationCoordinates.halfSpaceProdModel) (J := I) a K p).symm
  have hlast : (mfderiv (𝓡 3) I σ (jO p)).comp (mfderiv FiniteCoreOrientationCoordinates.halfSpaceProdModel (𝓡 3) jO p) =
      ((mfderiv (𝓡 3) I σ (jO p)).comp (mfderiv FiniteCoreOrientationCoordinates.halfSpaceProdModel (𝓡 3) j p.val) : ER →L[ℝ] E) :=
    congrArg (fun A : ER →L[ℝ] FiniteCoreOrientationCoordinates.E3 => (mfderiv (𝓡 3) I σ (jO p)).comp A) hDj
  exact hrestrict.trans (hd.symm.trans (hcomp.trans hlast))

def finiteCoreCollarLift (b : ι × Bool) :
    FiniteCoreOrientationCoordinates.S2 × Ico (0 : ℝ) (cuttingCollarWidth (precision b.1)) → finiteCapNeighborhoodOpens hL hδ f hf hdisj b :=
  fun q => ⟨finiteCoreInclusion hL hδ f (fun i => (hf i).injective) hdisj
    (cuttingCollarMap hδ f (fun i => (hf i).injective) hdisj b q), Or.inr ⟨q, rfl⟩⟩

include hs in
theorem finiteCoreCollarLift_contMDiff (b : ι × Bool) :
    letI := halfClosedIntervalChartedSpace (cuttingCollarWidth_pos (hδ b.1))
    let : ChartedSpace FiniteCoreOrientationCoordinates.E3 CoreCoordinateQ := finiteCapChartedSpace I hdim hL hδ f hf hdisj
    ContMDiff FiniteCoreOrientationCoordinates.halfSpaceProdModel (𝓡 3) ∞ (finiteCoreCollarLift hL hδ f hf hdisj b) := by
  let := halfClosedIntervalChartedSpace (cuttingCollarWidth_pos (hδ b.1))
  let : ChartedSpace FiniteCoreOrientationCoordinates.IH (cutCore f) := cutCoreBoundaryChartedSpace I hdim hδ f hf hdisj
  let : ChartedSpace FiniteCoreOrientationCoordinates.E3 CoreCoordinateQ := finiteCapChartedSpace I hdim hL hδ f hf hdisj
  apply (ContMDiff.subtypeVal_comp_iff (finiteCapNeighborhoodOpens hL hδ f hf hdisj b)
    (finiteCoreCollarLift hL hδ f hf hdisj b)).mp
  exact (finiteCoreInclusion_isSmoothEmbedding I hdim hL hδ f hf hdisj hs).contMDiff.comp
    (cuttingCollarMap_isLocalDiffeomorph I hdim hδ f hf hdisj hs b).contMDiff

theorem finiteCoreCollarLift_radial_coordinate (b : ι × Bool) :
    let : ChartedSpace FiniteCoreOrientationCoordinates.E3 CoreCoordinateQ := finiteCapChartedSpace I hdim hL hδ f hf hdisj
    finiteCapRadialCoordinateMap I hdim hL hδ f hf hdisj hs b ∘ finiteCoreCollarLift hL hδ f hf hdisj b =
      radialCollarOrientationMap L (cuttingCollarWidth (precision b.1)) := by
  let : ChartedSpace FiniteCoreOrientationCoordinates.E3 CoreCoordinateQ := finiteCapChartedSpace I hdim hL hδ f hf hdisj
  funext q
  exact finiteCapNeighborhoodHomeomorph_collar hL hδ f hf hdisj b q

theorem finiteCoreCollarLift_radial_mfderiv (b : ι × Bool)
    (q : FiniteCoreOrientationCoordinates.S2 × Ico (0 : ℝ) (cuttingCollarWidth (precision b.1))) :
    letI := halfClosedIntervalChartedSpace (cuttingCollarWidth_pos (hδ b.1))
    let : ChartedSpace FiniteCoreOrientationCoordinates.IH (cutCore f) := cutCoreBoundaryChartedSpace I hdim hδ f hf hdisj
    let : ChartedSpace FiniteCoreOrientationCoordinates.E3 CoreCoordinateQ := finiteCapChartedSpace I hdim hL hδ f hf hdisj
    mfderiv FiniteCoreOrientationCoordinates.halfSpaceProdModel (𝓡 3) (radialCollarOrientationMap L (cuttingCollarWidth (precision b.1))) q =
      (mfderiv (𝓡 3) (𝓡 3) (finiteCapRadialCoordinateMap I hdim hL hδ f hf hdisj hs b)
        (finiteCoreCollarLift hL hδ f hf hdisj b q)).comp
      ((mfderiv FiniteCoreOrientationCoordinates.halfSpaceProdModel (𝓡 3) (finiteCoreInclusion hL hδ f (fun i => (hf i).injective) hdisj)
        (cuttingCollarMap hδ f (fun i => (hf i).injective) hdisj b q)).comp
       (mfderiv FiniteCoreOrientationCoordinates.halfSpaceProdModel FiniteCoreOrientationCoordinates.halfSpaceProdModel (cuttingCollarMap hδ f (fun i => (hf i).injective) hdisj b) q)) := by
  let := halfClosedIntervalChartedSpace (cuttingCollarWidth_pos (hδ b.1))
  let : ChartedSpace FiniteCoreOrientationCoordinates.IH (cutCore f) := cutCoreBoundaryChartedSpace I hdim hδ f hf hdisj
  let : ChartedSpace FiniteCoreOrientationCoordinates.E3 CoreCoordinateQ := finiteCapChartedSpace I hdim hL hδ f hf hdisj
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
  have hN : (mfderiv FiniteCoreOrientationCoordinates.halfSpaceProdModel (𝓡 3) jN q : ER →L[ℝ] FiniteCoreOrientationCoordinates.E3) =
      mfderiv FiniteCoreOrientationCoordinates.halfSpaceProdModel (𝓡 3) (j ∘ κ) q := (mfderiv_comp_open_val FiniteCoreOrientationCoordinates.halfSpaceProdModel (𝓡 3) N jN hjN q).symm
  have hjκ : (mfderiv FiniteCoreOrientationCoordinates.halfSpaceProdModel (𝓡 3) (j ∘ κ) q : ER →L[ℝ] FiniteCoreOrientationCoordinates.E3) =
      (mfderiv FiniteCoreOrientationCoordinates.halfSpaceProdModel (𝓡 3) j (κ q)).comp (mfderiv FiniteCoreOrientationCoordinates.halfSpaceProdModel FiniteCoreOrientationCoordinates.halfSpaceProdModel κ q) :=
    mfderiv_comp (f := κ) (g := j) q (hj.mdifferentiableAt (by simp)) (hκ.mdifferentiableAt (by simp))
  have hcomp : (mfderiv FiniteCoreOrientationCoordinates.halfSpaceProdModel (𝓡 3) (C ∘ jN) q : ER →L[ℝ] FiniteCoreOrientationCoordinates.E3) =
      (mfderiv (𝓡 3) (𝓡 3) C (jN q)).comp (mfderiv FiniteCoreOrientationCoordinates.halfSpaceProdModel (𝓡 3) jN q) :=
    mfderiv_comp (f := jN) (g := C) q (hC.mdifferentiableAt (by simp)) (hjN.mdifferentiableAt (by simp))
  let D : (FiniteCoreOrientationCoordinates.S2 × Ico (0 : ℝ) (cuttingCollarWidth (precision b.1)) → FiniteCoreOrientationCoordinates.E3) → (ER →L[ℝ] FiniteCoreOrientationCoordinates.E3) :=
    fun g => mfderiv FiniteCoreOrientationCoordinates.halfSpaceProdModel (𝓡 3) g q
  have hd : (mfderiv FiniteCoreOrientationCoordinates.halfSpaceProdModel (𝓡 3) (C ∘ jN) q : ER →L[ℝ] FiniteCoreOrientationCoordinates.E3) = mfderiv FiniteCoreOrientationCoordinates.halfSpaceProdModel (𝓡 3) ρ q :=
    congrArg D (finiteCoreCollarLift_radial_coordinate I hdim hL hδ f hf hdisj hs b)
  exact hd.symm.trans (hcomp.trans
    (congrArg (fun A : ER →L[ℝ] FiniteCoreOrientationCoordinates.E3 => (mfderiv (𝓡 3) (𝓡 3) C (jN q)).comp A) (hN.trans hjκ)))
end DifferentialGeometry.Topology.ThreeManifold.Surgery
