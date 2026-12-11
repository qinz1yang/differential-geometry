module

public import DifferentialGeometry.Analysis.LinearAlgebra.FinrankIdentities
public import DifferentialGeometry.Topology.Manifold.HalfClosedIntervalSmoothMaps
public import DifferentialGeometry.Topology.ThreeManifold.Surgery.FiniteCap.CoreInteriorCoordinates
public import DifferentialGeometry.Topology.ThreeManifold.Surgery.FiniteCap.CutCoreCollarSmooth
public import DifferentialGeometry.Topology.ThreeManifold.Surgery.FiniteCap.CutCoreInteriorCollar
public import DifferentialGeometry.Topology.ThreeManifold.Surgery.FiniteCap.PositiveCuttingCoordinates
import all DifferentialGeometry.Topology.ThreeManifold.Surgery.FiniteCap.CoreInteriorCoordinates
import all DifferentialGeometry.Topology.ThreeManifold.Surgery.FiniteCap.CutCoreBoundaryAtlas
import all DifferentialGeometry.Topology.ThreeManifold.Surgery.FiniteCap.CutCoreCollarSmooth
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
import all Mathlib.Geometry.Manifold.Algebra.Structures
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
import all Mathlib.Order.Notation
import all Mathlib.RingTheory.Finiteness.Prod
import all Mathlib.Topology.Neighborhoods

@[expose] public section

section

set_option autoImplicit false
noncomputable section
open Set Function TopologicalSpace Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Neck DifferentialGeometry.Geometry.Metric DifferentialGeometry.Topology.Manifold
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Topology.ThreeManifold.Surgery
abbrev PosE3 := EuclideanSpace ℝ (Fin 3)
abbrev PosS2 := Metric.sphere (0 : PosE3) 1
abbrev PositiveCollarModel := (𝓡 2).prod 𝓘(ℝ)
abbrev PositiveCollarBoundaryModel := (𝓡 2).prod (𝓡∂ 1)

def positiveCuttingCollarInclusion (B : ℝ) : positiveCuttingCylinder B → PosS2 × Ico (0 : ℝ) B :=
  fun q => (q.val.1, ⟨q.val.2, q.property.1.le, q.property.2⟩)

theorem positiveCuttingCollarInclusion_contMDiff {B : ℝ} (hB : 0 < B) :
    let : ChartedSpace (EuclideanHalfSpace 1) (Ico (0 : ℝ) B) := halfClosedIntervalChartedSpace hB
    ContMDiff PositiveCollarModel PositiveCollarBoundaryModel ∞ (positiveCuttingCollarInclusion B) := by
  let : ChartedSpace (EuclideanHalfSpace 1) (Ico (0 : ℝ) B) := halfClosedIntervalChartedSpace hB
  have hf : ContMDiff PositiveCollarModel (𝓡 2) ∞ (fun q : positiveCuttingCylinder B => q.val.1) :=
    contMDiff_fst.comp (contMDiff_subtype_val (I := PositiveCollarModel) (U := positiveCuttingCylinder B))
  have ht : ContMDiff PositiveCollarModel 𝓘(ℝ) ∞ (fun q : positiveCuttingCylinder B => q.val.2) :=
    contMDiff_snd.comp (contMDiff_subtype_val (I := PositiveCollarModel) (U := positiveCuttingCylinder B))
  exact hf.prodMk (contMDiff_halfClosedInterval_of_val PositiveCollarModel hB
    (fun q : positiveCuttingCylinder B => ⟨q.val.2, q.property.1.le, q.property.2⟩) ht)

def cuttingPositiveCylinderMap {δ : ℝ} (hδ : 0 < δ) (b : Bool) :
    positiveCuttingCylinder (cuttingCollarWidth δ) → bufferedCylinder δ :=
  cuttingCollarCylinderMap hδ b ∘ positiveCuttingCollarInclusion (cuttingCollarWidth δ)

theorem cuttingPositiveCylinderMap_contMDiff {δ : ℝ} (hδ : 0 < δ) (b : Bool) :
    ContMDiff PositiveCollarModel PositiveCollarModel ∞ (cuttingPositiveCylinderMap hδ b) := by
  let : ChartedSpace (EuclideanHalfSpace 1) (Ico (0 : ℝ) (cuttingCollarWidth δ)) :=
    halfClosedIntervalChartedSpace (cuttingCollarWidth_pos hδ)
  exact (cuttingCollarCylinderMap_contMDiff hδ b).comp
    (positiveCuttingCollarInclusion_contMDiff (cuttingCollarWidth_pos hδ))

theorem cuttingPositiveCylinderMap_injective {δ : ℝ} (hδ : 0 < δ) (b : Bool) :
    Injective (cuttingPositiveCylinderMap hδ b) := by
  intro q r he
  have hα := (isEmbedding_cuttingCollarCylinderMap hδ b).injective he
  have h₁ : q.val.1 = r.val.1 := congrArg
    (fun z : PosS2 × Ico (0 : ℝ) (cuttingCollarWidth δ) => z.1) hα
  have h₂ : q.val.2 = r.val.2 := congrArg
    (fun z : PosS2 × Ico (0 : ℝ) (cuttingCollarWidth δ) => z.2.val) hα
  exact Subtype.ext (Prod.ext h₁ h₂)

theorem cuttingPositiveCylinderMap_mfderiv {δ : ℝ} (hδ : 0 < δ) (b : Bool)
    (q : positiveCuttingCylinder (cuttingCollarWidth δ)) :
    mfderiv PositiveCollarModel PositiveCollarModel (cuttingPositiveCylinderMap hδ b) q =
      mfderiv PositiveCollarModel PositiveCollarModel (cylinderAxialDiffeomorph (I := 𝓡 2) (M := PosS2)
        (Topology.boolSign b) (Topology.boolSign b) (cuttingSign_sq b)) q.val := by
  let D := cylinderAxialDiffeomorph (I := 𝓡 2) (M := PosS2)
    (Topology.boolSign b) (Topology.boolSign b) (cuttingSign_sq b)
  have hκ := cuttingPositiveCylinderMap_contMDiff hδ b
  have hl := mfderiv_comp q
    ((contMDiff_subtype_val (I := PositiveCollarModel) (U := bufferedCylinder δ) (n := ∞)).mdifferentiableAt (by simp))
    (hκ.mdifferentiableAt (by simp))
  have hr := mfderiv_comp q (D.contMDiff.mdifferentiableAt (by simp))
    ((contMDiff_subtype_val (I := PositiveCollarModel) (U := positiveCuttingCylinder (cuttingCollarWidth δ)) (n := ∞)).mdifferentiableAt (by simp))
  rw [mfderiv_subtype_val] at hl hr
  dsimp only [TangentSpace] at hl hr ⊢
  have hraw : (Subtype.val : bufferedCylinder δ → PosS2 × ℝ) ∘ cuttingPositiveCylinderMap hδ b =
      D ∘ (Subtype.val : positiveCuttingCylinder (cuttingCollarWidth δ) → PosS2 × ℝ) := rfl
  rw [hraw] at hl
  apply ContinuousLinearMap.ext
  intro v
  have hlv : mfderiv PositiveCollarModel PositiveCollarModel (D ∘ (Subtype.val : positiveCuttingCylinder (cuttingCollarWidth δ) → PosS2 × ℝ)) q v =
      mfderiv PositiveCollarModel PositiveCollarModel (cuttingPositiveCylinderMap hδ b) q v :=
    congrArg (fun L : (EuclideanSpace ℝ (Fin 2) × ℝ) →L[ℝ] (EuclideanSpace ℝ (Fin 2) × ℝ) => L v) hl
  have hrv : mfderiv PositiveCollarModel PositiveCollarModel (D ∘ (Subtype.val : positiveCuttingCylinder (cuttingCollarWidth δ) → PosS2 × ℝ)) q v =
      mfderiv PositiveCollarModel PositiveCollarModel D q.val v := congrArg (fun L : (EuclideanSpace ℝ (Fin 2) × ℝ) →L[ℝ] (EuclideanSpace ℝ (Fin 2) × ℝ) => L v) hr
  exact hlv.symm.trans hrv

theorem cuttingPositiveCylinderMap_isLocalDiffeomorph {δ : ℝ} (hδ : 0 < δ) (b : Bool) :
    IsLocalDiffeomorph PositiveCollarModel PositiveCollarModel ∞ (cuttingPositiveCylinderMap hδ b) := by
  apply isLocalDiffeomorph_of_injective_mfderiv _ (cuttingPositiveCylinderMap_contMDiff hδ b) _ rfl
  intro q
  rw [cuttingPositiveCylinderMap_mfderiv]
  exact ((cylinderAxialDiffeomorph (I := 𝓡 2) (M := PosS2)
    (Topology.boolSign b) (Topology.boolSign b) (cuttingSign_sq b)).isLocalDiffeomorph.mfderivToContinuousLinearEquiv (by simp) q.val).injective

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
variable [TopologicalSpace M] [ChartedSpace H M]
variable {ι : Type*} {precision : ι → ℝ}

theorem cuttingPositiveAmbient_isLocalDiffeomorph
    (hδ : ∀ i, 0 < precision i) (f : ∀ i : ι, bufferedCylinder (precision i) → M)
    (hs : ∀ i, IsLocalDiffeomorph PositiveCollarModel I ∞ (f i)) (b : ι × Bool) :
    IsLocalDiffeomorph PositiveCollarModel I ∞ (f b.1 ∘ cuttingPositiveCylinderMap (hδ b.1) b.2) :=
  fun q => ((cuttingPositiveCylinderMap_isLocalDiffeomorph (hδ b.1) b.2) q).comp I M
    (hs b.1 (cuttingPositiveCylinderMap (hδ b.1) b.2 q))
end DifferentialGeometry.Topology.ThreeManifold.Surgery
end
end

section

set_option autoImplicit false
noncomputable section
open Set Function TopologicalSpace Manifold Filter
open DifferentialGeometry.Geometry.Neck DifferentialGeometry.Topology.Manifold
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Topology.ThreeManifold.Surgery
abbrev ToCollarE3 := EuclideanSpace ℝ (Fin 3)
abbrev ToCollarE2 := EuclideanSpace ℝ (Fin 2)
abbrev ToCollarS2 := Metric.sphere (0 : ToCollarE3) 1
abbrev InteriorToCollarHalfSpace := ModelProd ToCollarE2 (EuclideanHalfSpace 1)
abbrev InteriorToCollarBoundaryModel := (𝓡 2).prod (𝓡∂ 1)
abbrev InteriorToCollarModel := (𝓡 2).prod 𝓘(ℝ)
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
variable [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
variable {ι : Type*} [Finite ι] {precision : ι → ℝ}
variable (hdim : Module.finrank ℝ E = 3) (hδ : ∀ i, 0 < precision i)
variable (f : ∀ i : ι, bufferedCylinder (precision i) → M)
variable (hf : ∀ i, _root_.Topology.IsOpenEmbedding (f i))
variable (hdisj : Pairwise (fun i j => Disjoint (range (f i)) (range (f j))))

theorem cutCoreInteriorHalfChart_to_collar_contMDiff
    (hs : ∀ i, IsLocalDiffeomorph InteriorToCollarModel I ∞ (f i)) (b : ι × Bool)
    (q : ToCollarS2 × Ico (0 : ℝ) (cuttingCollarWidth (precision b.1)))
    (x : coreInteriorDomain f) :
    ContMDiffOn InteriorToCollarBoundaryModel InteriorToCollarBoundaryModel ∞
      ((cutCoreInteriorHalfChart I hdim f x).symm.trans (cutCoreCollarHalfChart hδ f hf hdisj b q))
      ((cutCoreInteriorHalfChart I hdim f x).symm.trans (cutCoreCollarHalfChart hδ f hf hdisj b q)).source := by
  let : ChartedSpace (EuclideanHalfSpace 1) (Ico (0 : ℝ) (cuttingCollarWidth (precision b.1))) :=
    halfClosedIntervalChartedSpace (cuttingCollarWidth_pos (hδ b.1))
  let : IsManifold (𝓡∂ 1) ∞ (Ico (0 : ℝ) (cuttingCollarWidth (precision b.1))) :=
    halfClosedInterval_isManifold (cuttingCollarWidth_pos (hδ b.1))
  let c := cutCoreInteriorHalfChart I hdim f x
  let e := cutCoreCollarHalfChart hδ f hf hdisj b q
  let R : InteriorToCollarHalfSpace → M := fun z => (c.symm z).val
  let F := f b.1 ∘ cuttingPositiveCylinderMap (hδ b.1) b.2
  let α := positiveCuttingCollarInclusion (cuttingCollarWidth (precision b.1))
  have hF : IsLocalDiffeomorph InteriorToCollarModel I ∞ F := cuttingPositiveAmbient_isLocalDiffeomorph I hδ f hs b
  have hinj : Injective F := (hf b.1).injective.comp (cuttingPositiveCylinderMap_injective (hδ b.1) b.2)
  have hα : ContMDiff InteriorToCollarModel InteriorToCollarBoundaryModel ∞ α :=
    positiveCuttingCollarInclusion_contMDiff (cuttingCollarWidth_pos (hδ b.1))
  have hparam (z : InteriorToCollarHalfSpace) (hz : z ∈ (c.symm.trans e).source) :
      ∃ u : positiveCuttingCylinder (cuttingCollarWidth (precision b.1)),
        α u ∈ (chartAt InteriorToCollarHalfSpace q).source ∧
        e (c.symm z) = chartAt InteriorToCollarHalfSpace q (α u) ∧ F u = R z := by
    obtain ⟨r, hr, he⟩ := hz.2
    change cuttingCollarMap hδ f (fun i => (hf i).injective) hdisj b r = c.symm z at he
    have hI : (c.symm z).val ∈ interior (cutCore f) := by
      dsimp only [c]
      rw [cutCoreInteriorHalfChart_symm_original]
      exact ((chartAt H x).symm ((coreInteriorModelDiffeomorph I hdim).symm
        (z.1, z.2.val 0 + ((coreInteriorModelDiffeomorph I hdim (chartAt H x x)).2 - 1)))).property
    have hpos : 0 < r.2.val := by
      apply (cuttingCollar_interior_iff hδ f hf hdisj b r).mp
      exact (congrArg Subtype.val he).symm ▸ hI
    let u : positiveCuttingCylinder (cuttingCollarWidth (precision b.1)) :=
      ⟨(r.1, r.2.val), hpos, r.2.property.2⟩
    have hur : α u = r := rfl
    refine ⟨u, hur.symm ▸ hr, ?_, ?_⟩
    · rw [← he]
      exact (cutCoreCollarHalfChart_apply hδ f hf hdisj b q r).trans (congrArg (chartAt InteriorToCollarHalfSpace q) hur.symm)
    · change (cuttingCollarMap hδ f (fun i => (hf i).injective) hdisj b (α u)).val = (c.symm z).val
      rw [hur]
      exact congrArg Subtype.val he
  intro z hz
  obtain ⟨u, hu, he, hFu⟩ := hparam z hz
  have hR : ContMDiffAt InteriorToCollarBoundaryModel I ∞ R z :=
    (cutCoreInteriorHalfChart_symm_ambient_contMDiffOn I hdim f x).contMDiffAt
      (c.open_target.mem_nhds hz.1)
  have hlocal : ContMDiffAt I InteriorToCollarModel ∞ (hF u).localInverse (R z) := by
    rw [← hFu]
    exact (hF u).contMDiffAt_localInverse
  have hmem : R z ∈ (hF u).localInverse.source := by
    rw [← hFu]
    exact (hF u).localInverse_mem_source
  have hInv : (hF u).localInverse (R z) = u :=
    hinj (((hF u).localInverse_right_inv hmem).trans hFu.symm)
  have hchart : ContMDiffAt InteriorToCollarBoundaryModel InteriorToCollarBoundaryModel ∞ (chartAt InteriorToCollarHalfSpace q)
      (α ((hF u).localInverse (R z))) := by
    rw [hInv]
    exact (contMDiffOn_chart (I := InteriorToCollarBoundaryModel) (n := ∞) (x := q)).contMDiffAt
      ((chartAt InteriorToCollarHalfSpace q).open_source.mem_nhds hu)
  let G : InteriorToCollarHalfSpace → InteriorToCollarHalfSpace := fun y => chartAt InteriorToCollarHalfSpace q (α ((hF u).localInverse (R y)))
  have hG : ContMDiffAt InteriorToCollarBoundaryModel InteriorToCollarBoundaryModel ∞ G z :=
    hchart.comp z (hα.contMDiffAt.comp z (hlocal.comp z hR))
  have hn : ∀ᶠ y in 𝓝 z, R y ∈ (hF u).localInverse.source :=
    hR.continuousAt.preimage_mem_nhds ((hF u).localInverse_open_source.mem_nhds hmem)
  have heq : (fun y => e (c.symm y)) =ᶠ[𝓝 z] G := by
    filter_upwards [(c.symm.trans e).open_source.mem_nhds hz, hn] with y hy hny
    obtain ⟨v, _, hev, hFv⟩ := hparam y hy
    have hiv : (hF u).localInverse (R y) = v :=
      hinj (((hF u).localInverse_right_inv hny).trans hFv.symm)
    exact hev.trans (congrArg (fun t => chartAt InteriorToCollarHalfSpace q (α t)) hiv.symm)
  exact (hG.congr_of_eventuallyEq heq).contMDiffWithinAt
end DifferentialGeometry.Topology.ThreeManifold.Surgery
end
end

section

set_option autoImplicit false
noncomputable section
open Set Function TopologicalSpace Manifold
open DifferentialGeometry.Geometry.Neck
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Topology.ThreeManifold.Surgery
abbrev ToInteriorE3 := EuclideanSpace ℝ (Fin 3)
abbrev ToInteriorS2 := Metric.sphere (0 : ToInteriorE3) 1
abbrev CollarToInteriorBoundaryModel := (𝓡 2).prod (𝓡∂ 1)
abbrev CollarToInteriorModel := (𝓡 2).prod 𝓘(ℝ)
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
variable [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable {ι : Type*} {precision : ι → ℝ}
variable (hdim : Module.finrank ℝ E = 3) (hδ : ∀ i, 0 < precision i)
variable (f : ∀ i : ι, bufferedCylinder (precision i) → M)
variable (hf : ∀ i, _root_.Topology.IsOpenEmbedding (f i))
variable (hdisj : Pairwise (fun i j => Disjoint (range (f i)) (range (f j))))

theorem cutCoreCollarHalfChart_to_interior_contMDiff
    (hs : ∀ i, ContMDiff CollarToInteriorModel I ∞ (f i)) (b : ι × Bool)
    (q : ToInteriorS2 × Ico (0 : ℝ) (cuttingCollarWidth (precision b.1)))
    (x : coreInteriorDomain f) :
    ContMDiffOn CollarToInteriorBoundaryModel CollarToInteriorBoundaryModel ∞
      ((cutCoreCollarHalfChart hδ f hf hdisj b q).symm.trans (cutCoreInteriorHalfChart I hdim f x))
      ((cutCoreCollarHalfChart hδ f hf hdisj b q).symm.trans (cutCoreInteriorHalfChart I hdim f x)).source := by
  intro z hz
  have hF := (cutCoreCollarHalfChart_symm_ambient_contMDiffOn I hδ f hdisj hs hf b q).contMDiffAt
    ((cutCoreCollarHalfChart hδ f hf hdisj b q).open_target.mem_nhds hz.1)
  exact (cutCoreInteriorHalfChart_comp_contMDiffAt I hdim f CollarToInteriorBoundaryModel
    (cutCoreCollarHalfChart hδ f hf hdisj b q).symm x z hF hz.2).contMDiffWithinAt
end DifferentialGeometry.Topology.ThreeManifold.Surgery
end
end


set_option autoImplicit false
noncomputable section
open Set Function TopologicalSpace Manifold
open DifferentialGeometry.Geometry.Neck
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Topology.ThreeManifold.Surgery
abbrev CoreSmoothE2 := EuclideanSpace ℝ (Fin 2)
abbrev CoreSmoothBoundaryModel := (𝓡 2).prod (𝓡∂ 1)
abbrev CoreSmoothCollarModel := (𝓡 2).prod 𝓘(ℝ)
abbrev CoreSmoothHalfSpace := ModelProd CoreSmoothE2 (EuclideanHalfSpace 1)
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
variable [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
variable {ι : Type*} [Finite ι] {precision : ι → ℝ}
variable (hdim : Module.finrank ℝ E = 3) (hδ : ∀ i, 0 < precision i)
variable (f : ∀ i : ι, bufferedCylinder (precision i) → M)
variable (hf : ∀ i, _root_.Topology.IsOpenEmbedding (f i))
variable (hdisj : Pairwise (fun i j => Disjoint (range (f i)) (range (f j))))

theorem cutCore_isManifold
    (hs : ∀ i, IsLocalDiffeomorph CoreSmoothCollarModel I ∞ (f i)) :
    let : ChartedSpace CoreSmoothHalfSpace (cutCore f) := cutCoreBoundaryChartedSpace I hdim hδ f hf hdisj
    IsManifold CoreSmoothBoundaryModel ∞ (cutCore f) := by
  let : ChartedSpace CoreSmoothHalfSpace (cutCore f) := cutCoreBoundaryChartedSpace I hdim hδ f hf hdisj
  apply isManifold_of_contDiffOn CoreSmoothBoundaryModel ∞ (cutCore f)
  intro e e' he he'
  have hT : ContMDiffOn CoreSmoothBoundaryModel CoreSmoothBoundaryModel ∞ (e.symm.trans e') (e.symm.trans e').source := by
    change e ∈ cutCoreBoundaryAtlas I hdim hδ f hf hdisj at he
    change e' ∈ cutCoreBoundaryAtlas I hdim hδ f hf hdisj at he'
    rcases he with ⟨p, rfl⟩ | ⟨⟨b, q⟩, rfl⟩
    · rcases he' with ⟨p', rfl⟩ | ⟨⟨b', q'⟩, rfl⟩
      · exact cutCoreInteriorHalfChart_contMDiff_transition I hdim f p p'
      · exact cutCoreInteriorHalfChart_to_collar_contMDiff I hdim hδ f hf hdisj hs b' q' p
    · rcases he' with ⟨p', rfl⟩ | ⟨⟨b', q'⟩, rfl⟩
      · exact cutCoreCollarHalfChart_to_interior_contMDiff I hdim hδ f hf hdisj (fun i => (hs i).contMDiff) b q p'
      · exact cutCoreCollarHalfChart_contMDiff_transition hδ f hf hdisj b b' q q'
  have hcoord := hT.comp
    (CoreSmoothBoundaryModel.contMDiffOn_symm.mono
      (inter_subset_right : CoreSmoothBoundaryModel.symm ⁻¹' (e.symm.trans e').source ∩ range CoreSmoothBoundaryModel ⊆ range CoreSmoothBoundaryModel))
    (fun z hz => hz.1)
  exact (CoreSmoothBoundaryModel.contMDiff.comp_contMDiffOn hcoord).contDiffOn
end DifferentialGeometry.Topology.ThreeManifold.Surgery
