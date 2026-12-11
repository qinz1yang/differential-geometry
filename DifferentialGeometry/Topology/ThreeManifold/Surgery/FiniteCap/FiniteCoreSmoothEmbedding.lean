module

public import DifferentialGeometry.Analysis.LinearAlgebra.FinrankIdentities
public import DifferentialGeometry.Topology.Manifold.Attachment.RadialEmbedding
public import DifferentialGeometry.Topology.Manifold.CylinderCollar.Coordinates
public import DifferentialGeometry.Topology.Manifold.EuclideanHalfSpaceProd
public import DifferentialGeometry.Topology.Manifold.ImmersionEqualDimension
public import DifferentialGeometry.Topology.Manifold.ImmersionLiftSource
public import DifferentialGeometry.Topology.Manifold.SmoothEmbeddingFromOpen
public import DifferentialGeometry.Topology.ThreeManifold.Surgery.FiniteCap.CutCoreCollarLocalDiffeomorph
public import DifferentialGeometry.Topology.ThreeManifold.Surgery.FiniteCap.FiniteCapNeighborhoodSmooth
public import DifferentialGeometry.Topology.Manifold.SmoothLiftedCharts
public import DifferentialGeometry.Topology.ThreeManifold.Surgery.FiniteCap.CoreAmbientCoordinates
public import DifferentialGeometry.Topology.ThreeManifold.Surgery.FiniteCap.CoreInteriorCoordinates
public import DifferentialGeometry.Topology.ThreeManifold.Surgery.FiniteCap.CutCoreBoundaryAtlas
public import DifferentialGeometry.Topology.ThreeManifold.Surgery.FiniteCap.CutCoreSmoothManifold
public import DifferentialGeometry.Topology.ThreeManifold.Surgery.FiniteCap.FiniteCoreInteriorSmooth
public import DifferentialGeometry.Topology.ThreeManifold.Surgery.FiniteCap.FiniteCapPatchSelection
public import DifferentialGeometry.Topology.ThreeManifold.Surgery.FiniteCap.RetainedCoreBall
public import DifferentialGeometry.Topology.ThreeManifold.Surgery.FiniteCap.SelectedCoreSmoothManifolds
public import Mathlib.Algebra.Order.PUnit
import all DifferentialGeometry.Topology.ThreeManifold.Surgery.FiniteCap.CoreInteriorCoordinates
import all DifferentialGeometry.Topology.ThreeManifold.Surgery.FiniteCap.CutCoreBoundaryAtlas

@[expose] public section

set_option autoImplicit false
noncomputable section
open Set Function TopologicalSpace Manifold
open DifferentialGeometry.Geometry.Neck DifferentialGeometry.Topology.Manifold DifferentialGeometry.Topology.Manifold.Attachment
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Topology.ThreeManifold.Surgery
abbrev CappedCollarE3 := EuclideanSpace ℝ (Fin 3)
abbrev CappedCollarE2 := EuclideanSpace ℝ (Fin 2)
abbrev CappedCollarS2 := Metric.sphere (0 : CappedCollarE3) 1
abbrev cappedCollarHalfSpaceProdModel := (𝓡 2).prod (𝓡∂ 1)
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
variable [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
variable {ι : Type*} [Finite ι] {precision : ι → ℝ} {L : ℝ}
variable (hdim : Module.finrank ℝ E = 3) (hL : 0 < L) (hδ : ∀ i, 0 < precision i)
variable (f : ∀ i : ι, bufferedCylinder (precision i) → M)
variable (hf : ∀ i, _root_.Topology.IsOpenEmbedding (f i))
variable (hdisj : Pairwise (fun i j => Disjoint (range (f i)) (range (f j))))
variable (hs : ∀ i, IsLocalDiffeomorph SphereCylinderModel I ∞ (f i))
local notation "CoreCappedQ" => FiniteCapQuotient hL hδ f (fun i => _root_.Topology.IsEmbedding.injective (_root_.Topology.IsOpenEmbedding.toIsEmbedding (hf i))) hdisj

include hs in
theorem finiteCoreInclusion_collar_isSmoothEmbedding (b : ι × Bool) :
    let : ChartedSpace (EuclideanHalfSpace 1) (Ico (0 : ℝ) (cuttingCollarWidth (precision b.1))) :=
      halfClosedIntervalChartedSpace (cuttingCollarWidth_pos (hδ b.1))
    let : ChartedSpace CappedCollarE3 CoreCappedQ := finiteCapChartedSpace I hdim hL hδ f hf hdisj
    IsSmoothEmbedding cappedCollarHalfSpaceProdModel (𝓡 3) ∞
      (finiteCoreInclusion hL hδ f (fun i => (hf i).injective) hdisj ∘
        cuttingCollarMap hδ f (fun i => (hf i).injective) hdisj b) := by
  let : ChartedSpace (EuclideanHalfSpace 1) (Ico (0 : ℝ) (cuttingCollarWidth (precision b.1))) :=
    halfClosedIntervalChartedSpace (cuttingCollarWidth_pos (hδ b.1))
  let : ChartedSpace CappedCollarE3 CoreCappedQ := finiteCapChartedSpace I hdim hL hδ f hf hdisj
  let : IsManifold (𝓡 3) ∞ CoreCappedQ := finiteCapQuotient_isManifold hdim hL hδ f hf hdisj hs
  let N := finiteCapNeighborhoodOpens hL hδ f hf hdisj b
  let D := finiteCapNeighborhoodDiffeomorph I hdim hL hδ f hf hdisj hs b
  let ρ := retainedRadialMap (B := cuttingCollarWidth (precision b.1)) hL
  have hρ : IsSmoothEmbedding cappedCollarHalfSpaceProdModel (𝓡 3) ∞ ρ :=
    isSmoothEmbedding_retainedRadialMap hL (cuttingCollarWidth_pos (hδ b.1))
  have hN : IsSmoothEmbedding cappedCollarHalfSpaceProdModel (𝓡 3) ∞ (D.symm ∘ ρ) :=
    isSmoothEmbedding_diffeomorph_comp cappedCollarHalfSpaceProdModel (𝓡 3) ρ hρ D.symm
  have hQ : IsSmoothEmbedding cappedCollarHalfSpaceProdModel (𝓡 3) ∞ (Subtype.val ∘ (D.symm ∘ ρ)) :=
    isSmoothEmbedding_fromOpen cappedCollarHalfSpaceProdModel (𝓡 3) N (D.symm ∘ ρ) hN
  have heq : Subtype.val ∘ (D.symm ∘ ρ) =
      finiteCoreInclusion hL hδ f (fun i => (hf i).injective) hdisj ∘
        cuttingCollarMap hδ f (fun i => (hf i).injective) hdisj b := by
    funext q
    let p : N := ⟨finiteCoreInclusion hL hδ f (fun i => (hf i).injective) hdisj
      (cuttingCollarMap hδ f (fun i => (hf i).injective) hdisj b q), Or.inr ⟨q, rfl⟩⟩
    have hp : D p = ρ q := by
      apply Subtype.ext
      exact finiteCapNeighborhoodHomeomorph_collar hL hδ f hf hdisj b q
    change (D.symm (ρ q)).val = p.val
    rw [← hp, D.symm_apply_apply]
  exact heq ▸ hQ

include hs in
theorem finiteCoreInclusion_isImmersionAt_collar (b : ι × Bool)
    (q : CappedCollarS2 × Ico (0 : ℝ) (cuttingCollarWidth (precision b.1))) :
    let : ChartedSpace DifferentialGeometry.Manifold.ProdModel (cutCore f) := cutCoreBoundaryChartedSpace I hdim hδ f hf hdisj
    let : ChartedSpace CappedCollarE3 CoreCappedQ := finiteCapChartedSpace I hdim hL hδ f hf hdisj
    IsImmersionAtOfComplement Unit cappedCollarHalfSpaceProdModel (𝓡 3) ∞
      (finiteCoreInclusion hL hδ f (fun i => (hf i).injective) hdisj)
      (cuttingCollarMap hδ f (fun i => (hf i).injective) hdisj b q) := by
  let : ChartedSpace (EuclideanHalfSpace 1) (Ico (0 : ℝ) (cuttingCollarWidth (precision b.1))) :=
    halfClosedIntervalChartedSpace (cuttingCollarWidth_pos (hδ b.1))
  let : ChartedSpace DifferentialGeometry.Manifold.ProdModel (cutCore f) := cutCoreBoundaryChartedSpace I hdim hδ f hf hdisj
  let : IsManifold cappedCollarHalfSpaceProdModel ∞ (cutCore f) := cutCore_isManifold I hdim hδ f hf hdisj hs
  let : ChartedSpace CappedCollarE3 CoreCappedQ := finiteCapChartedSpace I hdim hL hδ f hf hdisj
  have h := (finiteCoreInclusion_collar_isSmoothEmbedding I hdim hL hδ f hf hdisj hs b).isImmersion.isImmersionAt q
  have hUnit := isImmersionAtOfComplement_unit_of_equalDimension cappedCollarHalfSpaceProdModel (𝓡 3) _ q h (by simp)
  exact isImmersionAtOfComplement_lift_source cappedCollarHalfSpaceProdModel (𝓡 3) _
    (isOpenEmbedding_cuttingCollarMap hδ f hf hdisj b)
    (cuttingCollarMap_isLocalDiffeomorph I hdim hδ f hf hdisj hs b) _ q hUnit
end DifferentialGeometry.Topology.ThreeManifold.Surgery
set_option autoImplicit false
noncomputable section
open Set Function TopologicalSpace Manifold IsManifold
open DifferentialGeometry.Geometry.Neck DifferentialGeometry.Topology.Manifold
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Topology.ThreeManifold.Surgery
abbrev CappedInteriorE3 := EuclideanSpace ℝ (Fin 3)
abbrev CappedInteriorE2 := EuclideanSpace ℝ (Fin 2)
abbrev cappedInteriorHalfSpaceProdModel := (𝓡 2).prod (𝓡∂ 1)
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
variable [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
variable {ι : Type*} [Finite ι] {precision : ι → ℝ} {L : ℝ}
variable (hdim : Module.finrank ℝ E = 3) (hL : 0 < L) (hδ : ∀ i, 0 < precision i)
variable (f : ∀ i : ι, bufferedCylinder (precision i) → M)
variable (hf : ∀ i, _root_.Topology.IsOpenEmbedding (f i))
variable (hdisj : Pairwise (fun i j => Disjoint (range (f i)) (range (f j))))
variable (hs : ∀ i, IsLocalDiffeomorph SphereCylinderModel I ∞ (f i))
local notation "CappedInteriorQ" => FiniteCapQuotient hL hδ f (fun i => _root_.Topology.IsEmbedding.injective (_root_.Topology.IsOpenEmbedding.toIsEmbedding (hf i))) hdisj

include hs in
theorem finiteCoreInclusion_isImmersionAt_interior (x : coreInteriorDomain f) :
    let : ChartedSpace DifferentialGeometry.Manifold.ProdModel (cutCore f) := cutCoreBoundaryChartedSpace I hdim hδ f hf hdisj
    let : ChartedSpace CappedInteriorE3 CappedInteriorQ := finiteCapChartedSpace I hdim hL hδ f hf hdisj
    IsImmersionAtOfComplement Unit cappedInteriorHalfSpaceProdModel (𝓡 3) ∞
      (finiteCoreInclusion hL hδ f (fun i => (hf i).injective) hdisj)
      (coreInteriorInclusion f x) := by
  let : ChartedSpace DifferentialGeometry.Manifold.ProdModel (cutCore f) := cutCoreBoundaryChartedSpace I hdim hδ f hf hdisj
  let : IsManifold cappedInteriorHalfSpaceProdModel ∞ (cutCore f) := cutCore_isManifold I hdim hδ f hf hdisj hs
  let : ChartedSpace CappedInteriorE3 CappedInteriorQ := finiteCapChartedSpace I hdim hL hδ f hf hdisj
  let : IsManifold (𝓡 3) ∞ CappedInteriorQ := finiteCapQuotient_isManifold hdim hL hδ f hf hdisj hs
  let old := finiteCoreInteriorMap hL hδ f (fun i => (hf i).injective) hdisj
  let a := (coreInteriorModelDiffeomorph I hdim (chartAt H x x)).2 - 1
  let ψ := coreAmbientNormalizingHomeomorph I hdim a 1 (by norm_num)
  let ψ₀ := coreAmbientNormalizingHomeomorph I hdim 0 1 (by norm_num)
  let A := modelThreeDiffeomorph I hdim
  let Alinear := (LinearEquiv.ofFinrankEq (R := ℝ) E CappedInteriorE3 (by simpa using hdim)).toContinuousLinearEquiv
  let e := (chartAt H x).transHomeomorph ((ψ.symm.trans ψ₀).trans A.toHomeomorph)
  let hi := isOpenEmbedding_finiteCoreInteriorMap hL hδ f hf hdisj
  let d := e.lift_openEmbedding hi
  let c := cutCoreInteriorHalfChart I hdim f x
  have ho : IsLocalDiffeomorph I (𝓡 3) ∞ old := isLocalDiffeomorph_finiteCoreInteriorMap I hdim hL hδ f hf hdisj hs
  have hn : ContMDiff I I ∞ (ψ₀ ∘ ψ.symm) :=
    (coreAmbientNormalizingHomeomorph_contMDiff I hdim 0 1 (by norm_num)).comp
      (coreAmbientNormalizingHomeomorph_symm_contMDiff I hdim a 1 (by norm_num))
  have hn' : ContMDiff I I ∞ (ψ ∘ ψ₀.symm) :=
    (coreAmbientNormalizingHomeomorph_contMDiff I hdim a 1 (by norm_num)).comp
      (coreAmbientNormalizingHomeomorph_symm_contMDiff I hdim 0 1 (by norm_num))
  have he : ContMDiffOn I (𝓡 3) ∞ e e.source :=
    (A.contMDiff.comp hn).comp_contMDiffOn (contMDiffOn_chart (I := I) (n := ∞) (x := x))
  have he' : ContMDiffOn (𝓡 3) I ∞ e.symm e.target :=
    (contMDiffOn_chart_symm (I := I) (n := ∞) (x := x)).comp
      (hn'.comp A.symm.contMDiff).contMDiffOn (fun _ hz => hz)
  have hd : d ∈ maximalAtlas (𝓡 3) ∞ CappedInteriorQ :=
    d.mem_maximalAtlas_of_contMDiffOn
      (contMDiffOn_lift_openEmbedding I (𝓡 3) (𝓡 3) old hi ho e he)
      (contMDiffOn_lift_openEmbedding_symm I (𝓡 3) (𝓡 3) old hi ho.contMDiff e he')
  have hc : c ∈ maximalAtlas cappedInteriorHalfSpaceProdModel ∞ (cutCore f) := subset_maximalAtlas (Or.inl ⟨x, rfl⟩)
  let Lnormal := (ContinuousLinearEquiv.prodUnique ℝ (CappedInteriorE2 × EuclideanSpace ℝ (Fin 1)) Unit).trans
    ((coreBoundaryAmbientLinearEquiv hdim).trans Alinear)
  apply IsImmersionAtOfComplement.mk_of_continuousAt
    (isClosedEmbedding_finiteCoreInclusion hL hδ f hf hdisj).continuous.continuousAt
    Lnormal c d (cutCoreInteriorHalfChart_mem I hdim f x)
    ⟨x, mem_chart_source H x, rfl⟩ hc hd
  intro z hz
  have hzold := hz.2
  rw [cutCoreInteriorHalfChart_target_original] at hzold
  have hchart := (chartAt H x).right_inv hzold.2
  change d (finiteCoreInclusion hL hδ f (fun i => (hf i).injective) hdisj (c.symm (cappedInteriorHalfSpaceProdModel.symm z))) = Lnormal (z, 0)
  dsimp only [c]
  rw [cutCoreInteriorHalfChart_symm_original]
  change d (old ((chartAt H x).symm ((coreInteriorModelDiffeomorph I hdim).symm
    ((cappedInteriorHalfSpaceProdModel.symm z).1, (cappedInteriorHalfSpaceProdModel.symm z).2.val 0 + a)))) = Lnormal (z, 0)
  dsimp only [d]
  rw [OpenPartialHomeomorph.lift_openEmbedding_apply]
  change A (ψ₀ (ψ.symm (chartAt H x ((chartAt H x).symm ((coreInteriorModelDiffeomorph I hdim).symm
    ((cappedInteriorHalfSpaceProdModel.symm z).1, (cappedInteriorHalfSpaceProdModel.symm z).2.val 0 + a)))))) = Lnormal (z, 0)
  change chartAt H x ((chartAt H x).symm ((coreInteriorModelDiffeomorph I hdim).symm
    ((cappedInteriorHalfSpaceProdModel.symm z).1, (cappedInteriorHalfSpaceProdModel.symm z).2.val 0 + a))) =
      (coreInteriorModelDiffeomorph I hdim).symm
        ((cappedInteriorHalfSpaceProdModel.symm z).1, (cappedInteriorHalfSpaceProdModel.symm z).2.val 0 + a) at hchart
  rw [hchart]
  have hψ : ψ.symm ((coreInteriorModelDiffeomorph I hdim).symm
      ((cappedInteriorHalfSpaceProdModel.symm z).1, (cappedInteriorHalfSpaceProdModel.symm z).2.val 0 + a)) =
        ((cappedInteriorHalfSpaceProdModel.symm z).1, (cappedInteriorHalfSpaceProdModel.symm z).2.val 0) := by
    apply ψ.injective
    rw [ψ.apply_symm_apply]
    change (coreInteriorModelDiffeomorph I hdim).symm
      ((cappedInteriorHalfSpaceProdModel.symm z).1, (cappedInteriorHalfSpaceProdModel.symm z).2.val 0 + a) =
        (coreInteriorModelDiffeomorph I hdim).symm
          ((cappedInteriorHalfSpaceProdModel.symm z).1, a + 1 * (cappedInteriorHalfSpaceProdModel.symm z).2.val 0)
    simp only [one_mul, add_comm]
  rw [hψ]
  change Alinear (I (ψ₀ ((cappedInteriorHalfSpaceProdModel.symm z).1, (cappedInteriorHalfSpaceProdModel.symm z).2.val 0))) = Lnormal (z, 0)
  rw [coreAmbientNormalizingHomeomorph_extend]
  simp only [one_mul, zero_add]
  have hzcoords : ((cappedInteriorHalfSpaceProdModel.symm z).1, (cappedInteriorHalfSpaceProdModel.symm z).2.val 0) =
      (z.1, z.2 0) :=
    congrArg (fun v : CappedInteriorE2 × EuclideanSpace ℝ (Fin 1) => (v.1, v.2 0))
      (cappedInteriorHalfSpaceProdModel.right_inv (by rw [← cappedInteriorHalfSpaceProdModel.target_eq]; exact hz.1))
  rw [hzcoords]
  rfl
end DifferentialGeometry.Topology.ThreeManifold.Surgery
set_option autoImplicit false
noncomputable section
open Set Function TopologicalSpace Manifold
open DifferentialGeometry.Geometry.Neck DifferentialGeometry.Topology.Manifold
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Topology.ThreeManifold.Surgery
abbrev FiniteEmbeddedE3 := EuclideanSpace ℝ (Fin 3)
abbrev FiniteEmbeddedE2 := EuclideanSpace ℝ (Fin 2)
abbrev finiteEmbeddedHalfSpaceProdModel := (𝓡 2).prod (𝓡∂ 1)
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
variable [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
variable {ι : Type*} [Finite ι] {precision : ι → ℝ} {L : ℝ}
variable (hdim : Module.finrank ℝ E = 3) (hL : 0 < L) (hδ : ∀ i, 0 < precision i)
variable (f : ∀ i : ι, bufferedCylinder (precision i) → M)
variable (hf : ∀ i, _root_.Topology.IsOpenEmbedding (f i))
variable (hdisj : Pairwise (fun i j => Disjoint (range (f i)) (range (f j))))
variable (hs : ∀ i, IsLocalDiffeomorph SphereCylinderModel I ∞ (f i))
local notation "FiniteEmbeddedQ" => FiniteCapQuotient hL hδ f (fun i => _root_.Topology.IsEmbedding.injective (_root_.Topology.IsOpenEmbedding.toIsEmbedding (hf i))) hdisj

include hs in
theorem finiteCoreInclusion_isSmoothEmbedding :
    let : ChartedSpace DifferentialGeometry.Manifold.ProdModel (cutCore f) := cutCoreBoundaryChartedSpace I hdim hδ f hf hdisj
    let : ChartedSpace FiniteEmbeddedE3 FiniteEmbeddedQ := finiteCapChartedSpace I hdim hL hδ f hf hdisj
    IsSmoothEmbedding finiteEmbeddedHalfSpaceProdModel (𝓡 3) ∞
      (finiteCoreInclusion hL hδ f (fun i => (hf i).injective) hdisj) := by
  let : ChartedSpace DifferentialGeometry.Manifold.ProdModel (cutCore f) := cutCoreBoundaryChartedSpace I hdim hδ f hf hdisj
  let : ChartedSpace FiniteEmbeddedE3 FiniteEmbeddedQ := finiteCapChartedSpace I hdim hL hδ f hf hdisj
  refine ⟨?_, (isClosedEmbedding_finiteCoreInclusion hL hδ f hf hdisj).isEmbedding⟩
  suffices h : IsImmersionOfComplement Unit finiteEmbeddedHalfSpaceProdModel (𝓡 3) ∞
      (finiteCoreInclusion hL hδ f (fun i => (hf i).injective) hdisj) from h.isImmersion
  intro p
  by_cases hp : p.val ∈ interior (cutCore f)
  · exact finiteCoreInclusion_isImmersionAt_interior I hdim hL hδ f hf hdisj hs ⟨p.val, hp⟩
  · have hfront : p ∈ range (cuttingSphereAttachment hδ f (fun i => (hf i).injective) hdisj) := by
      rw [range_cuttingSphereAttachment hδ f hf hdisj]
      exact ⟨subset_closure p.property, hp⟩
    obtain ⟨⟨b, y⟩, he⟩ := hfront
    let q : _ × Ico (0 : ℝ) (cuttingCollarWidth (precision b.1)) :=
      (y, ⟨0, le_rfl, cuttingCollarWidth_pos (hδ b.1)⟩)
    have hq : cuttingCollarMap hδ f (fun i => (hf i).injective) hdisj b q = p :=
      (cuttingCollarMap_zero hδ f (fun i => (hf i).injective) hdisj b y).trans he
    have h : IsImmersionAtOfComplement Unit finiteEmbeddedHalfSpaceProdModel (𝓡 3) ∞
        (finiteCoreInclusion hL hδ f (fun i => (hf i).injective) hdisj)
        (cuttingCollarMap hδ f (fun i => (hf i).injective) hdisj b q) :=
      finiteCoreInclusion_isImmersionAt_collar I hdim hL hδ f hf hdisj hs b q
    exact hq ▸ h

include hs in
theorem finiteRetainedCoreInclusion_isSmoothEmbedding (R : Set (ConnectedComponents (cutCore f))) :
    let : LocallyPathConnectedSpace M := originalModel_locallyPathConnected I hdim
    let : ChartedSpace DifferentialGeometry.Manifold.ProdModel (retainedCore f R) := retainedCoreChartedSpace I hdim hδ f hf hdisj R
    let : ChartedSpace FiniteEmbeddedE3 FiniteEmbeddedQ := finiteCapChartedSpace I hdim hL hδ f hf hdisj
    IsSmoothEmbedding finiteEmbeddedHalfSpaceProdModel (𝓡 3) ∞ (finiteRetainedCoreInclusion hL hδ f hf hdisj R) := by
  let : LocallyPathConnectedSpace M := originalModel_locallyPathConnected I hdim
  let : ChartedSpace DifferentialGeometry.Manifold.ProdModel (cutCore f) := cutCoreBoundaryChartedSpace I hdim hδ f hf hdisj
  let : IsManifold finiteEmbeddedHalfSpaceProdModel ∞ (cutCore f) := cutCore_isManifold I hdim hδ f hf hdisj hs
  let : ChartedSpace DifferentialGeometry.Manifold.ProdModel (retainedCore f R) := retainedCoreChartedSpace I hdim hδ f hf hdisj R
  let : ChartedSpace FiniteEmbeddedE3 FiniteEmbeddedQ := finiteCapChartedSpace I hdim hL hδ f hf hdisj
  let : IsManifold (𝓡 3) ∞ FiniteEmbeddedQ := finiteCapQuotient_isManifold hdim hL hδ f hf hdisj hs
  have h : IsSmoothEmbedding finiteEmbeddedHalfSpaceProdModel (𝓡 3) ∞
      (fun p : retainedCore f R => finiteCoreInclusion hL hδ f (fun i => (hf i).injective) hdisj p.val) :=
    isSmoothEmbedding_restrictOpen finiteEmbeddedHalfSpaceProdModel (𝓡 3) _
      (finiteCoreInclusion_isSmoothEmbedding I hdim hL hδ f hf hdisj hs)
      (retainedCoreOpen I hdim hδ f hf hdisj R)
  exact isSmoothEmbedding_intoOpen finiteEmbeddedHalfSpaceProdModel (𝓡 3)
    (finiteCapRetained hL hδ f hf hdisj R) (finiteRetainedCoreInclusion hL hδ f hf hdisj R) h

include hs in
theorem finiteDiscardedCoreInclusion_isSmoothEmbedding (R : Set (ConnectedComponents (cutCore f))) :
    let : LocallyPathConnectedSpace M := originalModel_locallyPathConnected I hdim
    let : ChartedSpace DifferentialGeometry.Manifold.ProdModel (discardedCore f R) := retainedCoreChartedSpace I hdim hδ f hf hdisj Rᶜ
    let : ChartedSpace FiniteEmbeddedE3 FiniteEmbeddedQ := finiteCapChartedSpace I hdim hL hδ f hf hdisj
    IsSmoothEmbedding finiteEmbeddedHalfSpaceProdModel (𝓡 3) ∞
      (fun p : discardedCore f R => (finiteRetainedCoreInclusion hL hδ f hf hdisj Rᶜ p : finiteCapDiscarded hL hδ f hf hdisj R)) :=
  finiteRetainedCoreInclusion_isSmoothEmbedding I hdim hL hδ f hf hdisj hs Rᶜ
end DifferentialGeometry.Topology.ThreeManifold.Surgery
