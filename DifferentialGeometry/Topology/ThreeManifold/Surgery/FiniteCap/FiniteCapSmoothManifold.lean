module

public import DifferentialGeometry.Topology.Manifold.CylinderCollar.Coordinates
public import DifferentialGeometry.Analysis.LinearAlgebra.FinrankIdentities
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import DifferentialGeometry.Topology.ThreeManifold.Surgery.FiniteCap.FiniteCapOpenChart
public import DifferentialGeometry.Topology.ThreeManifold.Surgery.FiniteCap.FiniteCoreInteriorChart
public import DifferentialGeometry.Topology.Manifold.ModelSpace
public import DifferentialGeometry.Topology.ThreeManifold.Surgery.FiniteCap.CutCoreInteriorCollar
public import DifferentialGeometry.Topology.ThreeManifold.Surgery.FiniteCap.CuttingAnnulusCoordinates
public import DifferentialGeometry.Topology.ThreeManifold.Surgery.FiniteCap.FiniteCapChartOverlap

@[expose] public section

section FiniteCapAtlas
set_option autoImplicit false
noncomputable section
open Set Function TopologicalSpace
open DifferentialGeometry.Geometry.Neck
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Topology.ThreeManifold.Surgery
abbrev FiniteCap.FiniteCapSmoothManifold.FiniteCapAtlas.E3 := EuclideanSpace ℝ (Fin 3)
variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]

def modelThreeHomeomorph (hdim : Module.finrank ℝ E = 3) : H ≃ₜ FiniteCap.FiniteCapSmoothManifold.FiniteCapAtlas.E3 :=
  (ModelWithCorners.diffeomorphEuclidean I hdim).toHomeomorph

variable {ι M : Type*} [Finite ι] [TopologicalSpace M] [T2Space M] [ChartedSpace H M]
variable {precision : ι → ℝ} {L : ℝ}
variable (hdim : Module.finrank ℝ E = 3) (hL : 0 < L) (hδ : ∀ i, 0 < precision i)
variable (f : ∀ i : ι, bufferedCylinder (precision i) → M)
variable (hf : ∀ i, _root_.Topology.IsOpenEmbedding (f i))
variable (hdisj : Pairwise (fun i j => Disjoint (range (f i)) (range (f j))))
local notation "Q" => FiniteCapQuotient hL hδ f (fun i => _root_.Topology.IsEmbedding.injective (_root_.Topology.IsOpenEmbedding.toIsEmbedding (hf i))) hdisj

def finiteCoreThreeChart (x : coreInteriorDomain f) : OpenPartialHomeomorph Q FiniteCap.FiniteCapSmoothManifold.FiniteCapAtlas.E3 :=
  (finiteCoreOpenChart (H := H) hL hδ f hf hdisj x).transHomeomorph (modelThreeHomeomorph I hdim)

theorem finiteCoreThreeChart_source (x : coreInteriorDomain f) :
    (finiteCoreThreeChart I hdim hL hδ f hf hdisj x).source =
      (finiteCoreOpenChart (H := H) hL hδ f hf hdisj x).source := rfl

theorem finiteCoreThreeChart_apply (x p : coreInteriorDomain f) :
    finiteCoreThreeChart I hdim hL hδ f hf hdisj x
      (finiteCoreInteriorMap hL hδ f (fun i => (hf i).injective) hdisj p) =
        modelThreeHomeomorph I hdim (chartAt H x.val p.val) := by
  change modelThreeHomeomorph I hdim
    (finiteCoreOpenChart (H := H) hL hδ f hf hdisj x
      (finiteCoreInteriorMap hL hδ f (fun i => (hf i).injective) hdisj p)) = _
  rw [finiteCoreOpenChart_apply]

def finiteCapAtlas : Set (OpenPartialHomeomorph Q FiniteCap.FiniteCapSmoothManifold.FiniteCapAtlas.E3) :=
  range (finiteCoreThreeChart I hdim hL hδ f hf hdisj) ∪ range (finiteCapOpenChart hL hδ f hf hdisj)

theorem finiteCapAtlas_covers (q : Q) :
    ∃ e ∈ finiteCapAtlas I hdim hL hδ f hf hdisj, q ∈ e.source := by
  have hq := eq_univ_iff_forall.mp (finiteCapOpenChart_source_cover hL hδ f hf hdisj) q
  rcases hq with hq | hq
  · rw [← finiteCoreOpenChart_source_cover (H := H) hL hδ f hf hdisj] at hq
    obtain ⟨x, hx⟩ := mem_iUnion.mp hq
    exact ⟨finiteCoreThreeChart I hdim hL hδ f hf hdisj x, Or.inl ⟨x, rfl⟩, hx⟩
  · obtain ⟨b, hb⟩ := mem_iUnion.mp hq
    exact ⟨finiteCapOpenChart hL hδ f hf hdisj b, Or.inr ⟨b, rfl⟩, hb⟩

@[instance_reducible] def finiteCapChartedSpace : ChartedSpace FiniteCap.FiniteCapSmoothManifold.FiniteCapAtlas.E3 Q where
  atlas := finiteCapAtlas I hdim hL hδ f hf hdisj
  chartAt q := Classical.choose (finiteCapAtlas_covers I hdim hL hδ f hf hdisj q)
  mem_chart_source q := (Classical.choose_spec (finiteCapAtlas_covers I hdim hL hδ f hf hdisj q)).2
  chart_mem_atlas q := (Classical.choose_spec (finiteCapAtlas_covers I hdim hL hδ f hf hdisj q)).1

theorem finiteCapChartedSpace_atlas :
    @ChartedSpace.atlas FiniteCap.FiniteCapSmoothManifold.FiniteCapAtlas.E3 _ Q _ (finiteCapChartedSpace I hdim hL hδ f hf hdisj) =
      finiteCapAtlas I hdim hL hδ f hf hdisj := rfl

theorem finiteCapQuotient_topological_properties [CompactSpace M] :
    let : ChartedSpace FiniteCap.FiniteCapSmoothManifold.FiniteCapAtlas.E3 Q := finiteCapChartedSpace I hdim hL hδ f hf hdisj
    CompactSpace Q ∧ T2Space Q ∧ SecondCountableTopology Q ∧
      LocallyCompactSpace Q ∧ LocallyPathConnectedSpace Q := by
  let : ChartedSpace FiniteCap.FiniteCapSmoothManifold.FiniteCapAtlas.E3 Q := finiteCapChartedSpace I hdim hL hδ f hf hdisj
  let : CompactSpace Q := finiteCapQuotient_compactSpace hL hδ f hf hdisj
  exact ⟨inferInstance, finiteCapQuotient_t2Space hL hδ f hf hdisj,
    ChartedSpace.secondCountable_of_sigmaCompact FiniteCap.FiniteCapSmoothManifold.FiniteCapAtlas.E3 Q,
    ChartedSpace.locallyCompactSpace FiniteCap.FiniteCapSmoothManifold.FiniteCapAtlas.E3 Q, ChartedSpace.locallyPathConnectedSpace FiniteCap.FiniteCapSmoothManifold.FiniteCapAtlas.E3 Q⟩
end DifferentialGeometry.Topology.ThreeManifold.Surgery
end
end FiniteCapAtlas

section FiniteCapSmoothOverlap
set_option autoImplicit false
noncomputable section
open Set Function TopologicalSpace Manifold
open DifferentialGeometry.Geometry.Neck
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Topology.ThreeManifold.Surgery
private abbrev OverlapE3 := EuclideanSpace ℝ (Fin 3)
variable {ι M : Type*} [Finite ι] [TopologicalSpace M] [T2Space M]
variable {precision : ι → ℝ} {L : ℝ}
variable (hL : 0 < L) (hδ : ∀ i, 0 < precision i)
variable (f : ∀ i : ι, bufferedCylinder (precision i) → M)
variable (hf : ∀ i, _root_.Topology.IsOpenEmbedding (f i))
variable (hdisj : Pairwise (fun i j => Disjoint (range (f i)) (range (f j))))

def finiteCapAnnulusOldMap (b : ι × Bool) : cuttingAnnulus L (precision b.1) → coreInteriorDomain f :=
  fun x => ⟨f b.1 (cuttingAnnulusCylinderMap hL (hδ b.1) b.2 x),
    (cuttingCollar_interior_iff hδ f hf hdisj b (cuttingAnnulusCollar hL x)).mpr
      (by rw [cuttingAnnulusCollar_radius]; exact sub_pos.mpr x.property.1)⟩

theorem finiteCapAnnulusOldMap_val (b : ι × Bool) (x : cuttingAnnulus L (precision b.1)) :
    (finiteCapAnnulusOldMap hL hδ f hf hdisj b x).val =
      f b.1 (cuttingAnnulusCylinderMap hL (hδ b.1) b.2 x) := rfl

theorem finiteCapOpenChart_symm_annulus (b : ι × Bool) (x : cuttingAnnulus L (precision b.1)) :
    (finiteCapOpenChart hL hδ f hf hdisj b).symm x.val =
      finiteCoreInteriorMap hL hδ f (fun i => (hf i).injective) hdisj
        (finiteCapAnnulusOldMap hL hδ f hf hdisj b x) := by
  have he := finiteCapOpenChart_symm_collar hL hδ f hf hdisj b (cuttingAnnulusCollar hL x)
  rw [cuttingAnnulusCollar_radial] at he
  exact he

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [ChartedSpace H M]

theorem contMDiff_finiteCapAnnulusOldMap
    (hs : ∀ i, ContMDiff DifferentialGeometry.Topology.Manifold.SphereCylinderModel I ∞ (f i)) (b : ι × Bool) :
    ContMDiff (𝓡 3) I ∞ (finiteCapAnnulusOldMap hL hδ f hf hdisj b) := by
  apply (ContMDiff.subtypeVal_comp_iff (coreInteriorDomain f)
    (finiteCapAnnulusOldMap hL hδ f hf hdisj b)).mp
  exact (hs b.1).comp (contMDiff_cuttingAnnulusCylinderMap hL (hδ b.1) b.2)

omit hf hdisj [Finite ι] [T2Space M] in
theorem finiteCapAnnulusAmbient_isLocalDiffeomorph
    (hs : ∀ i, IsLocalDiffeomorph DifferentialGeometry.Topology.Manifold.SphereCylinderModel I ∞ (f i)) (b : ι × Bool) :
    IsLocalDiffeomorph (𝓡 3) I ∞ (f b.1 ∘ cuttingAnnulusCylinderMap hL (hδ b.1) b.2) := by
  intro x
  exact (cuttingAnnulusCylinderMap_isLocalDiffeomorph hL (hδ b.1) b.2 x).comp I M
    (hs b.1 (cuttingAnnulusCylinderMap hL (hδ b.1) b.2 x))

theorem finiteCoreOpenChart_annulus_transition (p : coreInteriorDomain f) (b : ι × Bool)
    (x : cuttingAnnulus L (precision b.1)) :
    finiteCoreOpenChart (H := H) hL hδ f hf hdisj p
      ((finiteCapOpenChart hL hδ f hf hdisj b).symm x.val) =
        chartAt H p.val (f b.1 (cuttingAnnulusCylinderMap hL (hδ b.1) b.2 x)) := by
  rw [finiteCapOpenChart_symm_annulus, finiteCoreOpenChart_apply]
  rfl

variable [FiniteDimensional ℝ E] [I.Boundaryless]

theorem finiteCoreThreeChart_annulus_transition (hdim : Module.finrank ℝ E = 3)
    (p : coreInteriorDomain f) (b : ι × Bool) (x : cuttingAnnulus L (precision b.1)) :
    finiteCoreThreeChart I hdim hL hδ f hf hdisj p
      ((finiteCapOpenChart hL hδ f hf hdisj b).symm x.val) =
        modelThreeHomeomorph I hdim
          (chartAt H p.val (f b.1 (cuttingAnnulusCylinderMap hL (hδ b.1) b.2 x))) := by
  rw [finiteCapOpenChart_symm_annulus, finiteCoreThreeChart_apply]
  rfl
end DifferentialGeometry.Topology.ThreeManifold.Surgery
end
end FiniteCapSmoothOverlap

section ModelThreeSmooth
set_option autoImplicit false
noncomputable section
open Set Function TopologicalSpace Manifold
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Topology.ThreeManifold.Surgery
abbrev FiniteCap.FiniteCapSmoothManifold.ModelThreeSmooth.E3 := EuclideanSpace ℝ (Fin 3)
variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]

def modelThreeDiffeomorph (hdim : Module.finrank ℝ E = 3) : H ≃ₘ⟮I, 𝓡 3⟯ FiniteCap.FiniteCapSmoothManifold.ModelThreeSmooth.E3 where
  toEquiv := (modelThreeHomeomorph I hdim).toEquiv
  contMDiff_toFun := by
    exact ((LinearEquiv.ofFinrankEq (R := ℝ) E FiniteCap.FiniteCapSmoothManifold.ModelThreeSmooth.E3 (by simpa using hdim)).toContinuousLinearEquiv.contDiff.contMDiff).comp I.contMDiff
  contMDiff_invFun := by
    have hs : ContMDiff 𝓘(ℝ, E) I ∞ I.symm := by
      rw [← contMDiffOn_univ, ← I.range_eq_univ]
      exact I.contMDiffOn_symm
    exact hs.comp ((LinearEquiv.ofFinrankEq (R := ℝ) E FiniteCap.FiniteCapSmoothManifold.ModelThreeSmooth.E3 (by simpa using hdim)).toContinuousLinearEquiv.symm.contDiff.contMDiff)

theorem modelThreeDiffeomorph_apply (hdim : Module.finrank ℝ E = 3) (x : H) :
    modelThreeDiffeomorph I hdim x = modelThreeHomeomorph I hdim x := rfl

theorem modelThreeDiffeomorph_symm_apply (hdim : Module.finrank ℝ E = 3) (x : FiniteCap.FiniteCapSmoothManifold.ModelThreeSmooth.E3) :
    (modelThreeDiffeomorph I hdim).symm x = (modelThreeHomeomorph I hdim).symm x := rfl
end DifferentialGeometry.Topology.ThreeManifold.Surgery
end
end ModelThreeSmooth

section FiniteCapForwardTransition
set_option autoImplicit false
noncomputable section
open Set Function TopologicalSpace Manifold
open DifferentialGeometry.Geometry.Neck
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Topology.ThreeManifold.Surgery
private abbrev ForwardE3 := EuclideanSpace ℝ (Fin 3)
variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {ι M : Type*} [Finite ι] [TopologicalSpace M] [T2Space M] [ChartedSpace H M]
variable [IsManifold I ∞ M] {precision : ι → ℝ} {L : ℝ}
variable (hdim : Module.finrank ℝ E = 3) (hL : 0 < L) (hδ : ∀ i, 0 < precision i)
variable (f : ∀ i : ι, bufferedCylinder (precision i) → M)
variable (hf : ∀ i, _root_.Topology.IsOpenEmbedding (f i))
variable (hdisj : Pairwise (fun i j => Disjoint (range (f i)) (range (f j))))

theorem contDiffOn_finiteCap_to_coreThree
    (hs : ∀ i, ContMDiff DifferentialGeometry.Topology.Manifold.SphereCylinderModel I ∞ (f i)) (b : ι × Bool) (p : coreInteriorDomain f) :
    ContDiffOn ℝ ∞
      ((finiteCapOpenChart hL hδ f hf hdisj b).symm.trans
        (finiteCoreThreeChart I hdim hL hδ f hf hdisj p))
      ((finiteCapOpenChart hL hδ f hf hdisj b).symm.trans
        (finiteCoreThreeChart I hdim hL hδ f hf hdisj p)).source := by
  let e := finiteCapOpenChart hL hδ f hf hdisj b
  let c := finiteCoreThreeChart I hdim hL hδ f hf hdisj p
  let old := finiteCoreInteriorMap hL hδ f (fun i => (hf i).injective) hdisj
  intro x hx
  change x ∈ e.target ∧ e.symm x ∈ c.source at hx
  have hsource : e.symm x ∈ old '' (chartAt H p).source := hx.2
  obtain ⟨q, hq, heq⟩ := hsource
  have hI : e.symm x ∈ finiteCoreInterior hL hδ f (fun i => (hf i).injective) hdisj := by
    rw [← range_finiteCoreInteriorMap]
    exact ⟨q, heq⟩
  have hA : x ∈ cuttingAnnulus L (precision b.1) := by
    change L < ‖x‖ ∧ ‖x‖ < L + cuttingCollarWidth (precision b.1)
    have him : x ∈ e '' (e.source ∩ finiteCoreInterior hL hδ f (fun i => (hf i).injective) hdisj) :=
      ⟨e.symm x, ⟨e.map_target hx.1, hI⟩, e.right_inv hx.1⟩
    rw [finiteCapOpenChart_interior_overlap_image hL hδ f hf hdisj b] at him
    exact him
  let a : cuttingAnnulus L (precision b.1) := ⟨x, hA⟩
  let g := finiteCapAnnulusOldMap hL hδ f hf hdisj b
  have hqa : q = g a := by
    apply (isOpenEmbedding_finiteCoreInteriorMap hL hδ f hf hdisj).injective
    exact heq.trans (finiteCapOpenChart_symm_annulus hL hδ f hf hdisj b a)
  have hag : (g a).val ∈ (chartAt H p.val).source := by
    subst q
    simpa only [TopologicalSpace.Opens.chartAt_eq, OpenPartialHomeomorph.subtypeRestr_source, mem_preimage] using hq
  have hg : ContMDiff (𝓡 3) I ∞ (fun z => (g z).val) :=
    (contMDiff_subtype_val (I := I) (U := coreInteriorDomain f)).comp
      (contMDiff_finiteCapAnnulusOldMap hL hδ f hf hdisj hs b)
  have hc : ContMDiffAt I I ∞ (chartAt H p.val) (g a).val :=
    (contMDiffOn_chart (I := I) (n := ∞)).contMDiffAt ((chartAt H p.val).open_source.mem_nhds hag)
  have ht : ContMDiffAt (𝓡 3) (𝓡 3) ∞
      (fun z : cuttingAnnulus L (precision b.1) => c (e.symm z.val)) a := by
    have hcomp := (modelThreeDiffeomorph I hdim).contMDiff.contMDiffAt.comp a (hc.comp a hg.contMDiffAt)
    have he : (fun z : cuttingAnnulus L (precision b.1) => c (e.symm z.val)) =
        (fun z => modelThreeDiffeomorph I hdim (chartAt H p.val (g z).val)) := by
      funext z
      exact finiteCoreThreeChart_annulus_transition hL hδ f hf hdisj hdim p b z
    rw [he]
    exact hcomp
  have ht' : ContMDiffAt (𝓡 3) (𝓡 3) ∞ (fun z => c (e.symm z)) x :=
    (contMDiffAt_subtype_iff (I := 𝓡 3) (I' := 𝓡 3)
      (U := cuttingAnnulus L (precision b.1)) (f := fun z => c (e.symm z)) (x := a)).mp ht
  exact ht'.contDiffAt.contDiffWithinAt
end DifferentialGeometry.Topology.ThreeManifold.Surgery
end
end FiniteCapForwardTransition

section FiniteCapHomogeneousTransitions
set_option autoImplicit false
noncomputable section
open Set Function TopologicalSpace Manifold
open DifferentialGeometry.Geometry.Neck
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Topology.ThreeManifold.Surgery
private abbrev HomogeneousE3 := EuclideanSpace ℝ (Fin 3)
variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {ι M : Type*} [Finite ι] [TopologicalSpace M] [T2Space M] [ChartedSpace H M]
variable [IsManifold I ∞ M] {precision : ι → ℝ} {L : ℝ}
variable (hdim : Module.finrank ℝ E = 3) (hL : 0 < L) (hδ : ∀ i, 0 < precision i)
variable (f : ∀ i : ι, bufferedCylinder (precision i) → M)
variable (hf : ∀ i, _root_.Topology.IsOpenEmbedding (f i))
variable (hdisj : Pairwise (fun i j => Disjoint (range (f i)) (range (f j))))

theorem contDiffOn_finiteCoreThree_transition (p q : coreInteriorDomain f) :
    ContDiffOn ℝ ∞
      ((finiteCoreThreeChart I hdim hL hδ f hf hdisj p).symm.trans
        (finiteCoreThreeChart I hdim hL hδ f hf hdisj q))
      ((finiteCoreThreeChart I hdim hL hδ f hf hdisj p).symm.trans
        (finiteCoreThreeChart I hdim hL hδ f hf hdisj q)).source := by
  let c := finiteCoreThreeChart I hdim hL hδ f hf hdisj p
  let d := finiteCoreThreeChart I hdim hL hδ f hf hdisj q
  let A := modelThreeDiffeomorph I hdim
  let old := finiteCoreInteriorMap hL hδ f (fun i => (hf i).injective) hdisj
  let r : HomogeneousE3 → coreInteriorDomain f := fun z => (chartAt H p).symm (A.symm z)
  intro x hx
  change x ∈ c.target ∧ c.symm x ∈ d.source at hx
  have hp : A.symm x ∈ (chartAt H p).target := hx.1
  have hrq : r x ∈ (chartAt H q).source := by
    have him : old (r x) ∈ old '' (chartAt H q).source := hx.2
    obtain ⟨q', hq', heq⟩ := him
    exact (isOpenEmbedding_finiteCoreInteriorMap hL hδ f hf hdisj).injective heq ▸ hq'
  have hr : ContMDiffAt (𝓡 3) I ∞ r x :=
    ((contMDiffOn_chart_symm (I := I) (n := ∞)).contMDiffAt
      ((chartAt H p).open_target.mem_nhds hp)).comp x A.symm.contMDiff.contMDiffAt
  have hq : ContMDiffAt I I ∞ (chartAt H q) (r x) :=
    (contMDiffOn_chart (I := I) (n := ∞)).contMDiffAt ((chartAt H q).open_source.mem_nhds hrq)
  have he : (fun z => d (c.symm z)) = (fun z => A (chartAt H q (r z))) := by
    funext z
    change d (old (r z)) = _
    rw [finiteCoreThreeChart_apply]
    rfl
  have ht : ContMDiffAt (𝓡 3) (𝓡 3) ∞ (fun z => d (c.symm z)) x := by
    rw [he]
    exact A.contMDiff.contMDiffAt.comp x (hq.comp x hr)
  exact ht.contDiffAt.contDiffWithinAt

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [I.Boundaryless] [ChartedSpace H M] [IsManifold I ∞ M] in
theorem contDiffOn_finiteCap_transition (b c : ι × Bool) :
    ContDiffOn ℝ ∞
      ((finiteCapOpenChart hL hδ f hf hdisj b).symm.trans (finiteCapOpenChart hL hδ f hf hdisj c))
      ((finiteCapOpenChart hL hδ f hf hdisj b).symm.trans (finiteCapOpenChart hL hδ f hf hdisj c)).source := by
  by_cases hbc : b = c
  · subst c
    apply contDiffOn_id.congr
    intro x hx
    exact (finiteCapOpenChart hL hδ f hf hdisj b).right_inv hx.1
  · intro x hx
    have hb := (finiteCapOpenChart hL hδ f hf hdisj b).map_target hx.1
    exact (disjoint_left.mp (pairwise_disjoint_finiteCapOpenChart_sources hL hδ f hf hdisj hbc) hb hx.2).elim
end DifferentialGeometry.Topology.ThreeManifold.Surgery
end
end FiniteCapHomogeneousTransitions

section FiniteCapReverseTransition
set_option autoImplicit false
noncomputable section
open Set Function TopologicalSpace Manifold Filter
open DifferentialGeometry.Geometry.Neck
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Topology.ThreeManifold.Surgery
private abbrev ReverseE3 := EuclideanSpace ℝ (Fin 3)
variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {ι M : Type*} [Finite ι] [TopologicalSpace M] [T2Space M] [ChartedSpace H M]
variable [IsManifold I ∞ M] {precision : ι → ℝ} {L : ℝ}
variable (hdim : Module.finrank ℝ E = 3) (hL : 0 < L) (hδ : ∀ i, 0 < precision i)
variable (f : ∀ i : ι, bufferedCylinder (precision i) → M)
variable (hf : ∀ i, _root_.Topology.IsOpenEmbedding (f i))
variable (hdisj : Pairwise (fun i j => Disjoint (range (f i)) (range (f j))))

theorem contDiffOn_coreThree_to_finiteCap
    (hs : ∀ i, IsLocalDiffeomorph DifferentialGeometry.Topology.Manifold.SphereCylinderModel I ∞ (f i)) (b : ι × Bool) (p : coreInteriorDomain f) :
    ContDiffOn ℝ ∞
      ((finiteCoreThreeChart I hdim hL hδ f hf hdisj p).symm.trans
        (finiteCapOpenChart hL hδ f hf hdisj b))
      ((finiteCoreThreeChart I hdim hL hδ f hf hdisj p).symm.trans
        (finiteCapOpenChart hL hδ f hf hdisj b)).source := by
  let e := finiteCapOpenChart hL hδ f hf hdisj b
  let c := finiteCoreThreeChart I hdim hL hδ f hf hdisj p
  let A := modelThreeDiffeomorph I hdim
  let old := finiteCoreInteriorMap hL hδ f (fun i => (hf i).injective) hdisj
  let r : ReverseE3 → coreInteriorDomain f := fun y => (chartAt H p).symm (A.symm y)
  let R : ReverseE3 → M := fun y => (r y).val
  let F := f b.1 ∘ cuttingAnnulusCylinderMap hL (hδ b.1) b.2
  have hF : IsLocalDiffeomorph (𝓡 3) I ∞ F :=
    finiteCapAnnulusAmbient_isLocalDiffeomorph hL hδ f hs b
  have hinj : Injective F := (hf b.1).injective.comp (cuttingAnnulusCylinderMap_injective hL (hδ b.1) b.2)
  have hinjOld := (isOpenEmbedding_finiteCoreInteriorMap hL hδ f hf hdisj).injective
  have hparam (y : ReverseE3) (hy : y ∈ (c.symm.trans e).source) :
      ∃ a : cuttingAnnulus L (precision b.1), a.val = e (c.symm y) ∧ F a = R y := by
    change y ∈ c.target ∧ c.symm y ∈ e.source at hy
    have hI : c.symm y ∈ finiteCoreInterior hL hδ f (fun i => (hf i).injective) hdisj := by
      rw [← range_finiteCoreInteriorMap]
      exact ⟨r y, rfl⟩
    have hA : e (c.symm y) ∈ cuttingAnnulus L (precision b.1) := by
      have him : e (c.symm y) ∈ e '' (e.source ∩ finiteCoreInterior hL hδ f (fun i => (hf i).injective) hdisj) :=
        ⟨c.symm y, ⟨hy.2, hI⟩, rfl⟩
      rw [finiteCapOpenChart_interior_overlap_image hL hδ f hf hdisj b] at him
      exact him
    let a : cuttingAnnulus L (precision b.1) := ⟨e (c.symm y), hA⟩
    refine ⟨a, rfl, ?_⟩
    have he : old (finiteCapAnnulusOldMap hL hδ f hf hdisj b a) = old (r y) :=
      (finiteCapOpenChart_symm_annulus hL hδ f hf hdisj b a).symm.trans (e.left_inv hy.2)
    exact congrArg Subtype.val (hinjOld he)
  intro y hy
  obtain ⟨a, ha, hRa⟩ := hparam y hy
  have ht : A.symm y ∈ (chartAt H p).target := hy.1
  have hr : ContMDiffAt (𝓡 3) I ∞ r y := by
    exact ((contMDiffOn_chart_symm (I := I) (n := ∞)).contMDiffAt
      ((chartAt H p).open_target.mem_nhds ht)).comp y A.symm.contMDiff.contMDiffAt
  have hR : ContMDiffAt (𝓡 3) I ∞ R y :=
    (contMDiff_subtype_val (I := I) (U := coreInteriorDomain f)).contMDiffAt.comp y hr
  have hl : ContMDiffAt I (𝓡 3) ∞ (hF a).localInverse (R y) := by
    rw [← hRa]
    exact (hF a).contMDiffAt_localInverse
  let G : ReverseE3 → ReverseE3 := fun z => ((hF a).localInverse (R z)).val
  have hG : ContMDiffAt (𝓡 3) (𝓡 3) ∞ G y :=
    (contMDiff_subtype_val (I := 𝓡 3) (U := cuttingAnnulus L (precision b.1))).contMDiffAt.comp y (hl.comp y hR)
  have hn : ∀ᶠ z in 𝓝 y, R z ∈ (hF a).localInverse.source := by
    apply hR.continuousAt.preimage_mem_nhds
    rw [← hRa]
    exact (hF a).localInverse_open_source.mem_nhds (hF a).localInverse_mem_source
  have heq : (fun z => e (c.symm z)) =ᶠ[𝓝 y] G := by
    filter_upwards [(c.symm.trans e).open_source.mem_nhds hy, hn] with z hz hnz
    obtain ⟨az, haz, hFaz⟩ := hparam z hz
    have he := hinj (((hF a).localInverse_right_inv hnz).trans hFaz.symm)
    exact haz.symm.trans (congrArg Subtype.val he).symm
  have hT : ContMDiffAt (𝓡 3) (𝓡 3) ∞ (fun z => e (c.symm z)) y := hG.congr_of_eventuallyEq heq
  exact hT.contDiffAt.contDiffWithinAt
end DifferentialGeometry.Topology.ThreeManifold.Surgery
end
end FiniteCapReverseTransition

set_option autoImplicit false
noncomputable section
open Set Function TopologicalSpace Manifold
open DifferentialGeometry.Geometry.Neck
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Topology.ThreeManifold.Surgery
abbrev FiniteCap.SmoothE3 := EuclideanSpace ℝ (Fin 3)
variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {ι M : Type*} [Finite ι] [TopologicalSpace M] [T2Space M] [ChartedSpace H M]
variable [IsManifold I ∞ M] {precision : ι → ℝ} {L : ℝ}
variable (hdim : Module.finrank ℝ E = 3) (hL : 0 < L) (hδ : ∀ i, 0 < precision i)
variable (f : ∀ i : ι, bufferedCylinder (precision i) → M)
variable (hf : ∀ i, _root_.Topology.IsOpenEmbedding (f i))
variable (hdisj : Pairwise (fun i j => Disjoint (range (f i)) (range (f j))))
local notation "SmoothQ" => FiniteCapQuotient hL hδ f (fun i => _root_.Topology.IsEmbedding.injective (_root_.Topology.IsOpenEmbedding.toIsEmbedding (hf i))) hdisj

theorem finiteCapQuotient_isManifold
    (hs : ∀ i, IsLocalDiffeomorph DifferentialGeometry.Topology.Manifold.SphereCylinderModel I ∞ (f i)) :
    let : ChartedSpace FiniteCap.SmoothE3 SmoothQ := finiteCapChartedSpace I hdim hL hδ f hf hdisj
    IsManifold (𝓡 3) ∞ SmoothQ := by
  let : ChartedSpace FiniteCap.SmoothE3 SmoothQ := finiteCapChartedSpace I hdim hL hδ f hf hdisj
  apply isManifold_of_contDiffOn (𝓡 3) ∞ SmoothQ
  intro e e' he he'
  change e ∈ range (finiteCoreThreeChart I hdim hL hδ f hf hdisj) ∪ range (finiteCapOpenChart hL hδ f hf hdisj) at he
  change e' ∈ range (finiteCoreThreeChart I hdim hL hδ f hf hdisj) ∪ range (finiteCapOpenChart hL hδ f hf hdisj) at he'
  simp only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, comp_id, id_comp, preimage_id, range_id, inter_univ]
  rcases he with ⟨p, rfl⟩ | ⟨b, rfl⟩
  · rcases he' with ⟨q, rfl⟩ | ⟨c, rfl⟩
    · exact contDiffOn_finiteCoreThree_transition hdim hL hδ f hf hdisj p q
    · exact contDiffOn_coreThree_to_finiteCap hdim hL hδ f hf hdisj hs c p
  · rcases he' with ⟨q, rfl⟩ | ⟨c, rfl⟩
    · exact contDiffOn_finiteCap_to_coreThree hdim hL hδ f hf hdisj (fun i => (hs i).contMDiff) b q
    · exact contDiffOn_finiteCap_transition hL hδ f hf hdisj b c

omit [IsManifold I ∞ M] in
theorem finiteCapQuotient_boundary_eq_empty :
    let : ChartedSpace FiniteCap.SmoothE3 SmoothQ := finiteCapChartedSpace I hdim hL hδ f hf hdisj
    (𝓡 3).boundary SmoothQ = ∅ := by
  let : ChartedSpace FiniteCap.SmoothE3 SmoothQ := finiteCapChartedSpace I hdim hL hδ f hf hdisj
  exact ModelWithCorners.Boundaryless.boundary_eq_empty

theorem finiteCapQuotient_isManifold_of_immersion
    (hs : ∀ i, ContMDiff DifferentialGeometry.Topology.Manifold.SphereCylinderModel I ∞ (f i))
    (hi : ∀ i x, Injective (mfderiv DifferentialGeometry.Topology.Manifold.SphereCylinderModel I (f i) x)) :
    let : ChartedSpace FiniteCap.SmoothE3 SmoothQ := finiteCapChartedSpace I hdim hL hδ f hf hdisj
    IsManifold (𝓡 3) ∞ SmoothQ :=
  finiteCapQuotient_isManifold hdim hL hδ f hf hdisj (fun i =>
    DifferentialGeometry.Topology.Manifold.isLocalDiffeomorph_of_injective_mfderiv (f i) (hs i) (hi i)
      (by rw [hdim]; simp))
end DifferentialGeometry.Topology.ThreeManifold.Surgery
