module

public import DifferentialGeometry.Topology.Manifold.CylinderCollar.Coordinates
public import DifferentialGeometry.Topology.ThreeManifold.Surgery.FiniteCap.CutCoreInteriorCollar
public import DifferentialGeometry.Topology.ThreeManifold.Surgery.FiniteCap.CuttingAnnulusCoordinates
public import DifferentialGeometry.Topology.ThreeManifold.Surgery.FiniteCap.FiniteCapAtlas
public import DifferentialGeometry.Analysis.LinearAlgebra.FinrankFacts

@[expose] public section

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
