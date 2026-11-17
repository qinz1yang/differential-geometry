module

public import DifferentialGeometry.Topology.ThreeManifold.Surgery.FiniteCap.CoreInteriorCoordinates
public import DifferentialGeometry.Topology.ThreeManifold.Surgery.FiniteCap.CutCoreInteriorCollar
public import DifferentialGeometry.Topology.ThreeManifold.Surgery.FiniteCap.CutCorePositiveCollar
import all DifferentialGeometry.Topology.ThreeManifold.Surgery.FiniteCap.CoreInteriorCoordinates
import all DifferentialGeometry.Topology.ThreeManifold.Surgery.FiniteCap.CutCoreBoundaryAtlas
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Analysis.Normed.Group.Constructions
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Data.FunLike.Basic
import all Mathlib.Data.FunLike.Equiv
import all Mathlib.Data.Set.BooleanAlgebra
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
import all Mathlib.Order.Notation
import all Mathlib.Topology.Neighborhoods
public import DifferentialGeometry.Analysis.LinearAlgebra.FinrankFacts

@[expose] public section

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
