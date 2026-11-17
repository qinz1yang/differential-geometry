module

public import DifferentialGeometry.Topology.Manifold.SmoothLiftedCharts
public import DifferentialGeometry.Topology.ThreeManifold.Surgery.FiniteCap.CoreAmbientCoordinates
public import DifferentialGeometry.Topology.ThreeManifold.Surgery.FiniteCap.CutCoreSmoothManifold
public import Mathlib.Algebra.Order.PUnit
import all DifferentialGeometry.Topology.ThreeManifold.Surgery.FiniteCap.CutCoreBoundaryAtlas
public import DifferentialGeometry.Analysis.LinearAlgebra.FinrankFacts

@[expose] public section

set_option autoImplicit false
noncomputable section
open Set Function TopologicalSpace Manifold IsManifold
open DifferentialGeometry.Geometry.Neck DifferentialGeometry.Geometry.Metric DifferentialGeometry.Topology.Manifold
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Topology.ThreeManifold.Surgery
abbrev ImmCollarE3 := EuclideanSpace ℝ (Fin 3)
abbrev ImmCollarE2 := EuclideanSpace ℝ (Fin 2)
abbrev ImmCollarS2 := Metric.sphere (0 : ImmCollarE3) 1
abbrev ImmersionCollarBoundaryModel := (𝓡 2).prod (𝓡∂ 1)
abbrev ImmersionCollarModel := (𝓡 2).prod 𝓘(ℝ)
abbrev ImmersionCollarHalfSpace := ModelProd ImmCollarE2 (EuclideanHalfSpace 1)
private abbrev ImmCollarH := ModelProd ImmCollarE2 ℝ
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
variable [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
variable {ι : Type*} [Finite ι] {precision : ι → ℝ}
variable (hdim : Module.finrank ℝ E = 3) (hδ : ∀ i, 0 < precision i)
variable (f : ∀ i : ι, bufferedCylinder (precision i) → M)
variable (hf : ∀ i, _root_.Topology.IsOpenEmbedding (f i))
variable (hdisj : Pairwise (fun i j => Disjoint (range (f i)) (range (f j))))
variable (hs : ∀ i, IsLocalDiffeomorph ImmersionCollarModel I ∞ (f i))

include hs in
theorem cutCore_ambientInclusion_isImmersionAt_collar (b : ι × Bool)
    (q : ImmCollarS2 × Ico (0 : ℝ) (cuttingCollarWidth (precision b.1))) :
    let : ChartedSpace ImmersionCollarHalfSpace (cutCore f) := cutCoreBoundaryChartedSpace I hdim hδ f hf hdisj
    IsImmersionAtOfComplement Unit ImmersionCollarBoundaryModel I ∞ (Subtype.val : cutCore f → M)
      (cuttingCollarMap hδ f (fun i => (hf i).injective) hdisj b q) := by
  let : Nonempty H := ⟨I.symm 0⟩
  let : ChartedSpace (EuclideanHalfSpace 1) (Ico (0 : ℝ) (cuttingCollarWidth (precision b.1))) :=
    halfClosedIntervalChartedSpace (cuttingCollarWidth_pos (hδ b.1))
  let : IsManifold (𝓡∂ 1) ∞ (Ico (0 : ℝ) (cuttingCollarWidth (precision b.1))) :=
    halfClosedInterval_isManifold (cuttingCollarWidth_pos (hδ b.1))
  let : ChartedSpace ImmersionCollarHalfSpace (cutCore f) := cutCoreBoundaryChartedSpace I hdim hδ f hf hdisj
  let : IsManifold ImmersionCollarBoundaryModel ∞ (cutCore f) := cutCore_isManifold I hdim hδ f hf hdisj hs
  let κ := cuttingCollarMap hδ f (fun i => (hf i).injective) hdisj b
  let qb := cuttingCollarCylinderMap (hδ b.1) b.2 q
  let ψ := coreAmbientNormalizingHomeomorph I hdim (-1) (Topology.boolSign b.2) (cuttingSign_sq b.2)
  let e := (chartAt ImmCollarH qb).transHomeomorph ψ
  let d := e.lift_openEmbedding (hf b.1)
  let c := cutCoreCollarHalfChart hδ f hf hdisj b q
  have he : ContMDiffOn ImmersionCollarModel I ∞ e e.source :=
    (coreAmbientNormalizingHomeomorph_contMDiff I hdim (-1) (Topology.boolSign b.2) (cuttingSign_sq b.2)).comp_contMDiffOn
      (contMDiffOn_chart (I := ImmersionCollarModel) (n := ∞) (x := qb))
  have he' : ContMDiffOn I ImmersionCollarModel ∞ e.symm e.target :=
    (contMDiffOn_chart_symm (I := ImmersionCollarModel) (n := ∞) (x := qb)).comp
      (coreAmbientNormalizingHomeomorph_symm_contMDiff I hdim (-1) (Topology.boolSign b.2) (cuttingSign_sq b.2)).contMDiffOn
      (fun _ hz => hz)
  have hd : d ∈ maximalAtlas I ∞ M :=
    d.mem_maximalAtlas_of_contMDiffOn
      (contMDiffOn_lift_openEmbedding ImmersionCollarModel I I (f b.1) (hf b.1) (hs b.1) e he)
      (contMDiffOn_lift_openEmbedding_symm ImmersionCollarModel I I (f b.1) (hf b.1) (hs b.1).contMDiff e he')
  have hc : c ∈ maximalAtlas ImmersionCollarBoundaryModel ∞ (cutCore f) := subset_maximalAtlas (Or.inr ⟨⟨b, q⟩, rfl⟩)
  let L := (ContinuousLinearEquiv.prodUnique ℝ (ImmCollarE2 × EuclideanSpace ℝ (Fin 1)) Unit).trans
    (coreBoundaryAmbientLinearEquiv hdim)
  apply IsImmersionAtOfComplement.mk_of_continuousAt continuous_subtype_val.continuousAt L c d
    (cutCoreCollarHalfChart_mem hδ f hf hdisj b q) ⟨qb, mem_chart_source ImmCollarH qb, rfl⟩ hc hd
  intro z hz
  let r := (chartAt ImmersionCollarHalfSpace q).symm (ImmersionCollarBoundaryModel.symm z)
  have hright : chartAt ImmersionCollarHalfSpace q r = ImmersionCollarBoundaryModel.symm z :=
    (chartAt ImmersionCollarHalfSpace q).right_inv hz.2
  have hfirst : (chartAt (EuclideanSpace ℝ (Fin 2)) q.1 r.1) = (ImmersionCollarBoundaryModel.symm z).1 :=
    congrArg (fun v : ImmersionCollarHalfSpace => v.1) hright
  have hheight : r.2.val = (ImmersionCollarBoundaryModel.symm z).2.val 0 := by
    have hh := congrArg (fun v : ImmersionCollarHalfSpace => v.2.val 0) hright
    change (extChartAt (𝓡∂ 1) q.2 r.2) 0 = (ImmersionCollarBoundaryModel.symm z).2.val 0 at hh
    rw [halfClosedInterval_extChartAt_apply] at hh
    simpa only [sub_zero] using hh
  change I (d ((c.extend ImmersionCollarBoundaryModel).symm z).val) = L (z, 0)
  change I (d (f b.1 (cuttingCollarCylinderMap (hδ b.1) b.2 r))) = L (z, 0)
  dsimp only [d]
  rw [OpenPartialHomeomorph.lift_openEmbedding_apply]
  change I (ψ (chartAt ImmCollarH qb (cuttingCollarCylinderMap (hδ b.1) b.2 r))) = L (z, 0)
  rw [coreAmbientNormalizingHomeomorph_extend]
  change (coreAmbientLinearEquiv hdim).symm
    (chartAt (EuclideanSpace ℝ (Fin 2)) q.1 r.1,
      -1 + Topology.boolSign b.2 * (Topology.boolSign b.2 + Topology.boolSign b.2 * r.2.val)) = L (z, 0)
  have hsigned : -1 + Topology.boolSign b.2 * (Topology.boolSign b.2 + Topology.boolSign b.2 * r.2.val) = r.2.val := by
    calc
      _ = -1 + (Topology.boolSign b.2) ^ 2 * (1 + r.2.val) := by ring
      _ = r.2.val := by rw [cuttingSign_sq]; ring
  rw [hsigned, hfirst, hheight]
  have hzcoords : ((ImmersionCollarBoundaryModel.symm z).1, (ImmersionCollarBoundaryModel.symm z).2.val 0) =
      (z.1, z.2 0) :=
    congrArg (fun v : ImmCollarE2 × EuclideanSpace ℝ (Fin 1) => (v.1, v.2 0))
      (ImmersionCollarBoundaryModel.right_inv (by rw [← ImmersionCollarBoundaryModel.target_eq]; exact hz.1))
  rw [hzcoords]
  rfl
end DifferentialGeometry.Topology.ThreeManifold.Surgery
