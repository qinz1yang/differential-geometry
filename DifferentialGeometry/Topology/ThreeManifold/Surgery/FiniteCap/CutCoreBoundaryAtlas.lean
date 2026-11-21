module

public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import DifferentialGeometry.Topology.Manifold.HalfClosedInterval
public import DifferentialGeometry.Topology.Manifold.HalfSpaceInteriorChart
public import DifferentialGeometry.Topology.ThreeManifold.Surgery.FiniteCap.CutCoreComponents
public import DifferentialGeometry.Analysis.LinearAlgebra.FinrankFacts

@[expose] public section

set_option autoImplicit false
noncomputable section
open Set Function TopologicalSpace Manifold
open DifferentialGeometry.Geometry.Neck DifferentialGeometry.Topology.Manifold
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Topology.ThreeManifold.Surgery
abbrev CoreE3 := EuclideanSpace ℝ (Fin 3)
abbrev CutCoreBoundaryAtlas.CoreE2 := EuclideanSpace ℝ (Fin 2)
abbrev CutCoreBoundaryAtlas.CoreHalfSpace := ModelProd CutCoreBoundaryAtlas.CoreE2 (EuclideanHalfSpace 1)
abbrev CoreS2 := Metric.sphere (0 : CoreE3) 1
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
variable [TopologicalSpace M] [ChartedSpace H M] [T2Space M]
variable {ι : Type*} [Finite ι] {precision : ι → ℝ}
variable (hdim : Module.finrank ℝ E = 3) (hδ : ∀ i, 0 < precision i)
variable (f : ∀ i : ι, bufferedCylinder (precision i) → M)
variable (hf : ∀ i, _root_.Topology.IsOpenEmbedding (f i))
variable (hdisj : Pairwise (fun i j => Disjoint (range (f i)) (range (f j))))
abbrev CoreCollar (b : ι × Bool) := CoreS2 × Ico (0 : ℝ) (cuttingCollarWidth (precision b.1))

def coreInteriorCoordinateChart (x : coreInteriorDomain f) : OpenPartialHomeomorph (cutCore f) (CutCoreBoundaryAtlas.CoreE2 × ℝ) := by
  let e : H ≃ₜ CutCoreBoundaryAtlas.CoreE2 × ℝ := I.toHomeomorph.trans
    ((LinearEquiv.ofFinrankEq (R := ℝ) E (CutCoreBoundaryAtlas.CoreE2 × ℝ) (by simpa using hdim)).toContinuousLinearEquiv.toHomeomorph)
  exact ((chartAt H x).transHomeomorph e).lift_openEmbedding (isOpenEmbedding_coreInteriorInclusion f)

omit [T2Space M] [Finite ι] in
private theorem coreInteriorCoordinateChart_mem (x : coreInteriorDomain f) :
    coreInteriorInclusion f x ∈ (coreInteriorCoordinateChart I hdim f x).source :=
  ⟨x, mem_chart_source H x, rfl⟩

def cutCoreInteriorHalfChart (x : coreInteriorDomain f) : OpenPartialHomeomorph (cutCore f) CutCoreBoundaryAtlas.CoreHalfSpace :=
  let e := coreInteriorCoordinateChart I hdim f x
  e.trans ((OpenPartialHomeomorph.refl CutCoreBoundaryAtlas.CoreE2).prod
    (halfSpaceInteriorChart ((e (coreInteriorInclusion f x)).2 - 1)))

omit [T2Space M] [Finite ι] in
theorem cutCoreInteriorHalfChart_mem (x : coreInteriorDomain f) :
    coreInteriorInclusion f x ∈ (cutCoreInteriorHalfChart I hdim f x).source := by
  refine ⟨coreInteriorCoordinateChart_mem I hdim f x, ?_⟩
  change True ∧ _
  refine ⟨trivial, ?_⟩
  change (coreInteriorCoordinateChart I hdim f x (coreInteriorInclusion f x)).2 - 1 <
    (coreInteriorCoordinateChart I hdim f x (coreInteriorInclusion f x)).2
  linarith

omit [T2Space M] [Finite ι] in
theorem cutCoreInteriorHalfChart_base_height (x : coreInteriorDomain f) :
    ((cutCoreInteriorHalfChart I hdim f x (coreInteriorInclusion f x)).2).val 0 = 1 := by
  let t := (coreInteriorCoordinateChart I hdim f x (coreInteriorInclusion f x)).2
  change (halfSpaceInteriorChart (t - 1) t).val 0 = 1
  rw [show (halfSpaceInteriorChart (t - 1) t).val 0 = t - (t - 1) from max_eq_left (by linarith)]
  ring

def cutCoreCollarHalfChart (b : ι × Bool) (q : CoreCollar (precision := precision) b) :
    OpenPartialHomeomorph (cutCore f) CutCoreBoundaryAtlas.CoreHalfSpace := by
  let : ChartedSpace (EuclideanHalfSpace 1) (Ico (0 : ℝ) (cuttingCollarWidth (precision b.1))) :=
    halfClosedIntervalChartedSpace (cuttingCollarWidth_pos (hδ b.1))
  exact (chartAt CutCoreBoundaryAtlas.CoreHalfSpace q).lift_openEmbedding (isOpenEmbedding_cuttingCollarMap hδ f hf hdisj b)

omit [T2Space M] [Finite ι] in
theorem cutCoreCollarHalfChart_apply (b : ι × Bool) (q r : CoreCollar (precision := precision) b) :
    let : ChartedSpace (EuclideanHalfSpace 1) (Ico (0 : ℝ) (cuttingCollarWidth (precision b.1))) :=
      halfClosedIntervalChartedSpace (cuttingCollarWidth_pos (hδ b.1))
    cutCoreCollarHalfChart hδ f hf hdisj b q
      (cuttingCollarMap hδ f (fun i => (hf i).injective) hdisj b r) = chartAt CutCoreBoundaryAtlas.CoreHalfSpace q r := by
  let : ChartedSpace (EuclideanHalfSpace 1) (Ico (0 : ℝ) (cuttingCollarWidth (precision b.1))) :=
    halfClosedIntervalChartedSpace (cuttingCollarWidth_pos (hδ b.1))
  dsimp only
  exact OpenPartialHomeomorph.lift_openEmbedding_apply (chartAt CutCoreBoundaryAtlas.CoreHalfSpace q)
    (isOpenEmbedding_cuttingCollarMap hδ f hf hdisj b)

omit [T2Space M] [Finite ι] in
theorem cutCoreCollarHalfChart_mem (b : ι × Bool) (q : CoreCollar (precision := precision) b) :
    cuttingCollarMap hδ f (fun i => (hf i).injective) hdisj b q ∈
      (cutCoreCollarHalfChart hδ f hf hdisj b q).source := by
  let : ChartedSpace (EuclideanHalfSpace 1) (Ico (0 : ℝ) (cuttingCollarWidth (precision b.1))) :=
    halfClosedIntervalChartedSpace (cuttingCollarWidth_pos (hδ b.1))
  exact ⟨q, mem_chart_source CutCoreBoundaryAtlas.CoreHalfSpace q, rfl⟩

omit [T2Space M] [Finite ι] in
theorem cutCoreCollarHalfChart_height (b : ι × Bool) (q r : CoreCollar (precision := precision) b) :
    ((cutCoreCollarHalfChart hδ f hf hdisj b q
      (cuttingCollarMap hδ f (fun i => (hf i).injective) hdisj b r)).2).val 0 = r.2.val := by
  let : ChartedSpace (EuclideanHalfSpace 1) (Ico (0 : ℝ) (cuttingCollarWidth (precision b.1))) :=
    halfClosedIntervalChartedSpace (cuttingCollarWidth_pos (hδ b.1))
  rw [cutCoreCollarHalfChart_apply]
  change (extChartAt (𝓡∂ 1) q.2 r.2) 0 = r.2.val
  rw [halfClosedInterval_extChartAt_apply]
  ring

def cutCoreBoundaryAtlas : Set (OpenPartialHomeomorph (cutCore f) CutCoreBoundaryAtlas.CoreHalfSpace) :=
  range (cutCoreInteriorHalfChart I hdim f) ∪
    range (fun q : Σ b : ι × Bool, CoreCollar (precision := precision) b =>
      cutCoreCollarHalfChart hδ f hf hdisj q.1 q.2)

theorem cutCoreBoundaryAtlas_covers (p : cutCore f) :
    ∃ e ∈ cutCoreBoundaryAtlas I hdim hδ f hf hdisj, p ∈ e.source := by
  by_cases hp : p.val ∈ interior (cutCore f)
  · let x : coreInteriorDomain f := ⟨p.val, hp⟩
    exact ⟨cutCoreInteriorHalfChart I hdim f x, Or.inl ⟨x, rfl⟩,
      cutCoreInteriorHalfChart_mem I hdim f x⟩
  · have hfront : p ∈ range (cuttingSphereAttachment hδ f (fun i => (hf i).injective) hdisj) := by
      rw [range_cuttingSphereAttachment hδ f hf hdisj]
      exact ⟨subset_closure p.property, hp⟩
    obtain ⟨⟨b, y⟩, he⟩ := hfront
    let q : CoreCollar (precision := precision) b :=
      (y, ⟨0, le_rfl, cuttingCollarWidth_pos (hδ b.1)⟩)
    refine ⟨cutCoreCollarHalfChart hδ f hf hdisj b q, Or.inr ⟨⟨b, q⟩, rfl⟩, ?_⟩
    have hq := cutCoreCollarHalfChart_mem hδ f hf hdisj b q
    have hval : cuttingCollarMap hδ f (fun i => (hf i).injective) hdisj b q = p :=
      (cuttingCollarMap_zero hδ f (fun i => (hf i).injective) hdisj b y).trans he
    exact hval ▸ hq

@[instance_reducible] def cutCoreBoundaryChartedSpace : ChartedSpace CutCoreBoundaryAtlas.CoreHalfSpace (cutCore f) where
  atlas := cutCoreBoundaryAtlas I hdim hδ f hf hdisj
  chartAt p := Classical.choose (cutCoreBoundaryAtlas_covers I hdim hδ f hf hdisj p)
  mem_chart_source p := (Classical.choose_spec (cutCoreBoundaryAtlas_covers I hdim hδ f hf hdisj p)).2
  chart_mem_atlas p := (Classical.choose_spec (cutCoreBoundaryAtlas_covers I hdim hδ f hf hdisj p)).1
end DifferentialGeometry.Topology.ThreeManifold.Surgery
