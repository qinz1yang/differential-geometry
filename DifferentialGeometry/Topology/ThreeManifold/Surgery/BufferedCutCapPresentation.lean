module

public import DifferentialGeometry.Topology.ThreeManifold.Surgery.BufferedTubeSystem
public import DifferentialGeometry.Topology.Manifold.ScaledClosedBall
public import DifferentialGeometry.Topology.ThreeManifold.Surgery.FiniteCap.FiniteCapExhaustiveness
public import DifferentialGeometry.Topology.ThreeManifold.Surgery.FiniteCap.FiniteCapDecomposition
public import DifferentialGeometry.Topology.ThreeManifold.LocallyPathConnected

open DifferentialGeometry.Topology.Manifold.Background

@[expose] public section

section BufferedFiniteCapping

set_option autoImplicit false
noncomputable section

open Set Function
open DifferentialGeometry.Geometry.Neck
open DifferentialGeometry.Topology.ThreeManifold.Surgery
open DifferentialGeometry.Topology.Manifold
open scoped Manifold ContDiff

open DifferentialGeometry.Topology.ThreeManifold (TubeSystem)
open DifferentialGeometry.Topology.Homotopy.LoopModel (ThreeSpace Sphere)
open DifferentialGeometry.Topology.Manifold.Background (ThreeModel)

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  {ι : Type} [Fintype ι] {δ : ι → ℝ} {L : ℝ}
  (hL : 0 < L) (hδ : ∀ i, 0 < δ i) (hδ1 : ∀ i, δ i < 1)
  (f : ∀ i : ι, bufferedCylinder (δ i) → M)
  (hf : ∀ i, _root_.Topology.IsOpenEmbedding (f i))
  (hdisj : Pairwise fun i j => Disjoint (range (f i)) (range (f j)))

local notation "T" => TubeSystem.ofBufferedCharts hδ hδ1 f hf hdisj
local notation "Q" => FiniteCapQuotient hL hδ f (fun i => _root_.Topology.IsEmbedding.injective (_root_.Topology.IsOpenEmbedding.toIsEmbedding (hf i))) hdisj


namespace DifferentialGeometry.Topology.ThreeManifold.Surgery

omit [T2Space M] in
def bufferedCutCoreHomeomorph : (T).core ≃ₜ cutCore f :=
  Homeomorph.setCongr (TubeSystem.ofBufferedCharts_core hδ hδ1 f hf hdisj)

omit [T2Space M] in
theorem bufferedCutCoreHomeomorph_boundary (b : ι × Bool) (y : Sphere 2) :
    bufferedCutCoreHomeomorph hδ hδ1 f hf hdisj ((T).coreBoundarySphere b y) =
      cuttingSphereAttachment hδ f (fun i => (hf i).injective) hdisj ⟨b, y⟩ := by
  apply Subtype.ext
  rcases b with ⟨i, side⟩
  cases side <;> rfl

def scaledThreeBallHomeomorph : ThreeBall ≃ₜ {x : ThreeSpace // ‖x‖ ≤ L} :=
  (DifferentialGeometry.Topology.Handle.closedCellBallHomeo 3).symm.trans (closedBallUnitHomeomorph hL).symm

private theorem scaledThreeBallHomeomorph_boundary (y : Sphere 2) :
    scaledThreeBallHomeomorph hL (sphereToThreeBall y) =
      DifferentialGeometry.Topology.Manifold.Attachment.radialCapBoundary hL y := by
  apply Subtype.ext
  rfl

def bufferedFiniteCoreMap : C((T).core, Q) :=
  ⟨fun x => finiteCoreInclusion hL hδ f (fun i => (hf i).injective) hdisj
      (bufferedCutCoreHomeomorph hδ hδ1 f hf hdisj x),
    (isClosedEmbedding_finiteCoreInclusion hL hδ f hf hdisj).continuous.comp
      (bufferedCutCoreHomeomorph hδ hδ1 f hf hdisj).continuous⟩

def bufferedFiniteCapMap (b : ι × Bool) : C(ThreeBall, Q) :=
  ⟨fun x => finiteCapInclusion hL hδ f (fun i => (hf i).injective) hdisj
      ⟨b, scaledThreeBallHomeomorph hL x⟩,
    (isClosedEmbedding_finiteCapInclusion hL hδ f hf hdisj).continuous.comp
      (continuous_sigmaMk.comp (scaledThreeBallHomeomorph hL).continuous)⟩

private theorem range_bufferedFiniteCoreMap :
    range (bufferedFiniteCoreMap hL hδ hδ1 f hf hdisj) =
      range (finiteCoreInclusion hL hδ f (fun i => (hf i).injective) hdisj) :=
  (bufferedCutCoreHomeomorph hδ hδ1 f hf hdisj).surjective.range_comp
    (finiteCoreInclusion hL hδ f (fun i => (hf i).injective) hdisj)

private theorem range_bufferedFiniteCapMap (b : ι × Bool) :
    range (bufferedFiniteCapMap hL hδ f hf hdisj b) =
      range (fun x : {x : ThreeSpace // ‖x‖ ≤ L} =>
        finiteCapInclusion hL hδ f (fun i => (hf i).injective) hdisj ⟨b, x⟩) :=
  (scaledThreeBallHomeomorph hL).surjective.range_comp
    (fun x => finiteCapInclusion hL hδ f (fun i => (hf i).injective) hdisj ⟨b, x⟩)

end DifferentialGeometry.Topology.ThreeManifold.Surgery

namespace DifferentialGeometry.Topology.ThreeManifold.Surgery

def _root_.DifferentialGeometry.Topology.ThreeManifold.Capping.ofBufferedFiniteCaps : Capping T Q where
  coreInclusion := bufferedFiniteCoreMap hL hδ hδ1 f hf hdisj
  coreEmbedding := (isClosedEmbedding_finiteCoreInclusion hL hδ f hf hdisj).isEmbedding.comp
    (bufferedCutCoreHomeomorph hδ hδ1 f hf hdisj).isEmbedding
  cap := bufferedFiniteCapMap hL hδ f hf hdisj
  capEmbedding b :=
    (isClosedEmbedding_finiteCapInclusion hL hδ f hf hdisj).isEmbedding.comp
      (_root_.Topology.IsEmbedding.sigmaMk.comp (scaledThreeBallHomeomorph hL).isEmbedding)
  attaching := fun _ => Homeomorph.refl _
  boundary_eq b y := by
    change ι × Bool at b
    change finiteCapInclusion hL hδ f (fun i => (hf i).injective) hdisj
        ⟨b, scaledThreeBallHomeomorph hL (sphereToThreeBall y)⟩ =
      finiteCoreInclusion hL hδ f (fun i => (hf i).injective) hdisj
        (bufferedCutCoreHomeomorph hδ hδ1 f hf hdisj ((T).coreBoundarySphere b y))
    rw [scaledThreeBallHomeomorph_boundary, bufferedCutCoreHomeomorph_boundary hδ hδ1 f hf hdisj b y]
    exact finiteCapQuotient_coherence hL hδ f (fun i => (hf i).injective) hdisj ⟨b, y⟩
  exhaustive := by
    change range (bufferedFiniteCoreMap hL hδ hδ1 f hf hdisj) ∪
      (⋃ b : ι × Bool, range (bufferedFiniteCapMap hL hδ f hf hdisj b)) = univ
    rw [range_bufferedFiniteCoreMap]
    simp_rw [range_bufferedFiniteCapMap]
    have h := finiteCapQuotient_cover hL hδ f (fun i => (hf i).injective) hdisj
    rw [union_comm] at h
    convert h using 2
    ext q
    simp only [mem_iUnion, mem_range]
    constructor
    · rintro ⟨b, x, rfl⟩
      exact ⟨⟨b, x⟩, rfl⟩
    · rintro ⟨⟨b, x⟩, rfl⟩
      exact ⟨b, x, rfl⟩
  core_cap_intersection b := by
    rw [range_bufferedFiniteCoreMap hL hδ hδ1 f hf hdisj, range_bufferedFiniteCapMap hL hδ f hf hdisj b,
      finiteCap_core_inter_ball hL hδ f hf hdisj b]
    congr 1
    funext y
    exact congrArg (finiteCoreInclusion hL hδ f (fun i => (hf i).injective) hdisj)
      (bufferedCutCoreHomeomorph_boundary hδ hδ1 f hf hdisj b y).symm
  cap_disjoint := by
    intro b c hbc
    change ι × Bool at b c
    rw [range_bufferedFiniteCapMap hL hδ f hf hdisj b, range_bufferedFiniteCapMap hL hδ f hf hdisj c]
    exact finiteCap_ball_images_disjoint hL hδ f hf hdisj hbc

theorem _root_.DifferentialGeometry.Topology.ThreeManifold.Capping.ofBufferedFiniteCaps_coreInclusion (x : (T).core) :
    (Capping.ofBufferedFiniteCaps hL hδ hδ1 f hf hdisj).coreInclusion x =
      finiteCoreInclusion hL hδ f (fun i => (hf i).injective) hdisj
        (bufferedCutCoreHomeomorph hδ hδ1 f hf hdisj x) := rfl

theorem _root_.DifferentialGeometry.Topology.ThreeManifold.Capping.ofBufferedFiniteCaps_cap (b : ι × Bool) (x : ThreeBall) :
    (Capping.ofBufferedFiniteCaps hL hδ hδ1 f hf hdisj).cap b x =
      finiteCapInclusion hL hδ f (fun i => (hf i).injective) hdisj
        ⟨b, ⟨L • (x : ThreeSpace), by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos hL]
          have hx : ‖(x : ThreeSpace)‖ ≤ 1 := mem_closedBall_zero_iff.mp x.property
          nlinarith⟩⟩ := rfl

end DifferentialGeometry.Topology.ThreeManifold.Surgery
end
end BufferedFiniteCapping


set_option autoImplicit false
noncomputable section

open Set Function
open DifferentialGeometry.Geometry.Neck
open DifferentialGeometry.Topology.ThreeManifold.Surgery
open scoped Manifold ContDiff

namespace DifferentialGeometry.Topology.ThreeManifold.Surgery

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace M]
  {ι : Type} [Fintype ι] {δ : ι → ℝ} {L : ℝ}
  (hL : 0 < L) (hδ : ∀ i, 0 < δ i) (hδ1 : ∀ i, δ i < 1)
  (f : ∀ i : ι, bufferedCylinder (δ i) → M)
  (hf : ∀ i, _root_.Topology.IsOpenEmbedding (f i))
  (hdisj : Pairwise fun i j => Disjoint (range (f i)) (range (f j)))
  (R : Set (ConnectedComponents (cutCore f)))

local notation "Q" => FiniteCapQuotient hL hδ f
  (fun i => _root_.Topology.IsEmbedding.injective (_root_.Topology.IsOpenEmbedding.toIsEmbedding (hf i))) hdisj
open scoped LocallyPathConnectedSpace
local notation "Ret" => finiteCapRetained hL hδ f hf hdisj R
local notation "Disc" => finiteCapDiscarded hL hδ f hf hdisj R
local notation "T" => TubeSystem.ofBufferedCharts hδ hδ1 f hf hdisj

noncomputable def _root_.DifferentialGeometry.Topology.ThreeManifold.CutCapTopology.ofBufferedFiniteCaps
    (hnontrivial : Nonempty ι ∨ Nonempty (DifferentialGeometry.Topology.ThreeManifold.Surgery.retainedCore f Rᶜ)) :
    CutCapTopology M Ret Disc Q where
  tubes := T
  capping := Capping.ofBufferedFiniteCaps hL hδ hδ1 f hf hdisj
  presentation := by
    letI : ChartedSpace (EuclideanSpace ℝ (Fin 3)) Q := finiteCapChartedSpace ThreeModel (by simp) hL hδ f hf hdisj
    exact (finiteCapSelectedDiffeomorph ThreeModel (by simp) hL hδ f hf hdisj R).symm.toHomeomorph
  nontrivial := hnontrivial.imp id ((finiteCapRetained_nonempty_iff_core hL hδ f hf hdisj Rᶜ).mpr)

theorem _root_.DifferentialGeometry.Topology.ThreeManifold.CutCapTopology.ofBufferedFiniteCaps_tubes
    (hnontrivial : Nonempty ι ∨ Nonempty (DifferentialGeometry.Topology.ThreeManifold.Surgery.retainedCore f Rᶜ)) :
    (CutCapTopology.ofBufferedFiniteCaps hL hδ hδ1 f hf hdisj R hnontrivial).tubes = T := rfl

theorem _root_.DifferentialGeometry.Topology.ThreeManifold.CutCapTopology.ofBufferedFiniteCaps_presentation
    (hnontrivial : Nonempty ι ∨ Nonempty (DifferentialGeometry.Topology.ThreeManifold.Surgery.retainedCore f Rᶜ)) :
    letI : ChartedSpace (EuclideanSpace ℝ (Fin 3)) Q := finiteCapChartedSpace ThreeModel (by simp) hL hδ f hf hdisj
    (CutCapTopology.ofBufferedFiniteCaps hL hδ hδ1 f hf hdisj R hnontrivial).presentation =
      (finiteCapSelectedDiffeomorph ThreeModel (by simp) hL hδ f hf hdisj R).symm.toHomeomorph := rfl

theorem _root_.DifferentialGeometry.Topology.ThreeManifold.CutCapTopology.ofBufferedFiniteCaps_retainedCore
    (hnontrivial : Nonempty ι ∨ Nonempty (DifferentialGeometry.Topology.ThreeManifold.Surgery.retainedCore f Rᶜ)) :
    (CutCapTopology.ofBufferedFiniteCaps hL hδ hδ1 f hf hdisj R hnontrivial).retainedCore =
      (bufferedCutCoreHomeomorph hδ hδ1 f hf hdisj) ⁻¹' DifferentialGeometry.Topology.ThreeManifold.Surgery.retainedCore f R := by
  let : ChartedSpace (EuclideanSpace ℝ (Fin 3)) Q := finiteCapChartedSpace ThreeModel (by simp) hL hδ f hf hdisj
  ext x
  change (∃ q : Ret,
      (finiteCapSelectedDiffeomorph ThreeModel (by simp) hL hδ f hf hdisj R).symm
        (finiteCoreInclusion hL hδ f (fun i => (hf i).injective) hdisj
          (bufferedCutCoreHomeomorph hδ hδ1 f hf hdisj x)) = Sum.inl q) ↔
    bufferedCutCoreHomeomorph hδ hδ1 f hf hdisj x ∈ DifferentialGeometry.Topology.ThreeManifold.Surgery.retainedCore f R
  constructor
  · rintro ⟨q, hq⟩
    have hh := congrArg (finiteCapSelectedDiffeomorph ThreeModel (by simp) hL hδ f hf hdisj R) hq
    rw [Diffeomorph.apply_symm_apply, finiteCapSelectedDiffeomorph_inl] at hh
    have hm : finiteCoreInclusion hL hδ f (fun i => (hf i).injective) hdisj
        (bufferedCutCoreHomeomorph hδ hδ1 f hf hdisj x) ∈ Ret := hh ▸ q.property
    exact hm
  · intro hx
    exact ⟨⟨_, hx⟩, finiteCapSelectedDiffeomorph_symm_retained ThreeModel (by simp)
      hL hδ f hf hdisj R
      (finiteCoreInclusion hL hδ f (fun i => (hf i).injective) hdisj
        (bufferedCutCoreHomeomorph hδ hδ1 f hf hdisj x)) hx⟩

theorem _root_.DifferentialGeometry.Topology.ThreeManifold.CutCapTopology.ofBufferedFiniteCaps_retainedBoundary_iff
    (hnontrivial : Nonempty ι ∨ Nonempty (DifferentialGeometry.Topology.ThreeManifold.Surgery.retainedCore f Rᶜ))
    (b : ι × Bool) :
    (∀ y : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2, (TubeSystem.ofBufferedCharts hδ hδ1 f hf hdisj).coreBoundarySphere b y ∈
      (CutCapTopology.ofBufferedFiniteCaps hL hδ hδ1 f hf hdisj R hnontrivial).retainedCore) ↔
      cuttingSphereComponent hδ f hf hdisj b ∈ R := by
  constructor
  · intro hb
    have hh := hb spherePoint
    rw [CutCapTopology.ofBufferedFiniteCaps_retainedCore] at hh
    change bufferedCutCoreHomeomorph hδ hδ1 f hf hdisj
      ((TubeSystem.ofBufferedCharts hδ hδ1 f hf hdisj).coreBoundarySphere b spherePoint) ∈
      DifferentialGeometry.Topology.ThreeManifold.Surgery.retainedCore f R at hh
    erw [bufferedCutCoreHomeomorph_boundary hδ hδ1 f hf hdisj b spherePoint] at hh
    exact (cuttingSphere_mem_retainedCore_iff hδ f hf hdisj R b spherePoint).mp hh
  · intro hb y
    rw [CutCapTopology.ofBufferedFiniteCaps_retainedCore]
    change bufferedCutCoreHomeomorph hδ hδ1 f hf hdisj
      ((TubeSystem.ofBufferedCharts hδ hδ1 f hf hdisj).coreBoundarySphere b y) ∈
      DifferentialGeometry.Topology.ThreeManifold.Surgery.retainedCore f R
    erw [bufferedCutCoreHomeomorph_boundary hδ hδ1 f hf hdisj b y]
    exact (cuttingSphere_mem_retainedCore_iff hδ f hf hdisj R b y).mpr hb

end DifferentialGeometry.Topology.ThreeManifold.Surgery
