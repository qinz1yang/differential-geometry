module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.RowsLinkOfStage
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.SingletonRows
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.ConfigurationRowsLinks
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.SlimLoopConfiguration
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.DecompositionRows
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.RowsLinkOfStageGlobal
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.SlimOnlyCutGeometry

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open Manifold
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

def slimLoopQ (x : slimWc.Carrier) : Circle := slimLoopProjectionOnUniv ⟨x, trivial⟩

theorem slimLoop_slimLink :
    SlimLink (Equiv.refl slimWc.Carrier)
      (rowsOfDecompositionGeometry slimLoopDecompositionGeometry slimLoopCutChoice
        slimLoopCutGeometry).slim
      (fun c : Component slimLoopCutChoice.D₃ => slimLoopQ ⁻¹' c.1)
      (slimLoopQ ⁻¹' slimLoopCutChoice.D₃) := by
  have hid : StageIdent (Equiv.refl slimWc.Carrier)
      slimLoopDecompositionGeometry.slim.toSmoothSubmersion slimLoopQ
      (id : slimLoopDecompositionGeometry.slim.Base → Circle) :=
    ⟨Topology.IsEmbedding.id, fun x => rfl, fun p _ => trivial⟩
  exact slimLink_of_stage
    (rowsOfDecompositionGeometry_link slimLoopDecompositionGeometry slimLoopCutChoice
      slimLoopCutGeometry).zeroSlim hid (D₃c := slimLoopCutChoice.D₃) (image_id _)
    (Equiv.refl _) (fun c => image_id _)

theorem isEmpty_actualComponent_empty {Y : Type*} [TopologicalSpace Y] :
    IsEmpty (Component (∅ : Set Y)) :=
  ⟨fun K => by
    obtain ⟨x, hx, -⟩ := K.2
    exact hx⟩

def sphereExitsData : StageIdentData zeroW.Carrier PUnit.{1} where
  qs := fun _ => PUnit.unit
  q1 := fun _ => PUnit.unit
  q0 := fun _ => PUnit.unit
  U₂ := ∅
  hS := fun _ => 0
  lvl := 0
  slimC3 := ∅
  slab := ∅
  faces := ∅
  K₃ := ∅
  D₃ := ∅
  C₂ := ∅
  C₁ := ∅
  eO := ∅
  cO := ∅

def sphereStageKernel : StageGeometryKernelU (Equiv.refl zeroW.Carrier) zeroDomains
    zeroCusps sphereExitsData where
  slim := SlimSubmersion.empty zeroW
  edge := EdgeHeightSubmersion.empty zeroW
  circle := SmoothSubmersion.empty zeroW 2
  ιslim := fun b => PEmpty.elim b
  ιedge := fun b => PEmpty.elim b
  ιcircle := fun b => PEmpty.elim b
  slim_ident :=
    letI : IsEmpty (SlimSubmersion.empty zeroW).toSmoothSubmersion.Base :=
      PEmpty.instIsEmpty
    stageIdent_of_isEmpty _ _ _ _
  edge_ident := ⟨Topology.IsEmbedding.of_subsingleton _,
    fun x => (TopologicalSpace.Opens.mem_bot.mp x.2).elim, by
      change ((⊥ : TopologicalSpace.Opens zeroW.Carrier) : Set zeroW.Carrier) = _
      simp [sphereExitsData]⟩
  circle_ident := stageIdent_of_isEmpty _ _ _ _
  slim_C₃ := image_empty _
  slim_slab := image_empty _
  slim_faces := image_empty _
  edge_height := fun x => (TopologicalSpace.Opens.mem_bot.mp x.2).elim
  edge_level := rfl
  cut := sphereCutChoice
  cut_K₃ := image_empty _
  cut_D₃ := image_empty _
  cut_C₂ := image_empty _
  cut_C₁ := image_empty _
  cut_edgeOpen := image_empty _
  cut_circleOpen := image_empty _
  comp := @Equiv.equivOfIsEmpty _ _ isEmpty_actualComponent_empty
    isEmpty_actualComponent_empty
  comp_eq := fun c => (isEmpty_actualComponent_empty.false c).elim

theorem sphere_exitsKernel :
    ∃ (ι : Type) (dom inner outer : ι → Set zeroW.Carrier) (uv : ι → zeroW.Carrier → ℝ),
      Nonempty (ExitsKernelU (Equiv.refl zeroW.Carrier) zeroDomains zeroCusps
        sphereExitsData dom inner outer uv ∅) := by
  obtain ⟨ι, dom, inner, outer, uv, hz⟩ := zeroLink_configuration false
  exact ⟨ι, dom, inner, outer, uv, ⟨{
    zero := hz
    stages := sphereStageKernel
    geometry := sphereCutGeometry
    edgeSet_eq := by simp [sphereExitsData] }⟩⟩

theorem sphere_exitsKernel_tables :
    ∃ (ι : Type) (dom inner outer : ι → Set zeroW.Carrier) (uv : ι → zeroW.Carrier → ℝ)
      (Rw : Rows zeroW (Geometrization.GraphPresentation.BoundaryTori.empty zeroW)),
      ZeroLink (Equiv.refl zeroW.Carrier) Rw.zero dom inner outer uv ∧
      SlimLink (Equiv.refl zeroW.Carrier) Rw.slim
        (fun c : Component sphereExitsData.D₃ => sphereExitsData.qs ⁻¹' c.1)
        (sphereExitsData.qs ⁻¹' sphereExitsData.D₃) ∧
      EdgeLinkU (Equiv.refl zeroW.Carrier) Rw.edge sphereExitsData.q1
        sphereExitsData.hS sphereExitsData.lvl sphereExitsData.eO
        sphereExitsData.C₂ sphereExitsData.U₂ ∅ ∧
      CircleLink (Equiv.refl zeroW.Carrier) Rw.circle sphereExitsData.q0
        sphereExitsData.cO sphereExitsData.C₁
        (sphereExitsData.q0 ⁻¹' sphereExitsData.cO) ∅ := by
  obtain ⟨ι, dom, inner, outer, uv, ⟨E⟩⟩ := sphere_exitsKernel
  obtain ⟨Rw, h⟩ := E.rows_tables (subset_refl _) (M₃ := ∅)
    (by simp [sphereExitsData])
  exact ⟨ι, dom, inner, outer, uv, Rw, h⟩

def slimLoopExitsData : StageIdentData slimWc.Carrier Circle where
  qs := slimLoopQ
  q1 := fun _ => 1
  q0 := fun _ => 1
  U₂ := ∅
  hS := fun _ => 0
  lvl := 0
  slimC3 := univ
  slab := ∅
  faces := ∅
  K₃ := univ
  D₃ := univ
  C₂ := ∅
  C₁ := ∅
  eO := ∅
  cO := ∅

def slimLoopStageKernel : StageGeometryKernelU (Equiv.refl slimWc.Carrier) slimZero
    slimCusps slimLoopExitsData where
  slim := slimLoopSubmersion
  edge := EdgeHeightSubmersion.empty slimWc
  circle := SmoothSubmersion.empty slimWc 2
  ιslim := id
  ιedge := fun b => PEmpty.elim b
  ιcircle := fun b => PEmpty.elim b
  slim_ident := ⟨Topology.IsEmbedding.id, fun _ => rfl, fun _ _ => trivial⟩
  edge_ident := ⟨Topology.IsEmbedding.of_subsingleton _,
    fun x => (TopologicalSpace.Opens.mem_bot.mp x.2).elim,
    TopologicalSpace.Opens.coe_bot.trans (image_empty _).symm⟩
  circle_ident := stageIdent_of_isEmpty _ _ _ _
  slim_C₃ := image_id _
  slim_slab := image_empty _
  slim_faces := image_empty _
  edge_height := fun x => (TopologicalSpace.Opens.mem_bot.mp x.2).elim
  edge_level := rfl
  cut := slimLoopCutChoice
  cut_K₃ := image_id _
  cut_D₃ := image_id _
  cut_C₂ := image_empty _
  cut_C₁ := image_empty _
  cut_edgeOpen := image_empty _
  cut_circleOpen := image_empty _
  comp := Equiv.refl _
  comp_eq := fun _ => image_id _

theorem slimLoop_exitsKernel :
    ∃ (ι : Type) (dom inner outer : ι → Set slimWc.Carrier) (uv : ι → slimWc.Carrier → ℝ),
      Nonempty (ExitsKernelU (Equiv.refl slimWc.Carrier) slimZero slimCusps
        slimLoopExitsData dom inner outer uv ∅) := by
  obtain ⟨ι, dom, inner, outer, uv, hz⟩ := zeroLink_configuration true
  exact ⟨ι, dom, inner, outer, uv, ⟨{
    zero := hz
    stages := slimLoopStageKernel
    geometry := slimLoopCutGeometry
    edgeSet_eq := (empty_inter _).symm }⟩⟩

theorem slimLoop_exitsKernel_tables :
    ∃ (ι : Type) (dom inner outer : ι → Set slimWc.Carrier) (uv : ι → slimWc.Carrier → ℝ)
      (Rw : Rows slimWc (Geometrization.GraphPresentation.BoundaryTori.empty slimWc)),
      ZeroLink (Equiv.refl slimWc.Carrier) Rw.zero dom inner outer uv ∧
      SlimLink (Equiv.refl slimWc.Carrier) Rw.slim
        (fun c : Component slimLoopExitsData.D₃ => slimLoopExitsData.qs ⁻¹' c.1)
        (slimLoopExitsData.qs ⁻¹' slimLoopExitsData.D₃) ∧
      EdgeLinkU (Equiv.refl slimWc.Carrier) Rw.edge slimLoopExitsData.q1
        slimLoopExitsData.hS slimLoopExitsData.lvl slimLoopExitsData.eO
        slimLoopExitsData.C₂ slimLoopExitsData.U₂ ∅ ∧
      CircleLink (Equiv.refl slimWc.Carrier) Rw.circle slimLoopExitsData.q0
        slimLoopExitsData.cO slimLoopExitsData.C₁
        (slimLoopExitsData.q0 ⁻¹' slimLoopExitsData.cO) ∅ := by
  obtain ⟨ι, dom, inner, outer, uv, ⟨E⟩⟩ := slimLoop_exitsKernel
  obtain ⟨Rw, h⟩ := E.rows_tables (subset_refl _) (M₃ := ∅) preimage_empty.symm
  exact ⟨ι, dom, inner, outer, uv, Rw, h⟩

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition
