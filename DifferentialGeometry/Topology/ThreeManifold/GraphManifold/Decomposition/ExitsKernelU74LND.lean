import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.StageRows74
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.RowsLinkOfStage74
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.RowsLinkOfStage

set_option autoImplicit false

noncomputable section

open Set Function
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.Seifert DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open Manifold
open scoped Manifold ContDiff Topology

universe u v w z

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.FC39P0

structure StageIdentData_LND (X : Type v) (Bs : Type w) where
  qs : X → Bs
  q1 : X → Bs
  q0 : X → Bs
  U₂ : Set X
  hS : X → ℝ
  lvl : ℝ
  slimC3 : Set Bs
  slab : Set Bs
  faces : Set Bs
  K₃ : Set Bs
  D₃ : Set Bs
  C₂ : Set Bs
  C₁ : Set Bs
  eO : Set Bs
  cO : Set Bs

abbrev assembleStagesC_LND {W : CompactCarrier.{u}} (Zr : ZeroDomains W)
    (Cu : CuspCores W (BoundaryTori.empty W)) (sl : SlimStage74 W) (ed : EdgeStage74 W)
    (ci : StageProj74 W 2) : SmoothStageGeometry74 W (BoundaryTori.empty W) where
  zero := Zr
  cusp := Cu
  slim := sl
  edge := ed
  circle := ci

variable {X : Type v} [TopologicalSpace X] {Bs : Type w} [TopologicalSpace Bs]
  {W : CompactCarrier.{u}}

structure StageGeometryKernelU_LND (ψ : X ≃ W.Carrier) (Zr : ZeroDomains W)
    (Cu : CuspCores W (BoundaryTori.empty W)) (d : StageIdentData_LND X Bs) where
  slim : SlimStage74 W
  edge : EdgeStage74 W
  circle : StageProj74 W 2
  ιslim : slim.Base → Bs
  ιedge : edge.Base → Bs
  ιcircle : circle.Base → Bs
  slim_ident : StageIdent_LND74 ψ slim.toStageProj74 d.qs ιslim
  edge_ident : StageIdentU_LND74 ψ edge.toStageProj74 d.q1 ιedge d.U₂
  circle_ident : StageIdent_LND74 ψ circle d.q0 ιcircle
  slim_C₃ : ιslim '' slim.C₃ = d.slimC3
  slim_slab : ιslim '' slim.slabImage = d.slab
  slim_faces : ιslim '' slim.facePoints = d.faces
  edge_height : ∀ x : edge.parent, edge.height x = d.hS (ψ.symm x)
  edge_level : edge.level = d.lvl
  cut : StageCutChoice74 (assembleStagesC_LND Zr Cu slim edge circle)
  cut_K₃ : ιslim '' cut.K₃ = d.K₃
  cut_D₃ : ιslim '' cut.D₃ = d.D₃
  cut_C₂ : ιedge '' cut.C₂ = d.C₂
  cut_C₁ : ιcircle '' cut.C₁ = d.C₁
  cut_edgeOpen : ιedge '' (cut.edgeBaseOpen : Set edge.Base) = d.eO
  cut_circleOpen : ιcircle '' (cut.circleBaseOpen : Set circle.Base) = d.cO
  comp : ActualComponent cut.D₃ ≃ ActualComponent d.D₃
  comp_eq : ∀ c, ιslim '' c.1 = (comp c).1

abbrev StageGeometryKernelU_LND.A {ψ : X ≃ W.Carrier} {Zr : ZeroDomains W}
    {Cu : CuspCores W (BoundaryTori.empty W)} {d : StageIdentData_LND X Bs}
    (P : StageGeometryKernelU_LND ψ Zr Cu d) : SmoothStageGeometry74 W (BoundaryTori.empty W) :=
  assembleStagesC_LND Zr Cu P.slim P.edge P.circle

structure ExitsKernelU_LND {ι : Type z} (ψ : X ≃ W.Carrier) (Zr : ZeroDomains W)
    (Cu : CuspCores W (BoundaryTori.empty W)) (d : StageIdentData_LND X Bs)
    (dom inner outer : ι → Set X) (uv : ι → X → ℝ) (Eset : Set X) where
  zero : ZeroLink_LND74 ψ Zr dom inner outer uv
  stages : StageGeometryKernelU_LND ψ Zr Cu d
  geometry : StageCutGeometry74 stages.A stages.cut
  edgeSet_eq : Eset = d.U₂ ∩ (d.q1 ⁻¹' d.C₂ ∩ {p | d.hS p ≤ d.lvl})

theorem ExitsKernelU_LND.rows_tables {ι : Type z} {ψ : X ≃ W.Carrier} {Zr : ZeroDomains W}
    {Cu : CuspCores W (BoundaryTori.empty W)} {d : StageIdentData_LND X Bs}
    {dom inner outer : ι → Set X} {uv : ι → X → ℝ} {Eset : Set X}
    (E : ExitsKernelU_LND ψ Zr Cu d dom inner outer uv Eset) (hCV : d.C₂ ⊆ d.eO)
    {M₃ : Set X} (hM3 : M₃ = d.q0 ⁻¹' d.C₁) :
    ∃ Rw : FC39RowsV2 W (BoundaryTori.empty W),
      ZeroLink_LND74 ψ Rw.zero dom inner outer uv ∧
      SlimLink_LND74 ψ Rw.slim (fun c : ActualComponent d.D₃ => d.qs ⁻¹' c.1)
        (d.qs ⁻¹' d.D₃) ∧
      EdgeLinkU_LND74 ψ Rw.edge d.q1 d.hS d.lvl d.eO d.C₂ d.U₂ Eset ∧
      CircleLink_LND74 ψ Rw.circle d.q0 d.cO d.C₁ (d.q0 ⁻¹' d.cO) M₃ := by
  obtain ⟨Rw, L⟩ := rows_of_smooth_stage_geometry74 E.stages.A E.stages.cut E.geometry
  refine ⟨Rw, ?_, ?_, ?_, ?_⟩
  · rw [L.zeroSlim.zero_eq]
    exact E.zero
  · exact slimLink_of_stage_LND74 L.zeroSlim E.stages.slim_ident E.stages.cut_D₃
      E.stages.comp E.stages.comp_eq
  · exact edgeLinkU_of_stage_LND74 L.edge E.stages.edge_ident E.stages.edge_height
      E.stages.cut_edgeOpen E.stages.edge_level E.stages.cut_C₂ hCV E.edgeSet_eq
  · exact circleLink_of_stage_LND74 L.circle E.stages.circle_ident E.stages.cut_circleOpen
      E.stages.cut_C₁ hM3

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.FC39P0
