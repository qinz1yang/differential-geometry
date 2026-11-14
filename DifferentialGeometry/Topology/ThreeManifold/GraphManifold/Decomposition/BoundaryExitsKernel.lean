module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.DecompositionRows
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.RowsLinkOfStageSource
public import DifferentialGeometry.Topology.RelativeInterior

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.Seifert DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open Manifold
open scoped Manifold ContDiff Topology

universe u w z

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

structure BoundaryExitsData (W : CompactCarrier.{u}) (Bs : Type w) (n : ℕ) (ι : Type z) where
  q0 : W.Carrier → Bs
  q1 : W.Carrier → Bs
  q2 : W.Carrier → Bs
  src0 : Set W.Carrier
  src1 : Set W.Carrier
  src2 : Set W.Carrier
  eParent : Set W.Carrier
  base0 : Set Bs
  base1 : Set Bs
  height : W.Carrier → ℝ
  lvl : ℝ
  Dset : Set Bs
  slimPiece : Set W.Carrier
  edgePiece : Set W.Carrier
  remainder : Set W.Carrier
  M₁ : Set W.Carrier
  M₂ : Set W.Carrier
  zdom : ι → Set W.Carrier
  zdef : ι → W.Carrier → ℝ
  cuspCore : Fin n → Set W.Carrier
  cuspFront : Fin n → Set W.Carrier
  cuspFn : Fin n → W.Carrier → ℝ

abbrev assembleBoundaryStagesC {W : CompactCarrier.{u}} {n : ℕ} {Et : BoundaryTori W n}
    (zero : ZeroDomains W) (cusp : CuspCores W Et) (sl : SlimSubmersion W) (ed : EdgeHeightSubmersion W)
    (ci : SmoothSubmersion W 2) : SmoothDecompositionGeometry W Et where
  zero := zero
  cusp := cusp
  slim := sl
  edge := ed
  circle := ci

variable {W : CompactCarrier.{u}} {Bs : Type w} [TopologicalSpace Bs] {n : ℕ} {ι : Type z}

structure BoundaryExitsKernel (d : BoundaryExitsData W Bs n ι)
    (labels : Fin n → Set W.Carrier) where
  Et : BoundaryTori W n
  labels_eq : ∀ i, range (Et.torusMap i) = labels i
  zero : ZeroDomains W
  zero_link : ∃ σ : Fin zero.count ≃ ι, ∀ k,
    range (zero.piece k).map = d.zdom (σ k) ∧ zero.ratio k = d.zdef (σ k)
  cusp : CuspCores W Et
  cusp_link : ∀ i, range (cusp.piece i).map = d.cuspCore i ∧
    (range fun t => (cusp.piece i).map (cusp.product i (t, iccEnd true))) = d.cuspFront i ∧
    ∀ x ∈ cusp.near i, cusp.cuspFn i x = d.cuspFn i x
  slim : SlimSubmersion W
  edge : EdgeHeightSubmersion W
  circle : SmoothSubmersion W 2
  ιslim : slim.Base → Bs
  ιedge : edge.Base → Bs
  ιcircle : circle.Base → Bs
  slim_ident : StageIdentSrc slim.toSmoothSubmersion d.q2 ιslim d.src2
  edge_ident : StageIdentSrc edge.toSmoothSubmersion d.q1 ιedge d.eParent
  circle_ident : StageIdentSrc circle d.q0 ιcircle d.src0
  edge_range : range ιedge ⊆ d.base1
  circle_range : range ιcircle ⊆ d.base0
  edge_height : ∀ x : edge.parent, edge.height x = d.height x
  edge_level : edge.level = d.lvl
  cut : CutChoice (assembleBoundaryStagesC zero cusp slim edge circle)
  cut_D₃ : ιslim '' cut.D₃ = d.Dset
  cut_C₂ : ιedge '' cut.C₂ = d.q1 '' d.edgePiece
  cut_C₁ : ιcircle '' cut.C₁ = d.q0 '' d.remainder
  comp : Component cut.D₃ ≃ Component d.Dset
  comp_eq : ∀ c, ιslim '' c.1 = (comp c).1
  edgePiece_eq : d.edgePiece = d.eParent ∩ d.q1 ⁻¹' (ιedge '' cut.C₂) ∩
    {p | d.height p ≤ d.lvl}
  geometry : CutGeometry (assembleBoundaryStagesC zero cusp slim edge circle) cut
  src1_eq : d.src1 = d.eParent ∩ {p | d.height p ≤ d.lvl}
  slimPiece_eq : d.slimPiece = d.src2 ∩ d.q2 ⁻¹' d.Dset
  M₁_eq : d.M₁ = (interior ((⋃ k, d.zdom k) ∪ ⋃ i, d.cuspCore i))ᶜ
  M₂_eq : d.M₂ = d.M₁ \ Topology.relInterior d.M₁ d.slimPiece
  remainder_eq : d.remainder = d.M₂ \ Topology.relInterior d.M₂ d.edgePiece
  remainder_sat : d.remainder = d.src0 ∩ d.q0 ⁻¹' (d.q0 '' d.remainder)

theorem BoundaryExitsKernel.rows_link {d : BoundaryExitsData W Bs n ι}
    {labels : Fin n → Set W.Carrier} (E : BoundaryExitsKernel d labels) :
    ∃ Rw : Rows W E.Et,
      (∃ σ : Fin Rw.zero.count ≃ ι, ∀ k,
        range (Rw.zero.piece k).map = d.zdom (σ k) ∧ Rw.zero.ratio k = d.zdef (σ k)) ∧
      (∀ i, range (Rw.cusp.piece i).map = d.cuspCore i ∧
        (range fun t => (Rw.cusp.piece i).map (Rw.cusp.product i (t, iccEnd true))) =
          d.cuspFront i ∧ ∀ x ∈ Rw.cusp.near i, Rw.cusp.cuspFn i x = d.cuspFn i x) ∧
      (Rw.slim.union = d.slimPiece ∧
        ∃ σ : Fin Rw.slim.count ≃ Component d.Dset,
          ∀ j, range (Rw.slim.piece j).map = d.src2 ∩ d.q2 ⁻¹' (σ j).1) ∧
      (∃ ι' : Rw.edge.Base → Bs, Topology.IsEmbedding ι' ∧ range ι' ⊆ d.base1 ∧
        ι' '' Rw.edge.cbase = d.q1 '' d.edgePiece ∧
        (∀ x : Rw.edge.source, (x : W.Carrier) ∈ d.eParent ∧ ι' (Rw.edge.proj x) = d.q1 x ∧
          Rw.edge.height x = d.height x) ∧ Rw.edge.level = d.lvl ∧
        (∀ c', Rw.edge.disk c' = d.src1 ∩ d.q1 ⁻¹' {ι' c'}) ∧
        Rw.edge.edgePiece = d.edgePiece) ∧
      (∃ ι' : Rw.circle.Base → Bs, Topology.IsEmbedding ι' ∧ range ι' ⊆ d.base0 ∧
        ι' '' Rw.circle.cbase = d.q0 '' d.remainder ∧
        (∀ x : Rw.circle.domain, (x : W.Carrier) ∈ d.src0 ∧ ι' (Rw.circle.proj x) = d.q0 x) ∧
        (∀ c', Rw.circle.fibre c' = d.src0 ∩ d.q0 ⁻¹' {ι' c'}) ∧
        Rw.circle.region = d.remainder) ∧
      zeroCuspComplement Rw.zero Rw.cusp = d.M₁ ∧ slimExcisedRegion Rw.slim = d.M₂ ∧
        edgeExcisedRegion Rw.slim Rw.edge = d.remainder := by
  obtain ⟨Rw, L⟩ := rows_of_smooth_stage_geometry74
    (assembleBoundaryStagesC E.zero E.cusp E.slim E.edge E.circle) E.cut E.geometry
  refine ⟨Rw, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [L.zeroSlim.zero_eq]
    exact E.zero_link
  · rw [L.zeroSlim.cusp_eq]
    exact E.cusp_link
  · have h := slimLinkSrc_of_stage L.zeroSlim E.slim_ident E.cut_D₃ E.comp E.comp_eq
    rw [← E.slimPiece_eq] at h
    exact h
  · exact edgeLinkSrc_of_stage L.edge E.edge_ident E.edge_height E.edge_level
      E.edge_range E.src1_eq E.cut_C₂ E.edgePiece_eq
  · exact circleLinkSrc_of_stage L.circle E.circle_ident E.circle_range
      (remB := d.remainder) E.cut_C₁ (by rw [E.cut_C₁]; exact E.remainder_sat)
  · have hM1 : zeroCuspComplement E.zero E.cusp = d.M₁ := by
      obtain ⟨σ, hσ⟩ := E.zero_link
      have h1 : (⋃ i, range (E.zero.piece i).map) = ⋃ k, d.zdom k := by
        rw [← σ.surjective.iUnion_comp (fun k => d.zdom k)]
        exact iUnion_congr fun i => (hσ i).1
      have h2 : (⋃ b, range (E.cusp.piece b).map) = ⋃ i, d.cuspCore i :=
        iUnion_congr fun b => (E.cusp_link b).1
      unfold zeroCuspComplement
      rw [h1, h2, E.M₁_eq]
    have hS : E.cut.slimSet = d.slimPiece :=
      (stageSetSrc E.slim_ident E.cut.D₃).trans (by rw [E.cut_D₃, E.slimPiece_eq])
    have hE : E.cut.edgeSet = d.edgePiece :=
      (edgeSetSrc_of_stage E.edge_ident E.edge_height E.edge_level).trans
        E.edgePiece_eq.symm
    have hreg := regionsLinkSrc_of_stage L.regions hM1 hS hE (M₂c := d.M₂)
      (M₃c := d.remainder) E.M₂_eq E.remainder_eq
    exact ⟨hreg.1, hreg.2.1, hreg.2.2.1⟩

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition
