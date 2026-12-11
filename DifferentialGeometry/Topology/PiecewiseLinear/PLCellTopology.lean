/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
module

public import Mathlib.Analysis.Convex.Contractible
public import DifferentialGeometry.Topology.PiecewiseLinear.PLBallSphere
public import DifferentialGeometry.Topology.PiecewiseLinear.PLBallTopology
public import DifferentialGeometry.Topology.PiecewiseLinear.ControlledInwardPush
public import DifferentialGeometry.Topology.PiecewiseLinear.ExistsGeneralPositionSolidTorusRelative
public import DifferentialGeometry.Topology.PiecewiseLinear.PLCellChartGluing
public import DifferentialGeometry.Topology.PiecewiseLinear.PLCellOn
public import DifferentialGeometry.Topology.PiecewiseLinear.PLImage
public import DifferentialGeometry.Topology.PiecewiseLinear.LabelledCell
public import DifferentialGeometry.Topology.PiecewiseLinear.PLCompactModelEmbedding
public import DifferentialGeometry.Topology.PiecewiseLinear.Manifold
public import DifferentialGeometry.Topology.PiecewiseLinear.PolyhedronIn
public import DifferentialGeometry.Topology.PiecewiseLinear.Subcomplex
public import DifferentialGeometry.Topology.PiecewiseLinear.PLPieceInTopology

@[expose] public section

section PLCellChartBoundary

open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

theorem IsPLCellOn.boundary_subset_frontier_union_in_chart {B₁ B₁b B₂ B₂b E Eb : Set M}
    (hE : IsPLCellOn 2 E Eb) (hB₁ : IsPLCellOn 3 B₁ B₁b) (hB₂ : IsPLCellOn 3 B₂ B₂b)
    (hEq : B₁ ∩ B₂ = E) (hEfr : E ⊆ frontier B₁)
    {c : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3))}
    (hc : c ∈ (plGroupoid 3).maximalAtlas M) (hB₁c : B₁ ⊆ c.source) (hB₂c : B₂ ⊆ c.source) :
    Eb ⊆ frontier (B₁ ∪ B₂) := by
  have hEc : E ⊆ c.source := hEq.symm.subset.trans (inter_subset_left.trans hB₁c)
  obtain ⟨hB₁i, hB₁fr⟩ := hB₁.isPLBall_image_chart hc hB₁c
  obtain ⟨hB₂i, -⟩ := hB₂.isPLBall_image_chart hc hB₂c
  obtain ⟨q, hq, hqb⟩ := hE.exists_isPLHomeomorphOn_image_chart hc hEc
  have hEi : IsPLCellOn 2 (c '' E) (c '' Eb) := by
    rw [hqb]
    exact isPLCellOn_id_of_isPLBall hq
  have hEqi : c '' B₁ ∩ c '' B₂ = c '' E := by
    rw [← hEq]
    exact (c.injOn.image_inter hB₁c hB₂c).symm
  have hEfri : c '' E ⊆ frontier (c '' B₁) := by
    rw [← hB₁fr, hB₁.boundary_eq_frontier]
    exact image_mono hEfr
  have hW' := hB₂.union_of_inter_eq_of_subset_frontier_in_chart hB₁ hE
    (by rw [inter_comm, hEq]) hEfr hc hB₂c hB₁c
  have hW : IsPLCellOn 3 (B₁ ∪ B₂) (frontier (B₁ ∪ B₂)) := by
    simpa only [union_comm B₂ B₁] using hW'
  have hWfr := (hW.isPLBall_image_chart hc (union_subset hB₁c hB₂c)).2
  intro y hy
  have hcy := boundary_subset_frontier_union_of_inter_eq hB₁i hB₂i hEi hEqi hEfri
    (mem_image_of_mem c hy)
  rw [← image_union, ← hWfr] at hcy
  obtain ⟨x, hx, hxy⟩ := hcy
  have hxy' : x = y := c.injOn
    (union_subset hB₁c hB₂c (hW.isCompact.isClosed.frontier_subset hx))
    (hEc (hE.boundary_subset hy)) hxy
  exact hxy' ▸ hx

end DifferentialGeometry.Topology.PiecewiseLinear

end PLCellChartBoundary

section PLCellOnBoundarySphere

open Set Topology
open scoped Manifold

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem IsPLHomeomorphInto.exists_pLPiece_of_isPolyhedron {n : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [HasGroupoid M (plGroupoid n)] {P : Set (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n) → M} (hu : IsPLHomeomorphInto n u P)
    (hP : IsPolyhedron P) :
    ∃ T : PLPieceIn (EuclideanSpace ℝ (Fin n)) n M (u '' P),
      T.map = u ∧ T.complex.space = P := by
  obtain ⟨K, hfin, hKP⟩ := hP.exists_simplicialComplex
  rw [← hKP] at hu ⊢
  refine ⟨{
    complex := K
    finite_faces := hfin
    map := u
    bijOn := hu.injOn.bijOn_image
    continuousOn := hu.continuousOn
    isPiecewiseAffineOn_chart := ?_
    isPiecewiseAffineOn_chart_symm := ?_ }, rfl, rfl⟩
  · intro e he x hx
    have hlocal := IsPLWithinAt.mono_of_mem_nhdsWithin (hu.isPLOn x hx.1) inter_subset_left
      (Filter.inter_mem self_mem_nhdsWithin
        ((hu.continuousOn x hx.1).preimage_mem_nhdsWithin (e.open_source.mem_nhds hx.2)))
    exact ((isPLWithinAt_iff_of_mem_maximalAtlas
      (StructureGroupoid.chart_mem_maximalAtlas (plGroupoid n) x) (mem_chart_source _ x)
      (StructureGroupoid.subset_maximalAtlas (plGroupoid n) he) hx.2).mp hlocal).2
  · intro e he y hy
    have hinv := hu.isPLOn_inverse hu.injOn.leftInvOn_invFunOn (e.symm y) hy.2
    have hcoord := ((isPLWithinAt_iff_of_mem_maximalAtlas
      (StructureGroupoid.subset_maximalAtlas (plGroupoid n) he) (e.map_target hy.1)
      (StructureGroupoid.chart_mem_maximalAtlas (plGroupoid n)
        (Function.invFunOn u K.space (e.symm y))) (mem_chart_source _ _)).mp hinv).2
    change IsPiecewiseAffineWithinAt (Function.invFunOn u K.space ∘ e.symm)
      (e.symm ⁻¹' (u '' K.space)) (e (e.symm y)) at hcoord
    rw [e.right_inv hy.1] at hcoord
    simpa only [inter_comm] using hcoord.inter_of_mem_nhds (e.open_target.mem_nhds hy.1)

theorem IsPLCellOn.isPolyhedralSphere_boundary {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [HasGroupoid M (plGroupoid 3)]
    {Y Yb : Set M} (h : IsPLCellOn 3 Y Yb) : IsPolyhedralSphere (n := 3) 2 Yb := by
  obtain ⟨P, r, u, hr, hu, -, rfl⟩ := h
  have hP : IsPLBall 3 P := ⟨r, hr⟩
  rw [hr.image_stdSimplexBoundary]
  obtain ⟨T, hTu, hTP⟩ := hu.exists_pLPiece_of_isPolyhedron hP.isPolyhedron
  have hbd := hP.isPLSphere_frontier
  obtain ⟨S, hSP, -⟩ := T.exists_restrict_of_isPolyhedron hbd.isPolyhedron
    (hTP.symm ▸ hP.isPolyhedron.isClosed.frontier_subset)
  have hresult : IsPolyhedralSphere (n := 3) 2 (T.map '' frontier P) :=
    ⟨⟨3, S⟩, hSP.symm ▸ hbd⟩
  simpa only [hTu] using hresult

end DifferentialGeometry.Topology.PiecewiseLinear

end PLCellOnBoundarySphere

section PLHomeomorphPartition

open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

private theorem image_sdiff_of_fixed_complement {α : Type*} {f : α → α} {P Q R O : Set α}
    (h : BijOn f P Q) (hRP : R ⊆ P) (hout : Q \ O = P \ O)
    (hfix : EqOn f id (P \ O)) : (f '' R) \ O = R \ O := by
  ext y
  constructor
  · rintro ⟨⟨x, hxR, rfl⟩, hfxO⟩
    have hfxP : f x ∈ P \ O := hout.subset ⟨h.mapsTo (hRP hxR), hfxO⟩
    have heq : x = f x := h.injOn (hRP hxR) hfxP.1 (hfix hfxP).symm
    exact ⟨heq ▸ hxR, hfxO⟩
  · rintro ⟨hyR, hyO⟩
    exact ⟨⟨y, hyR, hfix ⟨hRP hyR, hyO⟩⟩, hyO⟩

theorem exists_partition_of_isPLHomeomorphOn_union
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {P₀ P₁ D Q O : Set E} {f : E → E}
    (hP₀ : IsPolyhedron P₀) (hP₁ : IsPolyhedron P₁) (hD : IsPolyhedron D)
    (hdis : Disjoint (P₀ ∪ D) P₁) (hDO : D ⊆ O)
    (hf : IsPLHomeomorphOn f ((P₀ ∪ P₁) ∪ D) Q)
    (hout : Q \ O = (P₀ ∪ P₁) \ O) (hfix : EqOn f id ((P₀ ∪ P₁) \ O)) :
    ∃ Q₀ Q₁ : Set E, IsPLHomeomorphOn f (P₀ ∪ D) Q₀ ∧ IsPLHomeomorphOn f P₁ Q₁ ∧
      IsPolyhedron Q₀ ∧ IsPolyhedron Q₁ ∧ Disjoint Q₀ Q₁ ∧ Q = Q₀ ∪ Q₁ ∧
      Q₀ \ O = P₀ \ O ∧ Q₁ \ O = P₁ \ O := by
  have h₀sub : P₀ ∪ D ⊆ (P₀ ∪ P₁) ∪ D := by
    rintro x (hx₀ | hxD)
    · exact Or.inl (Or.inl hx₀)
    · exact Or.inr hxD
  have h₁sub : P₁ ⊆ (P₀ ∪ P₁) ∪ D := fun x hx => Or.inl (Or.inr hx)
  have hsource : (P₀ ∪ P₁) ∪ D = (P₀ ∪ D) ∪ P₁ := by
    ext x
    simp only [mem_union]
    tauto
  have hsourceOut : ((P₀ ∪ P₁) ∪ D) \ O = (P₀ ∪ P₁) \ O := by
    rw [union_sdiff_distrib, sdiff_eq_empty.mpr hDO, union_empty]
  have hfixed : EqOn f id (((P₀ ∪ P₁) ∪ D) \ O) := by
    rw [hsourceOut]
    exact hfix
  have htarget : Q \ O = ((P₀ ∪ P₁) ∪ D) \ O := hout.trans hsourceOut.symm
  have hf₀ := hf.restrict (hP₀.union hD) h₀sub
  have hf₁ := hf.restrict hP₁ h₁sub
  refine ⟨f '' (P₀ ∪ D), f '' P₁, hf₀, hf₁,
    (hP₀.union hD).image_of_isPiecewiseAffineOn hf₀.isPiecewiseAffineOn hf₀.bijOn.injOn,
    hP₁.image_of_isPiecewiseAffineOn hf₁.isPiecewiseAffineOn hf₁.bijOn.injOn, ?_, ?_, ?_, ?_⟩
  · apply disjoint_left.mpr
    rintro y ⟨a, ha, hay⟩ ⟨b, hb, hby⟩
    have hab := hf.bijOn.injOn (h₀sub ha) (h₁sub hb) (hay.trans hby.symm)
    exact disjoint_left.mp hdis ha (hab.symm ▸ hb)
  · rw [← hf.image_eq, hsource, image_union]
  · rw [image_sdiff_of_fixed_complement hf.bijOn h₀sub htarget hfixed,
      union_sdiff_distrib, sdiff_eq_empty.mpr hDO, union_empty]
  · exact image_sdiff_of_fixed_complement hf.bijOn h₁sub htarget hfixed

end DifferentialGeometry.Topology.PiecewiseLinear

end PLHomeomorphPartition

section PLModelTopology

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)

noncomputable def IsPLHomeomorphInto.compactModelHomeomorph
    {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace E3 M]
    {u : E3 → M} {P : Set E3} (hu : IsPLHomeomorphInto 3 u P) (hP : IsCompact P) :
    P ≃ₜ u '' P := by
  let _ : CompactSpace P := isCompact_iff_compactSpace.mp hP
  have he : IsClosedEmbedding (fun x : P => u x) :=
    hu.continuousOn.domRestrict.isClosedEmbedding
      (fun x y hxy => Subtype.ext (hu.injOn x.2 y.2 hxy))
  exact he.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr (by
    change range (u ∘ ((↑) : P → E3)) = u '' P
    rw [range_comp, Subtype.range_coe]))

theorem IsPLCellOn.contractibleSpace
    {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace E3 M]
    {d : ℕ} {A B : Set M} (hA : IsPLCellOn d A B) : ContractibleSpace A := by
  obtain ⟨P, r, u, hr, hu, rfl, -⟩ := hA
  have hP : IsPLBall d P := ⟨r, hr⟩
  let _ := hP.contractibleSpace
  exact (hu.compactModelHomeomorph hP.isPolyhedron.isCompact).symm.contractibleSpace

theorem IsPLCellOn.nullhomotopic_inclusion
    {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace E3 M]
    {d : ℕ} {D B A T : Set M} (hD : IsPLCellOn d D B)
    (hAD : A ⊆ D) (hDT : D ⊆ T) :
    (⟨Set.inclusion (hAD.trans hDT), continuous_inclusion _⟩ : C(A, T)).Nullhomotopic := by
  let _ := hD.contractibleSpace
  let i : C(A, D) := ⟨Set.inclusion hAD, continuous_inclusion hAD⟩
  let j : C(D, T) := ⟨Set.inclusion hDT, continuous_inclusion hDT⟩
  exact ((id_nullhomotopic D).comp_left i).comp_right j

theorem IsCombinatorialSolidTorus.isTopologicalSolidTorus_image
    {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace E3 M]
    {u : E3 → M} {P : Set E3} (hP : IsCombinatorialSolidTorus P)
    (hu : IsPLHomeomorphInto 3 u P) : IsTopologicalSolidTorus (u '' P) :=
  ⟨(hu.compactModelHomeomorph hP.isPolyhedron.isCompact).symm.trans (Classical.choice hP.1)⟩

theorem IsPLCellOn.image_of_subset
    {M N : Type*} [TopologicalSpace M] [ChartedSpace E3 M]
    [TopologicalSpace N] [T2Space N] [ChartedSpace E3 N]
    {d : ℕ} {S B A : Set M} {f : M → N} (hS : IsPLCellOn d S B)
    (hf : IsPLHomeomorphInto 3 f A) (hSA : S ⊆ A) :
    IsPLCellOn d (f '' S) (f '' B) := by
  obtain ⟨P, r, u, hr, hu, rfl, rfl⟩ := hS
  have hmap : MapsTo u P A := fun x hx => hSA ⟨x, hx, rfl⟩
  have hfu : IsPLOn 3 3 (f ∘ u) P := IsPLOn.comp_of_mapsTo hf.isPLOn hu.isPLOn hmap
  have hinj : InjOn (f ∘ u) P := hf.injOn.comp hu.injOn hmap
  have hP : IsPLBall d P := ⟨r, hr⟩
  exact ⟨P, r, f ∘ u, hr,
    hfu.isPLHomeomorphInto_of_isCompact hP.isPolyhedron.isCompact hinj,
    (image_comp f u P).symm, (image_comp f u (r '' stdSimplexBoundary d)).symm⟩

end DifferentialGeometry.Topology.PiecewiseLinear

end PLModelTopology
