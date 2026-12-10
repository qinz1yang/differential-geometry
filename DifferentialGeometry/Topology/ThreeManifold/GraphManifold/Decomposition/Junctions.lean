module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Edges
public import DifferentialGeometry.Topology.RelativeInterior

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open Manifold
open scoped Manifold ContDiff Topology

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

variable {W : CompactCarrier.{u}} {n : ℕ} {E : Geometrization.GraphPresentation.BoundaryTori W n}

namespace SlimPieces

variable {Z : ZeroDomains W} {C : CuspCores W E} (S : SlimPieces W Z C)

abbrev RowIndex : Type :=
  Fin Z.count ⊕ Fin n ⊕ Fin S.count

def rowSet : S.RowIndex → Set W.Carrier
  | .inl i => range (Z.piece i).map
  | .inr (.inl b) => range (C.piece b).map
  | .inr (.inr j) => range (S.piece j).map

def ResidualFace : Type u :=
  {F : NeighbourFace Z C // ∀ e, S.endKind e ≠ some F} ⊕ S.NewEnd

def residualSet : S.ResidualFace → Set W.Carrier
  | .inl F => neighbourSet F.1
  | .inr e => S.endSet e.1

def residualFn : S.ResidualFace → W.Carrier → ℝ
  | .inl ⟨.inl F, _⟩ => Z.ratio F.1
  | .inl ⟨.inr F, _⟩ => C.cuspFn F.1
  | .inr e => S.endFn e

def residualNear : S.ResidualFace → TopologicalSpace.Opens W.Carrier
  | .inl ⟨.inl F, _⟩ => Z.near F.1
  | .inl ⟨.inr F, _⟩ => C.near F.1
  | .inr e => S.endNear e

def residualOwner : S.ResidualFace → S.RowIndex
  | .inl ⟨.inl F, _⟩ => .inl F.1
  | .inl ⟨.inr F, _⟩ => .inr (.inl F.1)
  | .inr e => .inr (.inr e.1.1.1)

def residualBoundary : Set W.Carrier :=
  ⋃ F, S.residualSet F

end SlimPieces

inductive CircleFaceLabel (Hor Ver : Type*)
  | horizontal (F : Hor)
  | vertical (c : Ver)

def circleFaceSet {Z : ZeroDomains W} {C : CuspCores W E} (S : SlimPieces W Z C)
    (P : EdgeBundle W) : CircleFaceLabel S.ResidualFace P.EdgeBaseComponent → Set W.Carrier
  | .horizontal F => S.residualSet F
  | .vertical c => P.wholeVertical c

def allPieces {Z : ZeroDomains W} {C : CuspCores W E} (S : SlimPieces W Z C)
    (P : EdgeBundle W) (R : CircleBundle W) : S.RowIndex ⊕ Bool → Set W.Carrier
  | .inl i => S.rowSet i
  | .inr true => P.edgePiece
  | .inr false => R.region

def zeroCuspComplement (Z : ZeroDomains W) (C : CuspCores W E) : Set W.Carrier :=
  (interior ((⋃ i, range (Z.piece i).map) ∪ ⋃ b, range (C.piece b).map))ᶜ

def slimExcisedRegion {Z : ZeroDomains W} {C : CuspCores W E} (S : SlimPieces W Z C) : Set W.Carrier :=
  zeroCuspComplement Z C \ Topology.relInterior (zeroCuspComplement Z C) S.union

def edgeExcisedRegion {Z : ZeroDomains W} {C : CuspCores W E} (S : SlimPieces W Z C)
    (P : EdgeBundle W) : Set W.Carrier :=
  slimExcisedRegion S \ Topology.relInterior (slimExcisedRegion S) P.edgePiece

def EdgeBundle.horizontalDisks (P : EdgeBundle W) : Set W.Carrier :=
  ⋃ e : P.EdgeEnd, P.disk e.1

structure Junctions (W : CompactCarrier.{u}) {n : ℕ} (E : Geometrization.GraphPresentation.BoundaryTori W n) (Z : ZeroDomains W)
    (C : CuspCores W E) (S : SlimPieces W Z C) (P : EdgeBundle W) (R : CircleBundle W) where
  cover : (⋃ a, allPieces S P R a) = univ
  interiors_disjoint : Pairwise fun a a' =>
    Disjoint (interior (allPieces S P R a)) (interior (allPieces S P R a'))
  shared_eq : ∀ e F, S.endKind e = some F → S.endSet e = neighbourSet F
  zero_cusp_disjoint : ∀ i b, Disjoint (range (Z.piece i).map) (range (C.piece b).map)
  horizontal : P.EdgeEnd → S.ResidualFace
  horizontal_disk : ∀ e, P.disk e.1 ⊆ S.residualSet (horizontal e)
  edge_faces : ∀ F, P.edgePiece ∩ S.residualSet F = ⋃ (e : P.EdgeEnd) (_ : horizontal e = F),
    P.disk e.1
  rimBase : P.Base → R.Base
  rimBase_smooth : ContMDiffOn (𝓡 1) (𝓡 2) ∞ rimBase P.cbase
  rim_fibre : ∀ c ∈ P.cbase, P.rim c = R.fibre (rimBase c)
  edge_region : P.edgePiece ∩ R.region = P.vertical
  local_faces : ∀ c ∈ frontier R.cbase, ∃ U : TopologicalSpace.Opens R.Base, c ∈ U ∧
    ∃ (L : Finset (CircleFaceLabel S.ResidualFace P.EdgeBaseComponent))
      (φ : CircleFaceLabel S.ResidualFace P.EdgeBaseComponent → R.Base → ℝ),
      1 ≤ L.card ∧ L.card ≤ 2 ∧
      (∀ f ∈ L, ContMDiffOn (𝓡 2) 𝓘(ℝ, ℝ) ∞ (φ f) U ∧ φ f c = 0 ∧
        {c' | c' ∈ U ∧ c' ∈ R.cbase ∧ φ f c' = 0} =
          {c' | c' ∈ U ∧ c' ∈ R.cbase ∧ R.fibre c' ⊆ circleFaceSet S P f}) ∧
      (Surjective fun w : TangentSpace (𝓡 2) c => fun f : L => mfderiv (𝓡 2) 𝓘(ℝ, ℝ) (φ f) c w) ∧
      R.cbase ∩ U = {c' | c' ∈ U ∧ ∀ f ∈ L, φ f c' ≤ 0}
  region_eq : edgeExcisedRegion S P = R.region
  frontier_slimExcisedRegion_eq_residualBoundary : frontier (slimExcisedRegion S) = S.residualBoundary
  region_boundary : R.region ∩ S.residualBoundary =
    S.residualBoundary \ Topology.relInterior S.residualBoundary P.horizontalDisks
  slim_union_inter_slimExcisedRegion_eq_iUnion_endSet : S.union ∩ slimExcisedRegion S = ⋃ e : S.NewEnd, S.endSet e.1
  shared_removed : ∀ σ : SharedFace S, S.endSet σ.1 ⊆ Topology.relInterior (zeroCuspComplement Z C) S.union

structure LabelledCornerTubes {Z : ZeroDomains W} {C : CuspCores W E} {S : SlimPieces W Z C}
    {P : EdgeBundle W} {R : CircleBundle W} (J : Junctions W E Z C S P R) where
  base : P.EdgeEnd → TopologicalSpace.Opens R.Base
  rimBase_mem : ∀ e, J.rimBase e.1 ∈ base e
  chart : P.EdgeEnd → PartialDiffeomorph (𝓡 2) 𝓘(ℝ, ℝ × ℝ) R.Base (ℝ × ℝ) ∞
  chart_source : ∀ e, (chart e).source = base e
  chart_center : ∀ e, chart e (J.rimBase e.1) = (0, 0)
  tube_source : ∀ e, R.tube (base e) ⊆ P.source
  tube_near : ∀ e, R.tube (base e) ⊆ S.residualNear (J.horizontal e)
  height_eq : ∀ e (x : R.domain), R.proj x ∈ base e →
    ∃ hx : (x : W.Carrier) ∈ P.source, (chart e (R.proj x)).1 = P.height ⟨x, hx⟩ - P.level
  face_eq : ∀ e (x : R.domain), R.proj x ∈ base e →
    (chart e (R.proj x)).2 = S.residualFn (J.horizontal e) x
  descended : P.EdgeEnd → P.Base → ℝ
  descended_smooth : ∀ e, ∃ U : TopologicalSpace.Opens P.Base, e.1 ∈ U ∧
    ContMDiffOn (𝓡 1) 𝓘(ℝ, ℝ) ∞ (descended e) U
  descended_regular : ∀ e, mfderiv (𝓡 1) 𝓘(ℝ, ℝ) (descended e) e.1 ≠ 0
  descended_eq : ∀ e (x : R.domain), R.proj x ∈ base e →
    ∃ hx : (x : W.Carrier) ∈ P.source,
      S.residualFn (J.horizontal e) x = descended e (P.proj ⟨x, hx⟩)
  vertex_side : ∀ {e} {x : R.domain}, R.proj x ∈ base e →
    ((x : W.Carrier) ∈ S.rowSet (S.residualOwner (J.horizontal e)) ↔
      (chart e (R.proj x)).2 ≤ 0)
  edge_side : ∀ {e} {x : R.domain}, R.proj x ∈ base e →
    ((x : W.Carrier) ∈ P.wholeComponent e.component ↔
      0 ≤ (chart e (R.proj x)).2 ∧ (chart e (R.proj x)).1 ≤ 0)
  region_side : ∀ {e} {x : R.domain}, R.proj x ∈ base e →
    ((x : W.Carrier) ∈ R.region ↔ 0 ≤ (chart e (R.proj x)).1 ∧ 0 ≤ (chart e (R.proj x)).2)

def LabelledCornerTubes.tube {Z : ZeroDomains W} {C : CuspCores W E} {S : SlimPieces W Z C}
    {P : EdgeBundle W} {R : CircleBundle W} {J : Junctions W E Z C S P R}
    (T : LabelledCornerTubes J) (e : P.EdgeEnd) : Set W.Carrier :=
  R.tube (T.base e)

structure Rows (W : CompactCarrier.{u}) {n : ℕ} (E : Geometrization.GraphPresentation.BoundaryTori W n) where
  zero : ZeroDomains W
  cusp : CuspCores W E
  slim : SlimPieces W zero cusp
  edge : EdgeBundle W
  edgeModels : EdgeComponentModels edge
  circle : CircleBundle W
  junctions : Junctions W E zero cusp slim edge circle
  labelledTubes : LabelledCornerTubes junctions

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition
