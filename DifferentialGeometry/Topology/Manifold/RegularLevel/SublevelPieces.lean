module

public import DifferentialGeometry.Topology.Manifold.RegularLevel.BoundarySublevel
public import DifferentialGeometry.Topology.Manifold.OpenTarget
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Pieces
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Nat.Defs
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Order.Group.Unbundled.Basic
import all Mathlib.Algebra.Order.Monoid.Defs
import all Mathlib.Algebra.Order.ZeroLEOne
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Analysis.Normed.Group.Constructions
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.Normed.Group.Uniform
import all Mathlib.Analysis.Normed.Order.Lattice
import all Mathlib.Analysis.RCLike.Lemmas
import all Mathlib.Data.FunLike.Basic
import all Mathlib.Data.FunLike.Equiv
import all Mathlib.Data.Set.BooleanAlgebra
import all Mathlib.Data.Set.Image
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
import all Mathlib.Order.BooleanAlgebra.Basic
import all Mathlib.Order.Notation
import all Mathlib.Topology.Algebra.Module.LocallyConvex
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.Connected.LocallyConnected
import all Mathlib.Topology.Order.OrderClosed

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold Manifold
open DifferentialGeometry.Manifold.RegularLevel
open DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open scoped Manifold ContDiff Topology

universe u

namespace DifferentialGeometry.Topology.Manifold

theorem locallyConnectedSpace_euclideanHalfSpace_three :
    LocallyConnectedSpace (EuclideanHalfSpace 3) := by
  have : LocallyPathConnectedSpace (range (𝓡∂ 3)) :=
    (𝓡∂ 3).convex_range.locallyPathConnectedSpace
  exact (𝓡∂ 3).isClosedEmbedding.isEmbedding.toHomeomorph.locallyConnectedSpace

section Sublevel

variable (W : CompactCarrier.{u})

theorem exists_boundary_sliceChart_regularSublevel (x : W.Carrier) (hb : W.model.IsBoundaryPoint x)
    {U : Set W.Carrier} (hU : IsOpen U) (hxU : x ∈ U) :
    ∃ Φ : PartialDiffeomorph W.model ((𝓡∂ 3).prod 𝓘(ℝ, Fin 0 → ℝ)) W.Carrier
        (EuclideanHalfSpace 3 × (Fin 0 → ℝ)) ∞,
      x ∈ Φ.source ∧ Φ.source ⊆ U ∧ ((Φ x).1.1 0 = 0 ↔ W.model.IsBoundaryPoint x) := by
  cases W with
  | mk k M =>
  cases k with
  | closed =>
    exfalso
    change (𝓡 3).IsBoundaryPoint x at hb
    exact ((𝓡 3).isInteriorPoint_iff_not_isBoundaryPoint x).mp
      BoundarylessManifold.isInteriorPoint hb
  | withBoundary =>
    exact exists_sliceChart_restrict (m := 2) x hU hxU

variable (f : W.Carrier → ℝ) (c : ℝ)

theorem regularSublevel_sliceCharts (hf : ContMDiff W.model 𝓘(ℝ, ℝ) ∞ f)
    (hreg : ∀ x, f x = c → mfderiv W.model 𝓘(ℝ, ℝ) f x ≠ 0)
    (hint : ∀ x, f x = c → x ∈ W.interior) :
    ∀ x, f x ≤ c → ∃ p : PartialDiffeomorph W.model ((𝓡∂ 3).prod 𝓘(ℝ, Fin 0 → ℝ)) W.Carrier
        (EuclideanHalfSpace 3 × (Fin 0 → ℝ)) ∞ × ℝ,
      0 ≤ p.2 ∧ x ∈ p.1.source ∧
      (∀ y ∈ p.1.source, f y ≤ c ↔ ((p.1 y).2 = 0 ∧ p.2 ≤ (p.1 y).1.1 0)) ∧
      ((p.1 x).1.1 0 = p.2 ↔ (W.model.IsBoundaryPoint x ∨ f x = c)) := by
  intro x hx
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) =
      2 + 1 + Module.finrank ℝ (Fin 0 → ℝ) := by
    simp
  have hΨ : ContMDiff W.model 𝓘(ℝ, Fin 0 → ℝ) ∞ (fun _ : W.Carrier => (0 : Fin 0 → ℝ)) :=
    contMDiff_const
  have hB : ContMDiff W.model 𝓘(ℝ, ℝ) ∞ (fun y => c - f y) :=
    (contDiff_const.sub contDiff_id).contMDiff.comp hf
  have hiff : ∀ y, ((0 : Fin 0 → ℝ) = 0 ∧ 0 ≤ c - f y) ↔ f y ≤ c := fun y => by
    simp [sub_nonneg]
  by_cases hxr : f x = c
  · have hne : mfderiv W.model 𝓘(ℝ, ℝ) (fun y => c - f y) x ≠ 0 := by
      intro h0
      apply hreg x hxr
      have h := DifferentialGeometry.Manifold.mfderiv_const_sub_real
        ((hf x).mdifferentiableAt (by simp)) c
      have h' : -(show EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ from
          mfderiv W.model 𝓘(ℝ, ℝ) f x) = 0 := h.symm.trans h0
      exact neg_eq_zero.mp h'
    have hxint : W.model.IsInteriorPoint x := hint x hxr
    obtain ⟨Φ, hxΦ, hΦ1, hΦ⟩ := exists_sliceChart_of_zero (d := 2) hdim hΨ hB hxint
      (by rw [hxr, sub_self])
      (DifferentialGeometry.Topology.Manifold.surjective_mfderiv_zero_prod
        ((hB x).mdifferentiableAt (by simp)) hne)
    exact ⟨(Φ, 1), zero_le_one, hxΦ, fun y hy => (hiff y).symm.trans (hΦ y hy),
      iff_of_true hΦ1 (Or.inr hxr)⟩
  · have hlt : f x < c := lt_of_le_of_ne hx hxr
    by_cases hb : W.model.IsBoundaryPoint x
    · obtain ⟨Φ, hxΦ, hsub, hbd⟩ := exists_boundary_sliceChart_regularSublevel W x hb
        (isOpen_lt hf.continuous continuous_const) hlt
      refine ⟨(Φ, 0), le_rfl, hxΦ, fun y hy => ?_, ?_⟩
      · exact iff_of_true (le_of_lt (hsub hy)) ⟨Subsingleton.elim _ _, (Φ y).1.2⟩
      · exact hbd.trans (or_iff_left hxr).symm
    · have hint' : W.model.IsInteriorPoint x :=
        (W.model.isInteriorPoint_iff_not_isBoundaryPoint x).mpr hb
      obtain ⟨Φ, hxΦ, hΦpos, hΦ⟩ := exists_sliceChart_of_pos (d := 2) hdim hΨ hB hint'
        (sub_pos.mpr hlt) (fun _ => ⟨0, Subsingleton.elim (α := Fin 0 → ℝ) _ _⟩)
      exact ⟨(Φ, 0), le_rfl, hxΦ, fun y hy => (hiff y).symm.trans (hΦ y hy),
        iff_of_false (hΦpos x hxΦ).ne' (fun h => h.elim hb hxr)⟩

variable (hf : ContMDiff W.model 𝓘(ℝ, ℝ) ∞ f)
  (hreg : ∀ x, f x = c → mfderiv W.model 𝓘(ℝ, ℝ) f x ≠ 0)
  (hint : ∀ x, f x = c → x ∈ W.interior)

@[reducible]
def regularSublevelChartedSpace :
    ChartedSpace (EuclideanHalfSpace 3) {x : W.Carrier // f x ≤ c} :=
  sliceChartedSpace (d := 2) (fun x => f x ≤ c) (fun x => W.model.IsBoundaryPoint x ∨ f x = c)
    (regularSublevel_sliceCharts W f c hf hreg hint)

theorem regularSublevel_isManifold :
    letI := regularSublevelChartedSpace W f c hf hreg hint
    IsManifold (𝓡∂ 3) ∞ {x : W.Carrier // f x ≤ c} :=
  slice_isManifold (d := 2) _ _ (regularSublevel_sliceCharts W f c hf hreg hint)

theorem regularSublevel_contMDiff_val :
    letI := regularSublevelChartedSpace W f c hf hreg hint
    ContMDiff (𝓡∂ 3) W.model ∞ (Subtype.val : {x : W.Carrier // f x ≤ c} → W.Carrier) :=
  slice_contMDiff_val (d := 2) _ _ (regularSublevel_sliceCharts W f c hf hreg hint)

theorem regularSublevel_mfderiv_val_bijective (x : {x : W.Carrier // f x ≤ c}) :
    letI := regularSublevelChartedSpace W f c hf hreg hint
    Bijective (mfderiv (𝓡∂ 3) W.model
      (Subtype.val : {x : W.Carrier // f x ≤ c} → W.Carrier) x) :=
  slice_mfderiv_val_bijective (d := 2) _ _ (regularSublevel_sliceCharts W f c hf hreg hint)
    (by simp) x

variable {W f c} in
theorem regularSublevel_isBoundaryPoint_iff {x : {x : W.Carrier // f x ≤ c}} :
    letI := regularSublevelChartedSpace W f c hf hreg hint
    (𝓡∂ 3).IsBoundaryPoint x ↔ (W.model.IsBoundaryPoint x.1 ∨ f x.1 = c) :=
  slice_isBoundaryPoint_iff (d := 2) (regularSublevel_sliceCharts W f c hf hreg hint)

theorem compactSpace_regularSublevel (hfc : Continuous f) :
    CompactSpace {x : W.Carrier // f x ≤ c} :=
  isCompact_iff_compactSpace.mp (isClosed_le hfc continuous_const).isCompact

include hf hreg hint in
theorem locallyConnectedSpace_regularSublevel :
    LocallyConnectedSpace {x : W.Carrier // f x ≤ c} := by
  let _ := regularSublevelChartedSpace W f c hf hreg hint
  have := locallyConnectedSpace_euclideanHalfSpace_three
  exact ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace 3) _

include hf hreg hint in
def regularSublevelComponent (i : ConnectedComponents {x : W.Carrier // f x ≤ c}) :
    TopologicalSpace.Opens {x : W.Carrier // f x ≤ c} := by
  have := locallyConnectedSpace_regularSublevel W f c hf hreg hint
  exact ⟨ConnectedComponents.mk ⁻¹' {i},
    (isOpen_discrete {i}).preimage ConnectedComponents.continuous_coe⟩

theorem coe_regularSublevelComponent (i : ConnectedComponents {x : W.Carrier // f x ≤ c}) :
    (regularSublevelComponent W f c hf hreg hint i : Set {x : W.Carrier // f x ≤ c}) =
      ConnectedComponents.mk ⁻¹' {i} :=
  rfl

include hf hreg hint in
def regularSublevelPiece (i : ConnectedComponents {x : W.Carrier // f x ≤ c}) :
    PieceEmbedding W :=
  letI := regularSublevelChartedSpace W f c hf hreg hint
  haveI := regularSublevel_isManifold W f c hf hreg hint
  haveI := compactSpace_regularSublevel W f c hf.continuous
  haveI := locallyConnectedSpace_regularSublevel W f c hf hreg hint
  { Piece := regularSublevelComponent W f c hf hreg hint i
    secondCountable := (Topology.IsInducing.subtypeVal.comp Topology.IsInducing.subtypeVal :
      Topology.IsInducing (fun q : regularSublevelComponent W f c hf hreg hint i =>
        ((q : {x : W.Carrier // f x ≤ c}) : W.Carrier))).secondCountableTopology
    compact := isCompact_iff_compactSpace.mp
      ((isClosed_discrete {i}).preimage ConnectedComponents.continuous_coe).isCompact
    connected := by
      obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe i
      apply Subtype.connectedSpace
      change IsConnected (ConnectedComponents.mk ⁻¹' {ConnectedComponents.mk x})
      rw [connectedComponents_preimage_singleton]
      exact isConnected_connectedComponent
    map := fun q => ((q : {x : W.Carrier // f x ≤ c}) : W.Carrier)
    smooth := (regularSublevel_contMDiff_val W f c hf hreg hint).comp contMDiff_subtype_val
    mfderiv_bijective := by
      intro q
      have h1 : MDifferentiableAt (𝓡∂ 3) W.model
          (Subtype.val : {x : W.Carrier // f x ≤ c} → W.Carrier) q :=
        (regularSublevel_contMDiff_val W f c hf hreg hint).mdifferentiableAt (by simp)
      have h2 : MDifferentiableAt (𝓡∂ 3) (𝓡∂ 3)
          (Subtype.val : regularSublevelComponent W f c hf hreg hint i →
            {x : W.Carrier // f x ≤ c}) q :=
        (contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp)
      have hcomp := mfderiv_comp q h1 h2
      change Bijective (mfderiv (𝓡∂ 3) W.model
        ((Subtype.val : {x : W.Carrier // f x ≤ c} → W.Carrier) ∘
          (Subtype.val : regularSublevelComponent W f c hf hreg hint i →
            {x : W.Carrier // f x ≤ c})) q)
      rw [hcomp, DifferentialGeometry.mfderiv_subtype_val]
      exact regularSublevel_mfderiv_val_bijective W f c hf hreg hint q
    injective := Subtype.val_injective.comp Subtype.val_injective }

theorem range_regularSublevelPiece (i : ConnectedComponents {x : W.Carrier // f x ≤ c}) :
    range (regularSublevelPiece W f c hf hreg hint i).map =
      Subtype.val '' (ConnectedComponents.mk ⁻¹' {i}) := by
  ext x
  constructor
  · rintro ⟨q, rfl⟩
    exact ⟨q.1, q.2, rfl⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨⟨y, hy⟩, rfl⟩

variable {W f c hf hreg hint} in
theorem regularSublevelPiece_isBoundaryPoint_iff
    {i : ConnectedComponents {x : W.Carrier // f x ≤ c}}
    {q : (regularSublevelPiece W f c hf hreg hint i).Piece} :
    (𝓡∂ 3).IsBoundaryPoint q ↔
      (W.model.IsBoundaryPoint ((regularSublevelPiece W f c hf hreg hint i).map q) ∨
        f ((regularSublevelPiece W f c hf hreg hint i).map q) = c) := by
  let _ := regularSublevelChartedSpace W f c hf hreg hint
  exact (ModelWithCorners.isBoundaryPoint_iff_isBoundaryPoint_val
    (u := regularSublevelComponent W f c hf hreg hint i) (x := q)).trans
    (regularSublevel_isBoundaryPoint_iff hf hreg hint (x := q.1))

end Sublevel

theorem exists_pieces_of_regular_sublevel (W : CompactCarrier.{u}) (f : W.Carrier → ℝ) (c : ℝ)
    (hf : ContMDiff W.model 𝓘(ℝ, ℝ) ∞ f)
    (hreg : ∀ x, f x = c → mfderiv W.model 𝓘(ℝ, ℝ) f x ≠ 0)
    (hint : ∀ x, f x = c → x ∈ W.interior) :
    ∃ (m : ℕ) (P : Fin m → PieceEmbedding W),
      (⋃ k, range (P k).map) = {x | f x ≤ c} ∧
      Pairwise (fun k k' => Disjoint (range (P k).map) (range (P k').map)) ∧
      ∀ k q, (𝓡∂ 3).IsBoundaryPoint q ↔
        (W.model.IsBoundaryPoint ((P k).map q) ∨ f ((P k).map q) = c) := by
  have := locallyConnectedSpace_regularSublevel W f c hf hreg hint
  have := compactSpace_regularSublevel W f c hf.continuous
  let e := Finite.equivFin (ConnectedComponents {x : W.Carrier // f x ≤ c})
  refine ⟨Nat.card (ConnectedComponents {x : W.Carrier // f x ≤ c}),
    fun k => regularSublevelPiece W f c hf hreg hint (e.symm k), ?_, ?_, ?_⟩
  · ext x
    simp only [mem_iUnion, range_regularSublevelPiece, mem_ofPred_eq]
    constructor
    · rintro ⟨k, y, -, rfl⟩
      exact y.2
    · intro hx
      refine ⟨e (ConnectedComponents.mk ⟨x, hx⟩), ⟨x, hx⟩, ?_, rfl⟩
      simp
  · intro k k' hkk'
    rw [range_regularSublevelPiece, range_regularSublevelPiece]
    refine (Set.disjoint_image_iff Subtype.val_injective).mpr (Disjoint.preimage _ ?_)
    exact disjoint_singleton.mpr (fun h => hkk' (e.symm.injective h))
  · intro k q
    exact regularSublevelPiece_isBoundaryPoint_iff (i := e.symm k) (q := q)


section Local

variable (W : CompactCarrier.{u}) (f : W.Carrier → ℝ) (c : ℝ)
  (hf : ContMDiff W.model 𝓘(ℝ, ℝ) ∞ f)
  (hreg : ∀ x, f x = c → mfderiv W.model 𝓘(ℝ, ℝ) f x ≠ 0)
  (hint : ∀ x, f x = c → x ∈ W.interior)

def regularSublevelOpenPart (hfc : Continuous f) : TopologicalSpace.Opens {x : W.Carrier // f x ≤ c} :=
  ⟨{y | f y.1 < c}, isOpen_lt (hfc.comp continuous_subtype_val) continuous_const⟩

def regularStrictSublevel (hfc : Continuous f) : TopologicalSpace.Opens W.Carrier :=
  ⟨{x | f x < c}, isOpen_lt hfc continuous_const⟩

def regularSublevelOpenPartDiffeomorph :
    letI := regularSublevelChartedSpace W f c hf hreg hint
    regularSublevelOpenPart W f c hf.continuous ≃ₘ⟮𝓡∂ 3, W.model⟯
      regularStrictSublevel W f c hf.continuous := by
  letI := regularSublevelChartedSpace W f c hf hreg hint
  exact
    { toFun := fun v => ⟨v.1.1, v.2⟩
      invFun := fun x => ⟨⟨x.1, le_of_lt x.2⟩, x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      contMDiff_toFun :=
        (DifferentialGeometry.Topology.contMDiff_subtypeVal_comp_iff
          (regularStrictSublevel W f c hf.continuous) _).mp
          ((regularSublevel_contMDiff_val W f c hf hreg hint).comp contMDiff_subtype_val)
      contMDiff_invFun :=
        (DifferentialGeometry.Topology.contMDiff_subtypeVal_comp_iff
          (regularSublevelOpenPart W f c hf.continuous) _).mp
          ((slice_contMDiff_iff (d := 2) (regularSublevel_sliceCharts W f c hf hreg hint)
            le_rfl).mpr contMDiff_subtype_val) }

theorem isLocalDiffeomorphAt_regularSublevel_val (y : {x : W.Carrier // f x ≤ c})
    (hy : f y.1 < c) :
    letI := regularSublevelChartedSpace W f c hf hreg hint
    IsLocalDiffeomorphAt (𝓡∂ 3) W.model ∞
      (Subtype.val : {x : W.Carrier // f x ≤ c} → W.Carrier) y := by
  let _ := regularSublevelChartedSpace W f c hf hreg hint
  let V := regularSublevelOpenPart W f c hf.continuous
  let O := regularStrictSublevel W f c hf.continuous
  have hV : Nonempty V := ⟨⟨y, hy⟩⟩
  have hO : Nonempty O := ⟨⟨y.1, hy⟩⟩
  let φ := regularSublevelOpenPartDiffeomorph W f c hf hreg hint
  let Ψ := (DifferentialGeometry.Manifold.openSubtypePartialDiffeomorph (𝓡∂ 3) V hV).symm.trans
    (φ.toPartialDiffeomorph.trans
      (DifferentialGeometry.Manifold.openSubtypePartialDiffeomorph W.model O hO))
  have hsource : ∀ z, z ∈ Ψ.source ↔ z ∈ (V : Set {x : W.Carrier // f x ≤ c}) := by
    intro z
    constructor
    · intro hz
      have hz1 : z ∈ (DifferentialGeometry.Manifold.openSubtypePartialDiffeomorph (𝓡∂ 3) V
          hV).target := hz.1
      simpa only [DifferentialGeometry.Manifold.openSubtypePartialDiffeomorph_target] using hz1
    · intro hz
      refine ⟨?_, mem_univ _, mem_univ _⟩
      change z ∈ (DifferentialGeometry.Manifold.openSubtypePartialDiffeomorph (𝓡∂ 3) V hV).target
      simpa only [DifferentialGeometry.Manifold.openSubtypePartialDiffeomorph_target] using hz
  refine ⟨Ψ, (hsource y).mpr hy, ?_⟩
  intro z hz
  have hzV := (hsource z).mp hz
  change z.1 = ((φ ((DifferentialGeometry.Manifold.openSubtypePartialDiffeomorph (𝓡∂ 3) V
    hV).symm z) : W.Carrier))
  rw [DifferentialGeometry.Manifold.openSubtypePartialDiffeomorph_symm_apply (𝓡∂ 3) V hV hzV]
  rfl

theorem regularSublevelPiece_isLocalDiffeomorphAt
    (i : ConnectedComponents {x : W.Carrier // f x ≤ c})
    (q : (regularSublevelPiece W f c hf hreg hint i).Piece)
    (hq : f ((regularSublevelPiece W f c hf hreg hint i).map q) < c) :
    IsLocalDiffeomorphAt (𝓡∂ 3) W.model ∞ (regularSublevelPiece W f c hf hreg hint i).map q := by
  let _ := regularSublevelChartedSpace W f c hf hreg hint
  let C := regularSublevelComponent W f c hf hreg hint i
  let q' : C := q
  have h1 : IsLocalDiffeomorphAt (𝓡∂ 3) (𝓡∂ 3) ∞
      (Subtype.val : C → {x : W.Carrier // f x ≤ c}) q' :=
    ⟨DifferentialGeometry.Manifold.openSubtypePartialDiffeomorph (𝓡∂ 3) C ⟨q'⟩, mem_univ _,
      fun _ _ => rfl⟩
  exact h1.comp W.model W.Carrier (isLocalDiffeomorphAt_regularSublevel_val W f c hf hreg hint q'.1 hq)

end Local

theorem exists_pieces_of_regular_sublevel_isLocalDiffeomorphAt (W : CompactCarrier.{u})
    (f : W.Carrier → ℝ) (c : ℝ) (hf : ContMDiff W.model 𝓘(ℝ, ℝ) ∞ f)
    (hreg : ∀ x, f x = c → mfderiv W.model 𝓘(ℝ, ℝ) f x ≠ 0)
    (hint : ∀ x, f x = c → x ∈ W.interior) :
    ∃ (m : ℕ) (P : Fin m → PieceEmbedding W),
      (⋃ k, range (P k).map) = {x | f x ≤ c} ∧
      Pairwise (fun k k' => Disjoint (range (P k).map) (range (P k').map)) ∧
      (∀ k q, (𝓡∂ 3).IsBoundaryPoint q ↔
        (W.model.IsBoundaryPoint ((P k).map q) ∨ f ((P k).map q) = c)) ∧
      (∀ k q, f ((P k).map q) < c → IsLocalDiffeomorphAt (𝓡∂ 3) W.model ∞ (P k).map q) ∧
      ∀ k q, W.model.IsBoundaryPoint ((P k).map q) →
        IsLocalDiffeomorphAt (𝓡∂ 3) W.model ∞ (P k).map q := by
  have := locallyConnectedSpace_regularSublevel W f c hf hreg hint
  have := compactSpace_regularSublevel W f c hf.continuous
  let e := Finite.equivFin (ConnectedComponents {x : W.Carrier // f x ≤ c})
  have hlt : ∀ k q, f ((regularSublevelPiece W f c hf hreg hint (e.symm k)).map q) < c →
      IsLocalDiffeomorphAt (𝓡∂ 3) W.model ∞
        (regularSublevelPiece W f c hf hreg hint (e.symm k)).map q :=
    fun k q hq => regularSublevelPiece_isLocalDiffeomorphAt W f c hf hreg hint (e.symm k) q hq
  refine ⟨Nat.card (ConnectedComponents {x : W.Carrier // f x ≤ c}),
    fun k => regularSublevelPiece W f c hf hreg hint (e.symm k), ?_, ?_, ?_, hlt, ?_⟩
  · ext x
    simp only [mem_iUnion, range_regularSublevelPiece, mem_ofPred_eq]
    constructor
    · rintro ⟨k, y, -, rfl⟩
      exact y.2
    · intro hx
      refine ⟨e (ConnectedComponents.mk ⟨x, hx⟩), ⟨x, hx⟩, ?_, rfl⟩
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Equiv.symm_apply_apply]
  · intro k k' hkk'
    rw [range_regularSublevelPiece, range_regularSublevelPiece]
    refine (Set.disjoint_image_iff Subtype.val_injective).mpr (Disjoint.preimage _ ?_)
    exact disjoint_singleton.mpr (fun h => hkk' (e.symm.injective h))
  · intro k q
    exact regularSublevelPiece_isBoundaryPoint_iff (i := e.symm k) (q := q)
  · intro k q hb
    refine hlt k q (lt_of_le_of_ne ?_ ?_)
    · exact (show regularSublevelComponent W f c hf hreg hint (e.symm k) from q).1.2
    · intro heq
      have hi : W.model.IsInteriorPoint ((regularSublevelPiece W f c hf hreg hint (e.symm k)).map q) :=
        hint _ heq
      exact ((W.model.isInteriorPoint_iff_not_isBoundaryPoint _).mp hi) hb


end DifferentialGeometry.Topology.Manifold
