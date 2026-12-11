module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.ClosedTriangleGeometryFlatMoves
public import DifferentialGeometry.Geometry.Euclidean.EuclideanTriangleGroup
public import DifferentialGeometry.Analysis.Complex.Circle
import all Mathlib.Algebra.CharZero.Defs
import all Mathlib.Algebra.EuclideanDomain.Basic
import all Mathlib.Algebra.EuclideanDomain.Field
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Int.Defs
import all Mathlib.Algebra.Group.Nat.Defs
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.GroupWithZero.NeZero
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Order.Group.Defs
import all Mathlib.Algebra.Order.Group.Int
import all Mathlib.Algebra.Order.GroupWithZero.Basic
import all Mathlib.Algebra.Order.GroupWithZero.Defs
import all Mathlib.Algebra.Order.Monoid.Defs
import all Mathlib.Algebra.Order.Ring.Defs
import all Mathlib.Algebra.Order.Ring.Int
import all Mathlib.Algebra.Order.Ring.Star
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Int.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.CStarAlgebra.Classes
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.RCLike.Lemmas
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Basic.FunLike.Equiv
import all Mathlib.Data.Int.Order.Basic
import all Mathlib.Algebra.Order.Star.Int
import all Mathlib.Data.Nat.Basic
import all Mathlib.Order.Notation
import all Mathlib.Tactic.CancelDenoms.Core
import all Mathlib.Tactic.Linarith.Lemmas
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Ineq
import all Mathlib.Tactic.NormNum.Inv
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.Metrizable.Basic

@[expose] public section

set_option autoImplicit false

noncomputable section
open Set Complex
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold DifferentialGeometry.Geometry
open scoped Topology ComplexConjugate ContDiff Manifold

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.ClosedTriangleGeometryFlatReduce




section SectorsT

variable {σ : Euclidean.EuclidShape} (D : σ.toCompactShape.FoldData)

theorem mem_triangle_of_discOne {z : ℂ} (hd : z ∈ ClosedTriangleGeometryFlatDiscs.discOne D) (h0 : 0 ≤ arg (σ.rotOne z))
    (h1 : arg (σ.rotOne z) ≤ σ.θ₁) : z ∈ σ.triangle := by
  intro i
  fin_cases i
  · have := ClosedTriangleGeometryFlatDiscs.wallSide_zero_of_mem_discOne D hd
    change 0 ≤ σ.wallSide 0 z
    linarith only [this, ClosedTriangleGeometryFlatDiscs.rhoZero_pos (σ := σ)]
  · change 0 ≤ σ.wallSide 1 z
    rw [σ.wallSide_one_eq_im_rotOne]
    exact arg_nonneg_iff.mp h0
  · change 0 ≤ σ.wallSide 2 z
    rw [σ.wallSide_two_eq_rotOne]
    linarith only [Complex.im_rot_nonpos_of_arg_le σ.θ₁_pos σ.θ₁_le h0 h1]

theorem mem_triangle_of_discTwo {z : ℂ} (hd : z ∈ ClosedTriangleGeometryFlatDiscs.discTwo D) (h0 : 0 ≤ arg (σ.rotTwo z))
    (h1 : arg (σ.rotTwo z) ≤ σ.θ₂) : z ∈ σ.triangle := by
  intro i
  fin_cases i
  · change 0 ≤ σ.wallSide 0 z
    rw [σ.wallSide_zero_eq_rotTwo]
    linarith only [Complex.im_rot_nonpos_of_arg_le σ.θ₂_pos σ.θ₂_le h0 h1]
  · have := ClosedTriangleGeometryFlatDiscs.wallSide_one_of_mem_discTwo D hd
    change 0 ≤ σ.wallSide 1 z
    linarith only [this, ClosedTriangleGeometryFlatDiscs.rhoZero_pos (σ := σ)]
  · exact arg_nonneg_iff.mp h0

theorem mem_triangle_of_discThree {z : ℂ} (hd : z ∈ ClosedTriangleGeometryFlatDiscs.discThree D) (h0 : 0 ≤ arg z)
    (h1 : arg z ≤ σ.θ₃) : z ∈ σ.triangle := by
  intro i
  fin_cases i
  · exact arg_nonneg_iff.mp h0
  · change 0 ≤ σ.wallSide 1 z
    rw [σ.wallSide_one_eq_rotThree]
    linarith only [Complex.im_rot_nonpos_of_arg_le σ.θ₃_pos σ.θ₃_le h0 h1]
  · have := ClosedTriangleGeometryFlatDiscs.wallSide_two_of_mem_discThree D hd
    change 0 ≤ σ.wallSide 2 z
    linarith only [this, ClosedTriangleGeometryFlatDiscs.rhoZero_pos (σ := σ)]

theorem refl_one_mem_triangle {z : ℂ} (hd : z ∈ ClosedTriangleGeometryFlatDiscs.discOne D) (h0 : -σ.θ₁ ≤ arg (σ.rotOne z))
    (h1 : arg (σ.rotOne z) < 0) : σ.refl 1 z ∈ σ.triangle := by
  have ha := Complex.arg_conj_of_neg h1
  apply mem_triangle_of_discOne D (ClosedTriangleGeometryFlatFold.refl_one_mem_discOne D hd)
  · rw [σ.rotOne_refl_one, ha]; linarith only [h1]
  · rw [σ.rotOne_refl_one, ha]; linarith only [h0]

theorem conj_mem_triangle_of_discTwo {z : ℂ} (hd : z ∈ ClosedTriangleGeometryFlatDiscs.discTwo D)
    (h0 : σ.θ₂ < arg (σ.rotTwo z)) (h1 : arg (σ.rotTwo z) < 2 * σ.θ₂) :
    conj z ∈ σ.triangle := by
  have hθ := σ.θ₂_pos
  have hθ' := σ.θ₂_le
  have hw : σ.rotTwo z ≠ 0 := by
    intro h; rw [h, arg_zero] at h0; linarith only [h0, hθ]
  have hcw : conj (σ.rotTwo z) ≠ 0 := (map_ne_zero _).2 hw
  have hneg : arg (conj (σ.rotTwo z)) = -arg (σ.rotTwo z) := by
    rw [arg_conj, ite_eq_right_iff.mpr (fun h' => absurd h' (by linarith only [h1, hθ', Real.pi_pos, h']))]
  have hr : σ.rotTwo (conj z) = exp ((2 * σ.θ₂ : ℝ) * I) * conj (σ.rotTwo z) := by
    have := σ.rotTwo_refl_zero z
    change σ.rotTwo (conj z) = _ at this
    rw [this]
    congr 2
    push_cast
    ring
  have harg : arg (σ.rotTwo (conj z)) = 2 * σ.θ₂ - arg (σ.rotTwo z) := by
    rw [hr, Complex.arg_exp_mul_of_mem hcw (by rw [hneg]; linarith only [h1, Real.pi_pos])
      (by rw [hneg]; linarith only [h0, hθ', Real.pi_pos]), hneg]
    ring
  apply mem_triangle_of_discTwo D (ClosedTriangleGeometryFlatLifts.conj_mem_discTwo D hd)
  · rw [harg]; linarith only [h1]
  · rw [harg]; linarith only [h0]

theorem conj_mem_triangle_of_discThree {z : ℂ} (hd : z ∈ ClosedTriangleGeometryFlatDiscs.discThree D)
    (h0 : -σ.θ₃ ≤ arg z) (h1 : arg z < 0) : conj z ∈ σ.triangle := by
  have ha := Complex.arg_conj_of_neg h1
  apply mem_triangle_of_discThree D (ClosedTriangleGeometryFlatLifts.conj_mem_discThree D hd)
  · rw [ha]; linarith only [h1]
  · rw [ha]; linarith only [h0]

theorem ne_vertices_of_discOne {z : ℂ} (hd : z ∈ ClosedTriangleGeometryFlatDiscs.discOne D) (h : σ.rotOne z ≠ 0) :
    z ≠ 0 ∧ z ≠ σ.vertexOne ∧ z ≠ σ.vertexTwo := by
  refine ⟨fun h0 => ?_, fun h1 => h (by rw [h1, σ.rotOne_vertexOne]), fun h2 => ?_⟩
  · apply disjoint_left.mp (ClosedTriangleGeometryFlatDiscs.disjoint_discOne_discThree D) hd
    change ‖z‖ < _; rw [h0, norm_zero]; exact ClosedTriangleGeometryFlatDiscs.radThree_pos D
  · apply disjoint_left.mp (ClosedTriangleGeometryFlatDiscs.disjoint_discOne_discTwo D) hd
    change ‖z - σ.vertexTwo‖ < _; rw [h2, sub_self, norm_zero]; exact ClosedTriangleGeometryFlatDiscs.radTwo_pos D

theorem ne_vertices_of_discTwo {z : ℂ} (hd : z ∈ ClosedTriangleGeometryFlatDiscs.discTwo D) (h : σ.rotTwo z ≠ 0) :
    z ≠ 0 ∧ z ≠ σ.vertexOne ∧ z ≠ σ.vertexTwo := by
  refine ⟨fun h0 => ?_, fun h1 => ?_, fun h2 => h (by rw [h2, σ.rotTwo_vertexTwo])⟩
  · apply disjoint_left.mp (ClosedTriangleGeometryFlatDiscs.disjoint_discTwo_discThree D) hd
    change ‖z‖ < _; rw [h0, norm_zero]; exact ClosedTriangleGeometryFlatDiscs.radThree_pos D
  · apply disjoint_left.mp (ClosedTriangleGeometryFlatDiscs.disjoint_discOne_discTwo D) _ hd
    change ‖z - σ.vertexOne‖ < _; rw [h1, sub_self, norm_zero]; exact ClosedTriangleGeometryFlatDiscs.radOne_pos D

theorem ne_vertices_of_discThree {z : ℂ} (hd : z ∈ ClosedTriangleGeometryFlatDiscs.discThree D) (h : z ≠ 0) :
    z ≠ 0 ∧ z ≠ σ.vertexOne ∧ z ≠ σ.vertexTwo := by
  refine ⟨h, fun h1 => ?_, fun h2 => ?_⟩
  · apply disjoint_left.mp (ClosedTriangleGeometryFlatDiscs.disjoint_discOne_discThree D) _ hd
    change ‖z - σ.vertexOne‖ < _; rw [h1, sub_self, norm_zero]; exact ClosedTriangleGeometryFlatDiscs.radOne_pos D
  · apply disjoint_left.mp (ClosedTriangleGeometryFlatDiscs.disjoint_discTwo_discThree D) _ hd
    change ‖z - σ.vertexTwo‖ < _; rw [h2, sub_self, norm_zero]; exact ClosedTriangleGeometryFlatDiscs.radTwo_pos D

theorem ne_vertices_of_intT {z : ℂ} (h : z ∈ ClosedTriangleGeometryFlatPatches.intT σ) :
    z ≠ 0 ∧ z ≠ σ.vertexOne ∧ z ≠ σ.vertexTwo :=
  ⟨ClosedTriangleGeometryFlatPatches.ne_zero_of_mem_intT h, ClosedTriangleGeometryFlatWalls.ne_vertexOne_of_mem_intT h, ClosedTriangleGeometryFlatWalls.ne_vertexTwo_of_mem_intT h⟩

theorem ne_zero_of_main {z : ℂ} (hm : z ∈ ClosedTriangleGeometryFlatPatches.mainSet D) : z ≠ 0 := by
  have hk := ClosedTriangleGeometryFlatDiscs.kap_pos D
  rintro rfl
  rcases hm with ((h | h) | h) | h
  · exact ClosedTriangleGeometryFlatPatches.ne_zero_of_mem_intT h rfl
  · have := h.2.1; rw [σ.wallSide_one_zero] at this; linarith only [this, hk]
  · have := h.2.1; rw [σ.wallSide_zero_zero] at this; linarith only [this, hk]
  · have := h.2.1; rw [σ.wallSide_zero_zero] at this; linarith only [this, hk]

end SectorsT

def reducedSet (K : ClosedTriangleGeometryFlatLifts.FlatDatum) : Set ModelCoordinates :=
  {y | SolidTorus.planeOf y = K.σ.vertexOne ∨ SolidTorus.planeOf y = K.σ.vertexTwo ∨ SolidTorus.planeOf y = 0 ∨
    (SolidTorus.planeOf y ∈ K.σ.triangle ∧ SolidTorus.planeOf y ≠ 0 ∧ SolidTorus.planeOf y ≠ K.σ.vertexOne ∧
      SolidTorus.planeOf y ≠ K.σ.vertexTwo) ∨
    (conj (SolidTorus.planeOf y) ∈ K.σ.triangle ∧ conj (SolidTorus.planeOf y) ≠ 0 ∧ conj (SolidTorus.planeOf y) ≠ K.σ.vertexOne ∧
      conj (SolidTorus.planeOf y) ≠ K.σ.vertexTwo)}

section Iterate

variable {W : CompactCarrier.{u}} {d : Seifert.Data.SeifertData} (C : BlockCharts.SeifertBlockCharts W d)
  (hc : d.ports = 0) (h3 : d.cones.length = 3) (K : ClosedTriangleGeometryFlatLifts.FlatDatum)

theorem discOne_subset_domain {x : ModelCoordinates} (hd : SolidTorus.planeOf x ∈ ClosedTriangleGeometryFlatDiscs.discOne K.D) :
    x ∈ ClosedTriangleGeometryFlatFold.flatDomain K := by
  change SolidTorus.planeOf x ∈ ClosedTriangleGeometryFlatFold.flatBase K
  simp only [ClosedTriangleGeometryFlatFold.flatBase, mem_union]
  exact Or.inl (Or.inl (Or.inl (Or.inr hd)))

theorem discTwo_subset_domain {x : ModelCoordinates} (hd : SolidTorus.planeOf x ∈ ClosedTriangleGeometryFlatDiscs.discTwo K.D) :
    x ∈ ClosedTriangleGeometryFlatFold.flatDomain K := by
  change SolidTorus.planeOf x ∈ ClosedTriangleGeometryFlatFold.flatBase K
  simp only [ClosedTriangleGeometryFlatFold.flatBase, mem_union]
  exact Or.inl (Or.inr hd)

theorem discThree_subset_domain {x : ModelCoordinates} (hd : SolidTorus.planeOf x ∈ ClosedTriangleGeometryFlatDiscs.discThree K.D) :
    x ∈ ClosedTriangleGeometryFlatFold.flatDomain K := by
  change SolidTorus.planeOf x ∈ ClosedTriangleGeometryFlatFold.flatBase K
  simp only [ClosedTriangleGeometryFlatFold.flatBase, mem_union]
  exact Or.inr hd

theorem iterate_screwOne {x : ModelCoordinates} (hd : SolidTorus.planeOf x ∈ ClosedTriangleGeometryFlatDiscs.discOne K.D) (k : ℕ) :
    ClosedTriangleGeometryRelation.FoldRel K.m.coneProfile.metric (ClosedTriangleGeometryFlatFold.flatDomain K) (ClosedTriangleGeometryFlatFold.flatMap C hc h3 K) x (K.screwOne^[k] x) ∧
      SolidTorus.planeOf (K.screwOne^[k] x) ∈ ClosedTriangleGeometryFlatDiscs.discOne K.D ∧
      K.σ.rotOne (SolidTorus.planeOf (K.screwOne^[k] x)) =
        (Circle.exp (-2 * Real.pi / K.σ.p₁) : ℂ) ^ k * K.σ.rotOne (SolidTorus.planeOf x) := by
  induction k with
  | zero => exact ⟨ClosedTriangleGeometryRelation.FoldRel.refl (ClosedTriangleGeometryFlatFold.flatDomain K).isOpen (discOne_subset_domain K hd), hd,
      by simp only [Function.iterate_zero_apply, pow_zero, one_mul]⟩
  | succ k ih =>
    obtain ⟨hr, hd', hrot⟩ := ih
    rw [Function.iterate_succ_apply']
    refine ⟨hr.trans (ClosedTriangleGeometryFlatMoves.foldRel_screwOne C hc h3 K hd'), K.screwOne_mem_discOne hd', ?_⟩
    rw [K.rotOne_screwOne, hrot, pow_succ]
    ring

theorem iterate_screwTwo {x : ModelCoordinates} (hd : SolidTorus.planeOf x ∈ ClosedTriangleGeometryFlatDiscs.discTwo K.D) (k : ℕ) :
    ClosedTriangleGeometryRelation.FoldRel K.m.coneProfile.metric (ClosedTriangleGeometryFlatFold.flatDomain K) (ClosedTriangleGeometryFlatFold.flatMap C hc h3 K) x (K.screwTwo^[k] x) ∧
      SolidTorus.planeOf (K.screwTwo^[k] x) ∈ ClosedTriangleGeometryFlatDiscs.discTwo K.D ∧
      K.σ.rotTwo (SolidTorus.planeOf (K.screwTwo^[k] x)) =
        (Circle.exp (-2 * Real.pi / K.σ.p₂) : ℂ) ^ k * K.σ.rotTwo (SolidTorus.planeOf x) := by
  induction k with
  | zero => exact ⟨ClosedTriangleGeometryRelation.FoldRel.refl (ClosedTriangleGeometryFlatFold.flatDomain K).isOpen (discTwo_subset_domain K hd), hd,
      by simp only [Function.iterate_zero_apply, pow_zero, one_mul]⟩
  | succ k ih =>
    obtain ⟨hr, hd', hrot⟩ := ih
    rw [Function.iterate_succ_apply']
    refine ⟨hr.trans (ClosedTriangleGeometryFlatMoves.foldRel_screwTwo C hc h3 K hd'), K.screwTwo_mem_discTwo hd', ?_⟩
    rw [K.rotTwo_screwTwo, hrot, pow_succ]
    ring

theorem iterate_screwThree {x : ModelCoordinates} (hd : SolidTorus.planeOf x ∈ ClosedTriangleGeometryFlatDiscs.discThree K.D) (k : ℕ) :
    ClosedTriangleGeometryRelation.FoldRel K.m.coneProfile.metric (ClosedTriangleGeometryFlatFold.flatDomain K) (ClosedTriangleGeometryFlatFold.flatMap C hc h3 K) x (K.screwThree^[k] x) ∧
      SolidTorus.planeOf (K.screwThree^[k] x) ∈ ClosedTriangleGeometryFlatDiscs.discThree K.D ∧
      SolidTorus.planeOf (K.screwThree^[k] x) =
        (Circle.exp (-2 * Real.pi / K.σ.p₃) : ℂ) ^ k * SolidTorus.planeOf x := by
  induction k with
  | zero => exact ⟨ClosedTriangleGeometryRelation.FoldRel.refl (ClosedTriangleGeometryFlatFold.flatDomain K).isOpen (discThree_subset_domain K hd), hd,
      by simp only [Function.iterate_zero_apply, pow_zero, one_mul]⟩
  | succ k ih =>
    obtain ⟨hr, hd', hrot⟩ := ih
    rw [Function.iterate_succ_apply']
    refine ⟨hr.trans (ClosedTriangleGeometryFlatMoves.foldRel_screwThree C hc h3 K hd'), K.screwThree_mem_discThree hd', ?_⟩
    rw [K.planeOf_screwThree, hrot, pow_succ]
    ring

theorem exists_reduced_discOne {x : ModelCoordinates} (hd : SolidTorus.planeOf x ∈ ClosedTriangleGeometryFlatDiscs.discOne K.D) :
    ∃ y, ClosedTriangleGeometryRelation.FoldRel K.m.coneProfile.metric (ClosedTriangleGeometryFlatFold.flatDomain K) (ClosedTriangleGeometryFlatFold.flatMap C hc h3 K) x y ∧
      y ∈ reducedSet K := by
  by_cases h : K.σ.rotOne (SolidTorus.planeOf x) = 0
  · exact ⟨x, ClosedTriangleGeometryRelation.FoldRel.refl (ClosedTriangleGeometryFlatFold.flatDomain K).isOpen (discOne_subset_domain K hd),
      Or.inl ((Geometry.Euclidean.EuclidShape.rotOne_eq_zero_iff K.σ).1 h)⟩
  have hθ := K.σ.θ₁_pos
  have hθ' := K.σ.θ₁_le
  obtain ⟨k, hk1, hk2⟩ := Complex.exists_rot_window (a := -K.σ.θ₁) K.p₁_pos K.σ.θ₁_mul
    (by linarith only [K.σ.θ₁_le, Real.pi_pos]) (by linarith only [K.σ.θ₁_le, Real.pi_pos]) h
  obtain ⟨hr, hd', hrot⟩ := iterate_screwOne C hc h3 K hd k
  rw [← hrot] at hk1 hk2
  have hne : K.σ.rotOne (SolidTorus.planeOf (K.screwOne^[k] x)) ≠ 0 := by
    rw [hrot]; exact DifferentialGeometry.Analysis.Complex.circle_pow_mul_ne_zero _ _ h
  by_cases hs : 0 ≤ arg (K.σ.rotOne (SolidTorus.planeOf (K.screwOne^[k] x)))
  · obtain ⟨n0, n1, n2⟩ := ne_vertices_of_discOne K.D hd' hne
    exact ⟨_, hr, Or.inr (Or.inr (Or.inr (Or.inl
      ⟨mem_triangle_of_discOne K.D hd' hs (by linarith only [hk2]), n0, n1, n2⟩)))⟩
  · push Not at hs
    refine ⟨K.screwThree (K.screwOne^[k] x),
      hr.trans (ClosedTriangleGeometryFlatMoves.foldRel_screwThree_discOne C hc h3 K hd'), ?_⟩
    have hT := refl_one_mem_triangle K.D hd' hk1 hs
    have hd'' := ClosedTriangleGeometryFlatFold.refl_one_mem_discOne K.D hd'
    have hne' : K.σ.rotOne (K.σ.refl 1 (SolidTorus.planeOf (K.screwOne^[k] x))) ≠ 0 := by
      rw [K.σ.rotOne_refl_one, map_ne_zero]; exact hne
    obtain ⟨n0, n1, n2⟩ := ne_vertices_of_discOne K.D hd'' hne'
    refine Or.inr (Or.inr (Or.inr (Or.inr ?_)))
    rw [K.conj_planeOf_screwThree]
    exact ⟨hT, n0, n1, n2⟩

theorem exists_reduced_discTwo {x : ModelCoordinates} (hd : SolidTorus.planeOf x ∈ ClosedTriangleGeometryFlatDiscs.discTwo K.D) :
    ∃ y, ClosedTriangleGeometryRelation.FoldRel K.m.coneProfile.metric (ClosedTriangleGeometryFlatFold.flatDomain K) (ClosedTriangleGeometryFlatFold.flatMap C hc h3 K) x y ∧
      y ∈ reducedSet K := by
  by_cases h : K.σ.rotTwo (SolidTorus.planeOf x) = 0
  · exact ⟨x, ClosedTriangleGeometryRelation.FoldRel.refl (ClosedTriangleGeometryFlatFold.flatDomain K).isOpen (discTwo_subset_domain K hd),
      Or.inr (Or.inl ((Geometry.Euclidean.EuclidShape.rotTwo_eq_zero_iff K.σ).1 h))⟩
  have hθ := K.σ.θ₂_pos
  have hθ' := K.σ.θ₂_le
  obtain ⟨k, hk1, hk2⟩ := Complex.exists_rot_window (a := 0) K.p₂_pos K.σ.θ₂_mul
    (by linarith only [Real.pi_pos]) (by linarith only [K.σ.θ₂_le, Real.pi_pos]) h
  obtain ⟨hr, hd', hrot⟩ := iterate_screwTwo C hc h3 K hd k
  rw [← hrot] at hk1 hk2
  have hne : K.σ.rotTwo (SolidTorus.planeOf (K.screwTwo^[k] x)) ≠ 0 := by
    rw [hrot]; exact DifferentialGeometry.Analysis.Complex.circle_pow_mul_ne_zero _ _ h
  refine ⟨_, hr, ?_⟩
  by_cases hs : arg (K.σ.rotTwo (SolidTorus.planeOf (K.screwTwo^[k] x))) ≤ K.σ.θ₂
  · obtain ⟨n0, n1, n2⟩ := ne_vertices_of_discTwo K.D hd' hne
    exact Or.inr (Or.inr (Or.inr (Or.inl
      ⟨mem_triangle_of_discTwo K.D hd' hk1 hs, n0, n1, n2⟩)))
  · push Not at hs
    have hT := conj_mem_triangle_of_discTwo K.D hd' hs (by linarith only [hk2])
    have hd'' := ClosedTriangleGeometryFlatLifts.conj_mem_discTwo K.D hd'
    have hne' : K.σ.rotTwo (conj (SolidTorus.planeOf (K.screwTwo^[k] x))) ≠ 0 := by
      have := K.σ.rotTwo_refl_zero (SolidTorus.planeOf (K.screwTwo^[k] x))
      change K.σ.rotTwo (conj _) = _ at this
      rw [this]
      exact mul_ne_zero (Complex.exp_ne_zero _) ((map_ne_zero _).2 hne)
    obtain ⟨n0, n1, n2⟩ := ne_vertices_of_discTwo K.D hd'' hne'
    exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hT, n0, n1, n2⟩)))

theorem exists_reduced_discThree {x : ModelCoordinates} (hd : SolidTorus.planeOf x ∈ ClosedTriangleGeometryFlatDiscs.discThree K.D) :
    ∃ y, ClosedTriangleGeometryRelation.FoldRel K.m.coneProfile.metric (ClosedTriangleGeometryFlatFold.flatDomain K) (ClosedTriangleGeometryFlatFold.flatMap C hc h3 K) x y ∧
      y ∈ reducedSet K := by
  by_cases h : SolidTorus.planeOf x = 0
  · exact ⟨x, ClosedTriangleGeometryRelation.FoldRel.refl (ClosedTriangleGeometryFlatFold.flatDomain K).isOpen (discThree_subset_domain K hd),
      Or.inr (Or.inr (Or.inl h))⟩
  have hθ := K.σ.θ₃_pos
  have hθ' := K.σ.θ₃_le
  obtain ⟨k, hk1, hk2⟩ := Complex.exists_rot_window (a := -K.σ.θ₃) K.p₃_pos K.σ.θ₃_mul
    (by linarith only [K.σ.θ₃_le, Real.pi_pos]) (by linarith only [K.σ.θ₃_le, Real.pi_pos]) h
  obtain ⟨hr, hd', hrot⟩ := iterate_screwThree C hc h3 K hd k
  rw [← hrot] at hk1 hk2
  have hne : SolidTorus.planeOf (K.screwThree^[k] x) ≠ 0 := by
    rw [hrot]; exact DifferentialGeometry.Analysis.Complex.circle_pow_mul_ne_zero _ _ h
  refine ⟨_, hr, ?_⟩
  by_cases hs : 0 ≤ arg (SolidTorus.planeOf (K.screwThree^[k] x))
  · obtain ⟨n0, n1, n2⟩ := ne_vertices_of_discThree K.D hd' hne
    exact Or.inr (Or.inr (Or.inr (Or.inl
      ⟨mem_triangle_of_discThree K.D hd' hs (by linarith only [hk2]), n0, n1, n2⟩)))
  · push Not at hs
    have hT := conj_mem_triangle_of_discThree K.D hd' hk1 hs
    obtain ⟨n0, n1, n2⟩ := ne_vertices_of_discThree K.D (ClosedTriangleGeometryFlatLifts.conj_mem_discThree K.D hd')
      ((map_ne_zero _).2 hne)
    exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hT, n0, n1, n2⟩)))

end Iterate

section Reduce

variable {W : CompactCarrier.{u}} {d : Seifert.Data.SeifertData} (C : BlockCharts.SeifertBlockCharts W d)
  (hc : d.ports = 0) (h3 : d.cones.length = 3)
  (h0 : d.orbChi = 0) (D : (C.closedEuclidShape hc h3 h0).toCompactShape.FoldData)

set_option hygiene false in
local notation "𝒦" => ClosedTriangleGeometryFlatFold.flatDatum C hc h3 h0 D

theorem planeOf_screwThree_symm (K : ClosedTriangleGeometryFlatLifts.FlatDatum) (x : ModelCoordinates) :
    SolidTorus.planeOf (K.screwThree.symm x) = K.σ.refl 1 (conj (SolidTorus.planeOf x)) := by
  rw [ClosedTriangleGeometryFlatLifts.FlatDatum.screwThree_symm, ClosedTriangleGeometryFlatLifts.FlatDatum.rotThreeInv, SolidTorus.planeOf_ofPlane]

theorem planeOf_screwTwo_symm (K : ClosedTriangleGeometryFlatLifts.FlatDatum) (x : ModelCoordinates) :
    SolidTorus.planeOf (K.screwTwo.symm x) = conj (K.σ.refl 2 (SolidTorus.planeOf x)) := by
  rw [ClosedTriangleGeometryFlatLifts.FlatDatum.screwTwo_symm, ClosedTriangleGeometryFlatLifts.FlatDatum.rotTwoInv, SolidTorus.planeOf_ofPlane]

theorem planeOf_screwTwo_eq (K : ClosedTriangleGeometryFlatLifts.FlatDatum) (x : ModelCoordinates) :
    SolidTorus.planeOf (K.screwTwo x) = K.σ.refl 2 (conj (SolidTorus.planeOf x)) := by
  have h := planeOf_screwTwo_symm K (K.screwTwo x)
  rw [Diffeomorph.symm_apply_apply] at h
  rw [h, Complex.conj_conj, K.σ.refl_refl]

theorem exists_foldRel_reduced {y : ModelCoordinates} (hy : y ∈ ClosedTriangleGeometryFlatFold.flatDomain (𝒦)) :
    ∃ y₀, ClosedTriangleGeometryRelation.FoldRel (𝒦).m.coneProfile.metric (ClosedTriangleGeometryFlatFold.flatDomain (𝒦)) (ClosedTriangleGeometryFlatFold.flatMap C hc h3 (𝒦)) y y₀ ∧
      y₀ ∈ reducedSet (𝒦) := by
  have hN := (ClosedTriangleGeometryFlatFold.flatDomain (𝒦)).isOpen
  change SolidTorus.planeOf y ∈ ClosedTriangleGeometryFlatFold.flatBase (𝒦) at hy
  simp only [ClosedTriangleGeometryFlatFold.flatBase, mem_union, mem_ofPred_eq] at hy
  rcases hy with ((((hm | hm) | hd) | hd) | hd) | hd
  · by_cases hT : SolidTorus.planeOf y ∈ (𝒦).σ.triangle
    · obtain ⟨n1, n2⟩ := ClosedTriangleGeometryFlatLifts.FlatDatum.mainSet_ne_vertex hm
      exact ⟨y, ClosedTriangleGeometryRelation.FoldRel.refl hN (by
        change SolidTorus.planeOf y ∈ ClosedTriangleGeometryFlatFold.flatBase (𝒦); exact ClosedTriangleGeometryFlatMoves.main_subset_flatBase _ hm),
        Or.inr (Or.inr (Or.inr (Or.inl ⟨hT, ne_zero_of_main _ hm, n1, n2⟩)))⟩
    rcases hm with ((h | h) | h) | h
    · exact absurd (ClosedTriangleGeometryFlatPatches.intT_subset_triangle h) hT
    · have hi := ClosedTriangleGeometryFlatPatches.refl_mem_intT_of_patchZero _ h hT
      exact ⟨y, ClosedTriangleGeometryRelation.FoldRel.refl hN (by
          change SolidTorus.planeOf y ∈ ClosedTriangleGeometryFlatFold.flatBase (𝒦); exact ClosedTriangleGeometryFlatMoves.main_subset_flatBase _ (Or.inl (Or.inl
            (Or.inr h)))),
        Or.inr (Or.inr (Or.inr (Or.inr ⟨ClosedTriangleGeometryFlatPatches.intT_subset_triangle hi, ne_vertices_of_intT hi⟩)))⟩
    · have hi := ClosedTriangleGeometryFlatPatches.refl_mem_intT_of_patchOne _ h hT
      refine ⟨(𝒦).screwThree y, ClosedTriangleGeometryFlatMoves.foldRel_screwThree_patchOne C hc h3 h0 D h, ?_⟩
      refine Or.inr (Or.inr (Or.inr (Or.inr ?_)))
      rw [ClosedTriangleGeometryFlatLifts.FlatDatum.conj_planeOf_screwThree]
      exact ⟨ClosedTriangleGeometryFlatPatches.intT_subset_triangle hi, ne_vertices_of_intT hi⟩
    · have hi := ClosedTriangleGeometryFlatPatches.refl_mem_intT_of_patchTwo _ h hT
      refine ⟨(𝒦).screwTwo.symm y, ClosedTriangleGeometryFlatMoves.foldRel_screwTwoInv_patchTwo C hc h3 h0 D h, ?_⟩
      refine Or.inr (Or.inr (Or.inr (Or.inr ?_)))
      rw [planeOf_screwTwo_symm, Complex.conj_conj]
      exact ⟨ClosedTriangleGeometryFlatPatches.intT_subset_triangle hi, ne_vertices_of_intT hi⟩
  · by_cases hT : conj (SolidTorus.planeOf y) ∈ (𝒦).σ.triangle
    · obtain ⟨n1, n2⟩ := ClosedTriangleGeometryFlatLifts.FlatDatum.mainSet_ne_vertex hm
      exact ⟨y, ClosedTriangleGeometryRelation.FoldRel.refl hN (by
        change SolidTorus.planeOf y ∈ ClosedTriangleGeometryFlatFold.flatBase (𝒦); exact ClosedTriangleGeometryFlatMoves.conjMain_subset_flatBase _ hm),
        Or.inr (Or.inr (Or.inr (Or.inr ⟨hT, ne_zero_of_main _ hm, n1, n2⟩)))⟩
    rcases hm with ((h | h) | h) | h
    · exact absurd (ClosedTriangleGeometryFlatPatches.intT_subset_triangle h) hT
    · have hi := ClosedTriangleGeometryFlatPatches.refl_mem_intT_of_patchZero _ h hT
      change conj (conj (SolidTorus.planeOf y)) ∈ _ at hi
      rw [Complex.conj_conj] at hi
      exact ⟨y, ClosedTriangleGeometryRelation.FoldRel.refl hN (by
          change SolidTorus.planeOf y ∈ ClosedTriangleGeometryFlatFold.flatBase (𝒦); exact ClosedTriangleGeometryFlatMoves.main_subset_flatBase _ (Or.inl (Or.inl
            (Or.inl hi)))),
        Or.inr (Or.inr (Or.inr (Or.inl ⟨ClosedTriangleGeometryFlatPatches.intT_subset_triangle hi, ne_vertices_of_intT hi⟩)))⟩
    · have hi := ClosedTriangleGeometryFlatPatches.refl_mem_intT_of_patchOne _ h hT
      have hp : SolidTorus.planeOf ((𝒦).screwThree.symm y) ∈ ClosedTriangleGeometryFlatPatches.patchOne (𝒦).D := by
        rw [planeOf_screwThree_symm]; exact ClosedTriangleGeometryFlatPatches.refl_mem_patchOne _ h
      have hr := ClosedTriangleGeometryFlatMoves.foldRel_screwThree_patchOne C hc h3 h0 D hp
      rw [Diffeomorph.apply_symm_apply] at hr
      refine ⟨(𝒦).screwThree.symm y, hr.symm, Or.inr (Or.inr (Or.inr (Or.inl ?_)))⟩
      rw [planeOf_screwThree_symm]
      exact ⟨ClosedTriangleGeometryFlatPatches.intT_subset_triangle hi, ne_vertices_of_intT hi⟩
    · have hi := ClosedTriangleGeometryFlatPatches.refl_mem_intT_of_patchTwo _ h hT
      have hp : SolidTorus.planeOf ((𝒦).screwTwo y) ∈ ClosedTriangleGeometryFlatPatches.patchTwo (𝒦).D := by
        rw [planeOf_screwTwo_eq]; exact ClosedTriangleGeometryFlatPatches.refl_mem_patchTwo _ h
      have hr := ClosedTriangleGeometryFlatMoves.foldRel_screwTwoInv_patchTwo C hc h3 h0 D hp
      rw [Diffeomorph.symm_apply_apply] at hr
      refine ⟨(𝒦).screwTwo y, hr.symm, Or.inr (Or.inr (Or.inr (Or.inl ?_)))⟩
      rw [planeOf_screwTwo_eq]
      exact ⟨ClosedTriangleGeometryFlatPatches.intT_subset_triangle hi, ne_vertices_of_intT hi⟩
  · exact exists_reduced_discOne C hc h3 _ hd
  · have hd' : SolidTorus.planeOf ((𝒦).screwThree.symm y) ∈ ClosedTriangleGeometryFlatDiscs.discOne (𝒦).D := by
      rw [planeOf_screwThree_symm]
      exact ClosedTriangleGeometryFlatFold.refl_one_mem_discOne _ ((ClosedTriangleGeometryFlatDiscs.mem_discOneMirror_iff _).1 hd)
    have hr := ClosedTriangleGeometryFlatMoves.foldRel_screwThree_discOne C hc h3 _ hd'
    rw [Diffeomorph.apply_symm_apply] at hr
    obtain ⟨y₀, hr₀, hy₀⟩ := exists_reduced_discOne C hc h3 _ hd'
    exact ⟨y₀, hr.symm.trans hr₀, hy₀⟩
  · exact exists_reduced_discTwo C hc h3 _ hd
  · exact exists_reduced_discThree C hc h3 _ hd

end Reduce



end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.ClosedTriangleGeometryFlatReduce
