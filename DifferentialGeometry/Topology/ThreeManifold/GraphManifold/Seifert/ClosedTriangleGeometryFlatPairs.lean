module

public import DifferentialGeometry.Geometry.Euclidean.EuclideanTriangleGroup
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.ClosedTriangleGeometryFlatReduce
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.ClosedTriangleGeometryFlatSurj
public import DifferentialGeometry.Topology.Algebra.Group.BezoutShift
import all Mathlib.Algebra.Algebra.Rat
import all Mathlib.Algebra.CharZero.Defs
import all Mathlib.Algebra.Field.Basic
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.GroupWithZero.NeZero
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Order.Group.Defs
import all Mathlib.Algebra.Order.GroupWithZero.Basic
import all Mathlib.Algebra.Order.Monoid.Defs
import all Mathlib.Algebra.Order.Ring.Defs
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Int.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.CStarAlgebra.Classes
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.RCLike.Lemmas
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Basic.FunLike.Equiv
import all Mathlib.Data.Nat.Basic
import all Mathlib.Order.Notation
import all Mathlib.Tactic.CancelDenoms.Core
import all Mathlib.Tactic.Linarith.Lemmas
import all Mathlib.Tactic.Linarith.Preprocessing
import all Mathlib.Tactic.LinearCombination.Lemmas
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Ineq
import all Mathlib.Tactic.NormNum.Inv
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Positivity.Core
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.Metrizable.Basic

public section

set_option autoImplicit false

noncomputable section
open Set Complex
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold DifferentialGeometry.Geometry
open scoped Topology ComplexConjugate ContDiff Manifold

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert

namespace ClosedTriangleGeometryFlatPairs


theorem exists_int_of_eC_eq {a b : ℝ} (h : eC a = eC b) : ∃ n : ℤ, b = a + n := by
  rw [eC, eC, Circle.exp_eq_exp] at h
  obtain ⟨m, hm⟩ := h
  refine ⟨-m, ?_⟩
  have hπ : (2 * Real.pi) ≠ 0 := by positivity
  push_cast
  have : 2 * Real.pi * (a - b - m) = 0 := by linear_combination hm
  rcases mul_eq_zero.mp this with h | h
  · exact absurd h hπ
  · linear_combination -h

namespace FlatDatum

variable (K : ClosedTriangleGeometryFlatLifts.FlatDatum)

theorem _root_.DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.ClosedTriangleGeometryFlatLifts.FlatDatum.eq_deck_of {y y' : ModelCoordinates} (hp : SolidTorus.planeOf y' = SolidTorus.planeOf y) {n : ℤ}
    (h2 : y' 2 / K.ℓ = y 2 / K.ℓ + n) : y' = K.deck n y := by
  apply SolidTorus.modelCoordinates_ext
  · rw [K.planeOf_deck, hp]
  · rw [K.two_deck]
    have hℓ := K.ℓ_ne
    have h2' := congrArg (fun t : ℝ => t * K.ℓ) h2
    rw [div_mul_cancel₀ _ hℓ, add_mul, div_mul_cancel₀ _ hℓ] at h2'
    linarith

theorem _root_.DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.ClosedTriangleGeometryFlatLifts.FlatDatum.screwOne_vertex {y : ModelCoordinates} (hy : SolidTorus.planeOf y = K.σ.vertexOne) :
    SolidTorus.planeOf (K.screwOne y) = K.σ.vertexOne ∧ K.screwOne y 2 = y 2 - K.ℓ * K.q₁ / K.σ.p₁ := by
  constructor
  · rw [K.planeOf_screwOne, hy, sub_self, mul_zero, add_zero]
  · have h2 := K.two_screw K.σ.vertexOne K.pOne K.q₁ y
    rw [K.coe_pOne] at h2
    change K.screwOne y 2 = _ at h2
    rw [h2, hy, sub_self, mul_zero, sub_zero]
    simp [planeCrossC]

theorem _root_.DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.ClosedTriangleGeometryFlatLifts.FlatDatum.screwTwo_vertex {y : ModelCoordinates} (hy : SolidTorus.planeOf y = K.σ.vertexTwo) :
    SolidTorus.planeOf (K.screwTwo y) = K.σ.vertexTwo ∧ K.screwTwo y 2 = y 2 - K.ℓ * K.q₂ / K.σ.p₂ := by
  constructor
  · rw [K.planeOf_screwTwo, hy, sub_self, mul_zero, add_zero]
  · have h2 := K.two_screw K.σ.vertexTwo K.pTwo K.q₂ y
    rw [K.coe_pTwo] at h2
    change K.screwTwo y 2 = _ at h2
    rw [h2, hy, sub_self, mul_zero, sub_zero]
    simp [planeCrossC]

theorem _root_.DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.ClosedTriangleGeometryFlatLifts.FlatDatum.screwThree_vertex {y : ModelCoordinates} (hy : SolidTorus.planeOf y = 0) :
    SolidTorus.planeOf (K.screwThree y) = 0 ∧ K.screwThree y 2 = y 2 - K.ℓ * K.q₃ / K.σ.p₃ :=
  ⟨by rw [K.planeOf_screwThree, hy, mul_zero], K.two_screwThree y⟩

end FlatDatum

section VertexFibre

variable {W : CompactCarrier.{u}} {d : Seifert.Data.SeifertData} (C : BlockCharts.SeifertBlockCharts W d)
  (hc : d.ports = 0) (h3 : d.cones.length = 3) (K : ClosedTriangleGeometryFlatLifts.FlatDatum)

theorem foldRel_vertex_fibre (S : ModelCoordinates ≃ₘ⟮𝓡 3, 𝓡 3⟯ ModelCoordinates) (v : ℂ)
    {p : ℕ} (hp : 0 < p) {q a b : ℤ} (hb : (p : ℤ) * b - a * q = 1)
    (hS : ∀ y : ModelCoordinates, SolidTorus.planeOf y = v →
      ClosedTriangleGeometryRelation.FoldRel K.m.coneProfile.metric (ClosedTriangleGeometryFlatFold.flatDomain K) (ClosedTriangleGeometryFlatFold.flatMap C hc h3 K) y (S y) ∧
        SolidTorus.planeOf (S y) = v ∧ S y 2 = y 2 - K.ℓ * q / p)
    {y y' : ModelCoordinates} (hy : SolidTorus.planeOf y = v) (hy' : SolidTorus.planeOf y' = v) (n : ℤ)
    (h2 : y' 2 / K.ℓ = y 2 / K.ℓ + n / p) :
    ClosedTriangleGeometryRelation.FoldRel K.m.coneProfile.metric (ClosedTriangleGeometryFlatFold.flatDomain K) (ClosedTriangleGeometryFlatFold.flatMap C hc h3 K) y y' := by
  have hit : ∀ k : ℕ, ClosedTriangleGeometryRelation.FoldRel K.m.coneProfile.metric (ClosedTriangleGeometryFlatFold.flatDomain K) (ClosedTriangleGeometryFlatFold.flatMap C hc h3 K) y
      (S^[k] y) ∧ SolidTorus.planeOf (S^[k] y) = v ∧ (S^[k] y) 2 = y 2 - k * (K.ℓ * q / p) := by
    intro k
    induction k with
    | zero =>
      refine ⟨?_, hy, by simp⟩
      obtain ⟨hr, -, -⟩ := hS y hy
      exact ClosedTriangleGeometryRelation.FoldRel.refl (ClosedTriangleGeometryFlatFold.flatDomain K).isOpen hr.mem_left
    | succ k ih =>
      obtain ⟨hr, hv, h2k⟩ := ih
      obtain ⟨hr', hv', h2'⟩ := hS _ hv
      rw [Function.iterate_succ_apply']
      refine ⟨hr.trans hr', hv', ?_⟩
      rw [h2', h2k]
      push_cast
      ring
  obtain ⟨r, hrp, Q, hkey⟩ :=
    DifferentialGeometry.Topology.Algebra.Group.exists_mod_mul_sub p hp hb n
  obtain ⟨hrel, hv, h2k⟩ := hit r
  have hy'eq : y' = K.deck (n * b - Q * q) (S^[r] y) := by
    apply K.eq_deck_of (by rw [hv, hy'])
    rw [h2k, h2]
    have hℓ := K.ℓ_ne
    have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne'
    have hkey' : (n : ℝ) = -(r : ℝ) * q + p * (n * b - Q * q) := by
      exact_mod_cast hkey
    have e1 : (y 2 - (r : ℝ) * (K.ℓ * q / p)) / K.ℓ = y 2 / K.ℓ - (r : ℝ) * q / p := by
      field_simp
    have e2 : (n : ℝ) / p = -(r : ℝ) * q / p + (n * b - Q * q) := by
      field_simp
      linear_combination hkey'
    rw [e1]
    push_cast
    linear_combination e2
  rw [hy'eq]
  exact hrel.trans (ClosedTriangleGeometryFlatMoves.foldRel_deck C hc h3 K _ hrel.mem_right)

theorem tubeOne_snd_eq {x x' : ModelCoordinates} (K : ClosedTriangleGeometryFlatLifts.FlatDatum)
    (hx : SolidTorus.planeOf x = K.σ.vertexOne) (hx' : SolidTorus.planeOf x' = K.σ.vertexOne)
    (h : K.tubeOne x = K.tubeOne x') : ∃ n : ℤ, x' 2 / K.ℓ = x 2 / K.ℓ + n / K.σ.p₁ := by
  obtain ⟨n, hn⟩ := exists_int_of_eC_eq (congrArg Prod.snd h)
  refine ⟨n, ?_⟩
  have hp0 : (K.σ.p₁ : ℝ) ≠ 0 := by exact_mod_cast K.p₁_pos.ne'
  simp only [ClosedTriangleGeometryFlatLifts.FlatDatum.sOne, hx, hx'] at hn
  field_simp
  linear_combination hn

theorem tubeTwo_snd_eq {x x' : ModelCoordinates} (K : ClosedTriangleGeometryFlatLifts.FlatDatum)
    (hx : SolidTorus.planeOf x = K.σ.vertexTwo) (hx' : SolidTorus.planeOf x' = K.σ.vertexTwo)
    (h : K.tubeTwo x = K.tubeTwo x') : ∃ n : ℤ, x' 2 / K.ℓ = x 2 / K.ℓ + n / K.σ.p₂ := by
  obtain ⟨n, hn⟩ := exists_int_of_eC_eq (congrArg Prod.snd h)
  refine ⟨n, ?_⟩
  have hp0 : (K.σ.p₂ : ℝ) ≠ 0 := by exact_mod_cast K.p₂_pos.ne'
  simp only [ClosedTriangleGeometryFlatLifts.FlatDatum.sTwo, hx, hx'] at hn
  field_simp
  linear_combination hn

theorem tubeThree_snd_eq {x x' : ModelCoordinates} (K : ClosedTriangleGeometryFlatLifts.FlatDatum)
    (h : K.tubeThree x = K.tubeThree x') : ∃ n : ℤ, x' 2 / K.ℓ = x 2 / K.ℓ + n / K.σ.p₃ := by
  obtain ⟨n, hn⟩ := exists_int_of_eC_eq (congrArg Prod.snd h)
  refine ⟨n, ?_⟩
  have hp0 : (K.σ.p₃ : ℝ) ≠ 0 := by exact_mod_cast K.p₃_pos.ne'
  simp only [ClosedTriangleGeometryFlatLifts.FlatDatum.sThree] at hn
  field_simp
  linear_combination hn

theorem vertexOne_mem_discOne (K : ClosedTriangleGeometryFlatLifts.FlatDatum) : K.σ.vertexOne ∈ ClosedTriangleGeometryFlatDiscs.discOne K.D := by
  change ‖K.σ.vertexOne - K.σ.vertexOne‖ < _
  rw [sub_self, norm_zero]; exact ClosedTriangleGeometryFlatDiscs.radOne_pos K.D

theorem vertexTwo_mem_discTwo (K : ClosedTriangleGeometryFlatLifts.FlatDatum) : K.σ.vertexTwo ∈ ClosedTriangleGeometryFlatDiscs.discTwo K.D := by
  change ‖K.σ.vertexTwo - K.σ.vertexTwo‖ < _
  rw [sub_self, norm_zero]; exact ClosedTriangleGeometryFlatDiscs.radTwo_pos K.D

theorem zero_mem_discThree (K : ClosedTriangleGeometryFlatLifts.FlatDatum) : (0 : ℂ) ∈ ClosedTriangleGeometryFlatDiscs.discThree K.D := by
  change ‖(0 : ℂ)‖ < _
  rw [norm_zero]; exact ClosedTriangleGeometryFlatDiscs.radThree_pos K.D

theorem foldRel_vertexOne {x x' : ModelCoordinates} (hx : SolidTorus.planeOf x = K.σ.vertexOne)
    (hx' : SolidTorus.planeOf x' = K.σ.vertexOne) (h : ClosedTriangleGeometryFlatFold.flatMap C hc h3 K x = ClosedTriangleGeometryFlatFold.flatMap C hc h3 K x') :
    ClosedTriangleGeometryRelation.FoldRel K.m.coneProfile.metric (ClosedTriangleGeometryFlatFold.flatDomain K) (ClosedTriangleGeometryFlatFold.flatMap C hc h3 K) x x' := by
  have hd := vertexOne_mem_discOne K
  rw [ClosedTriangleGeometryFlatFold.flatMap_of_discOne C hc h3 K (hx ▸ hd), ClosedTriangleGeometryFlatFold.flatMap_of_discOne C hc h3 K (hx' ▸ hd)] at h
  have ht := ((C.tubeMap_eq_iff_of_core (by linarith only [C.ε_pos, ClosedTriangleGeometryFlatFold.norm_tubeOne_fst K (hx ▸ hd)])
    (by linarith only [C.ε_pos, ClosedTriangleGeometryFlatFold.norm_tubeOne_fst K (hx' ▸ hd)])).1 h).2
  obtain ⟨n, hn⟩ := tubeOne_snd_eq K hx hx' ht
  refine foldRel_vertex_fibre C hc h3 K K.screwOne K.σ.vertexOne K.p₁_pos K.bez₁ ?_ hx hx' n hn
  intro y hy
  obtain ⟨h1, h2⟩ := K.screwOne_vertex hy
  exact ⟨ClosedTriangleGeometryFlatMoves.foldRel_screwOne C hc h3 K (hy ▸ hd), h1, h2⟩

theorem foldRel_vertexTwo {x x' : ModelCoordinates} (hx : SolidTorus.planeOf x = K.σ.vertexTwo)
    (hx' : SolidTorus.planeOf x' = K.σ.vertexTwo) (h : ClosedTriangleGeometryFlatFold.flatMap C hc h3 K x = ClosedTriangleGeometryFlatFold.flatMap C hc h3 K x') :
    ClosedTriangleGeometryRelation.FoldRel K.m.coneProfile.metric (ClosedTriangleGeometryFlatFold.flatDomain K) (ClosedTriangleGeometryFlatFold.flatMap C hc h3 K) x x' := by
  have hd := vertexTwo_mem_discTwo K
  rw [ClosedTriangleGeometryFlatFold.flatMap_of_discTwo C hc h3 K (hx ▸ hd), ClosedTriangleGeometryFlatFold.flatMap_of_discTwo C hc h3 K (hx' ▸ hd)] at h
  have ht := ((C.tubeMap_eq_iff_of_core (by linarith only [C.ε_pos, ClosedTriangleGeometryFlatFold.norm_tubeTwo_fst K (hx ▸ hd)])
    (by linarith only [C.ε_pos, ClosedTriangleGeometryFlatFold.norm_tubeTwo_fst K (hx' ▸ hd)])).1 h).2
  obtain ⟨n, hn⟩ := tubeTwo_snd_eq K hx hx' ht
  refine foldRel_vertex_fibre C hc h3 K K.screwTwo K.σ.vertexTwo K.p₂_pos K.bez₂ ?_ hx hx' n hn
  intro y hy
  obtain ⟨h1, h2⟩ := K.screwTwo_vertex hy
  exact ⟨ClosedTriangleGeometryFlatMoves.foldRel_screwTwo C hc h3 K (hy ▸ hd), h1, h2⟩

theorem foldRel_vertexThree {x x' : ModelCoordinates} (hx : SolidTorus.planeOf x = 0)
    (hx' : SolidTorus.planeOf x' = 0) (h : ClosedTriangleGeometryFlatFold.flatMap C hc h3 K x = ClosedTriangleGeometryFlatFold.flatMap C hc h3 K x') :
    ClosedTriangleGeometryRelation.FoldRel K.m.coneProfile.metric (ClosedTriangleGeometryFlatFold.flatDomain K) (ClosedTriangleGeometryFlatFold.flatMap C hc h3 K) x x' := by
  have hd := zero_mem_discThree K
  rw [ClosedTriangleGeometryFlatFold.flatMap_of_discThree C hc h3 K (hx ▸ hd), ClosedTriangleGeometryFlatFold.flatMap_of_discThree C hc h3 K (hx' ▸ hd)] at h
  have ht := ((C.tubeMap_eq_iff_of_core (by linarith only [C.ε_pos, ClosedTriangleGeometryFlatFold.norm_tubeThree_fst K (hx ▸ hd)])
    (by linarith only [C.ε_pos, ClosedTriangleGeometryFlatFold.norm_tubeThree_fst K (hx' ▸ hd)])).1 h).2
  obtain ⟨n, hn⟩ := tubeThree_snd_eq K ht
  refine foldRel_vertex_fibre C hc h3 K K.screwThree 0 K.p₃_pos K.bez₃ ?_ hx hx' n hn
  intro y hy
  obtain ⟨h1, h2⟩ := K.screwThree_vertex hy
  exact ⟨ClosedTriangleGeometryFlatMoves.foldRel_screwThree C hc h3 K (hy ▸ hd), h1, h2⟩

theorem flatMap_vertex_core {x : ModelCoordinates}
    (hx : SolidTorus.planeOf x = K.σ.vertexOne ∨ SolidTorus.planeOf x = K.σ.vertexTwo ∨ SolidTorus.planeOf x = 0) :
    ∃ j : Fin 3, ∃ w : Circle, ClosedTriangleGeometryFlatFold.flatMap C hc h3 K x = C.tubeMap (C.closedHoleEquiv hc h3 j) (0, w) ∧
      SolidTorus.planeOf x = (if j = 1 then K.σ.vertexOne else if j = 2 then K.σ.vertexTwo else 0) := by
  rcases hx with hx | hx | hx
  · refine ⟨1, (K.tubeOne x).2, ?_, by simp [hx]⟩
    rw [ClosedTriangleGeometryFlatFold.flatMap_of_discOne C hc h3 K (hx ▸ vertexOne_mem_discOne K)]
    congr 1
    refine Prod.ext ?_ rfl
    change K.σ.rotOne (SolidTorus.planeOf x) * _ = 0
    rw [hx, K.σ.rotOne_vertexOne, zero_mul]
  · refine ⟨2, (K.tubeTwo x).2, ?_, by simp [hx]⟩
    rw [ClosedTriangleGeometryFlatFold.flatMap_of_discTwo C hc h3 K (hx ▸ vertexTwo_mem_discTwo K)]
    congr 1
    refine Prod.ext ?_ rfl
    change K.σ.rotTwo (SolidTorus.planeOf x) * _ = 0
    rw [hx, K.σ.rotTwo_vertexTwo, zero_mul]
  · refine ⟨0, (K.tubeThree x).2, ?_, by simp [hx]⟩
    rw [ClosedTriangleGeometryFlatFold.flatMap_of_discThree C hc h3 K (hx ▸ zero_mem_discThree K)]
    congr 1
    refine Prod.ext ?_ rfl
    change _ * SolidTorus.planeOf x * _ = 0
    rw [hx, mul_zero, zero_mul]

end VertexFibre

section Regular

variable {W : CompactCarrier.{u}} {d : Seifert.Data.SeifertData} (C : BlockCharts.SeifertBlockCharts W d)
  (hc : d.ports = 0) (h3 : d.cones.length = 3) (K : ClosedTriangleGeometryFlatLifts.FlatDatum)

theorem liftP_mem_closedDomain_of_T {x : ModelCoordinates} (hT : SolidTorus.planeOf x ∈ K.σ.triangle)
    (h0 : SolidTorus.planeOf x ≠ 0) (h1 : SolidTorus.planeOf x ≠ K.σ.vertexOne) (h2 : SolidTorus.planeOf x ≠ K.σ.vertexTwo) :
    K.liftP x ∈ closedDomain := by
  refine ⟨ClosedTriangleGeometryFlatWalls.norm_f_lt K.D hT h0, fun h => h1 ?_, fun h => h2 ?_⟩
  · exact ClosedTriangleGeometryFlatWalls.eq_of_f_eq K.D hT h0 K.σ.vertexOne_mem_triangle K.σ.vertexOne_ne_zero
      (h.trans (ClosedTriangleGeometryFlatWalls.f_vertexOne K.D).symm)
  · exact ClosedTriangleGeometryFlatWalls.eq_of_f_eq K.D hT h0 K.σ.vertexTwo_mem_triangle K.σ.vertexTwo_ne_zero
      (h.trans (ClosedTriangleGeometryFlatWalls.f_vertexTwo K.D).symm)

theorem liftM_fst (x : ModelCoordinates) :
    (K.liftM x).1 = conj (K.D.f (conj (SolidTorus.planeOf x))) := by
  change conj (K.D.f (SolidTorus.planeOf (ClosedTriangleGeometryFlatLifts.reflectMap K.c₀ x))) = _
  rw [ClosedTriangleGeometryFlatLifts.planeOf_reflectMap]

theorem liftM_mem_closedDomain_of_T {x : ModelCoordinates}
    (hT : conj (SolidTorus.planeOf x) ∈ K.σ.triangle) (h0 : conj (SolidTorus.planeOf x) ≠ 0)
    (h1 : conj (SolidTorus.planeOf x) ≠ K.σ.vertexOne) (h2 : conj (SolidTorus.planeOf x) ≠ K.σ.vertexTwo) :
    K.liftM x ∈ closedDomain := by
  have hP := liftP_mem_closedDomain_of_T K (x := ClosedTriangleGeometryFlatLifts.reflectMap K.c₀ x)
    (by rw [ClosedTriangleGeometryFlatLifts.planeOf_reflectMap]; exact hT) (by rw [ClosedTriangleGeometryFlatLifts.planeOf_reflectMap]; exact h0)
    (by rw [ClosedTriangleGeometryFlatLifts.planeOf_reflectMap]; exact h1) (by rw [ClosedTriangleGeometryFlatLifts.planeOf_reflectMap]; exact h2)
  obtain ⟨a, b, c⟩ := hP
  change ‖conj (K.liftP (ClosedTriangleGeometryFlatLifts.reflectMap K.c₀ x)).1‖ < 7 / 2 ∧
    conj (K.liftP (ClosedTriangleGeometryFlatLifts.reflectMap K.c₀ x)).1 ≠ 3 / 2 ∧ conj (K.liftP (ClosedTriangleGeometryFlatLifts.reflectMap K.c₀ x)).1 ≠ -(3 / 2)
  rw [Complex.norm_conj]
  refine ⟨a, fun h => b ?_, fun h => c ?_⟩
  · have := congrArg conj h
    rwa [Complex.conj_conj, map_div₀, map_ofNat, map_ofNat] at this
  · have := congrArg conj h
    rwa [Complex.conj_conj, map_neg, map_div₀, map_ofNat, map_ofNat] at this

theorem foldRel_of_liftP_eq {x x' : ModelCoordinates} (hx : x ∈ ClosedTriangleGeometryFlatFold.flatDomain K)
    (hT : SolidTorus.planeOf x ∈ K.σ.triangle) (h0 : SolidTorus.planeOf x ≠ 0)
    (hT' : SolidTorus.planeOf x' ∈ K.σ.triangle) (h0' : SolidTorus.planeOf x' ≠ 0) (h : K.liftP x = K.liftP x') :
    ClosedTriangleGeometryRelation.FoldRel K.m.coneProfile.metric (ClosedTriangleGeometryFlatFold.flatDomain K) (ClosedTriangleGeometryFlatFold.flatMap C hc h3 K) x x' := by
  have hz : SolidTorus.planeOf x' = SolidTorus.planeOf x :=
    (ClosedTriangleGeometryFlatWalls.eq_of_f_eq K.D hT h0 hT' h0' (congrArg Prod.fst h)).symm
  have h2 := congrArg Prod.snd h
  change eC (x 2 / K.ℓ) * K.psiC (SolidTorus.planeOf x) = eC (x' 2 / K.ℓ) * K.psiC (SolidTorus.planeOf x') at h2
  rw [hz] at h2
  obtain ⟨n, hn⟩ := exists_int_of_eC_eq (mul_right_cancel h2)
  rw [K.eq_deck_of hz hn]
  exact ClosedTriangleGeometryFlatMoves.foldRel_deck C hc h3 K n hx

theorem foldRel_of_liftM_eq {x x' : ModelCoordinates} (hx : x ∈ ClosedTriangleGeometryFlatFold.flatDomain K)
    (hT : conj (SolidTorus.planeOf x) ∈ K.σ.triangle) (h0 : conj (SolidTorus.planeOf x) ≠ 0)
    (hT' : conj (SolidTorus.planeOf x') ∈ K.σ.triangle) (h0' : conj (SolidTorus.planeOf x') ≠ 0)
    (h : K.liftM x = K.liftM x') :
    ClosedTriangleGeometryRelation.FoldRel K.m.coneProfile.metric (ClosedTriangleGeometryFlatFold.flatDomain K) (ClosedTriangleGeometryFlatFold.flatMap C hc h3 K) x x' := by
  have h' : K.liftP (ClosedTriangleGeometryFlatLifts.reflectMap K.c₀ x) = K.liftP (ClosedTriangleGeometryFlatLifts.reflectMap K.c₀ x') := by
    have := congrArg conjPair h
    simpa only [ClosedTriangleGeometryFlatLifts.FlatDatum.liftM, conjPair_conjPair] using this
  have hz : conj (SolidTorus.planeOf x') = conj (SolidTorus.planeOf x) := by
    have := (ClosedTriangleGeometryFlatWalls.eq_of_f_eq K.D hT h0 hT' h0' (by
      have := congrArg Prod.fst h'
      simpa only [ClosedTriangleGeometryFlatLifts.FlatDatum.liftP, ClosedTriangleGeometryFlatLifts.planeOf_reflectMap] using this)).symm
    exact this
  have hz' : SolidTorus.planeOf x' = SolidTorus.planeOf x := by simpa using congrArg conj hz
  have h2 := congrArg Prod.snd h'
  change eC (ClosedTriangleGeometryFlatLifts.reflectMap K.c₀ x 2 / K.ℓ) * K.psiC (SolidTorus.planeOf (ClosedTriangleGeometryFlatLifts.reflectMap K.c₀ x)) =
    eC (ClosedTriangleGeometryFlatLifts.reflectMap K.c₀ x' 2 / K.ℓ) * K.psiC (SolidTorus.planeOf (ClosedTriangleGeometryFlatLifts.reflectMap K.c₀ x')) at h2
  rw [ClosedTriangleGeometryFlatLifts.planeOf_reflectMap, ClosedTriangleGeometryFlatLifts.planeOf_reflectMap, hz] at h2
  obtain ⟨n, hn⟩ := exists_int_of_eC_eq (mul_right_cancel h2)
  rw [ClosedTriangleGeometryFlatLifts.reflectMap_two, ClosedTriangleGeometryFlatLifts.reflectMap_two] at hn
  have hn' : x' 2 / K.ℓ = x 2 / K.ℓ + ((-n : ℤ) : ℝ) := by
    rw [sub_div, sub_div] at hn
    push_cast
    linarith
  rw [K.eq_deck_of hz' hn']
  exact ClosedTriangleGeometryFlatMoves.foldRel_deck C hc h3 K _ hx

theorem planeOf_screwOne_of_wallTwo {x : ModelCoordinates}
    (hw : K.σ.wallSide 2 (SolidTorus.planeOf x) = 0) :
    SolidTorus.planeOf (K.screwOne x) = K.σ.refl 1 (SolidTorus.planeOf x) := by
  apply Euclidean.EuclidShape.rotOne_injective K.σ
  rw [K.rotOne_screwOne, K.σ.rotOne_refl_one]
  set w := K.σ.rotOne (SolidTorus.planeOf x)
  set u := exp (-((K.σ.θ₁ : ℂ) * I)) * w with hu
  have hui : u.im = 0 := by
    rw [K.σ.wallSide_two_eq_rotOne] at hw
    linarith
  have hcu : conj u = u := Complex.conj_eq_iff_im.mpr hui
  have hE : exp ((K.σ.θ₁ : ℂ) * I) * exp (-((K.σ.θ₁ : ℂ) * I)) = 1 := by
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  have hw' : w = exp ((K.σ.θ₁ : ℂ) * I) * u := by
    rw [hu, ← mul_assoc, hE, one_mul]
  have hω : (Circle.exp (-2 * Real.pi / K.σ.p₁) : ℂ) =
      exp (-((K.σ.θ₁ : ℂ) * I)) * exp (-((K.σ.θ₁ : ℂ) * I)) := by
    rw [Circle.coe_exp, ← Complex.exp_add, Real.eq_pi_div_of_mul_eq_pi K.p₁_pos K.σ.θ₁_mul]
    congr 1
    push_cast
    ring
  have hcE : conj (exp ((K.σ.θ₁ : ℂ) * I)) = exp (-((K.σ.θ₁ : ℂ) * I)) := by
    rw [← Complex.exp_conj]
    congr 1
    simp [map_mul, conj_ofReal, conj_I]
  rw [hω, hw', map_mul, hcE, hcu]
  linear_combination (exp (-((K.σ.θ₁ : ℂ) * I)) * u) * hE

end Regular

section Final

variable {W : CompactCarrier.{u}} {d : Seifert.Data.SeifertData} (C : BlockCharts.SeifertBlockCharts W d)
  (hc : d.ports = 0) (h3 : d.cones.length = 3)
  (h0 : d.orbChi = 0) (D : (C.closedEuclidShape hc h3 h0).toCompactShape.FoldData)

set_option hygiene false in
local notation "𝒦" => ClosedTriangleGeometryFlatFold.flatDatum C hc h3 h0 D

theorem foldRel_triangle_triangle {x x' : ModelCoordinates} (hT : SolidTorus.planeOf x ∈ (𝒦).σ.triangle)
    (h0' : SolidTorus.planeOf x ≠ 0) (h1 : SolidTorus.planeOf x ≠ (𝒦).σ.vertexOne) (h2 : SolidTorus.planeOf x ≠ (𝒦).σ.vertexTwo)
    (hT' : SolidTorus.planeOf x' ∈ (𝒦).σ.triangle) (h0'' : SolidTorus.planeOf x' ≠ 0)
    (h1' : SolidTorus.planeOf x' ≠ (𝒦).σ.vertexOne) (h2' : SolidTorus.planeOf x' ≠ (𝒦).σ.vertexTwo)
    (h : ClosedTriangleGeometryFlatFold.flatMap C hc h3 (𝒦) x = ClosedTriangleGeometryFlatFold.flatMap C hc h3 (𝒦) x') :
    ClosedTriangleGeometryRelation.FoldRel (𝒦).m.coneProfile.metric (ClosedTriangleGeometryFlatFold.flatDomain (𝒦)) (ClosedTriangleGeometryFlatFold.flatMap C hc h3 (𝒦)) x x' := by
  obtain ⟨hF, hx⟩ := flatMap_of_triangle C hc h3 h0 D hT h0' h1 h2
  obtain ⟨hF', -⟩ := flatMap_of_triangle C hc h3 h0 D hT' h0'' h1' h2'
  rw [hF, hF'] at h
  have hL := C.closedChart_injOn hc h3 (liftP_mem_closedDomain_of_T _ hT h0' h1 h2)
    (liftP_mem_closedDomain_of_T _ hT' h0'' h1' h2') h
  exact foldRel_of_liftP_eq C hc h3 _ hx hT h0' hT' h0'' hL

theorem foldRel {x x' : ModelCoordinates} (hT : conj (SolidTorus.planeOf x) ∈ (𝒦).σ.triangle)
    (h0' : conj (SolidTorus.planeOf x) ≠ 0) (h1 : conj (SolidTorus.planeOf x) ≠ (𝒦).σ.vertexOne)
    (h2 : conj (SolidTorus.planeOf x) ≠ (𝒦).σ.vertexTwo)
    (hT' : conj (SolidTorus.planeOf x') ∈ (𝒦).σ.triangle) (h0'' : conj (SolidTorus.planeOf x') ≠ 0)
    (h1' : conj (SolidTorus.planeOf x') ≠ (𝒦).σ.vertexOne) (h2' : conj (SolidTorus.planeOf x') ≠ (𝒦).σ.vertexTwo)
    (h : ClosedTriangleGeometryFlatFold.flatMap C hc h3 (𝒦) x = ClosedTriangleGeometryFlatFold.flatMap C hc h3 (𝒦) x') :
    ClosedTriangleGeometryRelation.FoldRel (𝒦).m.coneProfile.metric (ClosedTriangleGeometryFlatFold.flatDomain (𝒦)) (ClosedTriangleGeometryFlatFold.flatMap C hc h3 (𝒦)) x x' := by
  obtain ⟨hF, hx⟩ := flatMap_of_conjTriangle C hc h3 h0 D hT h0' h1 h2
  obtain ⟨hF', -⟩ := flatMap_of_conjTriangle C hc h3 h0 D hT' h0'' h1' h2'
  rw [hF, hF'] at h
  have hL := C.closedChart_injOn hc h3 (liftM_mem_closedDomain_of_T _ hT h0' h1 h2)
    (liftM_mem_closedDomain_of_T _ hT' h0'' h1' h2') h
  exact foldRel_of_liftM_eq C hc h3 _ hx hT h0' hT' h0'' hL

theorem foldRel_triangle_conj_triangle {x x' : ModelCoordinates} (hT : SolidTorus.planeOf x ∈ (𝒦).σ.triangle)
    (h0' : SolidTorus.planeOf x ≠ 0) (h1 : SolidTorus.planeOf x ≠ (𝒦).σ.vertexOne) (h2 : SolidTorus.planeOf x ≠ (𝒦).σ.vertexTwo)
    (hT' : conj (SolidTorus.planeOf x') ∈ (𝒦).σ.triangle) (h0'' : conj (SolidTorus.planeOf x') ≠ 0)
    (h1' : conj (SolidTorus.planeOf x') ≠ (𝒦).σ.vertexOne) (h2' : conj (SolidTorus.planeOf x') ≠ (𝒦).σ.vertexTwo)
    (h : ClosedTriangleGeometryFlatFold.flatMap C hc h3 (𝒦) x = ClosedTriangleGeometryFlatFold.flatMap C hc h3 (𝒦) x') :
    ClosedTriangleGeometryRelation.FoldRel (𝒦).m.coneProfile.metric (ClosedTriangleGeometryFlatFold.flatDomain (𝒦)) (ClosedTriangleGeometryFlatFold.flatMap C hc h3 (𝒦)) x x' := by
  have hk := ClosedTriangleGeometryFlatDiscs.kap_pos (𝒦).D
  have hρ := ClosedTriangleGeometryFlatDiscs.rhoZero_pos (σ := (𝒦).σ)
  obtain ⟨hF, hx⟩ := flatMap_of_triangle C hc h3 h0 D hT h0' h1 h2
  obtain ⟨hF', hx'⟩ := flatMap_of_conjTriangle C hc h3 h0 D hT' h0'' h1' h2'
  have h₀ := h
  rw [hF, hF'] at h
  have hL := C.closedChart_injOn hc h3 (liftP_mem_closedDomain_of_T _ hT h0' h1 h2)
    (liftM_mem_closedDomain_of_T _ hT' h0'' h1' h2') h
  set z := SolidTorus.planeOf x with hz
  set w := conj (SolidTorus.planeOf x') with hw
  have hf : (𝒦).D.f z = conj ((𝒦).D.f w) := by
    have := congrArg Prod.fst hL
    rw [liftM_fst] at this
    exact this
  have a1 := ClosedTriangleGeometryFlatWalls.im_f_nonneg (𝒦).D hT h0'
  have a2 := ClosedTriangleGeometryFlatWalls.im_f_nonneg (𝒦).D hT' h0''
  have him : ((𝒦).D.f z).im = 0 := by
    have := congrArg Complex.im hf
    rw [conj_im] at this
    linarith only [this, a1, a2]
  have himw : ((𝒦).D.f w).im = 0 := by
    have := congrArg Complex.im hf
    rw [conj_im] at this
    linarith only [this, a1, a2]
  have hzw : z = w := ClosedTriangleGeometryFlatWalls.eq_of_f_eq (𝒦).D hT h0' hT' h0''
    (hf.trans (Complex.conj_eq_iff_im.mpr himw))
  have hx'z : conj (SolidTorus.planeOf x') = z := hzw.symm
  have hwall : ∃ i, (𝒦).σ.wallSide i z = 0 := by
    have hnot : ¬ ∀ i, 0 < (𝒦).σ.wallSide i z := fun hi =>
      (ClosedTriangleGeometryFlatWalls.im_f_pos_of_intT (𝒦).D hi).ne' him
    obtain ⟨i, hi⟩ := not_forall.mp hnot
    exact ⟨i, le_antisymm (le_of_not_gt hi) (hT i)⟩
  have finish : ∀ x₁ : ModelCoordinates,
      ClosedTriangleGeometryRelation.FoldRel (𝒦).m.coneProfile.metric (ClosedTriangleGeometryFlatFold.flatDomain (𝒦)) (ClosedTriangleGeometryFlatFold.flatMap C hc h3 (𝒦)) x x₁ →
      conj (SolidTorus.planeOf x₁) = z →
      ClosedTriangleGeometryRelation.FoldRel (𝒦).m.coneProfile.metric (ClosedTriangleGeometryFlatFold.flatDomain (𝒦)) (ClosedTriangleGeometryFlatFold.flatMap C hc h3 (𝒦)) x x' := by
    intro x₁ hr hp
    refine hr.trans (foldRel C hc h3 h0 D (hp ▸ hT) (hp ▸ h0') (hp ▸ h1) (hp ▸ h2) hT' h0''
      h1' h2' ?_)
    rw [hr.map_eq]
    exact h₀
  obtain ⟨i, hwi⟩ := hwall
  fin_cases i
  · change (𝒦).σ.wallSide 0 z = 0 at hwi
    have hcz : conj z = z := Complex.conj_eq_iff_im.mpr hwi
    have hpx' : SolidTorus.planeOf x' = z := by
      have := congrArg conj hx'z
      rwa [Complex.conj_conj, hcz] at this
    have hV : SolidTorus.planeOf x' ∈ (𝒦).D.V 0 := by
      rw [hpx']; exact foldWall_diff_subset_V' (𝒦).D 0 ⟨⟨hT, hwi⟩, h0'⟩
    have hre : ((𝒦).D.f (SolidTorus.planeOf x')).re < -(3 / 2) := by
      rw [hpx']; exact (ClosedTriangleGeometryFlatWalls.re_f_wallZero (𝒦).D hT hwi h0' h2).2
    rw [(𝒦).liftM_eq_liftP hV hre] at hL
    exact foldRel_of_liftP_eq C hc h3 _ hx hT h0' (hpx' ▸ hT) (hpx' ▸ h0') hL
  · change (𝒦).σ.wallSide 1 z = 0 at hwi
    have hr1 : (𝒦).σ.refl 1 z = z := (𝒦).σ.refl_of_wallSide_eq_zero hwi
    have hS3 : conj (SolidTorus.planeOf ((𝒦).screwThree x)) = z := by
      rw [ClosedTriangleGeometryFlatLifts.FlatDatum.conj_planeOf_screwThree, ← hz, hr1]
    have hcov := ClosedTriangleGeometryFlatCover.mem_cover_of_wallOne (𝒦).D hT hwi h0'
    simp only [mem_union] at hcov
    rcases hcov with ((hm | hd) | hd) | hd
    · rcases hm with ((hm | hm) | hm) | hm
      · exact absurd hwi (hm 1).ne'
      · have := hm.2.1; rw [hwi] at this; linarith only [this, hk, hρ]
      · exact finish _ (ClosedTriangleGeometryFlatMoves.foldRel_screwThree_patchOne C hc h3 h0 D hm) hS3
      · have := hm.2.2.1; rw [hwi] at this; linarith only [this, hk, hρ]
    · exact finish _ (ClosedTriangleGeometryFlatMoves.foldRel_screwThree_discOne C hc h3 _ hd) hS3
    · have := ClosedTriangleGeometryFlatDiscs.wallSide_one_of_mem_discTwo (𝒦).D hd; rw [hwi] at this; linarith only [this, hk, hρ]
    · exact finish _ (ClosedTriangleGeometryFlatMoves.foldRel_screwThree C hc h3 _ hd) hS3
  · change (𝒦).σ.wallSide 2 z = 0 at hwi
    have hr2 : (𝒦).σ.refl 2 z = z := (𝒦).σ.refl_of_wallSide_eq_zero hwi
    have hS2 : conj (SolidTorus.planeOf ((𝒦).screwTwo.symm x)) = z := by
      rw [ClosedTriangleGeometryFlatReduce.planeOf_screwTwo_symm, Complex.conj_conj, ← hz, hr2]
    have hcov := ClosedTriangleGeometryFlatCover.mem_cover_of_wallTwo (𝒦).D hT hwi h0'
    simp only [mem_union] at hcov
    rcases hcov with ((hm | hd) | hd) | hd
    · rcases hm with ((hm | hm) | hm) | hm
      · exact absurd hwi (hm 2).ne'
      · have := hm.2.2.1; rw [hwi] at this; linarith only [this, hk, hρ]
      · have := hm.2.2.1; rw [hwi] at this; linarith only [this, hk, hρ]
      · exact finish _ (ClosedTriangleGeometryFlatMoves.foldRel_screwTwoInv_patchTwo C hc h3 h0 D hm) hS2
    · have hd1 := (𝒦).screwOne_mem_discOne hd
      refine finish _ ((ClosedTriangleGeometryFlatMoves.foldRel_screwOne C hc h3 _ hd).trans
        (ClosedTriangleGeometryFlatMoves.foldRel_screwThree_discOne C hc h3 _ hd1)) ?_
      rw [ClosedTriangleGeometryFlatLifts.FlatDatum.conj_planeOf_screwThree, planeOf_screwOne_of_wallTwo _ hwi, ← hz,
        (𝒦).σ.refl_refl]
    · have hd2 : SolidTorus.planeOf ((𝒦).screwTwo.symm x) ∈ ClosedTriangleGeometryFlatDiscs.discTwo (𝒦).D := by
        rw [ClosedTriangleGeometryFlatReduce.planeOf_screwTwo_symm, ← hz, hr2]; exact ClosedTriangleGeometryFlatLifts.conj_mem_discTwo _ hd
      have hr := ClosedTriangleGeometryFlatMoves.foldRel_screwTwo C hc h3 _ hd2
      rw [Diffeomorph.apply_symm_apply] at hr
      exact finish _ hr.symm hS2
    · have := ClosedTriangleGeometryFlatDiscs.wallSide_two_of_mem_discThree (𝒦).D hd; rw [hwi] at this; linarith only [this, hk, hρ]

theorem flatMap_regular {x : ModelCoordinates}
    (hx : (SolidTorus.planeOf x ∈ (𝒦).σ.triangle ∧ SolidTorus.planeOf x ≠ 0 ∧ SolidTorus.planeOf x ≠ (𝒦).σ.vertexOne ∧
      SolidTorus.planeOf x ≠ (𝒦).σ.vertexTwo) ∨
      (conj (SolidTorus.planeOf x) ∈ (𝒦).σ.triangle ∧ conj (SolidTorus.planeOf x) ≠ 0 ∧
        conj (SolidTorus.planeOf x) ≠ (𝒦).σ.vertexOne ∧ conj (SolidTorus.planeOf x) ≠ (𝒦).σ.vertexTwo)) :
    ∃ Y ∈ closedDomain, ClosedTriangleGeometryFlatFold.flatMap C hc h3 (𝒦) x = C.closedChart hc h3 Y := by
  rcases hx with ⟨a, b, c, e⟩ | ⟨a, b, c, e⟩
  · exact ⟨_, liftP_mem_closedDomain_of_T _ a b c e,
      (flatMap_of_triangle C hc h3 h0 D a b c e).1⟩
  · exact ⟨_, liftM_mem_closedDomain_of_T _ a b c e,
      (flatMap_of_conjTriangle C hc h3 h0 D a b c e).1⟩

theorem foldRel_of_reduced {x x' : ModelCoordinates} (hx : x ∈ ClosedTriangleGeometryFlatReduce.reducedSet (𝒦))
    (hx' : x' ∈ ClosedTriangleGeometryFlatReduce.reducedSet (𝒦)) (h : ClosedTriangleGeometryFlatFold.flatMap C hc h3 (𝒦) x = ClosedTriangleGeometryFlatFold.flatMap C hc h3 (𝒦) x') :
    ClosedTriangleGeometryRelation.FoldRel (𝒦).m.coneProfile.metric (ClosedTriangleGeometryFlatFold.flatDomain (𝒦)) (ClosedTriangleGeometryFlatFold.flatMap C hc h3 (𝒦)) x x' := by
  have hcore : ∀ {y : ModelCoordinates}, y ∈ ClosedTriangleGeometryFlatReduce.reducedSet (𝒦) →
      (SolidTorus.planeOf y = (𝒦).σ.vertexOne ∨ SolidTorus.planeOf y = (𝒦).σ.vertexTwo ∨ SolidTorus.planeOf y = 0) ∨
      ((SolidTorus.planeOf y ∈ (𝒦).σ.triangle ∧ SolidTorus.planeOf y ≠ 0 ∧ SolidTorus.planeOf y ≠ (𝒦).σ.vertexOne ∧
        SolidTorus.planeOf y ≠ (𝒦).σ.vertexTwo) ∨
      (conj (SolidTorus.planeOf y) ∈ (𝒦).σ.triangle ∧ conj (SolidTorus.planeOf y) ≠ 0 ∧
        conj (SolidTorus.planeOf y) ≠ (𝒦).σ.vertexOne ∧ conj (SolidTorus.planeOf y) ≠ (𝒦).σ.vertexTwo)) := by
    intro y hy
    rcases hy with hy | hy | hy | hy | hy
    · exact Or.inl (Or.inl hy)
    · exact Or.inl (Or.inr (Or.inl hy))
    · exact Or.inl (Or.inr (Or.inr hy))
    · exact Or.inr (Or.inl hy)
    · exact Or.inr (Or.inr hy)
  rcases hcore hx with hv | hr <;> rcases hcore hx' with hv' | hr'
  · obtain ⟨j, w, hF, hp⟩ := flatMap_vertex_core C hc h3 _ hv
    obtain ⟨j', w', hF', hp'⟩ := flatMap_vertex_core C hc h3 _ hv'
    have h₁ := h
    rw [hF, hF'] at h₁
    have h00 : ‖((0 : ℂ), w).1‖ < 1 + C.ε := by
      change ‖(0 : ℂ)‖ < _; rw [norm_zero]; linarith only [C.ε_pos]
    have h00' : ‖((0 : ℂ), w').1‖ < 1 + C.ε := by
      change ‖(0 : ℂ)‖ < _; rw [norm_zero]; linarith only [C.ε_pos]
    have hjj := (C.closedHoleEquiv hc h3).injective ((C.tubeMap_eq_iff_of_core h00 h00').1 h₁).1
    subst hjj
    have hpp : SolidTorus.planeOf x = SolidTorus.planeOf x' := hp.trans hp'.symm
    rcases hv with hv | hv | hv
    · exact foldRel_vertexOne C hc h3 _ hv (hpp ▸ hv) h
    · exact foldRel_vertexTwo C hc h3 _ hv (hpp ▸ hv) h
    · exact foldRel_vertexThree C hc h3 _ hv (hpp ▸ hv) h
  · obtain ⟨j, w, hF, -⟩ := flatMap_vertex_core C hc h3 _ hv
    obtain ⟨Y, hY, hF'⟩ := flatMap_regular C hc h3 h0 D hr'
    rw [hF, hF'] at h
    exact absurd h.symm (C.closedChart_ne_tubeMap_zero hc h3 hY _ w)
  · obtain ⟨j, w, hF', -⟩ := flatMap_vertex_core C hc h3 _ hv'
    obtain ⟨Y, hY, hF⟩ := flatMap_regular C hc h3 h0 D hr
    rw [hF, hF'] at h
    exact absurd h (C.closedChart_ne_tubeMap_zero hc h3 hY _ w)
  · rcases hr with ⟨a, b, c, e⟩ | ⟨a, b, c, e⟩ <;>
      rcases hr' with ⟨a', b', c', e'⟩ | ⟨a', b', c', e'⟩
    · exact foldRel_triangle_triangle C hc h3 h0 D a b c e a' b' c' e' h
    · exact foldRel_triangle_conj_triangle C hc h3 h0 D a b c e a' b' c' e' h
    · exact (foldRel_triangle_conj_triangle C hc h3 h0 D a' b' c' e' a b c e h.symm).symm
    · exact foldRel C hc h3 h0 D a b c e a' b' c' e' h

theorem foldRel_of_flatMap_eq {y y' : ModelCoordinates} (hy : y ∈ ClosedTriangleGeometryFlatFold.flatDomain (𝒦))
    (hy' : y' ∈ ClosedTriangleGeometryFlatFold.flatDomain (𝒦)) (h : ClosedTriangleGeometryFlatFold.flatMap C hc h3 (𝒦) y = ClosedTriangleGeometryFlatFold.flatMap C hc h3 (𝒦) y') :
    ClosedTriangleGeometryRelation.FoldRel (𝒦).m.coneProfile.metric (ClosedTriangleGeometryFlatFold.flatDomain (𝒦)) (ClosedTriangleGeometryFlatFold.flatMap C hc h3 (𝒦)) y y' := by
  obtain ⟨y₀, r, hy₀⟩ := ClosedTriangleGeometryFlatReduce.exists_foldRel_reduced C hc h3 h0 D hy
  obtain ⟨y₀', r', hy₀'⟩ := ClosedTriangleGeometryFlatReduce.exists_foldRel_reduced C hc h3 h0 D hy'
  have h₀ : ClosedTriangleGeometryFlatFold.flatMap C hc h3 (𝒦) y₀ = ClosedTriangleGeometryFlatFold.flatMap C hc h3 (𝒦) y₀' := by
    rw [r.map_eq, r'.map_eq, h]
  exact r.trans ((foldRel_of_reduced C hc h3 h0 D hy₀ hy₀' h₀).trans r'.symm)

end Final

end ClosedTriangleGeometryFlatPairs

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert
