module

public import Mathlib.Topology.MetricSpace.Defs
public import DifferentialGeometry.Topology.MetricSpace.TotallyBounded

@[expose] public section

set_option autoImplicit false
noncomputable section
open Filter Set
open scoped Topology

namespace DifferentialGeometry.Topology.MetricSpace

universe u

structure AngleKernel (α : Type u) where
  angle : α → α → ℝ
  nonneg : ∀ a b, 0 ≤ angle a b
  self : ∀ a, angle a a = 0
  symm : ∀ a b, angle a b = angle b a
  triangle : ∀ a b c, angle a c ≤ angle a b + angle b c

namespace AngleKernel

variable {α : Type u} (K : AngleKernel α)

def setoid : Setoid α where
  r a b := K.angle a b = 0
  iseqv :=
    { refl := fun a => K.self a
      symm := fun {a b} h => by rw [K.symm b a]; exact h
      trans := fun {a b c} hab hbc => by
        have h := K.triangle a b c
        have h0 := K.nonneg a c
        rw [hab, hbc, add_zero] at h
        linarith }

def classOf : α → Quotient K.setoid := Quotient.mk K.setoid

theorem angle_congr_left {a a' : α} (ha : K.angle a a' = 0) (b : α) :
    K.angle a b = K.angle a' b := by
  have hsym : K.angle a' a = 0 := by rw [K.symm a' a]; exact ha
  have h₁ : K.angle a b ≤ K.angle a' b := by
    have h := K.triangle a a' b
    rw [ha, zero_add] at h
    exact h
  have h₂ : K.angle a' b ≤ K.angle a b := by
    have h := K.triangle a' a b
    rw [hsym, zero_add] at h
    exact h
  linarith

theorem angle_congr_right {b b' : α} (hb : K.angle b b' = 0) (a : α) :
    K.angle a b = K.angle a b' := by
  have hsym : K.angle b' b = 0 := by rw [K.symm b' b]; exact hb
  have h₁ : K.angle a b' ≤ K.angle a b := by
    have h := K.triangle a b b'
    rw [hb, add_zero] at h
    exact h
  have h₂ : K.angle a b ≤ K.angle a b' := by
    have h := K.triangle a b' b
    rw [hsym, add_zero] at h
    exact h
  linarith

theorem angle_eq_of_rel {a₁ b₁ a₂ b₂ : α}
    (ha : K.angle a₁ a₂ = 0) (hb : K.angle b₁ b₂ = 0) :
    K.angle a₁ b₁ = K.angle a₂ b₂ :=
  (K.angle_congr_left ha b₁).trans (K.angle_congr_right hb a₂)

def dist : Quotient K.setoid → Quotient K.setoid → ℝ :=
  fun x y => Quotient.liftOn₂ (s₁ := K.setoid) (s₂ := K.setoid) x y K.angle
    (fun _a₁ _b₁ _a₂ _b₂ ha hb => K.angle_eq_of_rel ha hb)

theorem dist_mk (a b : α) : K.dist (K.classOf a) (K.classOf b) = K.angle a b :=
  rfl

protected theorem dist_self (x : Quotient K.setoid) : K.dist x x = 0 := by
  obtain ⟨a, rfl⟩ := Quotient.exists_rep x
  exact K.self a

protected theorem dist_comm (x y : Quotient K.setoid) : K.dist x y = K.dist y x := by
  obtain ⟨a, rfl⟩ := Quotient.exists_rep x
  obtain ⟨b, rfl⟩ := Quotient.exists_rep y
  exact K.symm a b

protected theorem dist_triangle (x y z : Quotient K.setoid) :
    K.dist x z ≤ K.dist x y + K.dist y z := by
  obtain ⟨a, rfl⟩ := Quotient.exists_rep x
  obtain ⟨b, rfl⟩ := Quotient.exists_rep y
  obtain ⟨c, rfl⟩ := Quotient.exists_rep z
  exact K.triangle a b c

protected theorem eq_of_dist_eq_zero {x y : Quotient K.setoid} (h : K.dist x y = 0) : x = y := by
  obtain ⟨a, rfl⟩ := Quotient.exists_rep x
  obtain ⟨b, rfl⟩ := Quotient.exists_rep y
  exact Quotient.sound (show K.angle a b = 0 from h)

protected theorem dist_nonneg (x y : Quotient K.setoid) : 0 ≤ K.dist x y := by
  obtain ⟨a, rfl⟩ := Quotient.exists_rep x
  obtain ⟨b, rfl⟩ := Quotient.exists_rep y
  exact K.nonneg a b

@[instance_reducible]
def metricSpace : MetricSpace (Quotient K.setoid) where
  dist := K.dist
  dist_self := fun x => K.dist_self x
  dist_comm := fun x y => K.dist_comm x y
  dist_triangle := fun x y z => K.dist_triangle x y z
  eq_of_dist_eq_zero := fun {x y} h => K.eq_of_dist_eq_zero h

theorem classOf_surjective : Function.Surjective K.classOf := Quotient.mk_surjective

end AngleKernel

variable {ι : Type*}

theorem AngleKernel.totallyBounded_iff_finset_angle_net (K : AngleKernel ι) :
    let _ := K.metricSpace
    TotallyBounded (univ : Set (Quotient K.setoid)) ↔
      ∀ eps > 0, ∃ A : Finset ι, ∀ i, ∃ a ∈ A, K.angle a i < eps := by
  classical
  let _ := K.metricSpace
  change TotallyBounded (univ : Set (Quotient K.setoid)) ↔ _
  rw [Metric.totallyBounded_univ_iff_finset_net]
  choose rep hrep using K.classOf_surjective
  constructor
  · intro h eps heps
    obtain ⟨S, hS⟩ := h eps heps
    refine ⟨S.image rep, fun i => ?_⟩
    obtain ⟨q, hq, hd⟩ := hS (K.classOf i)
    refine ⟨rep q, Finset.mem_image.mpr ⟨q, hq, rfl⟩, ?_⟩
    have heq : K.angle (rep q) i = Dist.dist q (K.classOf i) := by
      change K.dist (K.classOf (rep q)) (K.classOf i) = _
      rw [hrep]
      rfl
    rw [heq, _root_.dist_comm]
    exact hd
  · intro h eps heps
    obtain ⟨A, hA⟩ := h eps heps
    refine ⟨A.image K.classOf, fun q => ?_⟩
    obtain ⟨i, rfl⟩ := K.classOf_surjective q
    obtain ⟨a, ha, hd⟩ := hA i
    refine ⟨K.classOf a, Finset.mem_image.mpr ⟨a, ha, rfl⟩, ?_⟩
    rw [_root_.dist_comm]
    exact hd

end DifferentialGeometry.Topology.MetricSpace
