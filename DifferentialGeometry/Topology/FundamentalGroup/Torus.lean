/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import DifferentialGeometry.Topology.FundamentalGroup.Circle
public import DifferentialGeometry.Topology.Surface.Recognition.DiskFaceCountRow
public import DifferentialGeometry.Topology.ThreeManifold.TorusCut.TorusCylinder
public import Mathlib.GroupTheory.SpecificGroups.Cyclic

@[expose] public section

namespace DifferentialGeometry.Topology

noncomputable def fundamentalGroupTorusEquivIntProd
    (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ×
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    FundamentalGroup _ p ≃* Multiplicative ℤ × Multiplicative ℤ := by
  let e := DifferentialGeometry.Topology.Surface.sphereTwoCircleHomeomorph.prodCongr DifferentialGeometry.Topology.Surface.sphereTwoCircleHomeomorph
  let c := fun z : Circle =>
    (FundamentalGroup.fundamentalGroupMulEquivOfPathConnected z (1 : Circle)).trans
      fundamentalGroupCircleEquivInt
  exact (fundamentalGroupMulEquivOfHomotopyEquiv e.toHomotopyEquiv p (e p) rfl).trans
    ((fundamentalGroupProdEquiv (e p).1 (e p).2).trans ((c (e p).1).prodCongr (c (e p).2)))

theorem exists_nontrivial_relation_of_surjective_first_factor
    {G H X : Type*} [Group G] [Group H] [Group X]
    (φ : G × H →* X) (l : G) (m : H)
    (hl : ∀ a : G, ∃ n : ℤ, l ^ n = a)
    (_hm : ∀ b : H, ∃ n : ℤ, m ^ n = b)
    (hm_infinite : ∀ n : ℤ, m ^ n = 1 → n = 0)
    (hsurj : Function.Surjective (φ.comp (MonoidHom.inl G H))) :
    (∀ x : X, ∃ n : ℤ, (φ (l, 1)) ^ n = x) ∧
      ∃ k : ℤ, φ (l ^ k, m) = 1 ∧ (l ^ k, m) ≠ 1 := by
  have hgen : ∀ x : X, ∃ n : ℤ, (φ (l, 1)) ^ n = x := by
    intro x
    obtain ⟨g, hg⟩ := hsurj x
    obtain ⟨n, rfl⟩ := hl g
    refine ⟨n, ?_⟩
    have hp : ((l, 1) : G × H) ^ n = (l ^ n, 1) := by ext <;> simp
    rw [← map_zpow, hp]
    simpa using hg
  refine ⟨hgen, ?_⟩
  obtain ⟨k, hk⟩ := hgen ((φ (1, m))⁻¹)
  refine ⟨k, ?_, ?_⟩
  · rw [show (l ^ k, m) = ((l, 1) : G × H) ^ k * ((1, m) : G × H) by ext <;> simp]
    rw [map_mul, map_zpow, hk, inv_mul_cancel]
  · intro h
    have hm1 : m = 1 := congrArg Prod.snd h
    exact one_ne_zero (hm_infinite 1 (by simp [hm1]))


theorem commute_torus (t : Torus) (a b : FundamentalGroup Torus t) : a * b = b * a := by
  let e := (FundamentalGroup.fundamentalGroupMulEquivOfPathConnected t (1, 1)).trans
    torusFundamentalGroup
  apply e.injective
  rw [map_mul, map_mul, mul_comm]

theorem nontrivial_torus (t : Torus) : Nontrivial (FundamentalGroup Torus t) := by
  let e := (FundamentalGroup.fundamentalGroupMulEquivOfPathConnected t (1, 1)).trans
    torusFundamentalGroup
  by_contra h
  rw [not_nontrivial_iff_subsingleton] at h
  apply not_isCyclic_prod_of_infinite_nontrivial (Multiplicative ℤ) (Multiplicative ℤ)
  have : Subsingleton (Multiplicative ℤ × Multiplicative ℤ) := e.symm.toEquiv.subsingleton
  infer_instance

end DifferentialGeometry.Topology
