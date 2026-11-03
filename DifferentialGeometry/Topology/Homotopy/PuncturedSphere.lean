module

public import Mathlib.Geometry.Manifold.Instances.Sphere
public import DifferentialGeometry.Topology.Homotopy.PuncturedSpace

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Topology

def twoPointComplHomeomorphNestedCompl
    {X : Type*} [TopologicalSpace X] (p q : X) (hpq : p ≠ q) :
    ({p, q}ᶜ : Set X) ≃ₜ
      ({(⟨q, hpq.symm⟩ : ({p}ᶜ : Set X))}ᶜ : Set ({p}ᶜ : Set X)) where
  toFun x := ⟨⟨x.1, by
      have hx : x.1 ≠ p ∧ x.1 ≠ q := by
        constructor
        · intro h
          exact x.2 (by simp [h])
        · intro h
          exact x.2 (by simp [h])
      exact hx.1⟩, by
        simp only [Set.mem_compl_iff, Set.mem_singleton_iff, Subtype.ext_iff]
        have hx : x.1 ≠ p ∧ x.1 ≠ q := by
          constructor
          · intro h
            exact x.2 (by simp [h])
          · intro h
            exact x.2 (by simp [h])
        exact hx.2⟩
  invFun x := ⟨x.1.1, by
    have hxp : x.1.1 ≠ p := by
      simpa only [Set.mem_compl_iff, Set.mem_singleton_iff] using x.1.2
    have hxq : x.1.1 ≠ q := by
      intro hx
      apply x.2
      apply Subtype.ext
      exact hx
    simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
      not_or]
    exact ⟨hxp, hxq⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

noncomputable def euclideanSpherePunctureHomeomorph (n : ℕ)
    (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    ({p}ᶜ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)) ≃ₜ
      EuclideanSpace ℝ (Fin n) := by
  letI : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1) := ⟨by simp⟩
  exact
    (Homeomorph.setCongr (stereographic'_source (n := n) p).symm).trans
      ((stereographic' n p).toHomeomorphSourceTarget.trans
        ((Homeomorph.setCongr (stereographic'_target (n := n) p)).trans
          (Homeomorph.Set.univ _)))

noncomputable def twoPointCompl_sphere_homotopyEquiv_sphere (n : ℕ)
    (p q : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) (hpq : p ≠ q) :
    ContinuousMap.HomotopyEquiv
      ({p, q}ᶜ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1))
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) := by
  let qp : ({p}ᶜ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)) :=
    ⟨q, by simp [hpq.symm]⟩
  let e := euclideanSpherePunctureHomeomorph n p
  let a : EuclideanSpace ℝ (Fin n) := e qp
  let er : ({qp}ᶜ : Set ({p}ᶜ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1))) ≃ₜ
      ({a}ᶜ : Set (EuclideanSpace ℝ (Fin n))) :=
    e.subtype (by
      intro x
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
      constructor
      · intro hx h
        exact hx (e.injective h)
      · intro hx h
        exact hx (congr_arg e h))
  let ea : ({a}ᶜ : Set (EuclideanSpace ℝ (Fin n))) ≃ₜ
      ({0}ᶜ : Set (EuclideanSpace ℝ (Fin n))) :=
    (Homeomorph.subRight a).subtype (by
      intro x
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff,
        Homeomorph.coe_subRight, sub_ne_zero])
  exact ((twoPointComplHomeomorphNestedCompl p q hpq).trans er).toHomotopyEquiv.trans
    (ea.toHomotopyEquiv.trans
      (puncturedSpaceHomotopyEquivSphere (E := EuclideanSpace ℝ (Fin n))))

end DifferentialGeometry.Topology
