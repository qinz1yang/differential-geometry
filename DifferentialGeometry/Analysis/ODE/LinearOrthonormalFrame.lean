module

public import DifferentialGeometry.Analysis.ODE.Flow.Interval
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Module
open DifferentialGeometry.Analysis.ODE.Flow

namespace DifferentialGeometry.Analysis

theorem exists_orthonormal_fundamentalSolution {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (A : ℝ → V →L[ℝ] V) (hA : Continuous A)
    (hskew : ∀ t, A t = -(A t).adjoint)
    (a b : ℝ) (_hab : a ≤ b) (t0 : ℝ) (_ht0 : t0 ∈ Icc a b)
    (e0 : OrthonormalBasis (Fin (finrank ℝ V)) ℝ V) :
    ∃ e : ℝ → OrthonormalBasis (Fin (finrank ℝ V)) ℝ V,
      e t0 = e0 ∧ ∀ t ∈ Icc a b, ∀ i, HasDerivAt (fun s => e s i) (A t (e t i)) t := by
  classical
  by_cases hn : Nonempty (Fin (finrank ℝ V))
  · have hex : ∀ i : Fin (finrank ℝ V), ∃ Z : ℝ → V,
        Z t0 = e0 i ∧ ∀ t, HasDerivAt Z (A t (Z t)) t := by
      intro i
      obtain ⟨Z, h0, hZ⟩ := exists_linear_ode_solution_on_interval
        (J := univ) (A := A) (t₀ := t0) ordConnected_univ (mem_univ t0)
        hA.continuousOn (e0 i)
      exact ⟨Z, h0, fun t => by simpa using hZ t (mem_univ t)⟩
    choose Z hZ0 hZ using hex
    have hderiv_inner : ∀ (i j : Fin (finrank ℝ V)) (t : ℝ),
        HasDerivAt (fun s => inner ℝ (Z i s) (Z j s)) 0 t := by
      intro i j t
      have hskew' : (A t).adjoint = -A t := by
        have h := congrArg Neg.neg (hskew t)
        simpa using h.symm
      have hadj : inner ℝ (A t (Z i t)) (Z j t) =
          -inner ℝ (Z i t) (A t (Z j t)) := by
        rw [← (A t).adjoint_inner_right (Z i t) (Z j t), hskew']
        simp
      have hsum : inner ℝ (Z i t) (A t (Z j t)) +
          inner ℝ (A t (Z i t)) (Z j t) = 0 := by
        rw [hadj]
        ring
      have h := (hZ i t).inner ℝ (hZ j t)
      simpa only [hsum] using h
    have hON : ∀ t, Orthonormal ℝ (fun i => Z i t) := by
      intro t
      rw [orthonormal_iff_ite]
      intro i j
      have hc : inner ℝ (Z i t) (Z j t) = inner ℝ (Z i t0) (Z j t0) :=
        is_const_of_deriv_eq_zero
          (fun s => (hderiv_inner i j s).differentiableAt)
          (fun s => (hderiv_inner i j s).deriv) t t0
      rw [hc, hZ0 i, hZ0 j]
      exact e0.inner_eq_ite i j
    let B : ℝ → OrthonormalBasis (Fin (finrank ℝ V)) ℝ V := fun t =>
      let b : Basis (Fin (finrank ℝ V)) ℝ V :=
        basisOfOrthonormalOfCardEqFinrank (𝕜 := ℝ) (v := fun i => Z i t)
          (hON t) (by simp)
      b.toOrthonormalBasis (by
        simpa only [b, coe_basisOfOrthonormalOfCardEqFinrank] using hON t)
    have hB_apply (t : ℝ) (i : Fin (finrank ℝ V)) : B t i = Z i t := by
      simp only [B, Module.Basis.coe_toOrthonormalBasis,
        coe_basisOfOrthonormalOfCardEqFinrank]
    refine ⟨B, ?_, ?_⟩
    · apply OrthonormalBasis.repr_injective
      apply (B t0).toBasis.ext_linearIsometryEquiv
      intro i
      simp only [OrthonormalBasis.coe_toBasis]
      rw [OrthonormalBasis.repr_self, hB_apply t0 i, hZ0 i, OrthonormalBasis.repr_self]
    · intro t ht i
      have h := hZ i t
      have heq : (fun s => B s i) = Z i := by
        funext s
        exact hB_apply s i
      rw [heq]
      rw [hB_apply t i]
      exact h
  · refine ⟨fun _ => e0, rfl, ?_⟩
    intro t ht i
    exact (not_nonempty_iff.mp hn).elim i

end DifferentialGeometry.Analysis

end
