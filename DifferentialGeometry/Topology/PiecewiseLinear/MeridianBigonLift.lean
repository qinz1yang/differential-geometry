module

public import Mathlib.Topology.Covering.AddCircle
public import Mathlib.Topology.Homotopy.Contractible
public import Mathlib.Topology.Homotopy.Lifting
public import DifferentialGeometry.Topology.PiecewiseLinear.CylindricalProduct
public import DifferentialGeometry.Topology.Covering.CircleLift

@[expose] public section

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem exists_real_circle_lift_of_nullhomotopic {X : Type*} [TopologicalSpace X]
    {g : C(X, loopCircle)} (hg : g.Nullhomotopic) :
    ∃ l : C(X, ℝ), ∀ x, (l x : loopCircle) = g x := by
  let d : C(AddCircle (1 : ℝ), Circle) :=
    ⟨AddCircle.diffeomorphCircle, AddCircle.diffeomorphCircle.continuous⟩
  obtain ⟨l, hl⟩ := ContinuousMap.exists_real_lift_of_nullhomotopic (d.comp g) (hg.comp_right d)
  refine ⟨⟨fun x => l x / (2 * Real.pi), l.continuous.div_const _⟩, fun x => ?_⟩
  have hx := hl x
  have hpi : 2 * Real.pi ≠ 0 := by positivity
  have harg : 2 * Real.pi * (l x / (2 * Real.pi)) = l x := by field_simp
  change ((l x / (2 * Real.pi) : ℝ) : AddCircle (1 : ℝ)) = g x
  apply AddCircle.diffeomorphCircle.injective
  change AddCircle.diffeomorphCircle ((l x / (2 * Real.pi) : ℝ) : AddCircle (1 : ℝ)) =
    AddCircle.diffeomorphCircle (g x)
  rw [AddCircle.diffeomorphCircle_apply_coe, harg]
  exact hx

theorem IsCylindricalDiagram.exists_meridian_height_lift_of_nullhomotopic
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E × ℝ → F} {P : Set E} {S J : Set F}
    (hf : IsCylindricalDiagram f P S) (hP : IsCompact P)
    (hends : ∀ x ∈ P, f (x, 0) = f (x, 1)) (hJS : J ⊆ S)
    (hnull : (⟨inclusion hJS, continuous_inclusion hJS⟩ : C(J, S)).Nullhomotopic) :
    ∃ e : S ≃ₜ (P × loopCircle),
      (∀ (x : P) (t : Icc (0 : ℝ) 1), (e.symm (x, (t : ℝ)) : F) = f (x, t)) ∧
      ∃ l : C(J, ℝ), (∀ x, (l x : loopCircle) = (e ⟨x.1, hJS x.2⟩).2) ∧
        ∀ x : J, x.1 ∈ f '' (P ×ˢ {(0 : ℝ)}) ↔ ∃ m : ℤ, l x = m := by
  obtain ⟨e, he⟩ := hf.exists_homeomorph_prod_circle_of_eq_ends hP hends
  let π : C(S, loopCircle) := ⟨fun y => (e y).2, continuous_snd.comp e.continuous⟩
  obtain ⟨l, hl⟩ := exists_real_circle_lift_of_nullhomotopic (hnull.comp_right π)
  change ∀ x : J, (l x : loopCircle) = (e ⟨x.1, hJS x.2⟩).2 at hl
  refine ⟨e, he, l, hl, ?_⟩
  intro x
  have hzero : x.1 ∈ f '' (P ×ˢ {(0 : ℝ)}) ↔ (e ⟨x.1, hJS x.2⟩).2 = 0 := by
    constructor
    · rintro ⟨⟨y, t⟩, ⟨hy, ht⟩, hxy⟩
      have ht' : t = 0 := ht
      subst t
      have hx : e.symm (⟨y, hy⟩, (0 : loopCircle)) = (⟨x.1, hJS x.2⟩ : S) := by
        apply Subtype.ext
        exact (he ⟨y, hy⟩ 0).trans hxy
      rw [← hx, e.apply_symm_apply]
    · intro hz
      have hx := he (e ⟨x.1, hJS x.2⟩).1 0
      change (e.symm ((e ⟨x.1, hJS x.2⟩).1, (0 : loopCircle)) : F) =
        f ((e ⟨x.1, hJS x.2⟩).1, 0) at hx
      have hp : ((e ⟨x.1, hJS x.2⟩).1, (0 : loopCircle)) = e ⟨x.1, hJS x.2⟩ :=
        Prod.ext rfl hz.symm
      rw [hp, e.symm_apply_apply] at hx
      exact ⟨(_, 0), ⟨(e ⟨x.1, hJS x.2⟩).1.2, rfl⟩, hx.symm⟩
  rw [hzero, ← hl x]
  simpa only [zsmul_eq_mul, mul_one, eq_comm] using
    (AddCircle.coe_eq_zero_iff (p := (1 : ℝ)) (x := l x))

end DifferentialGeometry.Topology.PiecewiseLinear
