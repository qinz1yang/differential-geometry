module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

@[expose] public section

noncomputable section

open scoped BigOperators

namespace DifferentialGeometry.Analysis.InnerProductSpace

theorem eq_sum_inner_smul_of_orthonormal_of_card_eq_finrank_sub_one
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (u : V) (F : ι → V) (hu : u ≠ 0)
    (hON : ∀ i j, inner ℝ (F i) (F j) = if i = j then 1 else 0)
    (hperp : ∀ i, inner ℝ (F i) u = 0)
    (hcard : Fintype.card ι = Module.finrank ℝ V - 1)
    {Z : V} (hZ : inner ℝ Z u = 0) :
    Z = ∑ i, inner ℝ (F i) Z • F i := by
  classical
  let W : Submodule ℝ V := (Submodule.span ℝ {u})ᗮ
  have hFmem : ∀ i, F i ∈ W := by
    intro i
    rw [Submodule.mem_orthogonal]
    intro w hw
    rw [Submodule.mem_span_singleton] at hw
    obtain ⟨c, rfl⟩ := hw
    rw [inner_smul_left, real_inner_comm (F i) u, hperp i, mul_zero]
  have hZmem : Z ∈ W := by
    rw [Submodule.mem_orthogonal]
    intro w hw
    rw [Submodule.mem_span_singleton] at hw
    obtain ⟨c, rfl⟩ := hw
    rw [inner_smul_left, real_inner_comm Z u, hZ, mul_zero]
  let v : ι → W := fun i => ⟨F i, hFmem i⟩
  have hONv : Orthonormal ℝ v := by
    rw [orthonormal_iff_ite]
    intro i j
    change inner ℝ (F i) (F j) = _
    exact hON i j
  have hdimW : Module.finrank ℝ W = Module.finrank ℝ V - 1 := by
    have h := W.finrank_add_finrank_orthogonal
    have horth : Wᗮ = Submodule.span ℝ {u} := by
      dsimp [W]
      rw [Submodule.orthogonal_orthogonal]
    rw [horth, finrank_span_singleton hu] at h
    omega
  have hcardv : Fintype.card ι = Module.finrank ℝ W := by
    rw [hcard, hdimW]
  let b : OrthonormalBasis ι ℝ W :=
    OrthonormalBasis.mk hONv (hONv.linearIndependent.span_eq_top_of_card_eq_finrank' hcardv).ge
  have hb : ⇑b = v := OrthonormalBasis.coe_mk _ _
  have hcoe := congrArg (fun x : W => (x : V)) (b.sum_repr' ⟨Z, hZmem⟩)
  simpa [hb, Submodule.coe_inner] using hcoe.symm

theorem eq_sum_apply_smul_of_orthonormal_of_card_eq_finrank_sub_one
    {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (b : V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (hb_symm : ∀ x y, b x y = b y x)
    (hb_pos : ∀ x, x ≠ 0 → 0 < b x x)
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (u : V) (F : ι → V) (hu : u ≠ 0)
    (hON : ∀ i j, b (F i) (F j) = if i = j then 1 else 0)
    (hperp : ∀ i, b (F i) u = 0)
    (hcard : Fintype.card ι = Module.finrank ℝ V - 1)
    {Z : V} (hZ : b Z u = 0) :
    Z = ∑ i, b (F i) Z • F i := by
  let core : InnerProductSpace.Core ℝ V :=
    { inner := fun x y => b x y
      conj_inner_symm := by
        intro x y
        rw [hb_symm y x]
        simp
      re_inner_nonneg := by
        intro x
        by_cases hx : x = 0
        · simp [hx]
        · exact (hb_pos x hx).le
      add_left := by
        intro x y z
        change b (x + y) z = b x z + b y z
        rw [map_add]
        rfl
      smul_left := by
        intro x y r
        change b (r • x) y = r * b x y
        rw [map_smul]
        rfl
      definite := by
        intro x hx
        by_contra h
        exact (ne_of_gt (hb_pos x h)) hx }
  let : NormedAddCommGroup V := core.toNormedAddCommGroup
  let : InnerProductSpace ℝ V := InnerProductSpace.ofCore core.toCore
  have hinner : ∀ x y, inner ℝ x y = b x y := fun x y => rfl
  have h := eq_sum_inner_smul_of_orthonormal_of_card_eq_finrank_sub_one
    (V := V) u F hu hON hperp hcard hZ
  simpa [hinner] using h

end DifferentialGeometry.Analysis.InnerProductSpace
