module

public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Geometry.Manifold.ContMDiff.Basic
public import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace ContMDiffSection

open Bundle Filter Set TopologicalSpace
open scoped Manifold ContDiff Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [∀ x : M, NormedAddCommGroup (V x)] [∀ x : M, NormedSpace ℝ (V x)]
  [totalSpaceTopology : TopologicalSpace (TotalSpace F V)] [fiberBundle : FiberBundle F V]
  [vectorBundle : VectorBundle ℝ F V]
  {n : ℕ∞ω}

theorem exists_time_deriv_eq_smul_on_open_of_tsupport_subset
    (U : Opens M) (A : ℕ → ℝ → (x : M) → V x)
    (hA : ∀ q t, ContMDiffOn I (I.prod 𝓘(ℝ, F)) n
      (fun x : M => (⟨x, A q t x⟩ : TotalSpace F V)) U)
    (χ : M → ℝ) (hχ : ContMDiff I 𝓘(ℝ) n χ) (hsupp : tsupport χ ⊆ (U : Set M))
    (J : Set ℝ)
    (hderiv : ∀ q t, t ∈ J → ∀ x : M, x ∈ U →
      HasDerivWithinAt (fun s => A q s x) (A (q + 1) t x) J t) :
    ∃ B : ℕ → ℝ → (x : M) → V x,
      (∀ q t, ContMDiff I (I.prod 𝓘(ℝ, F)) n
        (fun x : M => (⟨x, B q t x⟩ : TotalSpace F V))) ∧
      (∀ q t (x : M), x ∈ U → B q t x = χ x • A q t x) ∧
      (∀ q t (x : M), x ∉ U → B q t x = 0) ∧
      ∀ q t, t ∈ J → ∀ x : M,
        HasDerivWithinAt (fun s => B q s x) (B (q + 1) t x) J t := by
  classical
  let B : ℕ → ℝ → (x : M) → V x := fun q t x => χ x • A q t x
  have hBmem : ∀ q t (x : M), x ∈ U → B q t x = χ x • A q t x := fun q t x _ => rfl
  have hBout : ∀ q t (x : M), x ∉ U → B q t x = 0 := by
    intro q t x hx
    have hx' : x ∉ tsupport χ := fun h => hx (hsupp h)
    change χ x • A q t x = 0
    rw [image_eq_zero_of_notMem_tsupport hx', zero_smul]
  refine ⟨B, ?_, hBmem, hBout, ?_⟩
  · intro q t
    exact ContMDiffOn.smul_section_of_tsupport (F := F) (V := V) (s := A q t)
      (u := (U : Set M)) hχ.contMDiffOn U.isOpen hsupp (hA q t)
  · intro q t ht x
    by_cases hx : x ∈ U
    · have hd : HasDerivWithinAt (fun s => χ x • A q s x) (B (q + 1) t x) J t :=
        HasDerivWithinAt.congr_deriv
          (HasDerivWithinAt.const_smul (χ x) (hderiv q t ht x hx))
          (hBmem (q + 1) t x hx).symm
      refine HasDerivWithinAt.congr hd ?_ ?_
      · intro s _
        exact (hBmem q s x hx).symm
      · exact (hBmem q t x hx).symm
    · have hzero : ∀ (j : ℕ) (s : ℝ), B j s x = 0 := fun j s => hBout j s x hx
      refine HasDerivWithinAt.congr
        (HasDerivWithinAt.congr_deriv
          (hasDerivWithinAt_const (c := (0 : V x)) (s := J) (x := t)) (hzero (q + 1) t).symm) ?_ ?_
      · intro s _
        exact hzero q s
      · exact hzero q t

end ContMDiffSection
