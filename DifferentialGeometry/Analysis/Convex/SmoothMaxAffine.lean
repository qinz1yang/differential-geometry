module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Tactic.Positivity
public import DifferentialGeometry.Analysis.Calculus.SmoothMax

@[expose] public section

open Set
open scoped ContDiff

namespace DifferentialGeometry.Analysis.Convex

abbrev AffineRealMap (E : Type*) [AddCommGroup E] [Module ℝ E] :=
  @AffineMap ℝ E E ℝ ℝ _ _ _ (AddGroup.instAddTorsor E) _ _ (AddGroup.instAddTorsor ℝ)

noncomputable def iteratedSmoothMax {E : Type*} [AddCommGroup E] [Module ℝ E]
    (ε : ℝ) : {n : ℕ} → (Fin (n + 1) → AffineRealMap E) → E → ℝ
  | 0, f => f 0
  | n + 1, f => fun x =>
      Real.smoothMax ε
        (iteratedSmoothMax ε (fun i : Fin (n + 1) => f i.castSucc) x)
        (f (Fin.last (n + 1)) x)

@[simp]
theorem iteratedSmoothMax_zero {E : Type*} [AddCommGroup E] [Module ℝ E]
    (ε : ℝ) (f : Fin 1 → AffineRealMap E) :
    iteratedSmoothMax ε f = f 0 := rfl

@[simp]
theorem iteratedSmoothMax_succ {E : Type*} [AddCommGroup E] [Module ℝ E]
    {n : ℕ} (ε : ℝ) (f : Fin (n + 2) → AffineRealMap E) :
    iteratedSmoothMax ε f =
      fun x => Real.smoothMax ε
        (iteratedSmoothMax ε (fun i : Fin (n + 1) => f i.castSucc) x)
        (f (Fin.last (n + 1)) x) := rfl

private theorem smoothMax_eq_left_of_add_le {ε x y : ℝ} (hε : 0 < ε)
    (h : y + ε ≤ x) : Real.smoothMax ε x y = x := by
  rw [Real.smoothMax.eq_max_of_le hε ((by linarith : ε ≤ x - y).trans (le_abs_self _))]
  exact max_eq_left (by linarith)

private theorem smoothMax_eq_right_of_add_le {ε x y : ℝ} (hε : 0 < ε)
    (h : x + ε ≤ y) : Real.smoothMax ε x y = y := by
  rw [Real.smoothMax.comm hε.ne']
  exact smoothMax_eq_left_of_add_le hε h

theorem iteratedSmoothMax_fin_three_eq_smoothMax_of_add_le {E : Type*}
    [AddCommGroup E] [Module ℝ E] {f : Fin 3 → AffineRealMap E} {ε : ℝ}
    (hε : 0 < ε) (x : E) (i : Fin 3)
    (h : ∀ j : Fin 3, j ≠ i → f i x + ε ≤ f j x) :
    iteratedSmoothMax ε f x =
      Real.smoothMax ε (f (i + 1) x) (f (i + 2) x) := by
  fin_cases i
  · change Real.smoothMax ε (Real.smoothMax ε (f 0 x) (f 1 x)) (f 2 x) =
      Real.smoothMax ε (f 1 x) (f 2 x)
    have h1 : f 0 x + ε ≤ f 1 x := by simpa using h 1 (by decide)
    rw [smoothMax_eq_right_of_add_le hε h1]
  · change Real.smoothMax ε (Real.smoothMax ε (f 0 x) (f 1 x)) (f 2 x) =
      Real.smoothMax ε (f 2 x) (f 0 x)
    have h0 : f 1 x + ε ≤ f 0 x := by simpa using h 0 (by decide)
    rw [smoothMax_eq_left_of_add_le hε h0]
    exact Real.smoothMax.comm hε.ne' _ _
  · change Real.smoothMax ε (Real.smoothMax ε (f 0 x) (f 1 x)) (f 2 x) =
      Real.smoothMax ε (f 0 x) (f 1 x)
    have h0 : f 2 x + ε ≤ f 0 x := by simpa using h 0 (by decide)
    have hle : f 0 x ≤ Real.smoothMax ε (f 0 x) (f 1 x) :=
      (le_max_left _ _).trans (Real.smoothMax.max_le hε _ _)
    exact smoothMax_eq_left_of_add_le hε (by linarith)

theorem le_iteratedSmoothMax {E : Type*} [AddCommGroup E] [Module ℝ E]
    {ε : ℝ} (hε : 0 < ε) :
    ∀ {n : ℕ} (f : Fin (n + 1) → AffineRealMap E) (x : E) (i : Fin (n + 1)),
      f i x ≤ iteratedSmoothMax ε f x
  | 0, f, x, i => by
      fin_cases i
      simp [iteratedSmoothMax_zero]
  | n + 1, f, x, i => by
      rw [iteratedSmoothMax_succ]
      refine Fin.lastCases ?_ ?_ i
      · exact (le_max_right _ _).trans (Real.smoothMax.max_le hε _ _)
      · intro j
        exact ((le_iteratedSmoothMax hε (f := fun i : Fin (n + 1) => f i.castSucc)
          x j).trans (le_max_left _ _)).trans (Real.smoothMax.max_le hε _ _)

theorem iteratedSmoothMax_le_sup'_add {E : Type*} [AddCommGroup E] [Module ℝ E]
    {ε : ℝ} (hε : 0 < ε) :
    ∀ (n : ℕ) (f : Fin (n + 1) → AffineRealMap E) (x : E),
      iteratedSmoothMax ε f x ≤
        Finset.univ.sup' Finset.univ_nonempty (fun i => f i x) + (n : ℝ) * ε
  | 0, f, x => by
      simp [iteratedSmoothMax_zero]
  | n + 1, f, x => by
      rw [iteratedSmoothMax_succ]
      let g : Fin (n + 1) → AffineRealMap E := fun i => f i.castSucc
      let S : ℝ := Finset.univ.sup' Finset.univ_nonempty
        (fun i : Fin (n + 1) => g i x)
      let T : ℝ := Finset.univ.sup' Finset.univ_nonempty
        (fun i : Fin (n + 2) => f i x)
      have hleft : iteratedSmoothMax ε g x ≤ S + (n : ℝ) * ε :=
        iteratedSmoothMax_le_sup'_add hε n g x
      have hS : S ≤ T := by
        apply Finset.sup'_le
        intro i _
        exact Finset.le_sup' (f := fun i : Fin (n + 2) => f i x)
          (Finset.mem_univ i.castSucc)
      have hlast : f (Fin.last (n + 1)) x ≤ T :=
        Finset.le_sup' (f := fun i : Fin (n + 2) => f i x)
          (Finset.mem_univ (Fin.last (n + 1)))
      have hmax : max (iteratedSmoothMax ε g x) (f (Fin.last (n + 1)) x) ≤
          T + (n : ℝ) * ε := by
        apply max_le
        · linarith
        · exact hlast.trans (le_add_of_nonneg_right
            (mul_nonneg (Nat.cast_nonneg n) hε.le))
      calc
        Real.smoothMax ε (iteratedSmoothMax ε g x) (f (Fin.last (n + 1)) x)
            ≤ max (iteratedSmoothMax ε g x) (f (Fin.last (n + 1)) x) + ε :=
          Real.smoothMax.le_max_add hε _ _
        _ ≤ T + (n : ℝ) * ε + ε := by linarith
        _ = T + ((n + 1 : ℕ) : ℝ) * ε := by push_cast; ring

theorem convexOn_iteratedSmoothMax_aux {E : Type*} [AddCommGroup E] [Module ℝ E]
    {ε : ℝ} (hε : 0 < ε) :
    ∀ {n : ℕ} (f : Fin (n + 1) → AffineRealMap E),
      ConvexOn ℝ univ (fun x => iteratedSmoothMax ε f x)
  | 0, f => by
      rw [iteratedSmoothMax_zero]
      exact (convexOn_id convex_univ).comp_affineMap (f 0)
  | n + 1, f => by
      rw [iteratedSmoothMax_succ]
      exact Real.smoothMax.comp_convexOn hε
        (convexOn_iteratedSmoothMax_aux hε (f := fun i : Fin (n + 1) => f i.castSucc))
        ((convexOn_id convex_univ).comp_affineMap (f (Fin.last (n + 1))))

theorem contDiff_iteratedSmoothMax_affine {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {ε : ℝ} :
    ∀ {n : ℕ} {f : Fin (n + 1) → AffineRealMap E},
      (∀ i, ContDiff ℝ ∞ (fun x => f i x)) →
      ContDiff ℝ ∞ (fun x => iteratedSmoothMax ε f x)
  | 0, f, hf => by
      rw [iteratedSmoothMax_zero]
      exact hf 0
  | n + 1, f, hf => by
      rw [iteratedSmoothMax_succ]
      exact (Real.smoothMax.contDiff ε).comp
        ((contDiff_iteratedSmoothMax_affine
          (f := fun i : Fin (n + 1) => f i.castSucc) (fun i => hf i.castSucc)).prodMk
            (hf (Fin.last (n + 1))))

theorem le_of_nonpos_iteratedSmoothMax {E : Type*} [AddCommGroup E] [Module ℝ E]
    {ε : ℝ} (hε : 0 < ε) :
    ∀ {n : ℕ} {f : Fin (n + 1) → AffineRealMap E} {x : E},
      iteratedSmoothMax ε f x ≤ 0 → ∀ i, f i x ≤ 0
  | 0, f, x, hx, i => by
      fin_cases i
      simpa [iteratedSmoothMax_zero] using hx
  | n + 1, f, x, hx, i => by
      rw [iteratedSmoothMax_succ] at hx
      have hmax : max (iteratedSmoothMax ε (fun i : Fin (n + 1) => f i.castSucc) x)
          (f (Fin.last (n + 1)) x) ≤ 0 :=
        (Real.smoothMax.max_le hε _ _).trans hx
      have hleft : iteratedSmoothMax ε (fun i : Fin (n + 1) => f i.castSucc) x ≤ 0 :=
        (le_max_left _ _).trans hmax
      have hlast : f (Fin.last (n + 1)) x ≤ 0 := (le_max_right _ _).trans hmax
      refine Fin.lastCases ?_ ?_ i
      · exact hlast
      · intro j
        exact le_of_nonpos_iteratedSmoothMax hε hleft j

theorem convexOn_iteratedSmoothMax_affine {E : Type*} [AddCommGroup E] [Module ℝ E]
    {n : ℕ} (f : Fin (n + 1) → AffineRealMap E) {ε : ℝ} (hε : 0 < ε) :
    ConvexOn ℝ univ (fun x => iteratedSmoothMax ε f x) ∧
      ∀ x, iteratedSmoothMax ε f x ≤ 0 → ∀ i, f i x ≤ 0 := by
  exact ⟨convexOn_iteratedSmoothMax_aux hε f, fun x hx i =>
    le_of_nonpos_iteratedSmoothMax hε hx i⟩

end DifferentialGeometry.Analysis.Convex
