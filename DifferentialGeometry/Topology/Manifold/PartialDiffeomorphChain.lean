module

public import Mathlib.Geometry.Manifold.LocalDiffeomorph
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.Order.IsBotOne
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
import all Mathlib.Order.Notation

@[expose] public section

set_option autoImplicit false

noncomputable section

open scoped Manifold ContDiff

namespace DifferentialGeometry.Manifold

universe u v

noncomputable def partialDiffeomorphToFirstAux {n : ℕ} {E : Type u} {H : Type v}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} {M : Fin (n + 1) → Type u}
    [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace H (M i)]
    (top first₀ : Fin (n + 1))
    (F : ∀ i : Fin n, first₀ ≤ i.castSucc → i.succ ≤ top →
      PartialDiffeomorph I I (M i.succ) (M i.castSucc) ∞) :
    ∀ (k : ℕ) (first : Fin (n + 1)),
      top.val - first.val = k → first₀ ≤ first → first ≤ top →
      PartialDiffeomorph I I (M top) (M first) ∞
  | 0, first, hgap, hfirst, hle => by
      have hfl : first = top := Fin.ext (by omega)
      subst first
      exact (Diffeomorph.refl I (M top) ∞).toPartialDiffeomorph
  | k + 1, first, hgap, hfirst, hle => by
      have hlt : first.val < top.val := by omega
      let i : Fin n := ⟨first.val, by omega⟩
      have hfirst' : first₀ ≤ i.succ := by
        simp only [Fin.le_iff_val_le_val, Fin.val_succ, i]
        omega
      have hsucc : i.succ ≤ top := by
        simp only [Fin.le_iff_val_le_val, Fin.val_succ, i]
        omega
      have hgap' : top.val - i.succ.val = k := by
        simp only [Fin.val_succ, i]
        omega
      have hF1 : first₀ ≤ i.castSucc := hfirst
      exact (partialDiffeomorphToFirstAux top first₀ F k i.succ hgap' hfirst' hsucc).trans
        (F i hF1 hsucc)

noncomputable def partialDiffeomorphToFirst {n : ℕ} {E : Type u} {H : Type v}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} {M : Fin (n + 1) → Type u}
    [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace H (M i)]
    (top first₀ : Fin (n + 1))
    (F : ∀ i : Fin n, first₀ ≤ i.castSucc → i.succ ≤ top →
      PartialDiffeomorph I I (M i.succ) (M i.castSucc) ∞)
    (first : Fin (n + 1)) (hfirst : first₀ ≤ first) (hle : first ≤ top) :
    PartialDiffeomorph I I (M top) (M first) ∞ :=
  partialDiffeomorphToFirstAux top first₀ F (top.val - first.val) first rfl hfirst hle

private theorem partialDiffeomorphToFirstAux_apply {n : ℕ} {E : Type u} {H : Type v}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} {M : Fin (n + 1) → Type u}
    [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace H (M i)]
    (top first₀ : Fin (n + 1))
    (F : ∀ i : Fin n, first₀ ≤ i.castSucc → i.succ ≤ top →
      PartialDiffeomorph I I (M i.succ) (M i.castSucc) ∞)
    (x : ∀ i, M i)
    (hx : ∀ i h₁ h₂, x i.succ ∈ (F i h₁ h₂).source ∧
      F i h₁ h₂ (x i.succ) = x i.castSucc) :
    ∀ (k : ℕ) (first : Fin (n + 1)) (hgap : top.val - first.val = k)
      (hfirst : first₀ ≤ first) (hle : first ≤ top),
      x top ∈ (partialDiffeomorphToFirstAux top first₀ F k first hgap hfirst hle).source ∧
        partialDiffeomorphToFirstAux top first₀ F k first hgap hfirst hle (x top) = x first := by
  intro k
  induction k with
  | zero =>
      intro first hgap hfirst hle
      have hfl : first = top := Fin.ext (by omega)
      subst first
      have hzero : partialDiffeomorphToFirstAux top first₀ F 0 top hgap hfirst hle =
          (Diffeomorph.refl I (M top) ∞).toPartialDiffeomorph := by
        simp [partialDiffeomorphToFirstAux]
      rw [hzero]
      exact ⟨Set.mem_univ _, rfl⟩
  | succ k ih =>
      intro first hgap hfirst hle
      have hlt : first.val < top.val := by omega
      let i : Fin n := ⟨first.val, by omega⟩
      have hfirst' : first₀ ≤ i.succ := by
        simp only [Fin.le_iff_val_le_val, Fin.val_succ, i]
        omega
      have hsucc : i.succ ≤ top := by
        simp only [Fin.le_iff_val_le_val, Fin.val_succ, i]
        omega
      have hgap' : top.val - i.succ.val = k := by
        simp only [Fin.val_succ, i]
        omega
      have hF1 : first₀ ≤ i.castSucc := hfirst
      have hrec := ih i.succ hgap' hfirst' hsucc
      have hstep : partialDiffeomorphToFirstAux top first₀ F (k + 1) first hgap hfirst hle =
          (partialDiffeomorphToFirstAux top first₀ F k i.succ hgap' hfirst' hsucc).trans
            (F i hF1 hsucc) := by
        simp [partialDiffeomorphToFirstAux, i]
      rw [hstep]
      constructor
      · change x top ∈
          ((partialDiffeomorphToFirstAux top first₀ F k i.succ hgap' hfirst' hsucc).trans
            (F i hF1 hsucc)).source
        change x top ∈
          (partialDiffeomorphToFirstAux top first₀ F k i.succ hgap' hfirst' hsucc).source ∧
          partialDiffeomorphToFirstAux top first₀ F k i.succ hgap' hfirst' hsucc (x top) ∈
            (F i hF1 hsucc).source
        exact ⟨hrec.1, by simpa [hrec.2] using (hx i hF1 hsucc).1⟩
      · change (F i hF1 hsucc)
          (partialDiffeomorphToFirstAux top first₀ F k i.succ hgap' hfirst' hsucc (x top)) =
          x i.castSucc
        rw [hrec.2, (hx i hF1 hsucc).2]

theorem partialDiffeomorphToFirst_apply {n : ℕ} {E : Type u} {H : Type v}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} {M : Fin (n + 1) → Type u}
    [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace H (M i)]
    (top first₀ : Fin (n + 1))
    (F : ∀ i : Fin n, first₀ ≤ i.castSucc → i.succ ≤ top →
      PartialDiffeomorph I I (M i.succ) (M i.castSucc) ∞)
    (x : ∀ i, M i)
    (hx : ∀ i h₁ h₂, x i.succ ∈ (F i h₁ h₂).source ∧
      F i h₁ h₂ (x i.succ) = x i.castSucc)
    (first : Fin (n + 1)) (hfirst : first₀ ≤ first) (hle : first ≤ top) :
    x top ∈ (partialDiffeomorphToFirst top first₀ F first hfirst hle).source ∧
      partialDiffeomorphToFirst top first₀ F first hfirst hle (x top) = x first :=
  partialDiffeomorphToFirstAux_apply top first₀ F x hx (top.val - first.val) first rfl hfirst hle

theorem exists_partialDiffeomorph_of_chain {n : ℕ} {E : Type u} {H : Type v}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} {M : Fin (n + 1) → Type u}
    [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace H (M i)]
    [∀ i, IsManifold I ∞ (M i)]
    (F : ∀ i : Fin n,
      PartialDiffeomorph I I (M i.succ) (M i.castSucc) ∞)
    (x : ∀ i, M i)
    (hx : ∀ i, x i.succ ∈ (F i).source ∧ F i (x i.succ) = x i.castSucc) :
    ∃ G : PartialDiffeomorph I I (M (Fin.last n)) (M 0) ∞,
      x (Fin.last n) ∈ G.source ∧ G (x (Fin.last n)) = x 0 := by
  classical
  let F' : ∀ i : Fin n, (0 : Fin (n + 1)) ≤ i.castSucc → i.succ ≤ Fin.last n →
      PartialDiffeomorph I I (M i.succ) (M i.castSucc) ∞ := fun i _ _ => F i
  let G := partialDiffeomorphToFirst (Fin.last n) 0 F' 0 (by simp) (by simp)
  have hx' : ∀ i h₁ h₂, x i.succ ∈ (F' i h₁ h₂).source ∧
      F' i h₁ h₂ (x i.succ) = x i.castSucc := by
    intro i _ _; exact hx i
  exact ⟨G, partialDiffeomorphToFirst_apply (Fin.last n) 0 F' x hx' 0 (by simp) (by simp)⟩

end DifferentialGeometry.Manifold
