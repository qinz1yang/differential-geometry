/-
Copyright (c) 2026 Zhengyang Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhengyang Zhang
-/
module

public import DifferentialGeometry.Analysis.GeometricMeasure.Isodiametric.SteinerVolume

@[expose] public section

open Metric Set MeasureTheory
open scoped ENNReal

namespace DifferentialGeometry.Analysis.GeometricMeasure.Steiner

def coordinateReflection {n : ℕ} (j : Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (Function.update x.ofLp j (-x j))

@[simp] theorem coordinateReflection_same {n : ℕ} (j : Fin n)
    (x : EuclideanSpace ℝ (Fin n)) : coordinateReflection j x j = -x j := by
  simp [coordinateReflection]

theorem coordinateReflection_of_ne {n : ℕ} {i j : Fin n} (hij : i ≠ j)
    (x : EuclideanSpace ℝ (Fin n)) : coordinateReflection j x i = x i :=
  Function.update_of_ne hij _ _

@[simp] theorem coordinateReflection_involutive {n : ℕ} (j : Fin n)
    (x : EuclideanSpace ℝ (Fin n)) :
    coordinateReflection j (coordinateReflection j x) = x := by
  ext i
  by_cases hij : i = j
  · subst i
    simp
  · simp only [coordinateReflection_of_ne hij]

theorem continuous_coordinateReflection {n : ℕ} (j : Fin n) :
    Continuous (coordinateReflection j : EuclideanSpace ℝ (Fin n) → _) := by
  apply (PiLp.continuous_toLp 2 (fun _ : Fin n => ℝ)).comp
  apply continuous_pi
  intro i
  by_cases hij : i = j
  · subst i
    simpa only [Function.update_self] using
      (show Continuous (fun x : EuclideanSpace ℝ (Fin n) => -x j) by fun_prop)
  · simpa only [Function.update_of_ne hij] using
      (show Continuous (fun x : EuclideanSpace ℝ (Fin n) => x i) by fun_prop)

theorem coordinateSlice_reflection_same {n : ℕ} (j : Fin n)
    (A : Set (EuclideanSpace ℝ (Fin n))) (x : EuclideanSpace ℝ (Fin n)) :
    coordinateSlice j A (coordinateReflection j x) = coordinateSlice j A x := by
  ext t
  change (WithLp.toLp 2 (Function.update (Function.update x.ofLp j (-x j)) j t) ∈ A) ↔ _
  rw [Function.update_idem]
  rfl

theorem coordinateReflection_update {n : ℕ} {i j : Fin n} (hij : i ≠ j)
    (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    coordinateReflection i (WithLp.toLp 2 (Function.update x.ofLp j t)) =
      WithLp.toLp 2 (Function.update (coordinateReflection i x).ofLp j t) := by
  ext k
  by_cases hki : k = i
  · subst k
    simp [coordinateReflection, hij]
  · by_cases hkj : k = j
    · subst k
      simp [coordinateReflection, hij, Ne.symm hij]
    · simp [coordinateReflection, Function.update_apply, hki, hkj]

theorem coordinateSlice_reflection_of_symmetry {n : ℕ} {i j : Fin n} (hij : i ≠ j)
    {A : Set (EuclideanSpace ℝ (Fin n))}
    (hA : ∀ x ∈ A, coordinateReflection i x ∈ A)
    (x : EuclideanSpace ℝ (Fin n)) :
    coordinateSlice j A (coordinateReflection i x) = coordinateSlice j A x := by
  ext t
  change (WithLp.toLp 2 (Function.update (coordinateReflection i x).ofLp j t) ∈ A) ↔
    WithLp.toLp 2 (Function.update x.ofLp j t) ∈ A
  rw [← coordinateReflection_update hij]
  constructor
  · intro h
    simpa only [coordinateReflection_involutive] using hA _ h
  · exact hA _

theorem steinerSymmetrization_reflection {n : ℕ} (j : Fin n)
    (A : Set (EuclideanSpace ℝ (Fin n))) :
    ∀ x ∈ steinerSymmetrization j A,
      coordinateReflection j x ∈ steinerSymmetrization j A := by
  intro x hx
  change coordinateReflection j x j ∈
    centeredSlice (coordinateSlice j A (coordinateReflection j x))
  rw [coordinateReflection_same, coordinateSlice_reflection_same]
  exact neg_mem_centeredSlice hx

theorem steinerSymmetrization_preserves_reflection {n : ℕ} {i j : Fin n}
    (hij : i ≠ j) {A : Set (EuclideanSpace ℝ (Fin n))}
    (hA : ∀ x ∈ A, coordinateReflection i x ∈ A) :
    ∀ x ∈ steinerSymmetrization j A,
      coordinateReflection i x ∈ steinerSymmetrization j A := by
  intro x hx
  change coordinateReflection i x j ∈
    centeredSlice (coordinateSlice j A (coordinateReflection i x))
  rw [coordinateReflection_of_ne hij.symm, coordinateSlice_reflection_of_symmetry hij hA]
  exact hx

private theorem coordinate_reflection_mem_closure {n : ℕ} (i : Fin n)
    {A : Set (EuclideanSpace ℝ (Fin n))}
    (hA : ∀ x ∈ A, coordinateReflection i x ∈ A) :
    ∀ x ∈ closure A, coordinateReflection i x ∈ closure A := by
  intro x hx
  have hsub : A ⊆ coordinateReflection i ⁻¹' closure A :=
    fun y hy => subset_closure (hA y hy)
  exact closure_minimal hsub
    (isClosed_closure.preimage (continuous_coordinateReflection i)) hx

theorem compactSteiner_reflection {n : ℕ} (j : Fin n)
    (A : Set (EuclideanSpace ℝ (Fin n))) :
    ∀ x ∈ compactSteiner j A,
      coordinateReflection j x ∈ compactSteiner j A :=
  coordinate_reflection_mem_closure j (steinerSymmetrization_reflection j A)

theorem compactSteiner_preserves_reflection {n : ℕ} {i j : Fin n}
    (hij : i ≠ j) {A : Set (EuclideanSpace ℝ (Fin n))}
    (hA : ∀ x ∈ A, coordinateReflection i x ∈ A) :
    ∀ x ∈ compactSteiner j A,
      coordinateReflection i x ∈ compactSteiner j A :=
  coordinate_reflection_mem_closure i (steinerSymmetrization_preserves_reflection hij hA)

theorem neg_mem_of_coordinate_reflections {n : ℕ} {A : Set (EuclideanSpace ℝ (Fin n))}
    (hA : ∀ i, ∀ x ∈ A, coordinateReflection i x ∈ A) :
    ∀ x ∈ A, -x ∈ A := by
  intro x hx
  have hmem (s : Finset (Fin n)) :
      WithLp.toLp 2 (fun k => if k ∈ s then -x k else x k) ∈ A := by
    induction s using Finset.induction_on with
    | empty => simpa using hx
    | @insert i s hi ih =>
      have h := hA i _ ih
      convert h using 1
      ext k
      by_cases hki : k = i
      · subst k
        simp [coordinateReflection, hi]
      · simp [coordinateReflection, hki]
  have heq : (WithLp.toLp 2 fun k => -x k) = -x := by
    ext k
    rfl
  simpa only [Finset.mem_univ, ite_true, heq] using hmem Finset.univ

theorem exists_centrally_symmetric_compact_replacement {n : ℕ}
    {A : Set (EuclideanSpace ℝ (Fin n))} (hA : IsCompact A) :
    ∃ K : Set (EuclideanSpace ℝ (Fin n)), IsCompact K ∧ ediam K ≤ ediam A ∧
      volume A ≤ volume K ∧ ∀ x ∈ K, -x ∈ K := by
  have hfinite (s : Finset (Fin n)) :
      ∃ K : Set (EuclideanSpace ℝ (Fin n)), IsCompact K ∧ ediam K ≤ ediam A ∧
        volume A ≤ volume K ∧ ∀ i ∈ s, ∀ x ∈ K, coordinateReflection i x ∈ K := by
    induction s using Finset.induction_on with
    | empty => exact ⟨A, hA, le_rfl, le_rfl, by simp⟩
    | @insert i s hi ih =>
      obtain ⟨K, hK, hdiam, hvol, hsym⟩ := ih
      refine ⟨compactSteiner i K, isCompact_compactSteiner i hK,
        (ediam_compactSteiner_le i K).trans hdiam,
        hvol.trans (volume_le_volume_compactSteiner i hK), ?_⟩
      intro k hk
      rcases Finset.mem_insert.mp hk with hki | hk
      · subst k
        exact compactSteiner_reflection i K
      · apply compactSteiner_preserves_reflection
        · intro hki
          subst k
          exact hi hk
        · exact hsym k hk
  obtain ⟨K, hK, hdiam, hvol, hsym⟩ := hfinite Finset.univ
  exact ⟨K, hK, hdiam, hvol,
    neg_mem_of_coordinate_reflections (fun i => hsym i (Finset.mem_univ i))⟩

end DifferentialGeometry.Analysis.GeometricMeasure.Steiner
