/-
Copyright (c) 2026 Zhengyang Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhengyang Zhang
-/
module

public import DifferentialGeometry.Analysis.GeometricMeasure.Currents.Basic

@[expose] public section

open Filter Set
open scoped Topology

namespace DifferentialGeometry.Analysis.GeometricMeasure.Currents

noncomputable section

universe u

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

def IsCompactlyContainedOpen (W U : Set E) : Prop :=
  IsOpen W ∧ IsCompact (closure W) ∧ closure W ⊆ U

def testFormInclusion {W U : Set E} (hWU : W ⊆ U) (n : ℕ) :
    TestFormOn (E := E) W n →ₗ[ℝ] TestFormOn (E := E) U n where
  toFun omega := ⟨omega, omega.property.1, omega.property.2.trans hWU⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem testFormInclusion_coe {W U : Set E} (hWU : W ⊆ U)
    (n : ℕ) (omega : TestFormOn (E := E) W n) :
    ((testFormInclusion hWU n omega : TestFormOn (E := E) U n) :
      EuclideanForm E n) = omega :=
  rfl

def CurrentOn.restrictDomain {W U : Set E} {n : ℕ}
    (T : CurrentOn (E := E) U n) (hWU : W ⊆ U) :
    CurrentOn (E := E) W n where
  toAlgebraicCurrent := T.toAlgebraicCurrent.comp (testFormInclusion hWU n)
  continuous' omegaSeq hconv := by
    apply T.continuous'
    rcases hconv with ⟨K, hK, hKW, hseq, homega, hderiv⟩
    exact ⟨K, hK, hKW.trans hWU, hseq, homega, hderiv⟩

@[simp] theorem CurrentOn.restrictDomain_apply
    {W U : Set E} {n : ℕ} (T : CurrentOn (E := E) U n)
    (hWU : W ⊆ U) (omega : TestFormOn (E := E) W n) :
    T.restrictDomain hWU omega = T (testFormInclusion hWU n omega) :=
  rfl

def CurrentsAgreeOn {U₁ U₂ : Set E} {n : ℕ}
    (S : CurrentOn (E := E) U₁ n)
    (T : CurrentOn (E := E) U₂ n)
    (W : Set E) (hW₁ : W ⊆ U₁) (hW₂ : W ⊆ U₂) : Prop :=
  S.restrictDomain hW₁ = T.restrictDomain hW₂

theorem currentsAgreeOn_iff {U₁ U₂ : Set E} {n : ℕ}
    (S : CurrentOn (E := E) U₁ n)
    (T : CurrentOn (E := E) U₂ n)
    (W : Set E) (hW₁ : W ⊆ U₁) (hW₂ : W ⊆ U₂) :
    CurrentsAgreeOn S T W hW₁ hW₂ ↔
      ∀ omega : TestFormOn (E := E) W n,
        S (testFormInclusion hW₁ n omega) =
          T (testFormInclusion hW₂ n omega) := by
  rw [CurrentsAgreeOn]
  exact CurrentOn.ext_iff

theorem currentsAgreeOn_refl {U : Set E} {n : ℕ}
    (T : CurrentOn (E := E) U n) (W : Set E) (hWU : W ⊆ U) :
    CurrentsAgreeOn T T W hWU hWU :=
  rfl

theorem currentsAgreeOn_symm {U₁ U₂ : Set E} {n : ℕ}
    {S : CurrentOn (E := E) U₁ n}
    {T : CurrentOn (E := E) U₂ n}
    {W : Set E} {hW₁ : W ⊆ U₁} {hW₂ : W ⊆ U₂}
    (h : CurrentsAgreeOn S T W hW₁ hW₂) :
    CurrentsAgreeOn T S W hW₂ hW₁ :=
  h.symm

theorem currentsAgreeOn_trans {U₁ U₂ U₃ : Set E} {n : ℕ}
    {R : CurrentOn (E := E) U₁ n}
    {S : CurrentOn (E := E) U₂ n}
    {T : CurrentOn (E := E) U₃ n}
    {W : Set E} {hW₁ : W ⊆ U₁} {hW₂ : W ⊆ U₂} {hW₃ : W ⊆ U₃}
    (hRS : CurrentsAgreeOn R S W hW₁ hW₂)
    (hST : CurrentsAgreeOn S T W hW₂ hW₃) :
    CurrentsAgreeOn R T W hW₁ hW₃ :=
  hRS.trans hST

def CurrentOn.VanishesOn {U : Set E} {n : ℕ}
    (T : CurrentOn (E := E) U n) (W : Set E) : Prop :=
  ∀ omega : TestFormOn (E := E) U n,
    tsupport (omega : EuclideanForm E n) ⊆ W → T omega = 0

def CurrentOn.zeroRegion {U : Set E} {n : ℕ}
    (T : CurrentOn (E := E) U n) : Set E :=
  ⋃₀ {W : Set E | IsCompactlyContainedOpen W U ∧ T.VanishesOn W}

def CurrentOn.support {U : Set E} {n : ℕ}
    (T : CurrentOn (E := E) U n) : Set E :=
  U \ T.zeroRegion

theorem CurrentOn.isOpen_zeroRegion {U : Set E} {n : ℕ}
    (T : CurrentOn (E := E) U n) : IsOpen T.zeroRegion := by
  apply isOpen_sUnion
  intro W hW
  exact hW.1.1

theorem CurrentOn.support_subset_domain {U : Set E} {n : ℕ}
    (T : CurrentOn (E := E) U n) : T.support ⊆ U :=
  sdiff_subset

theorem CurrentOn.isClosed_supportInDomain {U : Set E} {n : ℕ}
    (T : CurrentOn (E := E) U n) :
    IsClosed {x : U | (x : E) ∈ T.support} := by
  have heq : {x : U | (x : E) ∈ T.support} =
      (Subtype.val : U → E) ⁻¹' (T.zeroRegion)ᶜ := by
    ext x
    simp [CurrentOn.support]
  rw [heq]
  exact T.isOpen_zeroRegion.isClosed_compl.preimage continuous_subtype_val

end

end DifferentialGeometry.Analysis.GeometricMeasure.Currents
