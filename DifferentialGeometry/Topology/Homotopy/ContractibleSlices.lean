module

public import Mathlib.Topology.Homotopy.Contractible
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Tactic.FunProp

@[expose] public section

noncomputable section
open Set
open Complex (I)
open scoped Topology

namespace DifferentialGeometry.Topology

def spinePoint (s : ℝ → ℝ) (x : ℝ) : ℂ := (x : ℂ) + (s x : ℂ) * I

theorem continuous_spinePoint {s : ℝ → ℝ} (hs : Continuous s) : Continuous (spinePoint s) := by
  unfold spinePoint
  fun_prop

theorem contractibleSpace_of_verticalSlices {S : Set ℂ} (hne : S.Nonempty) {s : ℝ → ℝ}
    (hs : Continuous s) (x₀ : ℝ)
    (hvert : ∀ z ∈ S, ∀ t ∈ Icc (0 : ℝ) 1,
      (z.re : ℂ) + (((1 - t) * z.im + t * s z.re : ℝ) : ℂ) * I ∈ S)
    (hspine : ∀ z ∈ S, ∀ t ∈ Icc (0 : ℝ) 1, spinePoint s ((1 - t) * z.re + t * x₀) ∈ S) :
    ContractibleSpace S := by
  have : Nonempty S := hne.to_subtype
  rw [contractible_iff_id_nullhomotopic]
  have hz₀ : spinePoint s x₀ ∈ S := by
    obtain ⟨z, hz⟩ := hne
    have h := hspine z hz 1 ⟨zero_le_one, le_rfl⟩
    simpa using h
  let F₁ : C(S, S) := ⟨fun z => ⟨spinePoint s z.1.re, by
      have h := hvert z.1 z.2 1 ⟨zero_le_one, le_rfl⟩
      simpa [spinePoint] using h⟩, by
    refine Continuous.subtype_mk ?_ _
    exact (continuous_spinePoint hs).comp (Complex.continuous_re.comp continuous_subtype_val)⟩
  have h1 : (ContinuousMap.id S).Homotopic F₁ := by
    refine ⟨{
      toFun := fun p => ⟨(p.2.1.re : ℂ) + (((1 - (p.1 : ℝ)) * p.2.1.im + (p.1 : ℝ) *
        s p.2.1.re : ℝ) : ℂ) * I, hvert p.2.1 p.2.2 p.1 p.1.2⟩
      continuous_toFun := by
        refine Continuous.subtype_mk ?_ _
        have hre : Continuous fun p : unitInterval × S => p.2.1.re :=
          Complex.continuous_re.comp (continuous_subtype_val.comp continuous_snd)
        have him : Continuous fun p : unitInterval × S => p.2.1.im :=
          Complex.continuous_im.comp (continuous_subtype_val.comp continuous_snd)
        have ht : Continuous fun p : unitInterval × S => (p.1 : ℝ) :=
          continuous_subtype_val.comp continuous_fst
        have hsr : Continuous fun p : unitInterval × S => s p.2.1.re := hs.comp hre
        fun_prop
      map_zero_left := fun z => by
        apply Subtype.ext
        simp [Complex.re_add_im]
      map_one_left := fun z => by
        apply Subtype.ext
        simp [F₁, spinePoint] }⟩
  have h2 : F₁.Homotopic (ContinuousMap.const S ⟨spinePoint s x₀, hz₀⟩) := by
    refine ⟨{
      toFun := fun p => ⟨spinePoint s ((1 - (p.1 : ℝ)) * p.2.1.re + (p.1 : ℝ) * x₀),
        hspine p.2.1 p.2.2 p.1 p.1.2⟩
      continuous_toFun := by
        refine Continuous.subtype_mk ?_ _
        have hre : Continuous fun p : unitInterval × S => p.2.1.re :=
          Complex.continuous_re.comp (continuous_subtype_val.comp continuous_snd)
        have ht : Continuous fun p : unitInterval × S => (p.1 : ℝ) :=
          continuous_subtype_val.comp continuous_fst
        exact (continuous_spinePoint hs).comp (by fun_prop)
      map_zero_left := fun z => by
        apply Subtype.ext
        simp [F₁]
      map_one_left := fun z => by
        apply Subtype.ext
        simp }⟩
  exact ⟨_, h1.trans h2⟩

def swapReIm (z : ℂ) : ℂ := I * (starRingEnd ℂ) z

theorem swapReIm_re (z : ℂ) : (swapReIm z).re = z.im := by simp [swapReIm]

theorem swapReIm_im (z : ℂ) : (swapReIm z).im = z.re := by simp [swapReIm]

theorem swapReIm_swapReIm (z : ℂ) : swapReIm (swapReIm z) = z := by
  apply Complex.ext <;> simp [swapReIm_re, swapReIm_im]

def swapReImHomeomorph : ℂ ≃ₜ ℂ where
  toFun := swapReIm
  invFun := swapReIm
  left_inv := swapReIm_swapReIm
  right_inv := swapReIm_swapReIm
  continuous_toFun := by unfold swapReIm; fun_prop
  continuous_invFun := by unfold swapReIm; fun_prop

theorem contractibleSpace_of_horizontalSlices {S : Set ℂ} (hne : S.Nonempty) {s : ℝ → ℝ}
    (hs : Continuous s) (y₀ : ℝ)
    (hhor : ∀ z ∈ S, ∀ t ∈ Icc (0 : ℝ) 1,
      (((1 - t) * z.re + t * s z.im : ℝ) : ℂ) + (z.im : ℂ) * I ∈ S)
    (hspine : ∀ z ∈ S, ∀ t ∈ Icc (0 : ℝ) 1,
      ((s ((1 - t) * z.im + t * y₀) : ℝ) : ℂ) + (((1 - t) * z.im + t * y₀ : ℝ) : ℂ) * I ∈ S) :
    ContractibleSpace S := by
  have hS' : ContractibleSpace (swapReImHomeomorph '' S) := by
    have hmem : ∀ w, w ∈ swapReImHomeomorph '' S ↔ swapReIm w ∈ S := by
      intro w
      constructor
      · rintro ⟨z, hz, rfl⟩
        change swapReIm (swapReIm z) ∈ S
        rwa [swapReIm_swapReIm]
      · intro hw
        exact ⟨swapReIm w, hw, swapReIm_swapReIm w⟩
    refine contractibleSpace_of_verticalSlices (hne.image _) hs y₀ (fun w hw t ht => ?_)
      (fun w hw t ht => ?_)
    · rw [hmem] at hw ⊢
      have h := hhor _ hw t ht
      rw [swapReIm_re, swapReIm_im] at h
      convert h using 1
      apply Complex.ext <;> simp [swapReIm]
    · rw [hmem] at hw ⊢
      have h := hspine _ hw t ht
      rw [swapReIm_im] at h
      convert h using 1
      apply Complex.ext <;> simp [swapReIm, spinePoint]
  exact (swapReImHomeomorph.image S).contractibleSpace

end DifferentialGeometry.Topology
