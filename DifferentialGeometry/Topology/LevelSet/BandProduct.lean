module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Topology.Homeomorph.Lemmas
public import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.Order.ProjIcc
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Set

@[expose] public section

noncomputable section

open Set Filter Topology

namespace DifferentialGeometry.Geometry.Collapse

variable {X : Type*} [TopologicalSpace X]

theorem exists_embedding_level_of_band_product {P : Type*} [TopologicalSpace P] [CompactSpace P]
    [T2Space P] {a b : ℝ} (hab : a ≤ b) {e : P × Icc a b → X} (he : Continuous e)
    (heinj : Function.Injective e) {F : X → ℝ} (hF : Continuous F) {s₀ : ℝ}
    (hmono : ∀ p, StrictMono (fun s : Icc a b => F (e (p, s))))
    (hlow : ∀ p, F (e (p, ⟨a, left_mem_Icc.2 hab⟩)) < s₀)
    (hhigh : ∀ p, s₀ < F (e (p, ⟨b, right_mem_Icc.2 hab⟩))) :
    ∃ c : P → X, Continuous c ∧ Function.Injective c ∧
      range c = {x | x ∈ range e ∧ F x = s₀} := by
  set G : Set (P × Icc a b) := {q | F (e q) = s₀} with hG
  have hGc : IsClosed G := isClosed_eq (hF.comp he) continuous_const
  have : CompactSpace G := isCompact_iff_compactSpace.1 hGc.isCompact
  have hex : ∀ p, ∃ s : Icc a b, F (e (p, s)) = s₀ := by
    intro p
    set f : ℝ → ℝ := fun s => F (e (p, projIcc a b hab s)) with hf
    have hfc : ContinuousOn f (Icc a b) :=
      (hF.comp (he.comp (continuous_const.prodMk continuous_projIcc))).continuousOn
    have hfa : f a = F (e (p, ⟨a, left_mem_Icc.2 hab⟩)) := by rw [hf]; simp [projIcc_left]
    have hfb : f b = F (e (p, ⟨b, right_mem_Icc.2 hab⟩)) := by rw [hf]; simp [projIcc_right]
    obtain ⟨s, hs, hfs⟩ := intermediate_value_Icc hab hfc
      ⟨(hfa ▸ hlow p).le, (hfb ▸ hhigh p).le⟩
    refine ⟨⟨s, hs⟩, ?_⟩
    rw [← hfs, hf]
    simp only [projIcc_of_mem hab hs]
  set π : G → P := fun q => q.1.1 with hπ
  have hπc : Continuous π := continuous_fst.comp continuous_subtype_val
  have hπbij : Function.Bijective π := by
    refine ⟨fun q q' hqq' => ?_, fun p => ?_⟩
    · obtain ⟨⟨p, s⟩, hq⟩ := q
      obtain ⟨⟨p', s'⟩, hq'⟩ := q'
      change p = p' at hqq'
      subst hqq'
      have hs : s = s' := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with h | h
        · have := hmono p h
          change F (e (p, s)) = s₀ at hq
          change F (e (p, s')) = s₀ at hq'
          linarith
        · have := hmono p h
          change F (e (p, s)) = s₀ at hq
          change F (e (p, s')) = s₀ at hq'
          linarith
      subst hs
      rfl
    · obtain ⟨s, hs⟩ := hex p
      exact ⟨⟨(p, s), hs⟩, rfl⟩
  set h : G ≃ₜ P := Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective π hπbij) hπc with hh
  refine ⟨fun p => e (h.symm p).1, he.comp (continuous_subtype_val.comp h.symm.continuous),
    fun p p' hpp' => h.symm.injective (Subtype.ext (heinj hpp')), ?_⟩
  ext x
  constructor
  · rintro ⟨p, rfl⟩
    exact ⟨⟨_, rfl⟩, (h.symm p).2⟩
  · rintro ⟨⟨q, rfl⟩, hq⟩
    refine ⟨h ⟨q, hq⟩, ?_⟩
    change e (h.symm (h ⟨q, hq⟩)).1 = e q
    rw [h.symm_apply_apply]

end DifferentialGeometry.Geometry.Collapse
