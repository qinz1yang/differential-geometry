module

public import Mathlib.Topology.Maps.Basic
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.UnitInterval

@[expose] public section

open Set Topology unitInterval

namespace DifferentialGeometry.Topology.Path

def IsArcBetween {X : Type*} [TopologicalSpace X] (A : Set X) (p q : X) : Prop :=
  ∃ f : ℝ → X, ContinuousOn f I ∧ InjOn f I ∧ f '' I = A ∧ f 0 = p ∧ f 1 = q

namespace IsArcBetween

theorem mem_nhdsWithin_of_subarc {X : Type*} [TopologicalSpace X] [T2Space X]
    {A B : Set X} {p q r : X} (hA : IsArcBetween A p q) (hB : IsArcBetween B p r)
    (hBA : B ⊆ A) : B ∈ 𝓝[A] p := by
  obtain ⟨f, hfc, hfi, hfA, hf0, _⟩ := hA
  obtain ⟨g, hgc, hgi, hgB, hg0, hg1⟩ := hB
  let γ : I → X := fun t => f t
  let δ : I → X := fun t => g t
  have hγc : Continuous γ := by
    simpa [γ, Function.comp_def] using
      hfc.comp_continuous continuous_subtype_val (fun t => t.2)
  have hδc : Continuous δ := by
    simpa [δ, Function.comp_def] using
      hgc.comp_continuous continuous_subtype_val (fun t => t.2)
  have hγi : Function.Injective γ := by
    intro a b hab
    exact Subtype.ext (hfi a.2 b.2 (by simpa [γ] using hab))
  have hδi : Function.Injective δ := by
    intro a b hab
    exact Subtype.ext (hgi a.2 b.2 (by simpa [δ] using hab))
  have hγr : Set.range γ = A := by
    ext x
    constructor
    · rintro ⟨t, rfl⟩
      exact hfA ▸ mem_image_of_mem f t.2
    · intro hx
      obtain ⟨t, ht, rfl⟩ := hfA.symm ▸ hx
      exact ⟨⟨t, ht⟩, rfl⟩
  have hδr : Set.range δ = B := by
    ext x
    constructor
    · rintro ⟨t, rfl⟩
      exact hgB ▸ mem_image_of_mem g t.2
    · intro hx
      obtain ⟨t, ht, rfl⟩ := hgB.symm ▸ hx
      exact ⟨⟨t, ht⟩, rfl⟩
  have hγ0 : γ 0 = p := hf0
  have hδ0 : δ 0 = p := hg0
  have hδ1 : δ 1 = r := hg1
  have hpr : p ≠ r := by
    intro h
    have h01 : (0 : I) = 1 := hδi (by simpa [hδ0, hδ1] using h)
    exact zero_ne_one h01
  have hbconn : IsConnected B := by
    rw [← hδr]
    simpa using isConnected_univ.image δ hδc.continuousOn
  have hγclosed : IsClosedMap γ := fun C hC =>
    (hC.isCompact.image hγc).isClosed
  have hpre : IsConnected (γ ⁻¹' B) :=
    hbconn.preimage_of_isClosedMap hγi hγclosed (by rw [hγr]; exact hBA)
  have hpB : p ∈ B := by
    rw [← hδr]
    exact ⟨0, hδ0⟩
  have hrB : r ∈ B := by
    rw [← hδr]
    exact ⟨1, hδ1⟩
  have hrA : r ∈ A := hBA hrB
  obtain ⟨s, hs⟩ : r ∈ Set.range γ := by
    rw [hγr]
    exact hrA
  have hs0 : s ≠ 0 := by
    intro h
    apply hpr
    calc
      p = γ 0 := hγ0.symm
      _ = γ s := by rw [h]
      _ = r := hs
  have hspos : (0 : I) < s := lt_of_le_of_ne s.2.1 (Ne.symm hs0)
  have h0mem : (0 : I) ∈ γ ⁻¹' B := by
    change γ 0 ∈ B
    rw [hγ0]
    exact hpB
  have hsmem : s ∈ γ ⁻¹' B := by
    change γ s ∈ B
    rw [hs]
    exact hrB
  have hIccsub : Set.Icc (0 : I) s ⊆ γ ⁻¹' B := hpre.Icc_subset h0mem hsmem
  have hsubB : γ '' Set.Icc (0 : I) s ⊆ B := Set.image_subset_iff.2 hIccsub
  have hIcc : Set.Icc (0 : I) s ∈ 𝓝 (0 : I) := by
    have hpre' : (Subtype.val : I → ℝ) ⁻¹' Set.Icc (-1 : ℝ) (s : ℝ) ∈ 𝓝 (0 : I) :=
      (continuous_subtype_val.continuousAt).preimage_mem_nhds
        (Icc_mem_nhds (by norm_num) (by exact_mod_cast hspos))
    convert hpre' using 1
    ext t
    simp only [Set.mem_Icc, Set.mem_preimage]
    constructor
    · rintro ⟨-, hts⟩
      exact ⟨by linarith [t.2.1], hts⟩
    · rintro ⟨-, hts⟩
      exact ⟨t.2.1, hts⟩
  have hemb : IsEmbedding γ :=
    (IsClosedEmbedding.of_continuous_injective_isClosedMap hγc hγi hγclosed).isEmbedding
  have hnhds : γ '' Set.Icc (0 : I) s ∈ 𝓝[Set.range γ] (γ 0) :=
    hemb.isInducing.image_mem_nhdsWithin hIcc
  exact Filter.mem_of_superset (by simpa [hγr, hγ0] using hnhds) hsubB

end IsArcBetween

end DifferentialGeometry.Topology.Path
