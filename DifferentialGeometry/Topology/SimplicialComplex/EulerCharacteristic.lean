module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Ring
public import DifferentialGeometry.Topology.SimplicialComplex.Incidence
public import Mathlib.Analysis.Normed.Module.Basic
public import DifferentialGeometry.Topology.SimplicialComplex.EdgeGraph

@[expose] public section

open Finset

namespace DifferentialGeometry.Topology.SimplicialComplex

noncomputable section

variable {ι : Type*} (K : PreAbstractSimplicialComplex ι) [Finite K.faces]

def faceEulerChar : ℤ := ∑ s ∈ (Set.toFinite K.faces).toFinset, -(-1 : ℤ) ^ s.card

theorem faceEulerChar_eq_sum (d : ℕ) (hd : ∀ s ∈ K, s.card ≤ d) :
    faceEulerChar K = ∑ n ∈ range (d + 1), -(-1 : ℤ) ^ n * (facesOfCard K n).card := by
  classical
  have hmap : ∀ s ∈ (Set.toFinite K.faces).toFinset, s.card ∈ range (d + 1) := by
    intro s hs
    exact mem_range.mpr (Nat.lt_succ_of_le (hd s ((Set.toFinite K.faces).mem_toFinset.mp hs)))
  unfold faceEulerChar
  rw [← sum_fiberwise_of_maps_to hmap]
  apply sum_congr rfl
  intro n hn
  change (∑ s ∈ facesOfCard K n, -(-1 : ℤ) ^ s.card) = _
  calc
    _ = ∑ _s ∈ facesOfCard K n, -(-1 : ℤ) ^ n := by
      apply sum_congr rfl
      intro s hs
      rw [((mem_facesOfCard K).mp hs).2]
    _ = _ := by simp [mul_comm]

theorem faceEulerChar_eq_of_card_le_four (hd : ∀ s ∈ K, s.card ≤ 4) :
    faceEulerChar K = (facesOfCard K 1).card - (facesOfCard K 2).card +
      (facesOfCard K 3).card - (facesOfCard K 4).card := by
  rw [faceEulerChar_eq_sum K 4 hd]
  simp [sum_range_succ]
  ring

theorem faceEulerChar_eq_of_card_le_three (hd : ∀ s ∈ K, s.card ≤ 3) :
    faceEulerChar K = (facesOfCard K 1).card - (facesOfCard K 2).card +
      (facesOfCard K 3).card := by
  rw [faceEulerChar_eq_sum K 3 hd]
  simp [sum_range_succ]
  ring

theorem faceEulerChar_eq_of_card_le_two (hd : ∀ s ∈ K, s.card ≤ 2) :
    faceEulerChar K = (facesOfCard K 1).card - (facesOfCard K 2).card := by
  rw [faceEulerChar_eq_sum K 2 hd]
  simp [sum_range_succ, sub_eq_add_neg, add_comm]

@[simp]
theorem faceEulerChar_bot : faceEulerChar (⊥ : PreAbstractSimplicialComplex ι) = 0 := by
  have h : (Set.toFinite (⊥ : PreAbstractSimplicialComplex ι).faces).toFinset = ∅ := by
    ext s
    simp only [Set.Finite.mem_toFinset, notMem_empty, iff_false]
    exact id
  simp [faceEulerChar, h]

theorem faceEulerChar_sup_add_faceEulerChar_inf
    (L : PreAbstractSimplicialComplex ι) [Finite L.faces] :
    faceEulerChar (K ⊔ L) + faceEulerChar (K ⊓ L) =
      faceEulerChar K + faceEulerChar L := by
  classical
  have hsup : (Set.toFinite (K ⊔ L).faces).toFinset =
      (Set.toFinite K.faces).toFinset ∪ (Set.toFinite L.faces).toFinset := by
    ext s
    simp only [Set.Finite.mem_toFinset, mem_union]
    rfl
  have hinf : (Set.toFinite (K ⊓ L).faces).toFinset =
      (Set.toFinite K.faces).toFinset ∩ (Set.toFinite L.faces).toFinset := by
    ext s
    simp only [Set.Finite.mem_toFinset, mem_inter]
    rfl
  simp only [faceEulerChar, hsup, hinf]
  exact sum_union_inter

theorem faceEulerChar_map_of_injective {κ : Type*} [DecidableEq κ]
    (f : ι → κ) (hf : Function.Injective f) :
    faceEulerChar (K.map f) = faceEulerChar K := by
  classical
  have hmap : (Set.toFinite (K.map f).faces).toFinset =
      (Set.toFinite K.faces).toFinset.image (fun s => s.image f) := by
    ext s
    simp only [Set.Finite.mem_toFinset, mem_image]
    rfl
  rw [faceEulerChar, hmap, sum_image]
  · apply sum_congr rfl
    intro s hs
    rw [card_image_of_injective _ hf]
  · exact (image_injective hf).injOn

end

def incidentEdges {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (K : Geometry.SimplicialComplex ℝ E) (v : E) : Set (Finset E) :=
  {e | e ∈ K.faces ∧ e.card = 2 ∧ v ∈ e}

theorem two_mul_eulerChar_eq_sum_two_sub_incidentEdges
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hdim : ∀ s ∈ K.faces, s.card ≤ 2) :
    2 * faceEulerChar K.toPreAbstractSimplicialComplex =
      ∑ v ∈ (SimplicialComplex.finite_vertices K).toFinset,
        (2 - ((incidentEdges K v).ncard : ℤ)) := by
  classical
  let F := (Set.toFinite K.faces).toFinset
  have hF : ∀ s, s ∈ F ↔ s ∈ K.faces := fun s => Set.Finite.mem_toFinset _
  let F2 := F.filter (fun s => s.card = 2)
  let VK := (SimplicialComplex.finite_vertices K).toFinset
  have hVK : ∀ v, v ∈ VK ↔ v ∈ K.vertices := fun v =>
    (SimplicialComplex.finite_vertices K).mem_toFinset
  have hF1 : F.filter (fun s => s.card = 1) = VK.image (fun v => ({v} : Finset E)) := by
    ext s
    simp only [Finset.mem_filter, hF, Finset.mem_image, hVK, Geometry.SimplicialComplex.mem_vertices]
    constructor
    · rintro ⟨hs, hcard⟩
      obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp hcard
      exact ⟨v, hs, rfl⟩
    · rintro ⟨v, hv, rfl⟩
      exact ⟨hv, Finset.card_singleton v⟩
  have hFnot : F.filter (fun s => ¬ s.card = 1) = F2 := by
    ext s
    simp only [Finset.mem_filter, F2]
    constructor
    · rintro ⟨hs, hne⟩
      refine ⟨hs, le_antisymm (hdim s ((hF s).mp hs)) ?_⟩
      have hpos := Finset.card_pos.mpr (K.nonempty_of_mem_faces ((hF s).mp hs))
      omega
    · rintro ⟨hs, hcard⟩
      exact ⟨hs, by omega⟩
  have hχ : faceEulerChar K.toPreAbstractSimplicialComplex = (VK.card : ℤ) - F2.card := by
    change (∑ s ∈ F, -(-1 : ℤ) ^ s.card) = _
    rw [← Finset.sum_filter_add_sum_filter_not F (fun s => s.card = 1), hFnot]
    have h1 : ∑ s ∈ F.filter (fun s => s.card = 1), -(-1 : ℤ) ^ s.card = VK.card := by
      rw [Finset.sum_congr rfl (f := fun s : Finset E => -(-1 : ℤ) ^ s.card)
        (g := fun _ => (1 : ℤ))
        fun s hs => by simp only [(Finset.mem_filter.mp hs).2]; norm_num]
      rw [Finset.sum_const, hF1, Finset.card_image_of_injective _ Finset.singleton_injective]
      simp
    have h2 : ∑ s ∈ F2, -(-1 : ℤ) ^ s.card = -(F2.card : ℤ) := by
      rw [Finset.sum_congr rfl (f := fun s : Finset E => -(-1 : ℤ) ^ s.card)
        (g := fun _ => (-1 : ℤ))
        fun s hs => by simp only [(Finset.mem_filter.mp hs).2]; norm_num]
      simp
    rw [h1, h2]
    ring
  have hdeg : ∀ v, ((incidentEdges K v).ncard : ℤ) =
      ((F2.filter (fun e => v ∈ e)).card : ℤ) := by
    intro v
    have hset : incidentEdges K v = ↑(F2.filter (fun e => v ∈ e)) := by
      ext e
      change (e ∈ K.faces ∧ e.card = 2 ∧ v ∈ e) ↔ e ∈ F2.filter (fun e => v ∈ e)
      rw [Finset.mem_filter, Finset.mem_filter, hF]
      tauto
    rw [hset, Set.ncard_coe_finset]
  have hsumdeg : ∑ v ∈ VK, ((F2.filter (fun e => v ∈ e)).card : ℤ) = 2 * F2.card := by
    have h1 : ∀ v ∈ VK, ((F2.filter (fun e => v ∈ e)).card : ℤ) =
        ∑ e ∈ F2, if v ∈ e then (1 : ℤ) else 0 := fun v _ => by
      rw [Finset.card_filter, Nat.cast_sum]
      exact Finset.sum_congr rfl fun e _ => by split_ifs <;> simp
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    have h2 : ∀ e ∈ F2, (∑ v ∈ VK, if v ∈ e then (1 : ℤ) else 0) = 2 := by
      intro e he
      obtain ⟨heF, hcard⟩ := Finset.mem_filter.mp he
      have hsub : VK.filter (fun v => v ∈ e) = e := by
        ext v
        simp only [Finset.mem_filter, hVK, Geometry.SimplicialComplex.mem_vertices]
        constructor
        · exact fun hv => hv.2
        · intro hv
          exact ⟨K.down_closed ((hF e).mp heF) (Finset.singleton_subset_iff.mpr hv)
            (Finset.singleton_nonempty v), hv⟩
      rw [← Finset.sum_filter, Finset.sum_const, hsub, hcard]
      simp
    rw [Finset.sum_congr rfl h2, Finset.sum_const, nsmul_eq_mul, mul_comm]
  rw [Finset.sum_sub_distrib, Finset.sum_congr rfl fun v _ => hdeg v, hsumdeg, hχ,
    Finset.sum_const, nsmul_eq_mul]
  ring

end DifferentialGeometry.Topology.SimplicialComplex
