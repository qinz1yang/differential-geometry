module

public import Mathlib.Geometry.Manifold.PartitionOfUnity
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.RingTheory.Finiteness.Prod

@[expose] public section

noncomputable section

open Bundle Manifold Set
open scoped Manifold Topology ContDiff

namespace DifferentialGeometry
namespace Analysis

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [SigmaCompactSpace X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]

omit [FiniteDimensional ℝ X] [SigmaCompactSpace X] in
theorem contDiff_smul_of_tsupport_subset {ρ : X → ℝ} {g : X → Y}
    {O : Set X} (hρ : ContDiff ℝ ∞ ρ) (hg : ContDiffOn ℝ ∞ g O) (hO : IsOpen O)
    (hsub : tsupport ρ ⊆ O) : ContDiff ℝ ∞ (fun y => ρ y • g y) := by
  rw [contDiff_iff_contDiffAt]
  intro y
  by_cases hy : y ∈ tsupport ρ
  · exact (hρ.contDiffAt.smul ((hg y (hsub hy)).contDiffAt (hO.mem_nhds (hsub hy))))
  · refine (contDiffAt_const (c := (0 : Y))).congr_of_eventuallyEq ?_
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hy] with z hz
    simp only [hz, Pi.zero_apply, zero_smul]

theorem exists_contDiff_eqOn_of_localCover {K : Set X} (hK : IsCompact K)
    {ι : Type*} (s : Finset ι) {U : ι → Set X} (hUo : ∀ i, IsOpen (U i))
    (hcover : K ⊆ ⋃ i ∈ s, U i) {g : ι → X → Y}
    (hg : ∀ i, ContDiffOn ℝ ∞ (g i) (U i))
    (hcons : ∀ i ∈ s, ∀ j ∈ s, ∀ q ∈ (K ∩ U i) ∩ U j, g i q = g j q) :
    ∃ G : X → Y, ContDiff ℝ ∞ G ∧ ∀ i ∈ s, ∀ q ∈ K ∩ U i, G q = g i q := by
  classical
  let U' : Option {i // i ∈ s} → Set X := fun o =>
    match o with
    | none => Kᶜ
    | some i => U i.1
  have hU'o : ∀ o, IsOpen (U' o) := by
    rintro (_ | i)
    · exact hK.isClosed.isOpen_compl
    · exact hUo i.1
  have hcover' : (univ : Set X) ⊆ ⋃ o, U' o := by
    intro q _
    by_cases hq : q ∈ K
    · obtain ⟨i, his, hqi⟩ := mem_iUnion₂.mp (hcover hq)
      exact mem_iUnion.mpr ⟨some ⟨i, his⟩, hqi⟩
    · exact mem_iUnion.mpr ⟨none, hq⟩
  obtain ⟨ρ, hρ⟩ :=
    SmoothPartitionOfUnity.exists_isSubordinate (𝓘(ℝ, X)) isClosed_univ U' hU'o hcover'
  let G' : Option {i // i ∈ s} → X → Y := fun o =>
    match o with
    | none => fun _ => 0
    | some i => g i.1
  have hG' : ∀ o, ContDiffOn ℝ ∞ (G' o) (U' o) := by
    rintro (_ | i)
    · exact contDiffOn_const
    · exact hg i.1
  refine ⟨fun q => ∑ o, ρ o q • G' o q, ?_, ?_⟩
  · refine ContDiff.sum fun o _ =>
      contDiff_smul_of_tsupport_subset (contMDiff_iff_contDiff.mp (ρ o).2) (hG' o) (hU'o o) (hρ o)
  · intro i his q hqi
    have hsum : ∑ o, ρ o q = 1 := by
      have h := ρ.sum_eq_one (mem_univ q)
      rwa [finsum_eq_sum_of_fintype] at h
    have hcongr : ∑ o, ρ o q • G' o q = ∑ o, ρ o q • g i q := by
      refine Finset.sum_congr rfl fun o _ => ?_
      by_cases h0 : ρ o q = 0
      · rw [h0, zero_smul, zero_smul]
      · have hmem : q ∈ U' o := hρ o (subset_closure (Function.mem_support.mpr h0))
        cases o with
        | none => exact absurd hqi.1 hmem
        | some j =>
          have hj := hcons j.1 j.2 i his q ⟨⟨hqi.1, hmem⟩, hqi.2⟩
          simp only [G']
          rw [hj]
    change (∑ o, ρ o q • G' o q) = g i q
    rw [hcongr, ← Finset.sum_smul, hsum, one_smul]

end Analysis
end DifferentialGeometry
