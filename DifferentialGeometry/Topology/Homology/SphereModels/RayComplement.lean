module

public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import DifferentialGeometry.Topology.Homotopy.RayComplement

@[expose] public section

noncomputable section
open Set

namespace DifferentialGeometry.Topology

universe u

variable {E : Type u} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  [ContinuousAdd E] [ContinuousSMul ℝ E] [T2Space E]

private theorem isClosed_nonnegative_ray (v : E) :
    IsClosed {x : E | ∃ c : ℝ, 0 ≤ c ∧ x = c • v} :=
  letI : IsTopologicalAddGroup E :=
    { continuous_add := continuous_add
      continuous_neg := (ContinuousNeg.of_continuousConstSMul (R := ℝ) (M := E)).continuous_neg }
  have h : IsClosed ((fun c : ℝ => c • v) '' Set.Ici (0 : ℝ)) :=
    isClosedMap_smul_left v (Set.Ici (0 : ℝ)) isClosed_Ici
  have hset : ((fun c : ℝ => c • v) '' Set.Ici (0 : ℝ)) =
      {x : E | ∃ c : ℝ, 0 ≤ c ∧ x = c • v} := by
    ext x
    simp only [Set.mem_image, Set.mem_Ici, Set.mem_ofPred_eq]
    exact ⟨fun ⟨c, hc, hcv⟩ => ⟨c, hc, hcv.symm⟩, fun ⟨c, hc, hcv⟩ => ⟨c, hc, hcv.symm⟩⟩
  hset ▸ h

private theorem isClosed_nonpositive_ray (v : E) :
    IsClosed {x : E | ∃ c : ℝ, 0 ≤ c ∧ x = -c • v} := by
  have h := isClosed_nonnegative_ray (-v)
  have hset : ({x : E | ∃ c : ℝ, 0 ≤ c ∧ x = c • (-v)} : Set E) =
      {x : E | ∃ c : ℝ, 0 ≤ c ∧ x = -c • v} := by
    ext x
    constructor
    · rintro ⟨c, hc, hx⟩
      exact ⟨c, hc, by simpa only [neg_smul, smul_neg] using hx⟩
    · rintro ⟨c, hc, hx⟩
      exact ⟨c, hc, by simpa only [neg_smul, smul_neg] using hx⟩
  rwa [hset] at h

theorem puncturedSpace_twoRayCover (v : E) (hv : v ≠ 0) :
    IsOpen {x : E | ¬ ∃ c : ℝ, 0 ≤ c ∧ x = -c • v} ∧
      IsOpen {x : E | ¬ ∃ c : ℝ, 0 ≤ c ∧ x = c • v} ∧
      ContractibleSpace {x : E | ¬ ∃ c : ℝ, 0 ≤ c ∧ x = -c • v} ∧
      ContractibleSpace {x : E | ¬ ∃ c : ℝ, 0 ≤ c ∧ x = c • v} ∧
      ({x : E | ¬ ∃ c : ℝ, 0 ≤ c ∧ x = -c • v} ∪
        {x : E | ¬ ∃ c : ℝ, 0 ≤ c ∧ x = c • v} : Set E) = {x : E | x ≠ 0} := by
  have hopenNeg : IsOpen {x : E | ¬ ∃ c : ℝ, 0 ≤ c ∧ x = -c • v} := by
    simpa only [Set.compl_ofPred] using (isClosed_nonpositive_ray v).isOpen_compl
  have hopenPos : IsOpen {x : E | ¬ ∃ c : ℝ, 0 ≤ c ∧ x = c • v} := by
    simpa only [Set.compl_ofPred] using (isClosed_nonnegative_ray v).isOpen_compl
  have hcontractNeg :
      ContractibleSpace {x : E | ¬ ∃ c : ℝ, 0 ≤ c ∧ x = -c • v} :=
    contractibleSpace_compl_nonpositive_ray v hv
  have hcontractPos :
      ContractibleSpace {x : E | ¬ ∃ c : ℝ, 0 ≤ c ∧ x = c • v} := by
    have h := contractibleSpace_compl_nonpositive_ray (-v) (neg_ne_zero.mpr hv)
    have hset : ({x : E | ¬ ∃ c : ℝ, 0 ≤ c ∧ x = -c • -v} : Set E) =
        {x : E | ¬ ∃ c : ℝ, 0 ≤ c ∧ x = c • v} := by
      simp only [neg_smul_neg]
    rwa [hset] at h
  have hcover : ({x : E | ¬ ∃ c : ℝ, 0 ≤ c ∧ x = -c • v} ∪
      {x : E | ¬ ∃ c : ℝ, 0 ≤ c ∧ x = c • v} : Set E) = {x : E | x ≠ 0} := by
    ext x
    constructor
    · rintro (hx | hx) hx0
      · exact hx ⟨0, le_rfl, by rw [hx0]; simp⟩
      · exact hx ⟨0, le_rfl, by rw [hx0]; simp⟩
    · intro hx0
      by_contra hmem
      have hA : ¬ x ∈ ({x : E | ¬ ∃ c : ℝ, 0 ≤ c ∧ x = -c • v} : Set E) :=
        fun h => hmem (Or.inl h)
      have hB : ¬ x ∈ ({x : E | ¬ ∃ c : ℝ, 0 ≤ c ∧ x = c • v} : Set E) :=
        fun h => hmem (Or.inr h)
      obtain ⟨a, ha, hxa⟩ := Classical.not_not.mp hA
      obtain ⟨b, hb, hxb⟩ := Classical.not_not.mp hB
      have hsum : (a + b) • v = 0 := by
        rw [add_smul]
        have h1 : a • v = -x := by
          rw [hxa]
          simp
        have h2 : b • v = x := hxb.symm
        rw [h1, h2, neg_add_cancel]
      have hab : a + b = 0 := by
        rcases smul_eq_zero.mp hsum with h | h
        · exact h
        · exact absurd h hv
      have ha0 : a = 0 := by linarith
      have hb0 : b = 0 := by linarith
      rw [hb0, zero_smul] at hxb
      exact hx0 hxb
  exact ⟨hopenNeg, hopenPos, hcontractNeg, hcontractPos, hcover⟩

end DifferentialGeometry.Topology
