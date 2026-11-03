module

public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Instances.Real.Lemmas

@[expose] public section

set_option autoImplicit false

open Set

namespace DifferentialGeometry.Topology

theorem is_compact_level_set {X : Type*} [TopologicalSpace X] {Q : Set X}
    (hQ : IsCompact Q) {F G : X × ℝ → ℝ}
    (hF : ContinuousOn F (Q ×ˢ Icc (0 : ℝ) 1))
    (hG : ContinuousOn G (Q ×ˢ Icc (0 : ℝ) 1))
    (a b : ℝ) :
    IsCompact {z : X × ℝ | z ∈ Q ×ˢ Icc (0 : ℝ) 1 ∧ F z = a ∧ G z ≤ b} := by
  let D : Set (X × ℝ) := Q ×ˢ Icc (0 : ℝ) 1
  have hD : IsCompact D := hQ.prod isCompact_Icc
  have hF' : Continuous (fun z : D => F z.1) :=
    hF.comp_continuous continuous_subtype_val (fun z => z.2)
  have hG' : Continuous (fun z : D => G z.1) :=
    hG.comp_continuous continuous_subtype_val (fun z => z.2)
  have hEq : IsClosed {z : D | F z.1 = a} := isClosed_eq hF' continuous_const
  have hLe : IsClosed {z : D | G z.1 ≤ b} := isClosed_le hG' continuous_const
  have hS' : IsClosed {z : D | F z.1 = a ∧ G z.1 ≤ b} := by
    convert hEq.inter hLe using 1
    ext z
    simp only [mem_ofPred_eq, mem_inter_iff]
  have hScompact : IsCompact {z : D | F z.1 = a ∧ G z.1 ≤ b} := by
    simpa only [univ_inter] using
      (isCompact_iff_compactSpace.mp hD).isCompact_univ.inter_right hS'
  have himage : IsCompact (Subtype.val '' {z : D | F z.1 = a ∧ G z.1 ≤ b}) :=
    hScompact.image continuous_subtype_val
  change IsCompact {z : X × ℝ | z ∈ D ∧ F z = a ∧ G z ≤ b}
  have hset : {z : X × ℝ | z ∈ D ∧ F z = a ∧ G z ≤ b} =
      Subtype.val '' {w : D | F w.1 = a ∧ G w.1 ≤ b} := by
    ext z
    constructor
    · rintro ⟨hzD, hzF, hzG⟩
      exact ⟨⟨z, hzD⟩, ⟨hzF, hzG⟩, rfl⟩
    · rintro ⟨w, hw, hwz⟩
      rw [← hwz]
      exact ⟨w.2, hw.1, hw.2⟩
  rw [hset]
  exact himage

end DifferentialGeometry.Topology
