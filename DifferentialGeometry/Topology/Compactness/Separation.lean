module

public import Mathlib.Topology.Separation.Hausdorff

@[expose] public section

set_option autoImplicit false

open Set Filter

namespace DifferentialGeometry.Topology

theorem exists_open_superset_images_disjoint
    {X Y Z : Type*} [TopologicalSpace X] [T2Space X] [TopologicalSpace Y] [TopologicalSpace Z]
    {A : Set Y} {B : Set Z} (hA : IsCompact A) (hB : IsCompact B)
    {F : Y → X} {G : Z → X} (hF : ∀ y ∈ A, ContinuousAt F y)
    (hG : ∀ z ∈ B, ContinuousAt G z)
    (h : Disjoint (F '' A) (G '' B)) :
    ∃ U : Set Y, ∃ V : Set Z, IsOpen U ∧ A ⊆ U ∧ IsOpen V ∧ B ⊆ V ∧
      Disjoint (F '' U) (G '' V) := by
  have hFA : ContinuousOn F A := fun y hy => (hF y hy).continuousWithinAt
  have hGB : ContinuousOn G B := fun z hz => (hG z hz).continuousWithinAt
  obtain ⟨O, P, hO, hP, hAO, hBP, hOP⟩ :=
    SeparatedNhds.of_isCompact_isCompact (hA.image_of_continuousOn hFA)
      (hB.image_of_continuousOn hGB) h
  let U : Set Y := {y | ∃ W : Set Y, IsOpen W ∧ F '' W ⊆ O ∧ y ∈ W}
  let V : Set Z := {z | ∃ W : Set Z, IsOpen W ∧ G '' W ⊆ P ∧ z ∈ W}
  have hUo : IsOpen U := by
    rw [isOpen_iff_forall_mem_open]
    rintro y ⟨W, hWo, hWO, hyW⟩
    exact ⟨W, fun z hz => ⟨W, hWo, hWO, hz⟩, hWo, hyW⟩
  have hVo : IsOpen V := by
    rw [isOpen_iff_forall_mem_open]
    rintro z ⟨W, hWo, hWO, hzW⟩
    exact ⟨W, fun z' hz' => ⟨W, hWo, hWO, hz'⟩, hWo, hzW⟩
  have hAU : A ⊆ U := by
    intro a ha
    have hFa : F a ∈ O := hAO ⟨a, ha, rfl⟩
    obtain ⟨W, hWsub, hWo, haW⟩ :=
      mem_nhds_iff.1 ((hF a ha).preimage_mem_nhds (hO.mem_nhds hFa))
    exact ⟨W, hWo, fun z hz => by
      obtain ⟨y, hyW, rfl⟩ := hz
      simpa only [mem_preimage] using hWsub hyW, haW⟩
  have hBV : B ⊆ V := by
    intro b hb
    have hGb : G b ∈ P := hBP ⟨b, hb, rfl⟩
    obtain ⟨W, hWsub, hWo, hbW⟩ :=
      mem_nhds_iff.1 ((hG b hb).preimage_mem_nhds (hP.mem_nhds hGb))
    exact ⟨W, hWo, fun z' hz' => by
      obtain ⟨z, hzW, rfl⟩ := hz'
      simpa only [mem_preimage] using hWsub hzW, hbW⟩
  have hFU : F '' U ⊆ O := by
    rintro _ ⟨y, ⟨W, hWo, hWO, hyW⟩, rfl⟩
    exact hWO ⟨y, hyW, rfl⟩
  have hGV : G '' V ⊆ P := by
    rintro _ ⟨z, ⟨W, hWo, hWO, hzW⟩, rfl⟩
    exact hWO ⟨z, hzW, rfl⟩
  exact ⟨U, V, hUo, hAU, hVo, hBV, hOP.mono hFU hGV⟩

end DifferentialGeometry.Topology
