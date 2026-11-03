module

public import Mathlib.Topology.VectorBundle.Basic

@[expose] public section

set_option autoImplicit false

noncomputable section

open Bundle Filter Set Topology

namespace DifferentialGeometry.Topology.VectorBundle

variable {B : Type*} {F : Type*} {E : B → Type*} [TopologicalSpace B]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace (TotalSpace F E)] [∀ b, TopologicalSpace (E b)]
  [∀ b, AddCommGroup (E b)] [∀ b, Module ℝ (E b)]
  [FiberBundle F E] [VectorBundle ℝ F E]

theorem isOpen_setOf_ne_zero : IsOpen {v : TotalSpace F E | v.2 ≠ 0} := by
  rw [isOpen_iff_mem_nhds]
  intro v hv
  set e := trivializationAt F E v.proj with he
  have hbase : v.proj ∈ e.baseSet := mem_baseSet_trivializationAt F E v.proj
  have hvsrc : v ∈ e.source := (e.mem_source).mpr hbase
  have hU : IsOpen {z : B × F | z.2 ≠ 0} :=
    isOpen_compl_singleton.preimage continuous_snd
  have hsub : e.source ∩ e ⁻¹' {z : B × F | z.2 ≠ 0} ⊆
      {w : TotalSpace F E | w.2 ≠ 0} := by
    rintro ⟨proj, snd⟩ hw hw0
    have hsnd : snd = 0 := by simpa using hw0
    have hwb : proj ∈ e.baseSet := (e.mem_source).mp hw.1
    have h' := congrArg Prod.snd
      (e.apply_eq_prod_continuousLinearEquivAt ℝ proj hwb snd)
    exact hw.2 (by simpa only [hsnd, map_zero] using h')
  refine mem_of_superset ?_ hsub
  have hvU : v ∈ e.source ∩ e ⁻¹' {z : B × F | z.2 ≠ 0} := by
    refine ⟨hvsrc, ?_⟩
    change (e v).2 ≠ 0
    rw [e.apply_eq_prod_continuousLinearEquivAt ℝ v.1 hbase v.2]
    exact fun hcon => hv ((e.continuousLinearEquivAt ℝ v.1 hbase).map_eq_zero_iff.mp hcon)
  exact (e.isOpen_inter_preimage hU).mem_nhds hvU

end DifferentialGeometry.Topology.VectorBundle
