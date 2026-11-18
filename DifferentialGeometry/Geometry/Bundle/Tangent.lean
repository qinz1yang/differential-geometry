module

public import Mathlib.Geometry.Manifold.VectorBundle.Tangent
public import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace

@[expose] public section

noncomputable section

open Bundle Filter Manifold Set
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry.Bundle

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

theorem isOpen_setOf_tangentBundle_snd_ne_zero :
    IsOpen {v : TangentBundle I M | v.2 ≠ 0} := by
  rw [isOpen_iff_mem_nhds]
  intro v hv
  set e := trivializationAt E (TangentSpace I) v.1 with he
  have hbase : v.1 ∈ e.baseSet := mem_baseSet_trivializationAt E (TangentSpace I) v.1
  have hvsrc : v ∈ e.source := (e.mem_source).mpr hbase
  have hU : IsOpen {z : M × E | z.2 ≠ 0} :=
    isOpen_compl_singleton.preimage continuous_snd
  have hsub : e.source ∩ e ⁻¹' {z : M × E | z.2 ≠ 0} ⊆ {w : TangentBundle I M | w.2 ≠ 0} := by
    rintro ⟨proj, snd⟩ hw hw0
    have hsnd : snd = 0 := by simpa using hw0
    have hwb : proj ∈ e.baseSet := (e.mem_source).mp hw.1
    have h' := congrArg Prod.snd
      (e.apply_eq_prod_continuousLinearEquivAt ℝ proj hwb snd)
    exact hw.2 (by simpa only [hsnd, map_zero] using h')
  refine mem_of_superset ?_ hsub
  have hvU : v ∈ e.source ∩ e ⁻¹' {z : M × E | z.2 ≠ 0} := by
    refine ⟨hvsrc, ?_⟩
    change (e v).2 ≠ 0
    rw [e.apply_eq_prod_continuousLinearEquivAt ℝ v.1 hbase v.2]
    exact fun hcon => hv ((e.continuousLinearEquivAt ℝ v.1 hbase).map_eq_zero_iff.mp hcon)
  exact (e.isOpen_inter_preimage hU).mem_nhds hvU

end DifferentialGeometry.Geometry.Bundle
