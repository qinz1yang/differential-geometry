module

public import Mathlib.Analysis.Normed.Group.Basic

@[expose] public section

noncomputable section

open Set

theorem IsCompact.exists_pos_forall_norm_sub_lt_imp_mem
    {X V : Type*} [TopologicalSpace X] [NormedAddCommGroup V]
    {K : Set X} (hK : IsCompact K) {f : X → V} (hf : Continuous f)
    {a : V} {U : Set X} (hU : IsOpen U) (hlevel : ∀ x ∈ K, f x = a → x ∈ U) :
    ∃ ε > 0, ∀ x ∈ K, ‖f x - a‖ < ε → x ∈ U := by
  have hbad : IsCompact (f '' (K \ U)) :=
    (hK.diff hU).image hf
  have ha : a ∈ (f '' (K \ U))ᶜ := by
    rintro ⟨x, hx, heq⟩
    exact hx.2 (hlevel x hx.1 heq)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (hbad.isClosed.isOpen_compl.mem_nhds ha)
  refine ⟨ε, hε, fun x hx hnorm => ?_⟩
  by_contra hxu
  exact hball (by simpa only [Metric.mem_ball, dist_eq_norm] using hnorm) ⟨x, ⟨hx, hxu⟩, rfl⟩
