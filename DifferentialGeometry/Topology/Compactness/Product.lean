module

public import Mathlib.Topology.Algebra.Support

@[expose] public section

open Set

namespace HasCompactSupport

theorem comp_prodMk_right {X Y Z : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [Zero Z] {f : X × Y → Z}
    (hf : HasCompactSupport f) (x : X) :
    HasCompactSupport (fun y : Y => f (x, y)) := by
  let K : Set Y := Prod.snd '' tsupport f
  have hK : IsCompact K := hf.image continuous_snd
  have hpre : IsClosed ((fun y : Y => (x, y)) ⁻¹' tsupport f) :=
    (isClosed_tsupport f).preimage (continuous_const.prodMk continuous_id)
  have hsupp : Function.support (fun y : Y => f (x, y)) ⊆
      (fun y : Y => (x, y)) ⁻¹' tsupport f := by
    intro y hy
    exact subset_tsupport f (by simpa using hy)
  have htsupp : tsupport (fun y : Y => f (x, y)) ⊆ K := by
    intro y hy
    have hmem : (x, y) ∈ tsupport f := (closure_minimal hsupp hpre) hy
    exact ⟨(x, y), hmem, rfl⟩
  exact IsCompact.of_isClosed_subset hK (isClosed_tsupport _) htsupp

end HasCompactSupport
