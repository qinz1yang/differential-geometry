module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Topology.Algebra.Support
public import Mathlib.Analysis.Normed.Lp.ProdLp
public import Mathlib.Analysis.InnerProductSpace.Basic

@[expose] public section

set_option autoImplicit false

open Set Function Filter
open scoped Topology

namespace DifferentialGeometry.Topology

theorem notMem_tsupport_of_invariant {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (P : H →L[ℝ] H) (hP : ∀ y, P (P y) = P y) (f : H → ℝ) (hf : ∀ y, f (P y) = f y) {z : H}
    (hz : z ∉ tsupport f) : P z ∉ tsupport f := by
  rw [notMem_tsupport_iff_eventuallyEq] at hz ⊢
  have hcont : Continuous fun w : H => w + (z - P z) := continuous_id.add continuous_const
  have hmap : Tendsto (fun w : H => w + (z - P z)) (𝓝 (P z)) (𝓝 z) := by
    have h := hcont.tendsto (P z)
    simp only [add_sub_cancel] at h
    exact h
  filter_upwards [hmap.eventually hz] with w hw
  have hd : P (z - P z) = 0 := by rw [map_sub, hP, sub_self]
  have h1 : f w = f (w + (z - P z)) := by
    rw [← hf w, ← hf (w + (z - P z)), map_add, hd, add_zero]
  rw [h1]
  exact hw

theorem tsupport_smul_prod_subset {M : Type*} [TopologicalSpace M] {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] (R ζ : M → ℝ) (η : M → V) :
    tsupport (fun p => WithLp.toLp 2 ((R p * ζ p) • η p, R p * ζ p)) ⊆ tsupport ζ := by
  refine closure_mono fun p hp => ?_
  rw [mem_support] at hp ⊢
  intro h0
  apply hp
  rw [h0, mul_zero, zero_smul]
  rfl

theorem extend_val_restrict_eq {Y : Type*} {S : Set Y} {f : Y → ℝ}
    (hf : ∀ p, f p ≠ 0 → p ∈ S) (p : Y) :
    (Subtype.val : S → Y).extend (fun z => f z.1) 0 p = f p := by
  by_cases hp : p ∈ S
  · exact Subtype.val_injective.extend_apply (fun z => f z.1) 0 ⟨p, hp⟩
  · rw [Function.extend_apply' _ _ _ (fun ⟨z, hz⟩ => hp (hz ▸ z.2))]
    by_contra h
    exact hp (hf p (Ne.symm h))

theorem le_of_mem_tsupport {Y : Type*} [TopologicalSpace Y] {f : Y → ℝ} {u : Y → ℝ} {c : ℝ}
    {x : Y} (hx : x ∈ tsupport f) (hu : ContinuousAt u x) (hf : ∀ y, f y ≠ 0 → u y < c) :
    u x ≤ c := by
  by_contra h
  rw [not_le] at h
  have hev : ∀ᶠ y in 𝓝 x, c < u y := hu.eventually (lt_mem_nhds h)
  have h0 : f =ᶠ[𝓝 x] 0 := by
    filter_upwards [hev] with y hy
    by_contra hne
    exact absurd (hf y hne) (not_lt.mpr hy.le)
  exact (notMem_tsupport_iff_eventuallyEq.mpr h0) hx

end DifferentialGeometry.Topology
