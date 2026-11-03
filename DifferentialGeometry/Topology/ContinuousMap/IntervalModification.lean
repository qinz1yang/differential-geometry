module

public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Order.ProjIcc
public import Mathlib.Tactic.Linarith

@[expose] public section

noncomputable section

namespace Topology

theorem exists_continuousMap_eq_nhds_on_Icc_of_mapsTo_isOpen
    {Y : Type*} [TopologicalSpace Y] (γ : C(ℝ, Y)) {V : Set Y} (hV : IsOpen V)
    {a b : ℝ} (hab : a ≤ b) (hγ : Set.MapsTo γ (Set.Icc a b) V) :
    ∃ γ' : C(ℝ, Y), (∀ t, γ' t ∈ V) ∧
      ∀ t ∈ Set.Icc a b, (γ' : ℝ → Y) =ᶠ[𝓝 t] γ := by
  obtain ⟨l₀, u₀, hlu₀, hsub₀⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    ((hV.preimage γ.continuous).mem_nhds (hγ ⟨le_rfl, hab⟩))
  obtain ⟨l₁, u₁, hlu₁, hsub₁⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    ((hV.preimage γ.continuous).mem_nhds (hγ ⟨hab, le_rfl⟩))
  let l := (l₀ + a) / 2
  let u := (b + u₁) / 2
  have hl : l < a := by dsimp only [l]; linarith [hlu₀.1]
  have hu : b < u := by dsimp only [u]; linarith [hlu₁.2]
  have hlu : l ≤ u := by dsimp only [l, u]; linarith [hlu₀.1, hab, hlu₁.2]
  have hmaps : Set.MapsTo γ (Set.Icc l u) V := by
    intro t ht
    by_cases hta : t < a
    · apply hsub₀
      constructor
      · dsimp only [l] at ht
        linarith [ht.1, hlu₀.1]
      · linarith [hta, hlu₀.2]
    · by_cases htb : b < t
      · apply hsub₁
        constructor
        · linarith [hlu₁.1, htb]
        · dsimp only [u] at ht
          linarith [ht.2, hlu₁.2]
      · exact hγ ⟨le_of_not_gt hta, le_of_not_gt htb⟩
  let τ : C(ℝ, ℝ) := ⟨fun t => (Set.projIcc l u hlu t : ℝ),
    continuous_subtype_val.comp continuous_projIcc⟩
  refine ⟨γ.comp τ, fun t => hmaps (Set.projIcc l u hlu t).property, ?_⟩
  intro t ht
  filter_upwards [Ioo_mem_nhds (show l < t by linarith [ht.1])
    (show t < u by linarith [ht.2])] with s hs
  change γ (Set.projIcc l u hlu s) = γ s
  rw [Set.projIcc_of_mem hlu ⟨hs.1.le, hs.2.le⟩]

end Topology
