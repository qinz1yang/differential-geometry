module

public import Mathlib.Topology.Order.Basic
public import Mathlib.Topology.Instances.Real.Lemmas

@[expose] public section

open Set Filter
open scoped Topology

namespace DifferentialGeometry.Topology

theorem map_subtype_val_Ici {H e : ℝ} (he : e ∈ Icc (0 : ℝ) H) :
    map (Subtype.val : Icc (0 : ℝ) H → ℝ) (𝓝[Ici (⟨e, he⟩ : Icc (0 : ℝ) H)] ⟨e, he⟩) =
      𝓝[Icc e H] e := by
  rw [nhdsWithin_subtype, map_comap, Set.image_subtype_val_Icc_Ici ⟨e, he⟩]
  refine inf_eq_left.mpr (le_trans inf_le_right (principal_mono.mpr ?_))
  rintro y ⟨h1, h2⟩
  exact ⟨⟨y, he.1.trans h1, h2⟩, rfl⟩

theorem map_subtype_val_Iio {H e : ℝ} (he : e ∈ Ioc (0 : ℝ) H) :
    map (Subtype.val : Icc (0 : ℝ) H → ℝ)
        (𝓝[Iio (⟨e, ⟨he.1.le, he.2⟩⟩ : Icc (0 : ℝ) H)]
          (⟨e, ⟨he.1.le, he.2⟩⟩ : Icc (0 : ℝ) H)) = 𝓝[Iio e] e := by
  have hset : Ico (0 : ℝ) e ∩ Ioi (0 : ℝ) = Iio e ∩ Ioi (0 : ℝ) := by
    ext y
    simp only [mem_inter_iff, mem_Ico, mem_Iio, mem_Ioi]
    constructor
    · rintro ⟨⟨_, h2⟩, h3⟩
      exact ⟨h2, h3⟩
    · rintro ⟨h2, h3⟩
      exact ⟨⟨h3.le, h2⟩, h3⟩
  have hIco : 𝓝[Ico 0 e] e = 𝓝[Iio e] e :=
    nhdsWithin_eq_nhdsWithin (t := Ico 0 e) (u := Iio e) he.1 isOpen_Ioi hset
  rw [nhdsWithin_subtype, map_comap, Set.image_subtype_val_Icc_Iio ⟨e, ⟨he.1.le, he.2⟩⟩]
  have hle : 𝓝[Ico 0 e] e ≤ 𝓟 (range (Subtype.val : Icc (0 : ℝ) H → ℝ)) :=
    le_trans inf_le_right (principal_mono.mpr (by
      rintro y ⟨h1, h2⟩
      exact ⟨⟨y, h1, h2.le.trans he.2⟩, rfl⟩))
  rw [inf_eq_left.mpr hle, hIco]

end DifferentialGeometry.Topology
