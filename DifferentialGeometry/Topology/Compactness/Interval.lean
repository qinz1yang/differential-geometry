module

public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.ContinuousMap.Basic

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set

namespace DifferentialGeometry.Topology

theorem isCompact_image_Iic_of_continuous {X : Type*} [TopologicalSpace X] {rho : ℝ}
    (g : C(Ico 0 rho, X)) (T : Ico 0 rho) :
    IsCompact (g '' {s : Ico 0 rho | (s : ℝ) ≤ T}) := by
  let f : Icc (0 : ℝ) (T : ℝ) → X := fun u =>
    g ⟨u.1, ⟨u.2.1, u.2.2.trans_lt T.2.2⟩⟩
  have hf : Continuous f :=
    g.continuous.comp (continuous_subtype_val.subtype_mk _)
  have hc : CompactSpace (Icc (0 : ℝ) (T : ℝ)) :=
    isCompact_iff_compactSpace.mp
      (by simpa using (isCompact_Icc : IsCompact (Icc (0 : ℝ) (T : ℝ))))
  let : CompactSpace (Icc (0 : ℝ) (T : ℝ)) := hc
  have himage : g '' {s : Ico 0 rho | (s : ℝ) ≤ T} = f '' univ := by
    ext x
    constructor
    · rintro ⟨s, hs, rfl⟩
      exact ⟨⟨s.1, ⟨s.2.1, hs⟩⟩, mem_univ _, rfl⟩
    · rintro ⟨u, -, rfl⟩
      exact ⟨⟨u.1, ⟨u.2.1, u.2.2.trans_lt T.2.2⟩⟩, u.2.2, rfl⟩
  rw [himage]
  exact (isCompact_univ : IsCompact (univ : Set (Icc (0 : ℝ) (T : ℝ)))).image hf

end DifferentialGeometry.Topology
