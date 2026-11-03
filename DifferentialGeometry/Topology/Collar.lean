module

public import Mathlib.Topology.Algebra.Ring.Real
public import Mathlib.Topology.Order.Compact

@[expose] public section

set_option autoImplicit false

open Set Topology

namespace DifferentialGeometry.Topology

theorem closure_image_prod_Iio_disjoint_farEnd {K X : Type*}
    [TopologicalSpace K] [CompactSpace K] [TopologicalSpace X] [T2Space X]
    (Φ : K × Icc (0 : ℝ) 1 → X) (hc : Continuous Φ) (hinj : Function.Injective Φ) :
    Disjoint (closure (Φ '' {p | (p.2 : ℝ) < 1 / 2}))
      (range fun k : K => Φ (k, ⟨1, zero_le_one, le_rfl⟩)) := by
  have hK : IsCompact (Φ '' {p : K × Icc (0 : ℝ) 1 | (p.2 : ℝ) ≤ 1 / 2}) :=
    ((isClosed_le (continuous_subtype_val.comp continuous_snd) continuous_const).isCompact).image hc
  have hcl : closure (Φ '' {p | (p.2 : ℝ) < 1 / 2}) ⊆
      Φ '' {p : K × Icc (0 : ℝ) 1 | (p.2 : ℝ) ≤ 1 / 2} :=
    closure_minimal (image_mono fun p (hp : ((p.2 : Icc (0 : ℝ) 1) : ℝ) < 1 / 2) =>
      show ((p.2 : Icc (0 : ℝ) 1) : ℝ) ≤ 1 / 2 from hp.le) hK.isClosed
  refine Disjoint.mono_left hcl ?_
  rw [Set.disjoint_left]
  rintro _ ⟨p, hp, rfl⟩ ⟨k, hk⟩
  have hpt : p = (k, (⟨1, zero_le_one, le_rfl⟩ : Icc (0 : ℝ) 1)) := hinj hk.symm
  have h1 : ((p.2 : Icc (0 : ℝ) 1) : ℝ) ≤ 1 / 2 := hp
  rw [hpt] at h1
  exact (not_le_of_gt (one_half_lt_one : (1 / 2 : ℝ) < 1)) h1

end DifferentialGeometry.Topology
