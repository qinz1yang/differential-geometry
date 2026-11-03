module

public import Mathlib.Topology.EMetricSpace.Basic

@[expose] public section

set_option autoImplicit false

namespace DifferentialGeometry

theorem local_ball_property_of_edist_le {X : Type*} [PseudoEMetricSpace X]
    {P : X → ℝ → Prop} {x y : X} {D σ : ℝ} (hD : 0 ≤ D)
    (hxy : edist x y ≤ ENNReal.ofReal D)
    (h : ∀ z, edist x z < ENNReal.ofReal σ → ∀ b, 0 < b → b ≤ σ → P z b) :
    ∀ z, edist y z < ENNReal.ofReal (σ - D) → ∀ b, 0 < b → b ≤ σ - D → P z b := by
  intro z hz b hb hbσ
  have hDσ : 0 ≤ σ - D := hb.le.trans hbσ
  have hxy' : edist x y ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hxy
  have hxz : edist x z < ENNReal.ofReal σ := by
    calc
      edist x z ≤ edist x y + edist y z := edist_triangle x y z
      _ < ENNReal.ofReal D + ENNReal.ofReal (σ - D) :=
        ENNReal.add_lt_add_of_le_of_lt hxy' hxy hz
      _ = ENNReal.ofReal σ := by
        rw [← ENNReal.ofReal_add hD hDσ]
        ring_nf
  exact h z hxz b hb (by linarith only [hbσ, hD])

end DifferentialGeometry
