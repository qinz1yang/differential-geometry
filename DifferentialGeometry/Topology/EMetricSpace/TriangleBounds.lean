module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Topology.EMetricSpace.Basic
public import Mathlib.Topology.Instances.ENNReal.Lemmas

@[expose] public section

namespace DifferentialGeometry.Topology

theorem edist_le_add_of_le_add_of_sqrt_budget {alpha : Type*} [PseudoEMetricSpace alpha]
    {O w x : alpha} {d : ENNReal} {L Rad R Rw : ℝ} (hR : 0 < R) (hRw : R ≤ Rw)
    (hL0 : 0 ≤ L) (hRad : 2 * max Rad 0 ≤ L)
    (hw : edist O w ≤ d + ENNReal.ofReal (L / 2 / Real.sqrt R))
    (hx : edist w x < ENNReal.ofReal (Rad / Real.sqrt Rw)) :
    edist O x ≤ d + ENNReal.ofReal (L / Real.sqrt R) := by
  have hsR : 0 < Real.sqrt R := Real.sqrt_pos.2 hR
  have hsRw : Real.sqrt R ≤ Real.sqrt Rw := Real.sqrt_le_sqrt hRw
  have hM : 0 ≤ max Rad 0 := le_max_right _ _
  have h1 : Rad / Real.sqrt Rw ≤ max Rad 0 / Real.sqrt R :=
    (div_le_div_of_nonneg_right (le_max_left _ _) (hsR.le.trans hsRw)).trans
      (div_le_div_of_nonneg_left hM hsR hsRw)
  have h2 : L / 2 / Real.sqrt R + max Rad 0 / Real.sqrt R ≤ L / Real.sqrt R := by
    rw [← add_div]
    exact div_le_div_of_nonneg_right (by linarith) hsR.le
  calc edist O x
      ≤ edist O w + edist w x := edist_triangle _ _ _
    _ ≤ (d + ENNReal.ofReal (L / 2 / Real.sqrt R)) + ENNReal.ofReal (max Rad 0 / Real.sqrt R) :=
        add_le_add hw (hx.le.trans (ENNReal.ofReal_le_ofReal h1))
    _ = d + ENNReal.ofReal (L / 2 / Real.sqrt R + max Rad 0 / Real.sqrt R) := by
        rw [add_assoc, ENNReal.ofReal_add (by positivity) (by positivity)]
    _ ≤ d + ENNReal.ofReal (L / Real.sqrt R) :=
        add_le_add le_rfl (ENNReal.ofReal_le_ofReal h2)

end DifferentialGeometry.Topology
