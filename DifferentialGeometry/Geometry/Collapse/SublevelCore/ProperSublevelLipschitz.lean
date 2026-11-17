module

public import DifferentialGeometry.Geometry.Metric.Comparison.RadialProperSublevel

@[expose] public section

set_option autoImplicit false

open Set
open scoped NNReal

namespace DifferentialGeometry.Geometry.Collapse

open DifferentialGeometry.Geometry.Metric.Comparison

variable {X : Type*} [MetricSpace X] [ProperSpace X]

theorem isProperMap_of_lipschitz_sub_dist {p : X} {η : X → ℝ} {ε : ℝ≥0}
    (hlip : LipschitzWith ε (fun x => η x - dist p x)) {e : ℝ}
    (hclose : ∀ x, |η x - dist p x| < e) : IsProperMap η := by
  have hη : Continuous η :=
    (hlip.continuous.add (continuous_const.dist continuous_id)).congr
      (fun x => sub_add_cancel (η x) (dist p x))
  exact isProperMap_of_abs_sub_dist_lt hη hclose

theorem isCompact_sublevel_of_lipschitz_sub_dist {p : X} {η : X → ℝ} {ε : ℝ≥0}
    (hlip : LipschitzWith ε (fun x => η x - dist p x)) {e : ℝ}
    (hclose : ∀ x, |η x - dist p x| < e) (t : ℝ) : IsCompact {x | η x ≤ t} := by
  have hset : {x | η x ≤ t} = η ⁻¹' Icc (-e) t := by
    ext x
    have h := abs_lt.mp (hclose x)
    have hd := dist_nonneg (x := p) (y := x)
    simp only [mem_ofPred_eq, mem_preimage, mem_Icc]
    exact ⟨fun hx => ⟨by linarith, hx⟩, fun hx => hx.2⟩
  rw [hset]
  exact (isProperMap_of_lipschitz_sub_dist hlip hclose).isCompact_preimage isCompact_Icc

end DifferentialGeometry.Geometry.Collapse
