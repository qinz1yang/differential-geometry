module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Nat.Find

@[expose] public section

namespace DifferentialGeometry.Analysis.Real

noncomputable def powBandIndex (b : ℝ) (hb : 1 < b) (v : ℝ) : ℕ :=
  Nat.find (pow_unbounded_of_one_lt v hb)

theorem powBandIndex_spec {b : ℝ} (hb : 1 < b) (v : ℝ) : v < b ^ powBandIndex b hb v :=
  Nat.find_spec (pow_unbounded_of_one_lt v hb)

theorem powBandIndex_min {b : ℝ} (hb : 1 < b) {v : ℝ} {m : ℕ} (h : v < b ^ m) :
    powBandIndex b hb v ≤ m :=
  Nat.find_min' (pow_unbounded_of_one_lt v hb) h

theorem powBandIndex_mono {b : ℝ} (hb : 1 < b) {v w : ℝ} (h : v ≤ w) :
    powBandIndex b hb v ≤ powBandIndex b hb w :=
  powBandIndex_min hb (h.trans_lt (powBandIndex_spec hb w))

end DifferentialGeometry.Analysis.Real
