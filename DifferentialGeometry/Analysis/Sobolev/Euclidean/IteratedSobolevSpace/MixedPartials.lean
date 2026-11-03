module

public import DifferentialGeometry.Analysis.Sobolev.Euclidean.IteratedSobolevSpace.IteratedSobolev

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace DifferentialGeometry.Analysis.Sobolev.Euclidean

variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)

def iteratedWeakPartial (p : ℝ≥0∞) :
    ∀ (m : ℕ), (Fin m → Fin d) → (E → ℝ) → Set E → E → ℝ
  | 0, _, u, _ => u
  | m + 1, dirs, u, Ω =>
      chosenWeakPartialOrZero p (dirs (Fin.last m))
        (iteratedWeakPartial p m (Fin.init dirs) u Ω) Ω

@[simp] lemma iteratedWeakPartial_succ (p : ℝ≥0∞) (m : ℕ)
    (dirs : Fin (m + 1) → Fin d) (u : E → ℝ) (Ω : Set E) :
    iteratedWeakPartial p (m + 1) dirs u Ω =
      chosenWeakPartialOrZero p (dirs (Fin.last m))
        (iteratedWeakPartial p m (Fin.init dirs) u Ω) Ω := rfl

theorem iteratedWeakPartial_memWkp_of_memWkp {p : ℝ≥0∞}
    {Ω : Set E} {u : E → ℝ} {k m : ℕ}
    (hu : MemWkp (k + m) p u Ω) (dirs : Fin m → Fin d) :
    MemWkp k p (iteratedWeakPartial p m dirs u Ω) Ω := by
  induction m generalizing k u with
  | zero =>
      simpa only [iteratedWeakPartial, Nat.add_zero] using hu
  | succ m ih =>
      have hu' : MemWkp ((k + 1) + m) p u Ω := by
        simpa only [Nat.add_assoc, Nat.add_comm m 1, Nat.add_left_comm] using hu
      have h := ih (k := k + 1) (u := u) hu' (Fin.init dirs)
      simpa only [iteratedWeakPartial] using h.chosenWeakPartial_mem (dirs (Fin.last m))

end DifferentialGeometry.Analysis.Sobolev.Euclidean
