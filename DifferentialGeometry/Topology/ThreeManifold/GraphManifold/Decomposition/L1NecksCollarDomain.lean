module

public import Mathlib.Analysis.InnerProductSpace.PiL2

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold

def collarDomain (η : ℝ) : Set (EuclideanSpace ℝ (Fin 2) × ℝ) :=
  {q | ‖q.1‖ < 15 / 16 ∧ |q.2| < η}

theorem isOpen_collarDomain (η : ℝ) : IsOpen (collarDomain η) :=
  (isOpen_lt (continuous_norm.comp continuous_fst) continuous_const).inter
    (isOpen_lt (continuous_abs.comp continuous_snd) continuous_const)

theorem mem_collarDomain {η : ℝ} {q : EuclideanSpace ℝ (Fin 2) × ℝ} :
    q ∈ collarDomain η ↔ ‖q.1‖ < 15 / 16 ∧ |q.2| < η :=
  Iff.rfl

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold
