module

public import Mathlib.Topology.Instances.ENat
public import DifferentialGeometry.Topology.PiecewiseLinear.GeneralPosition

@[expose] public section

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

def levelPolygons (S : Set E) (ℓ : E → ℝ) (r : ℝ) : Set (Set E) :=
  {J | IsPLSphere 1 J ∧ J ⊆ S ∩ {x | ℓ x = r}}

def heightSingularPoints (S : Set E) (ℓ : E → ℝ) : Set E :=
  {p | p ∈ S ∧ ¬ HasPLCrossingAt S {x | ℓ x = ℓ p} p ∧
    ¬ {p} ∈ 𝓝[S ∩ {x | ℓ x = ℓ p}] p}

noncomputable def heightIndex (S : Set E) (ℓ : E → ℝ) : ℕ∞ :=
  ∑' p : heightSingularPoints S ℓ, ((levelPolygons S ℓ (ℓ p)).encard - 1)

end DifferentialGeometry.Topology.PiecewiseLinear
