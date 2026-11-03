module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Order.Filter.Defs
public import Mathlib.Topology.Basic
public import Mathlib.Topology.Order.OrderClosed

@[expose] public section

set_option autoImplicit false

namespace DifferentialGeometry
namespace CheegerGromovCompactness

open Filter
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {ι : Type*} {l : Filter ι} [NeBot l]

theorem isSymm_and_two_sided_bound_of_tendsto
    {B : ι → E →L[ℝ] E →L[ℝ] ℝ} {Binf : E →L[ℝ] E →L[ℝ] ℝ}
    (h : ∀ v w, Tendsto (fun i => B i v w) l (𝓝 (Binf v w)))
    (hsymm : ∀ᶠ i in l, ∀ v w, B i v w = B i w v)
    (hlo : ∀ᶠ i in l, ∀ v, (1 / 2 : ℝ) * ‖v‖ ^ 2 ≤ B i v v)
    (hhi : ∀ᶠ i in l, ∀ v, B i v v ≤ 2 * ‖v‖ ^ 2) :
    (∀ v w, Binf v w = Binf w v) ∧
      ∀ v, (1 / 2 : ℝ) * ‖v‖ ^ 2 ≤ Binf v v ∧
        Binf v v ≤ 2 * ‖v‖ ^ 2 := by
  constructor
  · intro v w
    apply tendsto_nhds_unique (h v w)
    exact (h w v).congr' (hsymm.mono fun _i hi => (hi v w).symm)
  · intro v
    exact ⟨ge_of_tendsto (h v v) (hlo.mono fun _i hi => hi v),
      le_of_tendsto (h v v) (hhi.mono fun _i hi => hi v)⟩

end CheegerGromovCompactness
end DifferentialGeometry
