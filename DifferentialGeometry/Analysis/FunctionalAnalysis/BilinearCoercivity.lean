module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
public import Mathlib.Topology.Order.Compact
public import DifferentialGeometry.Analysis.FiniteDimensional.Coercivity

@[expose] public section

noncomputable section

open Set

namespace DifferentialGeometry

theorem exists_pos_mul_norm_sq_le_bilinear_of_isCompact
    {X E : Type*} [TopologicalSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {K : Set X} (hK : IsCompact K) (A : X → E →L[ℝ] E →L[ℝ] ℝ)
    (hA : ContinuousOn A K)
    (hpos : ∀ x ∈ K, ∀ v : E, v ≠ 0 → 0 < A x v v) :
    ∃ c : ℝ, 0 < c ∧ ∀ x ∈ K, ∀ v : E, c * ‖v‖ ^ 2 ≤ A x v v := by
  have hQ : ContinuousOn (fun p : X × E => A p.1 p.2 p.2) (K ×ˢ Set.univ) := by
    have hAf : ContinuousOn (fun p : X × E => A p.1) (K ×ˢ Set.univ) :=
      hA.comp continuous_fst.continuousOn (fun _ hp => hp.1)
    exact (hAf.clm_apply continuous_snd.continuousOn).clm_apply
      continuous_snd.continuousOn
  exact ContinuousOn.exists_uniform_bilin_quadratic_lower_bound hQ hK hpos

end DifferentialGeometry
