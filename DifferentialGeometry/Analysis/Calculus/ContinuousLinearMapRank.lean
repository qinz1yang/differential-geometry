module

public import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Topology.Order.DenselyOrdered

@[expose] public section

set_option autoImplicit false

open Set

namespace DifferentialGeometry.Analysis

namespace ContinuousLinearMap

theorem ker_eq_of_continuousOn_const_finrank
    {W Z : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {A : ℝ → W →L[ℝ] Z} {a b : ℝ} (hab : a < b)
    (hA : ContinuousOn A (Icc a b))
    (hrank : ∀ t ∈ Icc a b, Module.finrank ℝ (A t).range =
      Module.finrank ℝ (A a).range)
    (hker : ∀ s ∈ Ioo a b, ∀ t ∈ Ioo a b, (A s).ker = (A t).ker) :
    (A a).ker = (A b).ker := by
  let c := (a + b) / 2
  have hc : c ∈ Ioo a b := ⟨by dsimp [c]; linarith, by dsimp [c]; linarith⟩
  have hcle (r : ℝ) (hr : r ∈ Icc a b) : (A c).ker ≤ (A r).ker := by
    intro v hv
    apply LinearMap.mem_ker.mpr
    have hzero : (Ioo a b).EqOn (fun t => A t v) (fun _ => (0 : Z)) := by
      intro t ht
      apply LinearMap.mem_ker.mp
      rw [← hker c hc t ht]
      exact hv
    have hzero' := hzero.of_subset_closure (hA.clm_apply continuousOn_const)
      continuousOn_const Ioo_subset_Icc_self (by rw [closure_Ioo (ne_of_lt hab)])
    exact hzero' hr
  have hdim (r : ℝ) (hr : r ∈ Icc a b) :
      Module.finrank ℝ (A c).ker = Module.finrank ℝ (A r).ker := by
    have hcRank := hrank c ⟨hc.1.le, hc.2.le⟩
    have hrRank := hrank r hr
    have hcDim := (A c).toLinearMap.finrank_range_add_finrank_ker
    have hrDim := (A r).toLinearMap.finrank_range_add_finrank_ker
    omega
  have heq (r : ℝ) (hr : r ∈ Icc a b) : (A c).ker = (A r).ker :=
    Submodule.eq_of_le_of_finrank_eq (hcle r hr) (hdim r hr)
  exact (heq a ⟨le_rfl, hab.le⟩).symm.trans (heq b ⟨hab.le, le_rfl⟩)

end ContinuousLinearMap

end DifferentialGeometry.Analysis
