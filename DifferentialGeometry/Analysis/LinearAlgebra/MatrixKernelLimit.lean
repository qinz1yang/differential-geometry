module

public import Mathlib.Topology.Algebra.Ring.Real
public import Mathlib.Topology.Instances.Matrix

@[expose] public section

open scoped Matrix _root_.Topology

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Analysis.Matrix

open Filter

theorem ker_eq_of_eventually_const_ker_of_continuousWithinAt
    {n : ℕ} {b : ℝ} {A : ℝ → _root_.Matrix (Fin n) (Fin n) ℝ}
    {R : _root_.Matrix (Fin n) (Fin n) ℝ → _root_.Matrix (Fin n) (Fin n) ℝ}
    (hA : ContinuousWithinAt A (Set.Iio b) b) (hR : Continuous R)
    (K : Submodule ℝ (Fin n → ℝ))
    (hfixed : ∀ᶠ t in 𝓝[<] b, LinearMap.ker (A t).mulVecLin = K)
    (hdim : Module.finrank ℝ K =
      Module.finrank ℝ (LinearMap.ker (A b).mulVecLin))
    (hnull : ∀ᶠ t in 𝓝[<] b,
      LinearMap.ker (A t).mulVecLin ≤ LinearMap.ker (R (A t)).mulVecLin) :
    K = LinearMap.ker (A b).mulVecLin ∧
      LinearMap.ker (A b).mulVecLin ≤
        LinearMap.ker (R (A b)).mulVecLin := by
  have hle : K ≤ LinearMap.ker (A b).mulVecLin := by
    intro v hv
    have hlim : Tendsto (fun t => A t *ᵥ v) (𝓝[<] b) (𝓝 (A b *ᵥ v)) :=
      ((continuous_id.matrix_mulVec continuous_const :
        Continuous (fun A : _root_.Matrix (Fin n) (Fin n) ℝ => A *ᵥ v)).tendsto
          (A b)).comp hA
    have hzero : ∀ᶠ t in 𝓝[<] b, A t *ᵥ v = 0 := by
      filter_upwards [hfixed] with t ht
      change v ∈ LinearMap.ker (A t).mulVecLin
      rw [ht]
      exact hv
    change A b *ᵥ v = 0
    exact tendsto_nhds_unique hlim
      (tendsto_const_nhds.congr' (Filter.EventuallyEq.symm hzero))
  have hkernel : K = LinearMap.ker (A b).mulVecLin :=
    Submodule.eq_of_le_of_finrank_eq hle hdim
  have hQ : ContinuousWithinAt (fun t => R (A t)) (Set.Iio b) b :=
    hR.continuousAt.comp_continuousWithinAt hA
  have hleQ : K ≤ LinearMap.ker (R (A b)).mulVecLin := by
    intro v hv
    have hlim : Tendsto (fun t => R (A t) *ᵥ v) (𝓝[<] b) (𝓝 (R (A b) *ᵥ v)) :=
      ((continuous_id.matrix_mulVec continuous_const :
        Continuous (fun A : _root_.Matrix (Fin n) (Fin n) ℝ => A *ᵥ v)).tendsto
          (R (A b))).comp hQ
    have hzero : ∀ᶠ t in 𝓝[<] b, R (A t) *ᵥ v = 0 := by
      filter_upwards [hfixed, hnull] with t hker hreaction
      apply hreaction
      rw [hker]
      exact hv
    change R (A b) *ᵥ v = 0
    exact tendsto_nhds_unique hlim
      (tendsto_const_nhds.congr' (Filter.EventuallyEq.symm hzero))
  exact ⟨hkernel, by simpa only [hkernel] using hleQ⟩

end DifferentialGeometry.Analysis.Matrix

end
