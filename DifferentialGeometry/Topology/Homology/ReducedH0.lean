module

public import Mathlib.Algebra.DirectSum.Finsupp
public import Mathlib.LinearAlgebra.Dimension.RankNullity
public import Mathlib.LinearAlgebra.Dimension.Localization

@[expose] public section

set_option autoImplicit false

namespace DifferentialGeometry.Topology

theorem rank_ker_finsuppAugmentation_add_one {ι : Type*} [Nonempty ι] :
    Module.rank ℤ
        (LinearMap.ker (Finsupp.lsum ℤ
          (fun _ : ι => (LinearMap.id : ℤ →ₗ[ℤ] ℤ)))) + 1 =
      Module.rank ℤ (ι →₀ ℤ) := by
  let f : (ι →₀ ℤ) →ₗ[ℤ] ℤ := Finsupp.lsum ℤ (fun _ : ι => LinearMap.id)
  change Module.rank ℤ (LinearMap.ker f) + 1 = Module.rank ℤ (ι →₀ ℤ)
  have hf : Function.Surjective f := by
    classical
    intro z
    exact ⟨Finsupp.single (Classical.arbitrary ι) z, by simp [f]⟩
  have h := f.lift_rank_eq_of_surjective hf
  rw [CommSemiring.rank_self, Cardinal.lift_one] at h
  apply Cardinal.lift_injective
  rw [Cardinal.lift_add, Cardinal.lift_one, add_comm]
  exact h.symm

end DifferentialGeometry.Topology
