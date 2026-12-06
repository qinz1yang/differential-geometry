module

public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.LinearAlgebra.Multilinear.Basic

public section

namespace MultilinearMap

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

theorem domDomCongr_eq_of_finrank_eq_one
    (h : Module.finrank K V = 1) {d : ℕ}
    (f : MultilinearMap (RingHom.id K) (fun _ : Fin d => V) K) (σ : Equiv.Perm (Fin d)) :
    f.domDomCongr σ = f := by
  classical
  have hpos : 0 < Module.finrank K V := h ▸ Nat.one_pos
  set b := Module.finBasis K V
  set e : V := b ⟨0, hpos⟩
  have he : e ≠ 0 := b.ne_zero _
  ext v
  have hrep : ∀ i : Fin d, ∃ c : K, c • e = v i := fun i =>
    exists_smul_eq_of_finrank_eq_one h he (v i)
  choose c hc using hrep
  have hv : v = fun i => c i • e := by
    funext i
    exact (hc i).symm
  rw [MultilinearMap.domDomCongr_apply, hv]
  have hL : (f fun i => c (σ i) • e) = (∏ i, c (σ i)) • f (fun _ => e) :=
    f.map_smul_univ (fun i => c (σ i)) (fun _ => e)
  have hR : (f fun i => c i • e) = (∏ i, c i) • f (fun _ => e) :=
    f.map_smul_univ c (fun _ => e)
  rw [hL, hR, Equiv.prod_comp σ c]

end MultilinearMap
