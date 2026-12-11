module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Trace
public import Mathlib.LinearAlgebra.BilinearForm.Properties

public section

noncomputable section

open scoped BigOperators

namespace DifferentialGeometry.Geometry.Metric.TensorInner


theorem sum_orthonormalBasis_bilin_mul_invariant
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (K L : LinearMap.BilinForm ℝ V)
    {ι : Type*} [Fintype ι]
    (e f : OrthonormalBasis ι ℝ V) :
    (∑ a, ∑ b, K (e a) (e b) * L (e a) (e b)) =
      ∑ a, ∑ b, K (f a) (f b) * L (f a) (f b) := by
  classical
  let I : LinearMap.BilinForm ℝ V :=
    LinearMap.mk₂ ℝ (fun x y => inner ℝ x y)
      (fun x y z => by simp [inner_add_left])
      (fun c x y => by simp [inner_smul_left])
      (fun x y z => by simp [inner_add_right])
      (fun c x y => by simp [inner_smul_right])
  have hI : I.Nondegenerate := by
    constructor
    · intro x hx
      simpa [I] using hx x
    · intro y hy
      simpa [I] using hy y
  let TK : V →ₗ[ℝ] V := (I.toDual hI).symm.toLinearMap.comp K
  let TL : V →ₗ[ℝ] V := (I.toDual hI).symm.toLinearMap.comp L
  have hTK : ∀ x y : V, inner ℝ (TK x) y = K x y := by
    intro x y
    change I (TK x) y = K x y
    exact LinearMap.BilinForm.apply_toDual_symm_apply (hB := hI) (f := K x) (v := y)
  have hTL : ∀ x y : V, inner ℝ (TL x) y = L x y := by
    intro x y
    change I (TL x) y = L x y
    exact LinearMap.BilinForm.apply_toDual_symm_apply (hB := hI) (f := L x) (v := y)
  have hsum : ∀ b : OrthonormalBasis ι ℝ V,
      (∑ a, ∑ c, K (b a) (b c) * L (b a) (b c)) =
        LinearMap.trace ℝ V ((LinearMap.adjoint TK).comp TL) := by
    intro b
    have hinner : ∀ a, (∑ c, K (b a) (b c) * L (b a) (b c)) =
        inner ℝ (TK (b a)) (TL (b a)) := by
      intro a
      have hterm : ∀ c, K (b a) (b c) * L (b a) (b c) =
          inner ℝ (TK (b a)) (b c) * inner ℝ (b c) (TL (b a)) := by
        intro c
        rw [hTK (b a) (b c), real_inner_comm (TL (b a)) (b c), hTL (b a) (b c)]
      simp_rw [hterm]
      exact OrthonormalBasis.sum_inner_mul_inner b (TK (b a)) (TL (b a))
    simp_rw [hinner]
    calc
      (∑ x, inner ℝ (TK (b x)) (TL (b x)))
          = ∑ x, inner ℝ (b x) ((LinearMap.adjoint TK).comp TL (b x)) := by
            refine Finset.sum_congr rfl (fun x _ => ?_)
            rw [LinearMap.comp_apply]
            exact (LinearMap.adjoint_inner_right TK (b x) (TL (b x))).symm
      _ = LinearMap.trace ℝ V ((LinearMap.adjoint TK).comp TL) := by
            rw [LinearMap.trace_eq_sum_inner ((LinearMap.adjoint TK).comp TL) b]
  rw [hsum e, hsum f]


end DifferentialGeometry.Geometry.Metric.TensorInner
