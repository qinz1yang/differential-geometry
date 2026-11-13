module

public import DifferentialGeometry.Topology.PiecewiseLinear.GeneralPosition

@[expose] public section

open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

noncomputable def shellCrossingFan : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) where
  toFun p := (p.1 - p.2 / 2, p.2 + 2 * max (p.1 - p.2 / 2) 0)
  invFun p := (p.1 + (p.2 - 2 * max p.1 0) / 2, p.2 - 2 * max p.1 0)
  left_inv p := by ext <;> dsimp <;> ring
  right_inv p := by
    dsimp
    rw [show p.1 + (p.2 - 2 * max p.1 0) / 2 - (p.2 - 2 * max p.1 0) / 2 = p.1 by ring]
    ext <;> dsimp; ring
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

theorem isPLHomeomorphOn_shellCrossingFan :
    IsPLHomeomorphOn shellCrossingFan univ univ := by
  let T : (ℝ × ℝ) →ₗ[ℝ] ℝ := LinearMap.fst ℝ ℝ ℝ - (1 / 2 : ℝ) • LinearMap.snd ℝ ℝ ℝ
  have hT : IsPiecewiseAffineOn (fun p : ℝ × ℝ => p.1 - p.2 / 2) univ := by
    convert isPiecewiseAffineOn_of_affine T.toAffineMap isOpen_univ using 1
    ext p
    simp [T, div_eq_mul_inv, mul_comm]
  have hzero : IsPiecewiseAffineOn (fun _ : ℝ × ℝ => (0 : ℝ)) univ :=
    isPiecewiseAffineOn_of_affine (AffineMap.const ℝ _ 0) isOpen_univ
  have hR := isPiecewiseAffineOn_of_affine (LinearMap.snd ℝ ℝ ℝ).toAffineMap isOpen_univ
  have hpl : IsPiecewiseAffineOn shellCrossingFan univ := by
    convert hT.prod_mk (hR.add ((hT.max hzero).add (hT.max hzero))) using 1
    ext p <;> dsimp [shellCrossingFan]; ring
  have hbij : BijOn shellCrossingFan univ univ :=
    ⟨mapsTo_univ _ _, shellCrossingFan.injective.injOn, fun y _ =>
      ⟨shellCrossingFan.symm y, mem_univ _,
        shellCrossingFan.apply_symm_apply y⟩⟩
  have hinv := IsPiecewiseAffineOn.symm
    (e := shellCrossingFan.toOpenPartialHomeomorph) hpl
  refine ⟨hbij, hpl, hinv.congr fun y hy => ?_⟩
  apply shellCrossingFan.injective
  exact (hbij.invOn_invFunOn.2 hy).trans (shellCrossingFan.apply_symm_apply y).symm

theorem shellCrossingFan_horizontal_iff (p : ℝ × ℝ) :
    (shellCrossingFan p).2 = 2 * max (shellCrossingFan p).1 0 ↔
      p.2 = 0 := by
  change p.2 + 2 * max (p.1 - p.2 / 2) 0 = 2 * max (p.1 - p.2 / 2) 0 ↔ p.2 = 0
  exact add_eq_right

theorem shellCrossingFan_vertical_iff (p : ℝ × ℝ) :
    (shellCrossingFan p).2 = -2 * min (shellCrossingFan p).1 0 ↔
      p.1 = 0 := by
  change p.2 + 2 * max (p.1 - p.2 / 2) 0 = -2 * min (p.1 - p.2 / 2) 0 ↔ p.1 = 0
  have h := max_add_min (p.1 - p.2 / 2) 0
  constructor <;> intro hp <;> linarith

end DifferentialGeometry.Topology.PiecewiseLinear
