module

public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Topology.Algebra.ContinuousMonoidHom
public import Mathlib.Topology.Instances.Real.Lemmas
public import DifferentialGeometry.Topology.ThreeManifold.TorusCut.TorusCylinder

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Topology

namespace Torus

def linearTorusContinuousMonoidHom (A : Matrix (Fin 2) (Fin 2) ℤ) :
    ContinuousMonoidHom DifferentialGeometry.Topology.Torus
      DifferentialGeometry.Topology.Torus where
  toFun t :=
    ((t.1 : Circle) ^ A 0 0 * (t.2 : Circle) ^ A 0 1,
      (t.1 : Circle) ^ A 1 0 * (t.2 : Circle) ^ A 1 1)
  map_one' := by
    ext <;> simp
  map_mul' := by
    intro x y
    ext <;> simp only [Prod.fst_mul, Prod.snd_mul, mul_zpow] <;> ac_rfl
  continuous_toFun := by
    exact (continuous_fst.zpow _).mul (continuous_snd.zpow _) |>.prodMk
      ((continuous_fst.zpow _).mul (continuous_snd.zpow _))

@[simp] theorem linearTorusContinuousMonoidHom_apply (A : Matrix (Fin 2) (Fin 2) ℤ)
    (t : DifferentialGeometry.Topology.Torus) :
    linearTorusContinuousMonoidHom A t =
      ((t.1 : Circle) ^ A 0 0 * (t.2 : Circle) ^ A 0 1,
        (t.1 : Circle) ^ A 1 0 * (t.2 : Circle) ^ A 1 1) := rfl

theorem linearTorusContinuousMonoidHom_comp (A B : Matrix (Fin 2) (Fin 2) ℤ)
    (t : DifferentialGeometry.Topology.Torus) :
    linearTorusContinuousMonoidHom (A * B) t =
      linearTorusContinuousMonoidHom A (linearTorusContinuousMonoidHom B t) := by
  simp only [linearTorusContinuousMonoidHom_apply, Matrix.mul_apply, Fin.sum_univ_two]
  apply Prod.ext
  · apply Circle.coe_injective
    simp only [mul_zpow, ← zpow_mul]
    rw [zpow_add, zpow_add]
    ac_rfl
  · apply Circle.coe_injective
    simp only [mul_zpow, ← zpow_mul]
    rw [zpow_add, zpow_add]
    ac_rfl

end Torus

end DifferentialGeometry.Topology
