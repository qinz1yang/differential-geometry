module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Contract.EndNeckContractReduction
public import DifferentialGeometry.Topology.Manifold.PartialDiffeomorphTrans
public import DifferentialGeometry.Geometry.Neck.CylinderCoOrientation

public section

open DifferentialGeometry.RicciFlow.Surgery.Topology

set_option autoImplicit false

noncomputable section

open Set Function
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Contract


theorem cylinderAxialReflectionShift_trans_apply (c d : ℝ) (y : Neck.Cylinder) :
    (Surgery.Contract.cylinderAxialReflectionShift c).trans (Surgery.Contract.cylinderAxialReflectionShift d) y =
      Perelman.CanonicalNeighborhood.cylinderAxialShift (d - c) y := by
  rw [PartialDiffeomorph.trans_apply, Surgery.Contract.cylinderAxialReflectionShift_apply,
    Surgery.Contract.cylinderAxialReflectionShift_apply]
  change (y.1, d - (c - y.2)) = (y.1, y.2 + (d - c))
  exact Prod.ext rfl (by ring)

theorem cylinderAxialReflectionShift_trans_self_apply (c : ℝ) (y : Neck.Cylinder) :
    (Surgery.Contract.cylinderAxialReflectionShift c).trans (Surgery.Contract.cylinderAxialReflectionShift c) y = y := by
  rw [cylinderAxialReflectionShift_trans_apply]
  change (y.1, y.2 + (c - c)) = (y.1, y.2)
  exact Prod.ext rfl (by ring)

theorem cylinderAxialReflectionShift_trans_apply_fst (c d : ℝ) (y : Neck.Cylinder) :
    ((Surgery.Contract.cylinderAxialReflectionShift c).trans (Surgery.Contract.cylinderAxialReflectionShift d) y).1 = y.1 := by
  rw [cylinderAxialReflectionShift_trans_apply]
  rfl

theorem cylinderAxialReflectionShift_target (c : ℝ) :
    (Surgery.Contract.cylinderAxialReflectionShift c).target = Set.univ := by
  ext y
  simp [Surgery.Contract.cylinderAxialReflectionShift, Perelman.CanonicalNeighborhood.cylinderAxialShift, Neck.cylinderAxialReflection]

theorem cylinderAxialReflectionShift_trans_target (c d : ℝ) :
    ((Surgery.Contract.cylinderAxialReflectionShift c).trans (Surgery.Contract.cylinderAxialReflectionShift d)).target =
      Set.univ := by
  rw [show ((Surgery.Contract.cylinderAxialReflectionShift c).trans (Surgery.Contract.cylinderAxialReflectionShift d)).target = (Surgery.Contract.cylinderAxialReflectionShift d).target ∩ (Surgery.Contract.cylinderAxialReflectionShift d).symm ⁻¹' (Surgery.Contract.cylinderAxialReflectionShift c).target from PartialEquiv.trans_target _ _,
    cylinderAxialReflectionShift_target,
    cylinderAxialReflectionShift_target]
  simp

theorem _root_.DifferentialGeometry.Geometry.Neck.CylinderFiberPreserving.symm_of_apply_fst {Θ : PartialDiffeomorph Neck.CylinderModel Neck.CylinderModel Neck.Cylinder Neck.Cylinder ∞}
    (hfst : ∀ z : Neck.Cylinder, (Θ z).1 = z.1) (htgt : ∀ y : Neck.Cylinder, y ∈ Θ.target) :
    Neck.CylinderFiberPreserving Θ.symm := by
  intro y a
  have h1 : (Θ.symm y).1 = y.1 := by
    have h := congrArg Prod.fst (Θ.right_inv' (htgt y))
    rwa [hfst] at h
  have h2 : (Θ.symm (y.1, a)).1 = y.1 := by
    have h := congrArg Prod.fst (Θ.right_inv' (htgt (y.1, a)))
    rwa [hfst] at h
  rw [h2, h1]

theorem cylinderAxialReflectionShift_trans_fiberPreserving (c d : ℝ) :
    Neck.CylinderFiberPreserving
      ((Surgery.Contract.cylinderAxialReflectionShift c).trans (Surgery.Contract.cylinderAxialReflectionShift d)) :=
  Neck.CylinderFiberPreserving.trans (Surgery.Contract.cylinderAxialReflectionShift_fiberPreserving c)
    (Surgery.Contract.cylinderAxialReflectionShift_fiberPreserving d)

theorem cylinderAxialReflectionShift_trans_symm_fiberPreserving (c d : ℝ) :
    Neck.CylinderFiberPreserving
      ((Surgery.Contract.cylinderAxialReflectionShift c).trans (Surgery.Contract.cylinderAxialReflectionShift d)).symm :=
  Neck.CylinderFiberPreserving.symm_of_apply_fst
    (cylinderAxialReflectionShift_trans_apply_fst c d)
    (fun y => by rw [cylinderAxialReflectionShift_trans_target]; exact Set.mem_univ y)

theorem cylinderAxialReflectionShift_trans_axial_fderiv (c d : ℝ) (y : Neck.Cylinder) :
    fderiv ℝ (fun a : ℝ =>
        (((Surgery.Contract.cylinderAxialReflectionShift c).trans (Surgery.Contract.cylinderAxialReflectionShift d))
          (y.1, a)).2) y.2 1 = 1 := by
  have hfun : (fun a : ℝ =>
        (((Surgery.Contract.cylinderAxialReflectionShift c).trans (Surgery.Contract.cylinderAxialReflectionShift d))
          (y.1, a)).2) = fun a : ℝ => a + (d - c) := by
    funext a
    rw [cylinderAxialReflectionShift_trans_apply]
    rfl
  rw [hfun]
  simp

theorem cylinderAxialReflectionShift_trans_coOriented (c d : ℝ) :
    Neck.CylinderCoOriented
      ((Surgery.Contract.cylinderAxialReflectionShift c).trans (Surgery.Contract.cylinderAxialReflectionShift d)) :=
  ⟨cylinderAxialReflectionShift_trans_fiberPreserving c d,
    cylinderAxialReflectionShift_trans_symm_fiberPreserving c d,
    fun y _ => by
      rw [cylinderAxialReflectionShift_trans_axial_fderiv c d y]
      norm_num⟩

theorem _root_.DifferentialGeometry.Geometry.Neck.CylinderCoOriented.trans_reflectionShift_trans {Ψ : PartialDiffeomorph Neck.CylinderModel Neck.CylinderModel Neck.Cylinder Neck.Cylinder ∞}
    (hΨ : Neck.CylinderCoOriented Ψ) (c d : ℝ) :
    Neck.CylinderCoOriented
      (Ψ.trans ((Surgery.Contract.cylinderAxialReflectionShift c).trans (Surgery.Contract.cylinderAxialReflectionShift d))) :=
  hΨ.trans (cylinderAxialReflectionShift_trans_coOriented c d)

end DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Contract
