module

public import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
public import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
public import Mathlib.Topology.Homotopy.Basic
public import Mathlib.Geometry.Manifold.VectorBundle.Tangent
public import DifferentialGeometry.Topology.Manifold.Orientation.Euclidean
public import DifferentialGeometry.Topology.Manifold.Orientation.LocalClassTransport

@[expose] public section

set_option autoImplicit false

noncomputable section

open Bundle Manifold Set Function
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.Manifold

open DifferentialGeometry.Topology.Homotopy.LoopModel

theorem tangentOrientationSection_orientation_eq_threeSpace
    (o : Background.TangentOrientationSection ThreeSpace) (x y : ThreeSpace) :
    o.orientation x = o.orientation y := by
  let O : DifferentialGeometry.ManifoldOrientation Background.ThreeModel ThreeSpace 3 :=
    { dimension_eq := by simp [ThreeSpace]
      orientation := o.orientation
      locally_constant := o.locally_constant }
  exact DifferentialGeometry.Topology.manifoldOrientation_orientation_eq_euclidean O x y

def euclideanTranslationFun (v : ThreeSpace) : ThreeSpace → ThreeSpace :=
  fun z => z + v

def euclideanTranslationInvFun (v : ThreeSpace) : ThreeSpace → ThreeSpace :=
  fun z => z - v

theorem contMDiff_add_const_fun (v : ThreeSpace) :
    ContMDiff Background.ThreeModel Background.ThreeModel ∞ (fun z : ThreeSpace => z + v) := by
  rw [contMDiff_iff_contDiff]
  exact contDiff_id.add contDiff_const

theorem contMDiff_sub_const_fun (v : ThreeSpace) :
    ContMDiff Background.ThreeModel Background.ThreeModel ∞ (fun z : ThreeSpace => z - v) := by
  rw [contMDiff_iff_contDiff]
  exact contDiff_id.sub contDiff_const

def euclideanTranslationDiffeomorph (v : ThreeSpace) :
    ThreeSpace ≃ₘ⟮Background.ThreeModel, Background.ThreeModel⟯ ThreeSpace where
  toEquiv :=
    { toFun := euclideanTranslationFun v
      invFun := euclideanTranslationInvFun v
      left_inv := fun z => add_sub_cancel_right z v
      right_inv := fun z => sub_add_cancel z v }
  contMDiff_toFun := contMDiff_add_const_fun v
  contMDiff_invFun := contMDiff_sub_const_fun v

@[simp] theorem euclideanTranslationDiffeomorph_apply (v z : ThreeSpace) :
    euclideanTranslationDiffeomorph v z = z + v := rfl

private theorem fderiv_id_threeSpace (x : ThreeSpace) :
    fderiv ℝ (fun z : ThreeSpace => z) x = ContinuousLinearMap.id ℝ ThreeSpace :=
  (hasFDerivAt_id (𝕜 := ℝ) (x := x)).fderiv

private theorem euclidean_mfderiv_add_const (v x : ThreeSpace) :
    mfderiv Background.ThreeModel Background.ThreeModel (fun z : ThreeSpace => z + v) x =
      ContinuousLinearMap.id ℝ (TangentSpace Background.ThreeModel x) := by
  have h : mfderiv Background.ThreeModel Background.ThreeModel (fun z : ThreeSpace => z + v) x =
      ContinuousLinearMap.id ℝ ThreeSpace := by
    rw [mfderiv_eq_fderiv, fderiv_add_const]
    exact fderiv_id_threeSpace x
  exact h

private theorem euclidean_mfderiv_translationDiffeomorph (v x : ThreeSpace) :
    mfderiv Background.ThreeModel Background.ThreeModel (⇑(euclideanTranslationDiffeomorph v)) x =
      ContinuousLinearMap.id ℝ (TangentSpace Background.ThreeModel x) :=
  euclidean_mfderiv_add_const v x

private def euclideanTranslationHomotopy (v : ThreeSpace) :
    ContinuousMap.Homotopy
      (⟨⇑(euclideanTranslationDiffeomorph v),
        (euclideanTranslationDiffeomorph v).continuous⟩ : C(ThreeSpace, ThreeSpace))
      (ContinuousMap.id ThreeSpace) where
  toFun := fun p => p.2 + ((1 : ℝ) - (p.1 : ℝ)) • v
  continuous_toFun :=
    continuous_snd.add ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
      continuous_const)
  map_zero_left := fun z => by simp
  map_one_left := fun z => by simp

private theorem euclideanTranslation_homotopic_id (v : ThreeSpace) :
    (⟨⇑(euclideanTranslationDiffeomorph v),
      (euclideanTranslationDiffeomorph v).continuous⟩ : C(ThreeSpace, ThreeSpace)).Homotopic
        (ContinuousMap.id ThreeSpace) :=
  ⟨euclideanTranslationHomotopy v⟩

theorem preservesTangentOrientation_euclideanTranslationDiffeomorph
    (o : Background.TangentOrientationSection ThreeSpace) (v : ThreeSpace) :
    Background.PreservesTangentOrientation o o (euclideanTranslationDiffeomorph v) := by
  refine ⟨(euclideanTranslationDiffeomorph v).contMDiff_toFun, fun x => ?_⟩
  have hderiv := euclidean_mfderiv_translationDiffeomorph v x
  refine ⟨hderiv.symm ▸ Function.bijective_id, ?_⟩
  have hL : LinearEquiv.ofBijective
      (mfderiv Background.ThreeModel Background.ThreeModel (⇑(euclideanTranslationDiffeomorph v)) x).toLinearMap
      (hderiv.symm ▸ Function.bijective_id) = LinearEquiv.refl ℝ (TangentSpace Background.ThreeModel x) :=
    LinearEquiv.ext (fun w => by
      rw [LinearEquiv.ofBijective_apply, hderiv]
      rfl)
  unfold Background.PreservesTangentOrientationAt
  refine (congrArg (fun e => Orientation.map (Fin 3) e (o.orientation x)) hL).trans ?_
  refine (congrArg (fun e : Orientation ℝ (TangentSpace Background.ThreeModel x) (Fin 3) ≃
      Orientation ℝ (TangentSpace Background.ThreeModel x) (Fin 3) => e (o.orientation x))
    (Orientation.map_refl (R := ℝ) (M := TangentSpace Background.ThreeModel x) (Fin 3))).trans ?_
  exact tangentOrientationSection_orientation_eq_threeSpace o x
    (euclideanTranslationDiffeomorph v x)

theorem localClassTransport_threeSpace (o : Background.TangentOrientationSection ThreeSpace) :
    ThreeManifold.localClassTransport o :=
  DifferentialGeometry.Topology.localClassTransport_of_preconnectedSpace o

theorem localClassRealizationLocallyConstant_threeSpace (o : Background.TangentOrientationSection ThreeSpace) :
    ThreeManifold.localClassRealizationLocallyConstant o :=
  DifferentialGeometry.Topology.localClassRealizationLocallyConstant_of_preconnectedSpace o

end DifferentialGeometry.Topology.Manifold
