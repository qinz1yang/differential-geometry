module

public import DifferentialGeometry.Topology.FundamentalGroup.Basic
public import DifferentialGeometry.Topology.FundamentalGroup.MarkedFundamentalGroup

public section

set_option autoImplicit false

open CategoryTheory
open scoped ContinuousMap

namespace DifferentialGeometry.Topology

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

theorem fundamentalGroupChangeBasepoint_refl (x : X) :
    fundamentalGroupChangeBasepoint (Path.refl x) = MulEquiv.refl _ := by
  ext p
  change ((𝟙 (FundamentalGroupoid.mk x)) ≫ p.asHom) ≫ Groupoid.inv (𝟙 _) = p.asHom
  simp

theorem fundamentalGroupChangeBasepoint_trans {x y z : X} (α : Path x y) (β : Path y z) :
    fundamentalGroupChangeBasepoint (α.trans β) =
      (fundamentalGroupChangeBasepoint β).trans (fundamentalGroupChangeBasepoint α) := by
  ext p
  let a : FundamentalGroupoid.mk x ⟶ FundamentalGroupoid.mk y := ⟦α⟧
  let b : FundamentalGroupoid.mk y ⟶ FundamentalGroupoid.mk z := ⟦β⟧
  change ((a ≫ b) ≫ p.asHom) ≫ Groupoid.inv (a ≫ b) =
    (a ≫ ((b ≫ p.asHom) ≫ Groupoid.inv b)) ≫ Groupoid.inv a
  simp

theorem fundamentalGroupChangeBasepoint_symm {x y : X} (α : Path x y) :
    fundamentalGroupChangeBasepoint α.symm = (fundamentalGroupChangeBasepoint α).symm := by
  ext p
  let a : FundamentalGroupoid.mk x ⟶ FundamentalGroupoid.mk y := ⟦α⟧
  change (Groupoid.inv a ≫ p.asHom) ≫ Groupoid.inv (Groupoid.inv a) =
    (Groupoid.inv a ≫ p.asHom) ≫ a
  simp

theorem fundamentalGroupChangeBasepoint_naturality (f : C(X, Y))
    {x y : X} (α : Path x y) :
    (FundamentalGroup.map f x).comp (fundamentalGroupChangeBasepoint α).toMonoidHom =
      (fundamentalGroupChangeBasepoint (α.map f.continuous)).toMonoidHom.comp
        (FundamentalGroup.map f y) := by
  ext p
  let a : FundamentalGroupoid.mk x ⟶ FundamentalGroupoid.mk y := ⟦α⟧
  let F := FundamentalGroupoid.map f
  change F.map ((a ≫ p.asHom) ≫ Groupoid.inv a) =
    (F.map a ≫ F.map p.asHom) ≫ Groupoid.inv (F.map a)
  simp

end DifferentialGeometry.Topology

namespace DifferentialGeometry.Topology

open DifferentialGeometry.Topology

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

theorem markedMap_comp_map {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] (f : C(X, Y)) (g : C(Y, Z)) (x : X) {z : Z} (β : Path z (g (f x))) :
    (markedMap g (f x) β).comp (FundamentalGroup.map f x) =
      markedMap (g.comp f) x β := by
  rw [markedMap, markedMap, fundamentalGroup_map_comp, MonoidHom.comp_assoc]

theorem fundamentalGroup_map_comp_markedMap {X Y Z : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [TopologicalSpace Z] (f : C(X, Y)) (g : C(Y, Z)) (x : X)
    {y : Y} (γ : Path y (f x)) :
    (FundamentalGroup.map g y).comp (markedMap f x γ) =
      markedMap (g.comp f) x (γ.map g.continuous) := by
  ext1 a
  simp only [markedMap, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]
  change (FundamentalGroup.map g y) ((fundamentalGroupChangeBasepoint γ).toMonoidHom
    (FundamentalGroup.map f x a)) =
    (fundamentalGroupChangeBasepoint (γ.map g.continuous))
      ((FundamentalGroup.map (g.comp f) x) a)
  rw [← MonoidHom.comp_apply, fundamentalGroupChangeBasepoint_naturality, MonoidHom.comp_apply]
  exact congrArg (fundamentalGroupChangeBasepoint (γ.map g.continuous))
    (DFunLike.congr_fun (fundamentalGroup_map_comp f g x) a).symm

theorem markedMap_trans {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) (x : X) {y y' : Y} (β : Path y y') (γ : Path y' (f x))
    (a : FundamentalGroup X x) :
    markedMap f x (β.trans γ) a =
      fundamentalGroupChangeBasepoint β (markedMap f x γ a) :=
  DFunLike.congr_fun (fundamentalGroupChangeBasepoint_trans β γ)
    (FundamentalGroup.map f x a)

theorem markedMap_comp (f : C(X, Y)) (g : C(Y, Z)) (x : X) {y : Y} {z : Z}
    (α : Path y (f x)) (β : Path z (g y)) :
    markedMap (g.comp f) x (β.trans (α.map g.continuous)) =
      (markedMap g y β).comp (markedMap f x α) := by
  ext1 p
  change fundamentalGroupChangeBasepoint (β.trans (α.map g.continuous))
    (FundamentalGroup.map (g.comp f) x p) =
    fundamentalGroupChangeBasepoint β
      (FundamentalGroup.map g y (fundamentalGroupChangeBasepoint α
        (FundamentalGroup.map f x p)))
  rw [fundamentalGroupChangeBasepoint_trans, fundamentalGroup_map_comp]
  exact congrArg (fundamentalGroupChangeBasepoint β)
    (congrArg (fun k => k (FundamentalGroup.map f x p))
      (fundamentalGroupChangeBasepoint_naturality g α)).symm

theorem markedMap_eq_one_of_homotopy {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {f : C(X, Y)} (c : Y) (H : f.Homotopy (ContinuousMap.const X c))
    (x : X) {y : Y} (β : Path y (f x)) (a : FundamentalGroup X x) :
    markedMap f x β a = 1 := by
  have h := congrArg (fun φ => φ a) (homotopy_track f _ H x)
  have h1 : FundamentalGroup.map f x a = 1 := by
    rw [← h]
    simp only [markedMap, MonoidHom.comp_apply, fundamentalGroup_map_const, map_one]
  simp only [markedMap, MonoidHom.comp_apply, h1, map_one]

theorem markedMap_homotopy_track (f g : C(X, Y)) (H : f.Homotopy g)
    (x : X) {y : Y} (α : Path y (f x)) :
    markedMap g x (α.trans (H.evalAt x)) = markedMap f x α := by
  ext1 p
  change fundamentalGroupChangeBasepoint (α.trans (H.evalAt x))
    (FundamentalGroup.map g x p) =
      fundamentalGroupChangeBasepoint α (FundamentalGroup.map f x p)
  rw [fundamentalGroupChangeBasepoint_trans]
  exact congrArg (fundamentalGroupChangeBasepoint α)
    (congrArg (fun k => k p) (homotopy_track f g H x))

private theorem markedMap_ker (f : C(X, Y)) (x : X) {y : Y} (α : Path y (f x)) :
    (markedMap f x α).ker = (FundamentalGroup.map f x).ker := by
  ext p
  change fundamentalGroupChangeBasepoint α (FundamentalGroup.map f x p) = 1 ↔ _
  rw [← map_one (fundamentalGroupChangeBasepoint α),
    (fundamentalGroupChangeBasepoint α).injective.eq_iff]
  rfl

theorem homotopic_kernel (f g : C(X, Y)) (H : f.Homotopy g) (x : X) :
    (FundamentalGroup.map f x).ker = (FundamentalGroup.map g x).ker := by
  rw [← homotopy_track f g H x, markedMap_ker]

theorem common_core_homotopic_kernel {T : Type*} [TopologicalSpace T]
    (a b : C(T, X)) (H : a.Homotopy b) (jm : C(X, Y)) (jp : C(X, Z)) (t : T)
    (hm : Function.Injective (FundamentalGroup.map jm (a t)))
    (hp : Function.Injective (FundamentalGroup.map jp (b t))) :
    (FundamentalGroup.map (jm.comp a) t).ker =
      (FundamentalGroup.map (jp.comp b) t).ker := by
  rw [composite_kernel a jm t hm, composite_kernel b jp t hp]
  exact homotopic_kernel a b H t

end DifferentialGeometry.Topology
