module

public import DifferentialGeometry.Topology.FundamentalGroup.Product
public import DifferentialGeometry.Topology.FundamentalGroup.MarkedFundamentalGroup

public section

set_option autoImplicit false
noncomputable section
open CategoryTheory
open scoped ContinuousMap

namespace DifferentialGeometry.Topology

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

theorem fundamentalGroup_mapOfEq_comp (f : C(X, Y)) (g : C(Y, Z))
    {x : X} {y : Y} {z : Z} (hf : f x = y) (hg : g y = z) :
    FundamentalGroup.mapOfEq (g.comp f) ((congrArg g hf).trans hg) =
      (FundamentalGroup.mapOfEq g hg).comp (FundamentalGroup.mapOfEq f hf) := by
  ext a
  obtain ⟨q⟩ := a
  change Path.Homotopic.Quotient x x at q
  induction q using Path.Homotopic.Quotient.ind with
  | mk p =>
    simp only [MonoidHom.comp_apply, FundamentalGroup.mapOfEq_apply,
      ← Path.Homotopic.Quotient.mk_map, ← Path.Homotopic.Quotient.mk_cast]
    apply congrArg Path.Homotopic.Quotient.mk
    ext t
    rfl

theorem fundamentalGroup_mapOfEq_prodMk (f : C(X, Y)) (g : C(X, Z))
    {x : X} {y : Y} {z : Z} (hf : f x = y) (hg : g x = z)
    (a : FundamentalGroup X x) :
    fundamentalGroupProdEquiv y z
      (FundamentalGroup.mapOfEq (f.prodMk g) (show (f.prodMk g) x = (y, z) from Prod.ext hf hg) a) =
        (FundamentalGroup.mapOfEq f hf a, FundamentalGroup.mapOfEq g hg a) := by
  obtain ⟨q⟩ := a
  change Path.Homotopic.Quotient x x at q
  induction q using Path.Homotopic.Quotient.ind with
  | mk p =>
    rw [fundamentalGroupProdEquiv_apply]
    apply Prod.ext <;> apply CategoryTheory.End.ext <;>
      simp only [Path.Homotopic.projLeft, Path.Homotopic.projRight,
        FundamentalGroup.mapOfEq_apply, ← Path.Homotopic.Quotient.mk_map,
        ← Path.Homotopic.Quotient.mk_cast] <;>
      apply congrArg Path.Homotopic.Quotient.mk <;> ext t <;> rfl


private theorem fundamentalGroup_map_mulEquivOfPath {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] (f : C(X, Y)) {x y : X} (γ : Path x y)
    (g : FundamentalGroup X x) :
    FundamentalGroup.map f y (FundamentalGroup.fundamentalGroupMulEquivOfPath γ g) =
      FundamentalGroup.fundamentalGroupMulEquivOfPath (γ.map f.continuous)
        (FundamentalGroup.map f x g) := by
  have h : (FundamentalGroupoid.map f).mapIso ((Groupoid.isoEquivHom _ _).symm ⟦γ⟧) =
      (Groupoid.isoEquivHom _ _).symm ⟦γ.map f.continuous⟧ := Iso.ext rfl
  apply CategoryTheory.End.ext
  change (FundamentalGroupoid.map f).map (Iso.conj _ g).asHom =
    (Iso.conj _ ((FundamentalGroupoid.map f).mapEnd _ g)).asHom
  rw [Functor.map_conj, h]
  rfl

theorem injective_map_comp_of_hom {X Y T : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace T]
    (i : C(Y, X)) (y₀ : Y) {A : Type*} [Monoid A] (F : FundamentalGroup X (i y₀) →* A)
    (fY : FundamentalGroup Y y₀ →* A) (hF : F.comp (FundamentalGroup.map i y₀) = fY)
    (g : C(T, Y)) (t : T) (γ : Path y₀ (g t))
    (hinj : Function.Injective (fY.comp
      ((FundamentalGroup.fundamentalGroupMulEquivOfPath γ).symm.toMonoidHom.comp
        (FundamentalGroup.map g t)))) :
    Function.Injective (FundamentalGroup.map (i.comp g) t) := by
  rw [DifferentialGeometry.Topology.fundamentalGroup_map_comp]
  intro a b hab
  apply hinj
  have key : ∀ c, fY ((FundamentalGroup.fundamentalGroupMulEquivOfPath γ).symm c) =
      F ((FundamentalGroup.fundamentalGroupMulEquivOfPath (γ.map i.continuous)).symm
        (FundamentalGroup.map i (g t) c)) := by
    intro c
    obtain ⟨c, rfl⟩ := (FundamentalGroup.fundamentalGroupMulEquivOfPath γ).surjective c
    rw [fundamentalGroup_map_mulEquivOfPath, MulEquiv.symm_apply_apply,
      MulEquiv.symm_apply_apply, ← hF]
    rfl
  simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom] at hab ⊢
  rw [key, key, hab]

theorem nontrivial_of_injective_comp {Y Z T : Type*} [TopologicalSpace Y] [TopologicalSpace Z]
    [TopologicalSpace T] (f : C(T, Y)) (g : C(Y, Z))
    (t : T) [Nontrivial (FundamentalGroup T t)]
    (h : Function.Injective (FundamentalGroup.map (g.comp f) t)) :
    Nontrivial (FundamentalGroup Y (f t)) := by
  obtain ⟨a, ha⟩ := exists_ne (1 : FundamentalGroup T t)
  refine nontrivial_of_ne (FundamentalGroup.map f t a) 1 fun h1 => ha (h ?_)
  rw [DifferentialGeometry.Topology.fundamentalGroup_map_comp, MonoidHom.comp_apply, h1,
    map_one, map_one]

theorem bijective_fundamentalGroup_map_of_comp_right {T Y Z : Type*}
    [TopologicalSpace T] [TopologicalSpace Y] [TopologicalSpace Z]
    (f : C(T, Y)) (g : C(Y, Z)) (t : T)
    (hf : Function.Bijective (FundamentalGroup.map f t))
    (hgf : Function.Bijective (FundamentalGroup.map (g.comp f) t)) :
    Function.Bijective (FundamentalGroup.map g (f t)) := by
  rw [DifferentialGeometry.Topology.fundamentalGroup_map_comp, MonoidHom.coe_comp] at hgf
  refine ⟨fun a b hab => ?_, fun c => ?_⟩
  · obtain ⟨a', rfl⟩ := hf.2 a
    obtain ⟨b', rfl⟩ := hf.2 b
    rw [hgf.1 hab]
  · obtain ⟨x, hx⟩ := hgf.2 c
    exact ⟨_, hx⟩

theorem injective_fundamentalGroup_map_of_comp_right {T Y Z : Type*}
    [TopologicalSpace T] [TopologicalSpace Y] [TopologicalSpace Z]
    (f : C(T, Y)) (g : C(Y, Z)) (t : T)
    (hf : Function.Surjective (FundamentalGroup.map f t))
    (hgf : Function.Injective (FundamentalGroup.map (g.comp f) t)) :
    Function.Injective (FundamentalGroup.map g (f t)) := by
  rw [DifferentialGeometry.Topology.fundamentalGroup_map_comp, MonoidHom.coe_comp] at hgf
  intro a b hab
  obtain ⟨a', rfl⟩ := hf a
  obtain ⟨b', rfl⟩ := hf b
  rw [hgf hab]


theorem surjective_fundamentalGroup_map_of_comp_eq (s : C(X, Y)) (f : C(Y, Z)) (p : C(X, Z))
    (h : f.comp s = p) (x : X) (hf : Function.Injective (FundamentalGroup.map f (s x)))
    (hp : Function.Surjective (FundamentalGroup.map p x)) :
    Function.Surjective (FundamentalGroup.map s x) := by
  subst h
  intro a
  obtain ⟨b, hb⟩ := hp (FundamentalGroup.map f (s x) a)
  refine ⟨b, hf ?_⟩
  rw [← hb, DifferentialGeometry.Topology.fundamentalGroup_map_comp]
  rfl

theorem surjective_fundamentalGroup_map_of_comp (f : C(X, Y)) (g : C(Y, Z)) (x : X)
    (h : Function.Surjective (FundamentalGroup.map (g.comp f) x)) :
    Function.Surjective (FundamentalGroup.map g (f x)) := by
  rw [DifferentialGeometry.Topology.fundamentalGroup_map_comp] at h
  exact Function.Surjective.of_comp h

theorem surjective_fundamentalGroup_map_comp (f : C(X, Y)) (g : C(Y, Z)) (x : X)
    (hf : Function.Surjective (FundamentalGroup.map f x))
    (hg : Function.Surjective (FundamentalGroup.map g (f x))) :
    Function.Surjective (FundamentalGroup.map (g.comp f) x) := by
  rw [DifferentialGeometry.Topology.fundamentalGroup_map_comp]
  exact hg.comp hf

end DifferentialGeometry.Topology
