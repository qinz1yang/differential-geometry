module

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps
public import Mathlib.Tactic.Group
public import DifferentialGeometry.Topology.FundamentalGroup.BasepointChange

public section

namespace DifferentialGeometry.Topology
open DifferentialGeometry.Topology CategoryTheory
open scoped ContinuousMap
noncomputable section
universe u v w
variable {X : Type u} {Y : Type v} {Z : Type w}
variable [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

@[expose] def markedMap (f : C(X, Y)) (x : X) {y : Y} (β : Path y (f x)) :
    FundamentalGroup X x →* FundamentalGroup Y y :=
  (fundamentalGroupChangeBasepoint β).toMonoidHom.comp (FundamentalGroup.map f x)

theorem markedMap_refl (f : C(X, Y)) (x : X) :
    markedMap f x (Path.refl (f x)) = FundamentalGroup.map f x := by
  ext a
  simp only [markedMap, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]
  rw [fundamentalGroupChangeBasepoint_apply]
  change ((Path.Homotopic.Quotient.mk (Path.refl (f x))).trans
      (FundamentalGroup.map f x a).toPath).trans
    (Path.Homotopic.Quotient.mk (Path.refl (f x))).symm = (FundamentalGroup.map f x a).toPath
  rw [← Path.Homotopic.Quotient.mk_symm, Path.refl_symm, Path.Homotopic.Quotient.mk_refl,
    Path.Homotopic.Quotient.refl_trans, Path.Homotopic.Quotient.trans_refl]

theorem markedMap_injective_iff (f : C(X, Y)) (x : X) {y : Y}
    (β : Path y (f x)) :
    Function.Injective (markedMap f x β) ↔ Function.Injective (FundamentalGroup.map f x) := by
  constructor
  · intro h a b hab
    exact h (congrArg (fundamentalGroupChangeBasepoint β) hab)
  · intro h
    exact (fundamentalGroupChangeBasepoint β).injective.comp h

variable {G : Type*} [Group G]

theorem exists_conj_markedMap {x : X} (F : FundamentalGroup X x →* G) (f : C(Y, X)) (y : Y)
    (δ δ' : Path x (f y)) : ∃ k : G, ∀ a,
      F (markedMap f y δ' a) = k * F (markedMap f y δ a) * k⁻¹ := by
  refine ⟨(F (connectorLoop δ δ'))⁻¹, fun a => ?_⟩
  simp only [markedMap, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]
  rw [fundamentalGroupChangeBasepoint_connector δ δ', MulAut.conj_apply]
  simp only [map_mul, map_inv, inv_inv]

theorem forall_conj_of_exists {x : X} (F : FundamentalGroup X x →* G) (f : C(Y, X)) (y : Y)
    (E : FundamentalGroup Y y → G)
    (h : ∃ δ : Path x (f y), ∃ k : G, ∀ a, F (markedMap f y δ a) = k * E a * k⁻¹) :
    ∀ δ : Path x (f y), ∃ k : G, ∀ a, F (markedMap f y δ a) = k * E a * k⁻¹ := by
  obtain ⟨δ₀, k₀, h₀⟩ := h
  intro δ
  obtain ⟨k, hk⟩ := exists_conj_markedMap F f y δ₀ δ
  refine ⟨k * k₀, fun a => ?_⟩
  rw [hk, h₀]
  group

theorem forall_conj_map {H : Type*} [Group H] {T : Type*} [TopologicalSpace T]
    (ι : G →* H) {x : X}
    (F : FundamentalGroup X x →* G) (f : C(T, X)) (t : T) (E : FundamentalGroup T t → G)
    (h : ∀ δ : Path x (f t), ∃ k : G, ∀ a,
      F (markedMap f t δ a) = k * E a * k⁻¹) :
    ∀ δ : Path x (f t), ∃ k : H, ∀ a,
      (ι.comp F) (markedMap f t δ a) = k * ι (E a) * k⁻¹ := by
  intro δ
  obtain ⟨k, hk⟩ := h δ
  refine ⟨ι k, fun a => ?_⟩
  rw [MonoidHom.comp_apply, hk, map_mul, map_mul, map_inv]

theorem forall_conj_changeBasepoint {X T : Type*} [TopologicalSpace X] [TopologicalSpace T]
    {G : Type*} [Group G] {y x : X} (F : FundamentalGroup X y →* G) (β : Path y x)
    (f : C(T, X)) (t : T) (E : FundamentalGroup T t → G)
    (h : ∀ δ : Path y (f t), ∃ k : G, ∀ a,
      F (markedMap f t δ a) = k * E a * k⁻¹) :
    ∀ δ : Path x (f t), ∃ k : G, ∀ a,
      (F.comp (fundamentalGroupChangeBasepoint β).toMonoidHom)
        (markedMap f t δ a) = k * E a * k⁻¹ := by
  intro δ
  obtain ⟨k, hk⟩ := h (β.trans δ)
  refine ⟨k, fun a => ?_⟩
  have htrans : fundamentalGroupChangeBasepoint (β.trans δ) (FundamentalGroup.map f t a) =
      fundamentalGroupChangeBasepoint β
        (fundamentalGroupChangeBasepoint δ (FundamentalGroup.map f t a)) := by
    rw [fundamentalGroupChangeBasepoint_apply, fundamentalGroupChangeBasepoint_apply,
      fundamentalGroupChangeBasepoint_apply]
    apply CategoryTheory.End.ext
    change ((Path.Homotopic.Quotient.mk (β.trans δ)).trans
        (FundamentalGroup.map f t a).toPath).trans
      (Path.Homotopic.Quotient.mk (β.trans δ)).symm =
      ((Path.Homotopic.Quotient.mk β).trans
        (((Path.Homotopic.Quotient.mk δ).trans (FundamentalGroup.map f t a).toPath).trans
          (Path.Homotopic.Quotient.mk δ).symm)).trans
        (Path.Homotopic.Quotient.mk β).symm
    rw [← Path.Homotopic.Quotient.mk_symm, Path.trans_symm,
      Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_trans,
      Path.Homotopic.Quotient.mk_symm, Path.Homotopic.Quotient.mk_symm]
    simp only [Path.Homotopic.Quotient.trans_assoc]
  rw [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]
  change F (fundamentalGroupChangeBasepoint β
    (fundamentalGroupChangeBasepoint δ (FundamentalGroup.map f t a))) = k * E a * k⁻¹
  rw [← htrans]
  exact hk a

theorem fundamentalGroup_map_comp (f : C(X, Y)) (g : C(Y, Z)) (x : X) :
    FundamentalGroup.map (g.comp f) x =
      (FundamentalGroup.map g (f x)).comp (FundamentalGroup.map f x) := by
  ext p
  exact Path.Homotopic.Quotient.map_comp

theorem fundamentalGroup_map_comp_injective (f : C(X, Y)) (g : C(Y, Z)) (x : X)
    (hf : Function.Injective (FundamentalGroup.map f x))
    (hg : Function.Injective (FundamentalGroup.map g (f x))) :
    Function.Injective (FundamentalGroup.map (g.comp f) x) := by
  rw [fundamentalGroup_map_comp, MonoidHom.coe_comp]
  exact hg.comp hf

theorem injective_inner_of_composite (f : C(X, Y)) (g : C(Y, Z)) (x : X)
    (h : Function.Injective (FundamentalGroup.map (g.comp f) x)) :
    Function.Injective (FundamentalGroup.map f x) := by
  rw [fundamentalGroup_map_comp] at h
  intro a b hab
  exact h (congrArg (FundamentalGroup.map g (f x)) hab)

theorem composite_kernel (f : C(X, Y)) (g : C(Y, Z)) (x : X)
    (hg : Function.Injective (FundamentalGroup.map g (f x))) :
    (FundamentalGroup.map (g.comp f) x).ker = (FundamentalGroup.map f x).ker := by
  ext p
  change FundamentalGroup.map (g.comp f) x p = 1 ↔ FundamentalGroup.map f x p = 1
  rw [fundamentalGroup_map_comp]
  change FundamentalGroup.map g (f x) (FundamentalGroup.map f x p) = 1 ↔ _
  rw [← map_one (FundamentalGroup.map g (f x)), hg.eq_iff]

theorem homotopy_track (f g : C(X, Y)) (H : f.Homotopy g) (x : X) :
    markedMap g x (H.evalAt x) = FundamentalGroup.map f x := by
  ext p
  have hn := (FundamentalGroupoidFunctor.homotopicMapsNatIso H).naturality p.asHom
  change (FundamentalGroup.map f x p).toPath.trans (Path.Homotopic.Quotient.mk (H.evalAt x)) =
    Path.Homotopic.Quotient.trans ((Path.Homotopic.Quotient.mk (H.evalAt x)) : Path.Homotopic.Quotient (f x) (g x))
      (FundamentalGroup.map g x p).toPath at hn
  change (Path.Homotopic.Quotient.trans ((Path.Homotopic.Quotient.mk (H.evalAt x)) : Path.Homotopic.Quotient (f x) (g x))
    (FundamentalGroup.map g x p).toPath).trans
      (Path.Homotopic.Quotient.symm (Path.Homotopic.Quotient.mk (H.evalAt x))) = _
  rw [← hn, Path.Homotopic.Quotient.trans_assoc,
    Path.Homotopic.Quotient.trans_symm, Path.Homotopic.Quotient.trans_refl]

theorem homotopic_injective_iff (f g : C(X, Y)) (H : f.Homotopy g) (x : X) :
    Function.Injective (FundamentalGroup.map f x) ↔
      Function.Injective (FundamentalGroup.map g x) := by
  rw [← homotopy_track f g H x, markedMap_injective_iff]

theorem common_core_kernel {T : Type*} [TopologicalSpace T]
    (a : C(T, X)) (jm : C(X, Y)) (jp : C(X, Z)) (t : T)
    (hm : Function.Injective (FundamentalGroup.map jm (a t)))
    (hp : Function.Injective (FundamentalGroup.map jp (a t))) :
    (FundamentalGroup.map (jm.comp a) t).ker =
      (FundamentalGroup.map (jp.comp a) t).ker := by
  rw [composite_kernel a jm t hm, composite_kernel a jp t hp]

end
end DifferentialGeometry.Topology
