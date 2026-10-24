import DifferentialGeometry.Topology.FundamentalGroup.MarkedMapComposition
import DifferentialGeometry.Topology.ThreeManifold.TorusCut.TorusCylinder
import DifferentialGeometry.Topology.VanKampen.AmalgamatedProduct

set_option autoImplicit false

noncomputable section

open CategoryTheory Set

namespace DifferentialGeometry.Topology.VanKampen

private theorem mapOfEq_rfl {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z]
    (f : C(Y, Z)) (y : Y) :
    FundamentalGroup.mapOfEq f (rfl : f y = f y) = FundamentalGroup.map f y := by
  ext p
  rw [FundamentalGroup.mapOfEq_apply]
  exact Path.Homotopic.Quotient.cast_rfl_rfl _

private theorem fundamentalGroupEquivAmalgamatedProduct_of_false {X : Type*} [TopologicalSpace X]
    (U V : Set X) (hU : IsOpen U) (hV : IsOpen V) (hcover : U ∪ V = univ)
    (x : ↥(U ∩ V)) [PathConnectedSpace U] [PathConnectedSpace V]
    [PathConnectedSpace (↑(U ∩ V))] (g : FundamentalGroup U (interToLeft U V x)) :
    fundamentalGroupEquivAmalgamatedProduct U V hU hV hcover x.1 x.2
        (Monoid.PushoutI.of (φ := fundamentalGroupAmalgamation U V x.1 x.2) false g) =
      FundamentalGroup.map (subsetToAmbient U) (interToLeft U V x) g := by
  have h := DFunLike.congr_fun
    (fundamentalGroupEquivAmalgamatedProduct_comp_left U V hU hV hcover x.1 x.2) g
  change _ = FundamentalGroup.mapOfEq (subsetToAmbient U)
    (rfl : subsetToAmbient U (interToLeft U V x) = subsetToAmbient U (interToLeft U V x)) g at h
  rw [mapOfEq_rfl] at h
  exact h

private theorem fundamentalGroupEquivAmalgamatedProduct_of_true {X : Type*} [TopologicalSpace X]
    (U V : Set X) (hU : IsOpen U) (hV : IsOpen V) (hcover : U ∪ V = univ)
    (x : ↥(U ∩ V)) [PathConnectedSpace U] [PathConnectedSpace V]
    [PathConnectedSpace (↑(U ∩ V))] (g : FundamentalGroup V (interToRight U V x)) :
    fundamentalGroupEquivAmalgamatedProduct U V hU hV hcover x.1 x.2
        (Monoid.PushoutI.of (φ := fundamentalGroupAmalgamation U V x.1 x.2) true g) =
      FundamentalGroup.map (subsetToAmbient V) (interToRight U V x) g := by
  have h := DFunLike.congr_fun
    (fundamentalGroupEquivAmalgamatedProduct_comp_right U V hU hV hcover x.1 x.2) g
  change _ = FundamentalGroup.mapOfEq (subsetToAmbient V)
    (rfl : subsetToAmbient V (interToRight U V x) = subsetToAmbient V (interToRight U V x)) g at h
  rw [mapOfEq_rfl] at h
  exact h

private theorem markedMap_constant_path {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y))
    (x : X) {y : Y} (h : f x = y) :
    markedMap f x ((Path.refl y).cast rfl h) = FundamentalGroup.mapOfEq f h := by
  subst y
  ext a
  change fundamentalGroupChangeBasepoint (Path.refl (f x))
    (FundamentalGroup.map f x a) = FundamentalGroup.mapOfEq f rfl a
  rw [DifferentialGeometry.Topology.fundamentalGroupChangeBasepoint_refl,
    FundamentalGroup.mapOfEq_apply, Path.Homotopic.Quotient.cast_rfl_rfl]
  rfl

private theorem conj_multiplicative_int (k g : Multiplicative ℤ) :
    k * g * k⁻¹ = g := by
  rw [mul_comm k g, mul_assoc, mul_inv_cancel, mul_one]

private def circleHomAt {Y : Type*} [TopologicalSpace Y] (ρ : C(Y, Circle)) (y : Y)
    (β : Path 1 (ρ y)) : FundamentalGroup Y y →* Multiplicative ℤ :=
  fundamentalGroupCircleEquivInt.toMonoidHom.comp (markedMap ρ y β)

private def circleHom {Y : Type*} [TopologicalSpace Y] (ρ : C(Y, Circle)) (y : Y) :
    FundamentalGroup Y y →* Multiplicative ℤ :=
  circleHomAt ρ y (PathConnectedSpace.somePath 1 (ρ y))

private theorem circleHomAt_path_irrel {Y : Type*} [TopologicalSpace Y]
    (ρ : C(Y, Circle)) (y : Y) (β β' : Path 1 (ρ y)) (a : FundamentalGroup Y y) :
    circleHomAt ρ y β a = circleHomAt ρ y β' a := by
  have h := DFunLike.congr_fun
    (transportedFundamentalGroupHom_connector
      fundamentalGroupCircleEquivInt.toMonoidHom β β')
    (FundamentalGroup.map ρ y a)
  simp only [transportedFundamentalGroupHom, MonoidHom.comp_apply,
    MulEquiv.coe_toMonoidHom] at h
  simp only [circleHomAt, markedMap, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom] at ⊢
  rw [h, MulAut.conj_apply, inv_inv]
  rw [mul_comm ((fundamentalGroupCircleEquivInt (connectorLoop β β'))⁻¹)
    (fundamentalGroupCircleEquivInt ((fundamentalGroupChangeBasepoint β)
      ((FundamentalGroup.map ρ y) a)))]
  rw [mul_assoc, inv_mul_cancel, mul_one]

private theorem markedMap_comp_map {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] (f : C(X, Y)) (g : C(Y, Z)) (x : X) {z : Z}
    (γ : Path z (g (f x))) :
    (markedMap g (f x) γ).comp (FundamentalGroup.map f x) =
      markedMap (g.comp f) x γ := by
  ext a
  simp only [markedMap, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]
  rw [DifferentialGeometry.Topology.fundamentalGroup_map_comp]
  rfl

private theorem circleHomAt_comp_map {Y Y' : Type*} [TopologicalSpace Y] [TopologicalSpace Y']
    (ρ : C(Y, Circle)) (i : C(Y', Y)) (y : Y') (β : Path 1 (ρ (i y)))
    (a : FundamentalGroup Y' y) :
    circleHomAt ρ (i y) β (FundamentalGroup.map i y a) = circleHomAt (ρ.comp i) y β a := by
  change fundamentalGroupCircleEquivInt (markedMap ρ (i y) β (FundamentalGroup.map i y a)) =
    fundamentalGroupCircleEquivInt (markedMap (ρ.comp i) y β a)
  rw [← markedMap_comp_map i ρ y β]
  rfl

private theorem circleHom_map {Y Y' : Type*} [TopologicalSpace Y] [TopologicalSpace Y']
    (ρ : C(Y, Circle)) (i : C(Y', Y)) (y : Y') (a : FundamentalGroup Y' y) :
    circleHom ρ (i y) (FundamentalGroup.map i y a) = circleHom (ρ.comp i) y a := by
  let β : Path 1 (ρ (i y)) := PathConnectedSpace.somePath 1 (ρ (i y))
  calc
    circleHom ρ (i y) (FundamentalGroup.map i y a) =
        circleHomAt ρ (i y) β (FundamentalGroup.map i y a) := rfl
    _ = circleHomAt (ρ.comp i) y β a := circleHomAt_comp_map ρ i y β a
    _ = circleHom (ρ.comp i) y a := rfl

private theorem torusFundamentalGroup_second_eq
    (g : FundamentalGroup (Circle × Circle) (1, 1)) :
    (DifferentialGeometry.Topology.torusFundamentalGroup g).2 =
      fundamentalGroupCircleEquivInt (FundamentalGroup.map ContinuousMap.snd (1, 1) g) := by
  rw [DifferentialGeometry.Topology.torusFundamentalGroup, MulEquiv.trans_apply]
  change ((fundamentalGroupCircleEquivInt.prodCongr fundamentalGroupCircleEquivInt)
      ((fundamentalGroupProdEquiv 1 1) g)).2 = _
  change fundamentalGroupCircleEquivInt ((fundamentalGroupProdEquiv 1 1 g).2) = _
  rw [fundamentalGroupProdEquiv_apply]
  rfl

private theorem mapOfEq_snd_eq
    (hb : ContinuousMap.snd ((1 : Circle), (1 : Circle)) = 1)
    (g : FundamentalGroup (Circle × Circle) (1, 1)) :
    FundamentalGroup.mapOfEq ContinuousMap.snd hb g =
      FundamentalGroup.map ContinuousMap.snd (1, 1) g := by
  rw [show hb = rfl from Subsingleton.elim _ _]
  exact DFunLike.congr_fun (mapOfEq_rfl ContinuousMap.snd (1, 1)) g

private theorem circleHom_snd (g : FundamentalGroup (Circle × Circle) (1, 1)) :
    circleHom ContinuousMap.snd (1, 1) g =
      (DifferentialGeometry.Topology.torusFundamentalGroup g).2 := by
  let e : ContinuousMap.snd ((1 : Circle), (1 : Circle)) = 1 := by simp
  let β : Path 1 (ContinuousMap.snd ((1 : Circle), (1 : Circle))) :=
    (Path.refl 1).cast rfl e
  calc
    circleHom ContinuousMap.snd (1, 1) g =
        circleHomAt ContinuousMap.snd (1, 1) β g :=
      circleHomAt_path_irrel _ _ _ _ _
    _ = fundamentalGroupCircleEquivInt
        (markedMap ContinuousMap.snd (1, 1) β g) := rfl
    _ = fundamentalGroupCircleEquivInt
        (FundamentalGroup.mapOfEq ContinuousMap.snd e g) := by
      rw [markedMap_constant_path]
    _ = fundamentalGroupCircleEquivInt
        (FundamentalGroup.map ContinuousMap.snd (1, 1) g) := by
      rw [mapOfEq_snd_eq]
    _ = (DifferentialGeometry.Topology.torusFundamentalGroup g).2 :=
      (torusFundamentalGroup_second_eq g).symm

private theorem exists_hom_of_openCover {X : Type*} [TopologicalSpace X]
    (U V : Set X) (hU : IsOpen U) (hV : IsOpen V) (hcover : U ∪ V = univ)
    (x : ↥(U ∩ V)) [PathConnectedSpace U] [PathConnectedSpace V]
    [PathConnectedSpace (↑(U ∩ V))] {G : Type*} [Group G]
    (fL : FundamentalGroup U (interToLeft U V x) →* G)
    (fR : FundamentalGroup V (interToRight U V x) →* G)
    (h : fL.comp (FundamentalGroup.map (interToLeft U V) x) =
      fR.comp (FundamentalGroup.map (interToRight U V) x)) :
    ∃ F : FundamentalGroup X x.1 →* G,
      F.comp (FundamentalGroup.map (subsetToAmbient U) (interToLeft U V x)) = fL ∧
        F.comp (FundamentalGroup.map (subsetToAmbient V) (interToRight U V x)) = fR := by
  let f : ∀ i, fundamentalGroupFactor U V x.1 x.2 i →* G := fun i => match i with
    | false => fL
    | true => fR
  have hf : ∀ i, (f i).comp (fundamentalGroupAmalgamation U V x.1 x.2 i) =
      fL.comp (FundamentalGroup.map (interToLeft U V) x) := by
    intro i
    cases i with
    | false =>
      change fL.comp (FundamentalGroup.mapOfEq (interToLeft U V)
        (rfl : interToLeft U V x = interToLeft U V x)) = _
      rw [mapOfEq_rfl]
    | true =>
      change fR.comp (FundamentalGroup.mapOfEq (interToRight U V)
        (rfl : interToRight U V x = interToRight U V x)) = _
      rw [mapOfEq_rfl]
      exact h.symm
  let e := fundamentalGroupEquivAmalgamatedProduct U V hU hV hcover x.1 x.2
  refine ⟨(Monoid.PushoutI.lift f _ hf).comp e.symm.toMonoidHom, MonoidHom.ext fun g => ?_,
    MonoidHom.ext fun g => ?_⟩
  · change Monoid.PushoutI.lift f _ hf (e.symm (FundamentalGroup.map (subsetToAmbient U)
      (interToLeft U V x) g)) = fL g
    rw [← fundamentalGroupEquivAmalgamatedProduct_of_false U V hU hV hcover x g,
      MulEquiv.symm_apply_apply]
    exact Monoid.PushoutI.lift_of f _ hf (i := false) g
  · change Monoid.PushoutI.lift f _ hf (e.symm (FundamentalGroup.map (subsetToAmbient V)
      (interToRight U V x) g)) = fR g
    rw [← fundamentalGroupEquivAmalgamatedProduct_of_true U V hU hV hcover x g,
      MulEquiv.symm_apply_apply]
    exact Monoid.PushoutI.lift_of f _ hf (i := true) g

theorem exists_hom_of_openCover_of_seam_surjective {Z : Type*} [TopologicalSpace Z]
    (U V : Set Z) (hU : IsOpen U) (hV : IsOpen V) (hcover : U ∪ V = univ)
    [PathConnectedSpace U] [PathConnectedSpace V] [PathConnectedSpace (↑(U ∩ V))]
    (τ : C(Circle × Circle, ↥(U ∩ V)))
    (hτ : Function.Surjective (FundamentalGroup.map τ (1, 1)))
    (φ : C(U, Circle))
    (hφ : φ.comp ((interToLeft U V).comp τ) = ContinuousMap.snd)
    {G : Type*} [Group G]
    (fR : FundamentalGroup V (interToRight U V (τ (1, 1))) →* G) (y : G)
    (hfR : ∀ g, fR (FundamentalGroup.map ((interToRight U V).comp τ) (1, 1) g) =
      y ^ Multiplicative.toAdd
        (DifferentialGeometry.Topology.torusFundamentalGroup g).2) :
    ∃ F : FundamentalGroup Z (τ (1, 1)).1 →* G,
      F.comp (FundamentalGroup.map (subsetToAmbient V)
        (interToRight U V (τ (1, 1)))) = fR := by
  let b : ↥(U ∩ V) := τ (1, 1)
  let fL : FundamentalGroup U (interToLeft U V b) →* G :=
    (zpowersHom G y).comp (circleHom φ (interToLeft U V b))
  have hcompat : fL.comp (FundamentalGroup.map (interToLeft U V) b) =
      fR.comp (FundamentalGroup.map (interToRight U V) b) := by
    refine MonoidHom.ext fun c => ?_
    obtain ⟨g, rfl⟩ := hτ c
    simp only [fL, MonoidHom.comp_apply, zpowersHom_apply]
    have hleft : (FundamentalGroup.map (interToLeft U V) b)
        ((FundamentalGroup.map τ (1, 1)) g) =
        FundamentalGroup.map ((interToLeft U V).comp τ) (1, 1) g := by
      have h := DFunLike.congr_fun
        (DifferentialGeometry.Topology.fundamentalGroup_map_comp τ (interToLeft U V) (1, 1)) g
      simpa only [MonoidHom.comp_apply] using h.symm
    have hright : (FundamentalGroup.map (interToRight U V) b)
        ((FundamentalGroup.map τ (1, 1)) g) =
        FundamentalGroup.map ((interToRight U V).comp τ) (1, 1) g := by
      have h := DFunLike.congr_fun
        (DifferentialGeometry.Topology.fundamentalGroup_map_comp τ (interToRight U V) (1, 1)) g
      simpa only [MonoidHom.comp_apply] using h.symm
    rw [hleft, hright]
    change y ^ Multiplicative.toAdd
        (circleHom φ (((interToLeft U V).comp τ) (1, 1))
          (FundamentalGroup.map ((interToLeft U V).comp τ) (1, 1) g)) =
      fR (FundamentalGroup.map ((interToRight U V).comp τ) (1, 1) g)
    rw [circleHom_map φ ((interToLeft U V).comp τ) (1, 1) g]
    rw [hφ]
    rw [circleHom_snd g]
    rw [hfR g]
  obtain ⟨F, -, hF⟩ := exists_hom_of_openCover U V hU hV hcover b fL fR hcompat
  exact ⟨F, hF⟩

end DifferentialGeometry.Topology.VanKampen
