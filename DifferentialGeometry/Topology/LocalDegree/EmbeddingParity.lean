/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
module

public import DifferentialGeometry.Topology.Manifold.InvarianceOfDomainManifold
public import DifferentialGeometry.Topology.LocalDegree.EmbeddingComposition
public import DifferentialGeometry.Topology.LocalDegree.InjectiveDeterminantSign
public import DifferentialGeometry.Topology.LocalDegree.InjectiveOrientationCharacter
public import DifferentialGeometry.Topology.LocalDegree.Relative

@[expose] public section

open Set Filter
open scoped Topology

noncomputable section

namespace DifferentialGeometry.LocalDegree

section InjectiveRelativeIso

open CategoryTheory CategoryTheory.Limits Set Metric

open DifferentialGeometry.Homology

variable {d : ℕ}

theorem exists_relativeHomologyIso_of_isolatingRadius_injOn
    {f : EuclideanSpace ℝ (Fin (d + 1)) → EuclideanSpace ℝ (Fin (d + 1))}
    {x : EuclideanSpace ℝ (Fin (d + 1))} {R : ℝ}
    (hR : IsolatingRadius f x R) (hinj : InjOn f (ball x R)) :
    ∃ i : relativeHomology (TopCat.of (ball x R))
        ({(⟨x, mem_ball_self hR.pos⟩ : ball x R)}ᶜ : Set (ball x R))
        (ModuleCat.of ℤ ℤ) (d + 1) ≅
      relativeHomology (TopCat.of (EuclideanSpace ℝ (Fin (d + 1))))
        ({0}ᶜ : Set (EuclideanSpace ℝ (Fin (d + 1))))
        (ModuleCat.of ℤ ℤ) (d + 1),
      i.hom = hR.relativeHomologyMap (ModuleCat.of ℤ ℤ) (d + 1) := by
  classical
  let B : Set (EuclideanSpace ℝ (Fin (d + 1))) := ball x R
  let V : Set (EuclideanSpace ℝ (Fin (d + 1))) := f '' B
  have hBopen : IsOpen B := isOpen_ball
  have hfB : ContinuousOn f B := hR.continuousOn.mono ball_subset_closedBall
  have hVopen : IsOpen V :=
    DifferentialGeometry.Topology.invariance_of_domain_isOpen_image hBopen hfB hinj
  have hxB : x ∈ B := mem_ball_self hR.pos
  have hfx : f x = 0 := (hR.zero_iff x (mem_closedBall_self hR.pos.le)).2 rfl
  have hzV : (0 : EuclideanSpace ℝ (Fin (d + 1))) ∈ V := ⟨x, hxB, hfx⟩
  let g : B → EuclideanSpace ℝ (Fin (d + 1)) := B.domRestrict f
  have hgcont : Continuous g := hfB.domRestrict
  have hginj : Function.Injective g := fun a b hab => Subtype.ext (hinj a.2 b.2 hab)
  have hgopen : IsOpenMap g := by
    intro W hW
    have hWopen : IsOpen ((Subtype.val : B → EuclideanSpace ℝ (Fin (d + 1))) '' W) :=
      hBopen.isOpenMap_subtype_val W hW
    have hWB : ((Subtype.val : B → EuclideanSpace ℝ (Fin (d + 1))) '' W) ⊆ B :=
      fun _ ⟨a, _, ha⟩ => ha ▸ a.2
    have himg : g '' W = f '' ((Subtype.val : B → EuclideanSpace ℝ (Fin (d + 1))) '' W) := by
      rw [← image_comp]
      rfl
    rw [himg]
    exact DifferentialGeometry.Topology.invariance_of_domain_isOpen_image hWopen
      (hfB.mono hWB) (hinj.mono hWB)
  have hge : Topology.IsOpenEmbedding g :=
    Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap hgcont hginj hgopen
  have hrange : Set.range g = V := by
    ext z
    simp only [Set.mem_range]
    exact ⟨fun ⟨a, ha⟩ => ⟨a.1, a.2, ha⟩,
      fun ⟨a, ha, haz⟩ => ⟨⟨a, ha⟩, haz⟩⟩
  let e : B ≃ₜ V := hge.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hrange)
  have he_apply (a : B) : (e a : EuclideanSpace ℝ (Fin (d + 1))) = f a := rfl
  have he_zero : e ⟨x, hxB⟩ = ⟨0, hzV⟩ := Subtype.ext (he_apply _ |>.trans hfx)
  have he : ∀ a : B,
      a ∈ ({(⟨x, hxB⟩ : B)}ᶜ : Set B) ↔
        e a ∈ ({(⟨0, hzV⟩ : V)}ᶜ : Set V) := by
    intro a
    change a ≠ ⟨x, hxB⟩ ↔ e a ≠ ⟨0, hzV⟩
    rw [← he_zero]
    exact (not_congr e.injective.eq_iff).symm
  let i₁ : relativeHomology (TopCat.of B) ({(⟨x, hxB⟩ : B)}ᶜ : Set B)
      (ModuleCat.of ℤ ℤ) (d + 1) ≅
      relativeHomology (TopCat.of V) ({(⟨0, hzV⟩ : V)}ᶜ : Set V)
        (ModuleCat.of ℤ ℤ) (d + 1) :=
    relativeHomologyIso (X := TopCat.of B) (Y := TopCat.of V)
      (s := ({(⟨x, hxB⟩ : B)}ᶜ : Set B))
      (t := ({(⟨0, hzV⟩ : V)}ᶜ : Set V)) (ModuleCat.of ℤ ℤ) e he (d + 1)
  let i₂ := puncturedNeighborhoodHomologyIso
    (TopCat.of (EuclideanSpace ℝ (Fin (d + 1)))) V 0 hzV
      (ModuleCat.of ℤ ℤ) hVopen (d + 1)
  refine ⟨i₁ ≪≫ i₂, ?_⟩
  change i₁.hom ≫ i₂.hom = hR.relativeHomologyMap (ModuleCat.of ℤ ℤ) (d + 1)
  erw [relativeHomologyIso_hom, puncturedNeighborhoodHomologyIso_hom]
  erw [← relativeHomologyMap_comp]
  rw [hR.relativeHomologyMap_eq]
  congr 1

end InjectiveRelativeIso

section InjectiveUnit

open CategoryTheory CategoryTheory.Limits Set Metric Filter

open DifferentialGeometry.Homology

variable {d : ℕ}

theorem euclideanLocalDegree_isUnit_of_isolatingRadius_injOn
    {f : EuclideanSpace ℝ (Fin (d + 1)) → EuclideanSpace ℝ (Fin (d + 1))}
    {x : EuclideanSpace ℝ (Fin (d + 1))} {R : ℝ}
    (hR : IsolatingRadius f x R) (hinj : InjOn f (ball x R)) :
    IsUnit (euclideanLocalDegree f x ⟨R, hR⟩) := by
  classical
  obtain ⟨i, hi⟩ := exists_relativeHomologyIso_of_isolatingRadius_injOn hR hinj
  let A := relativeHomology (TopCat.of (ball x R))
    ({(⟨x, mem_ball_self hR.pos⟩ : ball x R)}ᶜ : Set (ball x R))
    (ModuleCat.of ℤ ℤ) (d + 1)
  let B := relativeHomology (TopCat.of (EuclideanSpace ℝ (Fin (d + 1))))
    ({0}ᶜ : Set (EuclideanSpace ℝ (Fin (d + 1))))
    (ModuleCat.of ℤ ℤ) (d + 1)
  let a : A ≃+ ℤ :=
    (localBallSphereHomologyIso _ x R hR.pos (ModuleCat.of ℤ ℤ) d).toLinearEquiv.toAddEquiv.trans
      (euclideanSphereTopReducedHomologyEquiv d)
  let b : B ≃+ ℤ :=
    (localEuclideanSphereHomologyIso (ModuleCat.of ℤ ℤ) (d + 1) d).toLinearEquiv.toAddEquiv.trans
      (euclideanSphereTopReducedHomologyEquiv d)
  have ha : a (euclideanBallLocalGenerator x R hR.pos) = 1 := by
    change euclideanSphereTopReducedHomologyEquiv d
      ((localBallSphereHomologyIso _ x R hR.pos (ModuleCat.of ℤ ℤ) d).hom
        (euclideanBallLocalGenerator x R hR.pos)) = 1
    simp [euclideanBallLocalGenerator, euclideanSphereTopReducedHomologyEquiv_generator]
  have hb : b (euclideanLocalGenerator d) = 1 := by
    change euclideanSphereTopReducedHomologyEquiv d
      ((localEuclideanSphereHomologyIso (ModuleCat.of ℤ ℤ) (d + 1) d).hom
        (euclideanLocalGenerator d)) = 1
    simp [euclideanLocalGenerator, euclideanSphereTopReducedHomologyEquiv_generator]
  let q : A := i.inv (euclideanLocalGenerator d)
  let m : ℤ := a q
  have hq : q = m • euclideanBallLocalGenerator x R hR.pos := by
    apply a.injective
    rw [map_zsmul, ha, smul_eq_mul, mul_one]
  have hgen := euclideanLocalDegree_relativeHomology hR
  have hmul : m * euclideanLocalDegree f x ⟨R, hR⟩ = 1 := by
    have hqi : i.hom q = euclideanLocalGenerator d := by
      exact congrArg (fun g => g (euclideanLocalGenerator d)) i.inv_hom_id
    have hqmap : hR.relativeHomologyMap (ModuleCat.of ℤ ℤ) (d + 1) q =
        euclideanLocalGenerator d := hi ▸ hqi
    rw [hq, map_zsmul, hgen, smul_smul] at hqmap
    have hbm := congrArg b hqmap
    rw [map_zsmul, hb, smul_eq_mul, mul_one] at hbm
    exact hbm
  exact isUnit_iff_dvd_one.mpr ⟨m, by
    calc
      (1 : ℤ) = m * euclideanLocalDegree f x ⟨R, hR⟩ := hmul.symm
      _ = euclideanLocalDegree f x ⟨R, hR⟩ * m := mul_comm _ _⟩

theorem euclideanLocalDegree_eq_one_or_neg_one_of_injOn
    {f : EuclideanSpace ℝ (Fin (d + 1)) → EuclideanSpace ℝ (Fin (d + 1))}
    {U : Set (EuclideanSpace ℝ (Fin (d + 1)))}
    (hU : IsOpen U) (hf : ContinuousOn f U) (hinj : InjOn f U)
    {x : EuclideanSpace ℝ (Fin (d + 1))} (hx : x ∈ U) :
    euclideanLocalDegree (fun y => f y - f x) x
        (isolatedZero_sub_of_injOn hU hf hinj hx) = 1 ∨
      euclideanLocalDegree (fun y => f y - f x) x
        (isolatedZero_sub_of_injOn hU hf hinj hx) = -1 := by
  obtain ⟨R, hR, hRU⟩ := nhds_basis_closedBall.mem_iff.mp (hU.mem_nhds hx)
  have hIso := isolatingRadius_sub_of_injOn hf hinj hR hRU
  have hInj : InjOn (fun y => f y - f x) (ball x R) := by
    intro y hy z hz h
    exact hinj (hRU (ball_subset_closedBall hy))
      (hRU (ball_subset_closedBall hz)) (add_right_cancel (by simpa only [sub_eq_add_neg] using h))
  exact Int.isUnit_iff.mp (euclideanLocalDegree_isUnit_of_isolatingRadius_injOn hIso hInj)

end InjectiveUnit

section InjectiveCarrierSign

open Set

variable {d : ℕ}
  {f : EuclideanSpace ℝ (Fin (d + 1)) → EuclideanSpace ℝ (Fin (d + 1))}
  {U A : Set (EuclideanSpace ℝ (Fin (d + 1)))}

theorem euclideanLocalDegree_sub_eq_of_isPreconnected
    (hU : IsOpen U) (hf : ContinuousOn f U) (hinj : InjOn f U)
    (hA : IsPreconnected A) (hAU : A ⊆ U)
    {x y : EuclideanSpace ℝ (Fin (d + 1))} (hx : x ∈ A) (hy : y ∈ A) :
    euclideanLocalDegree (fun z => f z - f x) x
        (isolatedZero_sub_of_injOn hU hf hinj (hAU hx)) =
      euclideanLocalDegree (fun z => f z - f y) y
        (isolatedZero_sub_of_injOn hU hf hinj (hAU hy)) := by
  let _ : PreconnectedSpace A := Subtype.preconnectedSpace hA
  let j : A → U := fun z => ⟨z, hAU z.2⟩
  have hj : Continuous j := continuous_subtype_val.subtype_mk _
  have hD := (isLocallyConstant_euclideanLocalDegree_sub_of_injOn hU hf hinj).comp_continuous hj
  exact hD.apply_eq_of_preconnectedSpace ⟨x, hx⟩ ⟨y, hy⟩

theorem exists_euclideanLocalDegree_sign_of_isConnected
    (hU : IsOpen U) (hf : ContinuousOn f U) (hinj : InjOn f U)
    (hA : IsConnected A) (hAU : A ⊆ U) :
    ∃ s : ZMod 2, ∀ x (hx : x ∈ A),
      euclideanLocalDegree (fun z => f z - f x) x
        (isolatedZero_sub_of_injOn hU hf hinj (hAU hx)) =
          if s = 0 then 1 else -1 := by
  obtain ⟨x₀, hx₀⟩ := hA.nonempty
  have hconst (x) (hx : x ∈ A) :=
    euclideanLocalDegree_sub_eq_of_isPreconnected hU hf hinj hA.isPreconnected hAU hx hx₀
  rcases euclideanLocalDegree_eq_one_or_neg_one_of_injOn hU hf hinj (hAU hx₀) with hp | hn
  · exact ⟨0, fun x hx => by simpa using (hconst x hx).trans hp⟩
  · refine ⟨1, fun x hx => ?_⟩
    simpa using (hconst x hx).trans hn

end InjectiveCarrierSign

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin (d + 1))

def embeddingOrientationParity {U : Set E} (hU : IsOpen U)
    {f : E → E} (hf : ContinuousOn f U) (hinj : InjOn f U) (x : U) : ZMod 2 :=
  if euclideanLocalDegree (fun z => f z - f x) x
    (isolatedZero_sub_of_injOn hU hf hinj x.2) = 1 then 0 else 1

theorem embeddingOrientationParity_eq_zero_iff {U : Set E} (hU : IsOpen U)
    {f : E → E} (hf : ContinuousOn f U) (hinj : InjOn f U) (x : U) :
    embeddingOrientationParity hU hf hinj x = 0 ↔
      euclideanLocalDegree (fun z => f z - f x) x
        (isolatedZero_sub_of_injOn hU hf hinj x.2) = 1 := by
  simp [embeddingOrientationParity]

theorem embeddingOrientationParity_eq_one_iff {U : Set E} (hU : IsOpen U)
    {f : E → E} (hf : ContinuousOn f U) (hinj : InjOn f U) (x : U) :
    embeddingOrientationParity hU hf hinj x = 1 ↔
      euclideanLocalDegree (fun z => f z - f x) x
        (isolatedZero_sub_of_injOn hU hf hinj x.2) = -1 := by
  rcases euclideanLocalDegree_eq_one_or_neg_one_of_injOn hU hf hinj x.2 with hp | hn
  · simp [embeddingOrientationParity, hp]
  · simp [embeddingOrientationParity, hn]

theorem isLocallyConstant_embeddingOrientationParity {U : Set E} (hU : IsOpen U)
    {f : E → E} (hf : ContinuousOn f U) (hinj : InjOn f U) :
    IsLocallyConstant (embeddingOrientationParity hU hf hinj) :=
  (isLocallyConstant_euclideanLocalDegree_sub_of_injOn hU hf hinj).comp
    (fun k : ℤ => if k = 1 then (0 : ZMod 2) else 1)

theorem embeddingOrientationParity_eq_of_isPreconnected
    {U A : Set E} (hU : IsOpen U) {f : E → E}
    (hf : ContinuousOn f U) (hinj : InjOn f U)
    (hA : IsPreconnected A) (hAU : A ⊆ U)
    {x y : E} (hx : x ∈ A) (hy : y ∈ A) :
    embeddingOrientationParity hU hf hinj ⟨x, hAU hx⟩ =
      embeddingOrientationParity hU hf hinj ⟨y, hAU hy⟩ := by
  unfold embeddingOrientationParity
  rw [euclideanLocalDegree_sub_eq_of_isPreconnected hU hf hinj hA hAU hx hy]

theorem embeddingOrientationParity_comp
    {U V : Set E} (hU : IsOpen U) (hV : IsOpen V)
    {f g : E → E} (hf : ContinuousOn f U) (hfi : InjOn f U)
    (hg : ContinuousOn g V) (hgi : InjOn g V) (hm : MapsTo f U V) (x : U) :
    embeddingOrientationParity hU (hg.comp hf hm) (hgi.comp hfi hm) x =
      embeddingOrientationParity hU hf hfi x +
        embeddingOrientationParity hV hg hgi ⟨f x, hm x.2⟩ := by
  unfold embeddingOrientationParity
  erw [euclideanLocalDegree_sub_comp_of_injOn hU hV hf hfi hg hgi hm x.2]
  rcases euclideanLocalDegree_eq_one_or_neg_one_of_injOn hU hf hfi x.2 with hp | hn
  · rcases euclideanLocalDegree_eq_one_or_neg_one_of_injOn hV hg hgi (hm x.2) with hgp | hgn
    · simp [hp, hgp]
    · simp [hp, hgn]
  · rcases euclideanLocalDegree_eq_one_or_neg_one_of_injOn hV hg hgi (hm x.2) with hgp | hgn
    · simp [hn, hgp]
    · simp [hn, hgn, show (1 : ZMod 2) + 1 = 0 from by decide]

theorem embeddingOrientationParity_congr
    {U V : Set E} (hU : IsOpen U) (hV : IsOpen V)
    {f g : E → E} (hf : ContinuousOn f U) (hfi : InjOn f U)
    (hg : ContinuousOn g V) (hgi : InjOn g V) {x : E}
    (hxU : x ∈ U) (hxV : x ∈ V) (hfg : f =ᶠ[𝓝 x] g) :
    embeddingOrientationParity hU hf hfi ⟨x, hxU⟩ =
      embeddingOrientationParity hV hg hgi ⟨x, hxV⟩ := by
  have hfgx : f x = g x := hfg.self_of_nhds
  have heq : (fun z => f z - f x) =ᶠ[𝓝 x] (fun z => g z - g x) := by
    filter_upwards [hfg] with z hz
    rw [hz, hfgx]
  unfold embeddingOrientationParity
  rw [euclideanLocalDegree_congr _ _ heq]

theorem embeddingOrientationParity_id {U : Set E} (hU : IsOpen U) (x : U) :
    embeddingOrientationParity hU continuousOn_id (injOn_id U) x = 0 := by
  have h := embeddingOrientationParity_comp hU hU continuousOn_id (injOn_id U)
    continuousOn_id (injOn_id U) (mapsTo_id U) x
  change embeddingOrientationParity hU continuousOn_id (injOn_id U) x =
    embeddingOrientationParity hU continuousOn_id (injOn_id U) x +
      embeddingOrientationParity hU continuousOn_id (injOn_id U) x at h
  exact add_left_cancel (h.symm.trans (add_zero _).symm)

end DifferentialGeometry.LocalDegree
