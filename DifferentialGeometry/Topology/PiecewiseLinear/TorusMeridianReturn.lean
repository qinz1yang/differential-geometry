/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
module

public import Mathlib.Topology.Covering.AddCircle
public import Mathlib.Topology.DiscreteSubset
public import DifferentialGeometry.Topology.Connected.MarkedExcursion
public import DifferentialGeometry.Topology.LoopSpace.PrimitiveCircleLift
public import DifferentialGeometry.Topology.PiecewiseLinear.CircleArcSplit
public import Mathlib.Analysis.Convex.PathConnected
public import Mathlib.Topology.Order.LocalExtr
public import DifferentialGeometry.Topology.PiecewiseLinear.FaceBallVocabulary
public import DifferentialGeometry.Topology.PiecewiseLinear.PLHeightLevelTopology

public section

section

open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem IsPLSphere.exists_isPLHomeomorphOn_Icc_image_circleInterval
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {J : Set E} (hJ : IsPLSphere 1 J) (e : loopCircle ≃ₜ J)
    {a b : ℝ} (hab : a < b) (hba : b < a + 1) :
    ∃ γ : ℝ → E,
      IsPLHomeomorphOn γ (Icc 0 1) ((fun t : ℝ => (e (t : loopCircle) : E)) '' Icc a b) ∧
      γ 0 = e (a : loopCircle) ∧ γ 1 = e (b : loopCircle) := by
  let g : ℝ → E := fun t => e (t : loopCircle)
  have hg : Continuous g :=
    continuous_subtype_val.comp (e.continuous.comp (AddCircle.continuous_mk' 1))
  have hinj : InjOn g (Ico a (a + 1)) := by
    intro s hs t ht hst
    exact (AddCircle.coe_eq_coe_iff_of_mem_Ico hs ht).mp
      (e.injective (Subtype.ext hst))
  have hperiod : g (a + 1) = g a := by
    change (e ((a + 1 : ℝ) : loopCircle) : E) = (e (a : loopCircle) : E)
    rw [AddCircle.coe_add_period]
  have hpq : g a ≠ g b := by
    intro h
    exact hab.ne (hinj ⟨le_rfl, by linarith⟩ ⟨hab.le, hba⟩ h)
  have hunion : g '' Icc a b ∪ g '' Icc b (a + 1) = J := by
    apply Subset.antisymm
    · rintro _ (⟨t, -, rfl⟩ | ⟨t, -, rfl⟩) <;> exact (e _).property
    · intro y hy
      have hmem : e.symm ⟨y, hy⟩ ∈
          ((↑) : ℝ → loopCircle) '' Ico a (a + 1) := by
        rw [AddCircle.coe_image_Ico_eq]
        exact mem_univ _
      obtain ⟨t, ht, he⟩ := hmem
      have hgt : g t = y := by
        change (e (t : loopCircle) : E) = y
        rw [he, e.apply_symm_apply]
      by_cases htb : t ≤ b
      · exact Or.inl ⟨t, ⟨ht.1, htb⟩, hgt⟩
      · exact Or.inr ⟨t, ⟨(not_le.mp htb).le, ht.2.le⟩, hgt⟩
  have hinter : g '' Icc a b ∩ g '' Icc b (a + 1) = {g a, g b} := by
    apply Subset.antisymm
    · rintro y ⟨⟨s, hs, rfl⟩, ⟨t, ht, hts⟩⟩
      by_cases hta : t = a + 1
      · rw [hta, hperiod] at hts
        exact mem_insert_iff.mpr (Or.inl hts.symm)
      · have hst : s = t := hinj ⟨hs.1, hs.2.trans_lt hba⟩
          ⟨hab.le.trans ht.1, lt_of_le_of_ne ht.2 hta⟩ hts.symm
        have hsb : s = b := le_antisymm hs.2 (by simpa only [hst] using ht.1)
        rw [hsb]
        exact mem_insert_of_mem _ rfl
    · intro y hy
      rcases mem_insert_iff.mp hy with hy | hy
      · subst y
        exact ⟨⟨a, ⟨le_rfl, hab.le⟩, rfl⟩,
          ⟨a + 1, ⟨hba.le, le_rfl⟩, hperiod⟩⟩
      · have hy' : y = g b := mem_singleton_iff.mp hy
        subst y
        exact ⟨⟨b, ⟨hab.le, le_rfl⟩, rfl⟩, ⟨b, ⟨le_rfl, hba.le⟩, rfl⟩⟩
  have hleft : (g '' Icc a b \ {g a, g b}).Nonempty := by
    let c := (a + b) / 2
    have hac : a < c := by dsimp [c]; linarith
    have hcb : c < b := by dsimp [c]; linarith
    refine ⟨g c, ⟨⟨c, ⟨hac.le, hcb.le⟩, rfl⟩, ?_⟩⟩
    intro hc
    rcases mem_insert_iff.mp hc with hc | hc
    · exact hac.ne' (hinj ⟨hac.le, hcb.trans hba⟩ ⟨le_rfl, by linarith⟩ hc)
    · exact hcb.ne (hinj ⟨hac.le, hcb.trans hba⟩ ⟨hab.le, hba⟩
        (mem_singleton_iff.mp hc))
  have hright : (g '' Icc b (a + 1) \ {g a, g b}).Nonempty := by
    let c := (b + (a + 1)) / 2
    have hbc : b < c := by dsimp [c]; linarith
    have hca : c < a + 1 := by dsimp [c]; linarith
    have hac : a < c := hab.trans hbc
    refine ⟨g c, ⟨⟨c, ⟨hbc.le, hca.le⟩, rfl⟩, ?_⟩⟩
    intro hc
    rcases mem_insert_iff.mp hc with hc | hc
    · exact hac.ne' (hinj ⟨hac.le, hca⟩ ⟨le_rfl, by linarith⟩ hc)
    · exact hbc.ne' (hinj ⟨hac.le, hca⟩ ⟨hab.le, hba⟩
        (mem_singleton_iff.mp hc))
  exact hJ.exists_isPLHomeomorphOn_Icc_of_union_eq_of_inter_eq_pair
    (isCompact_Icc.image hg).isClosed (isCompact_Icc.image hg).isClosed
    hunion hpq hinter hleft hright

end DifferentialGeometry.Topology.PiecewiseLinear

end

section

open Set Topology Filter

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem HasPLCurveCrossingOnAt.not_isLocalExtr_lift
    {S A B : Set E} {Y : Type*} [TopologicalSpace Y] {p : ℝ → A} {t : ℝ}
    (hc : HasPLCurveCrossingOnAt S A B (p t)) (hAS : A ⊆ S)
    (ρ : S → Y) (hρ : Continuous ρ) (hρopen : IsOpenMap ρ)
    (hp : IsLocalHomeomorph p) (q : ℝ → Y) (hq : IsLocalHomeomorph q)
    (F : ℝ → ℝ) (hF : Continuous F)
    (hlift : ∀ u, ρ ⟨p u, hAS (p u).property⟩ = q (F u))
    (hB : ∀ y : S, ρ y = q (F t) ↔ (y : E) ∈ B) : ¬ IsLocalExtr F t := by
  classical
  let L := hq.localInverseAt (F t)
  let x : S := ⟨p t, hAS (p t).property⟩
  let f : E → ℝ := Function.extend Subtype.val (fun y : S => L (ρ y)) (fun _ => 0)
  have hfeq (y : S) : f y = L (ρ y) :=
    Subtype.val_injective.extend_apply _ _ y
  have hxρ : ρ x = q (F t) := hlift t
  have hxL : ρ x ∈ L.source := by
    rw [hxρ]
    exact hq.apply_self_mem_localInverseAt_source
  have hxval : f x = F t := by
    rw [hfeq, hxρ]
    exact hq.localInverseAt_apply_self
  have hO : IsOpen (ρ ⁻¹' L.source) := L.open_source.preimage hρ
  obtain ⟨U, hU, hUeq⟩ := isOpen_induced_iff.mp hO
  have hUS : ∀ y : S, (y : E) ∈ U ↔ ρ y ∈ L.source := by
    intro y
    exact Set.ext_iff.mp hUeq y
  have hxU : (x : E) ∈ U := (hUS x).mpr hxL
  have hf : ContinuousOn f (S ∩ U) := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    have hi : Continuous (fun y : (S ∩ U : Set E) => (⟨y, y.property.1⟩ : S)) :=
      continuous_subtype_val.subtype_mk _
    have hρi := hρ.comp hi
    have hLi := L.continuousOn.comp_continuous hρi
      (fun y => (hUS ⟨y, y.property.1⟩).mp y.property.2)
    convert hLi using 1
    ext y
    exact hfeq ⟨y, y.property.1⟩
  have hlevel : ∀ y ∈ S ∩ U, f y = f x ↔ y ∈ B := by
    intro y hy
    rw [hfeq ⟨y, hy.1⟩, hxval]
    have hyL := (hUS ⟨y, hy.1⟩).mp hy.2
    constructor
    · intro heq
      apply (hB ⟨y, hy.1⟩).mp
      have hqeq := congrArg q heq
      rw [hq.apply_localInverseAt_of_mem hyL] at hqeq
      exact hqeq
    · intro hyB
      rw [(hB ⟨y, hy.1⟩).mpr hyB]
      exact hq.localInverseAt_apply_self
  have hmap : Filter.map f (𝓝[S] (x : E)) = 𝓝 (f x) := by
    rw [← map_nhds_subtype_val x, Filter.map_map]
    have hcomp : f ∘ Subtype.val = L ∘ ρ := funext hfeq
    rw [hcomp, ← Filter.map_map, hρopen.map_nhds_eq hρ.continuousAt,
      L.map_nhds_eq hxL, hfeq]
  have hnot : ¬ IsLocalExtrOn f A (x : E) :=
    hc.not_isLocalExtrOn_of_level hU hxU hf hlevel hmap.ge
  intro hext
  have hagree : (fun u => f (p u)) =ᶠ[𝓝 t] F := by
    have htarget : L.target ∈ 𝓝 (F t) :=
      L.open_target.mem_nhds hq.self_mem_localInverseAt_target
    filter_upwards [hF.continuousAt.preimage_mem_nhds htarget] with u hu
    rw [hfeq ⟨p u, hAS (p u).property⟩, hlift]
    have hright := L.right_inv hu
    simpa only [L, hq.localInverseAt_symm] using hright
  have hext' : IsLocalExtr (fun u => f (p u)) t :=
    hext.congr hagree.symm
  have hparam : Filter.map (fun u : ℝ => (p u : E)) (𝓝 t) = 𝓝[A] (x : E) := by
    rw [← map_nhds_subtype_val (p t), ← hp.map_nhds_eq t, Filter.map_map]
    rfl
  apply hnot
  rw [IsLocalExtrOn, ← hparam]
  exact hext'

theorem HasPLCurveCrossingOnAt.not_isLocalExtr_longitude_lift
    {M Q X J : Set E} (φ : (M × Q) ≃ₜ X) (hJX : J ⊆ X)
    (eJ : loopCircle ≃ₜ J) (eQ : loopCircle ≃ₜ Q)
    (F : ℝ → ℝ) (hF : Continuous F)
    (hlift : ∀ u : ℝ, eQ (F u : loopCircle) =
      (φ.symm ⟨eJ (u : loopCircle), hJX (eJ (u : loopCircle)).property⟩).2)
    {t : ℝ} {q : Q} (ht : eQ (F t : loopCircle) = q)
    (hc : HasPLCurveCrossingOnAt X J
      (Set.range (fun m : M => (φ (m, q) : E))) (eJ (t : loopCircle))) :
    ¬ IsLocalExtr F t := by
  let ρ : X → Q := fun y => (φ.symm y).2
  apply hc.not_isLocalExtr_lift hJX ρ (continuous_snd.comp φ.symm.continuous)
    (isOpenMap_snd.comp φ.symm.isOpenMap)
    (eJ.isLocalHomeomorph.comp (AddCircle.isLocalHomeomorph_coe (1 : ℝ)))
    (fun u : ℝ => eQ (u : loopCircle))
    (eQ.isLocalHomeomorph.comp (AddCircle.isLocalHomeomorph_coe (1 : ℝ)))
    F hF (fun u => (hlift u).symm)
  intro y
  rw [ht]
  constructor
  · intro hy
    refine ⟨(φ.symm y).1, ?_⟩
    have heq : φ ((φ.symm y).1, q) = y := by
      rw [← hy]
      exact φ.apply_symm_apply y
    exact congrArg Subtype.val heq
  · rintro ⟨m, hm⟩
    have heq : φ (m, q) = y := Subtype.ext hm
    have hcoord := congrArg (fun z : X => (φ.symm z).2) heq
    simpa only [φ.symm_apply_apply] using hcoord.symm

end DifferentialGeometry.Topology.PiecewiseLinear

end

open Set Topology
open scoped ContinuousMap

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem finite_circle_lift_inter_compact
    {K : Set loopCircle} (hK : K.Finite) {C : Set ℝ} (hC : IsCompact C) :
    (((↑) : ℝ → loopCircle) ⁻¹' K ∩ C).Finite := by
  have hd : IsDiscrete (((↑) : ℝ → loopCircle) ⁻¹' K) :=
    hK.isDiscrete.preimage' (AddCircle.continuous_mk' 1).continuousOn fun z =>
      ⟨(AddCircle.isCoveringMap_coe (1 : ℝ) z).discreteTopology_fiber⟩
  exact (hC.inter_left (hK.isClosed.preimage (AddCircle.continuous_mk' 1))).finite
    (hd.mono inter_subset_left)

theorem surjective_fundamentalGroup_map_homeomorph
    {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z] (e : Y ≃ₜ Z) (y : Y) :
    Function.Surjective (FundamentalGroup.map (e : C(Y, Z)) y) := by
  have h := (fundamentalGroup_mapOfEq_bijective_of_homotopyEquiv
    e.toHomotopyEquiv y (e y) rfl).2
  change Function.Surjective (FundamentalGroup.mapOfEq (e : C(Y, Z))
    (rfl : e y = e y)) at h
  have heq : FundamentalGroup.mapOfEq (e : C(Y, Z)) (rfl : e y = e y) =
      FundamentalGroup.map (e : C(Y, Z)) y := by
    ext u
    rw [FundamentalGroup.mapOfEq_apply, Path.Homotopic.Quotient.cast_rfl_rfl]
    rfl
  rwa [heq] at h

theorem product_fiber_mem_iff
    {E : Type*} [TopologicalSpace E] {M Q X : Set E}
    (φ : (M × Q) ≃ₜ X) (q : Q) (x : X) :
    (x : E) ∈ range (fun m : M => (φ (m, q) : E)) ↔ (φ.symm x).2 = q := by
  constructor
  · rintro ⟨m, hm⟩
    have hmx : φ (m, q) = x := Subtype.ext hm
    rw [← hmx, φ.symm_apply_apply]
  · intro hx
    refine ⟨(φ.symm x).1, ?_⟩
    have heq : ((φ.symm x).1, q) = φ.symm x := Prod.ext rfl hx.symm
    change (φ ((φ.symm x).1, q) : E) = (x : E)
    rw [heq, φ.apply_symm_apply]

theorem surjective_fundamentalGroup_circle_conjugate
    {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z]
    (eY : loopCircle ≃ₜ Y) (eZ : loopCircle ≃ₜ Z) (f : C(Y, Z))
    (hf : ∀ y, Function.Surjective (FundamentalGroup.map f y)) :
    Function.Surjective (FundamentalGroup.map
      ((eZ.symm : C(Z, loopCircle)).comp (f.comp (eY : C(loopCircle, Y)))) 0) := by
  intro u
  obtain ⟨v, hv⟩ := surjective_fundamentalGroup_map_homeomorph eZ.symm (f (eY 0)) u
  obtain ⟨w, hw⟩ := hf (eY 0) v
  obtain ⟨z, hz⟩ := surjective_fundamentalGroup_map_homeomorph eY 0 w
  refine ⟨z, ?_⟩
  apply CategoryTheory.End.ext
  change (Path.Homotopic.Quotient.map z.toPath
    ((eZ.symm : C(Z, loopCircle)).comp (f.comp (eY : C(loopCircle, Y))))) = u.toPath
  rw [Path.Homotopic.Quotient.map_comp, Path.Homotopic.Quotient.map_comp]
  change (FundamentalGroup.map (eZ.symm : C(Z, loopCircle)) (f (eY 0))
    (FundamentalGroup.map f (eY 0) (FundamentalGroup.map (eY : C(loopCircle, Y)) 0 z))).toPath =
      u.toPath
  rw [hz, hw, hv]

theorem exists_ordered_lifts_of_same_mark
    (ρ : C(loopCircle, loopCircle)) {K : Set loopCircle}
    (hmore : ∃ x y : loopCircle, x ≠ y ∧ ρ x = ρ y ∧ ρ x ∈ K) :
    ∃ a b : ℝ, a < b ∧ b < a + 1 ∧ ρ (a : loopCircle) = ρ (b : loopCircle) ∧
      ρ (a : loopCircle) ∈ K := by
  obtain ⟨x, y, hxy, hρ, hxK⟩ := hmore
  obtain ⟨a, ha, hax⟩ := exists_lift_mem_Ico x
  obtain ⟨b, hb, hby⟩ := exists_lift_mem_Ico y
  have hab : a ≠ b := fun h =>
    hxy (hax.symm.trans ((congrArg (fun t : ℝ => (t : loopCircle)) h).trans hby))
  rcases lt_or_gt_of_ne hab with hab | hba
  · refine ⟨a, b, hab, by linarith [ha.1, hb.2], ?_, ?_⟩
    · simpa only [hax, hby] using hρ
    · simpa only [hax] using hxK
  · refine ⟨b, a, hba, by linarith [hb.1, ha.2], ?_, ?_⟩
    · simpa only [hax, hby] using hρ.symm
    · simpa only [hby, ← hρ] using hxK

theorem exists_returning_arc_of_circle_interval
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {ι : Type*} {J M Q X : Set E} (hJ : IsPLSphere 1 J)
    (e : loopCircle ≃ₜ J) (φ : (M × Q) ≃ₜ X) (hJX : J ⊆ X) (q : ι → Q)
    {a b : ℝ} (hab : a < b) (hba : b < a + 1) (i : ι)
    (ha : (φ.symm ⟨e (a : loopCircle), hJX (e (a : loopCircle)).property⟩).2 = q i)
    (hb : (φ.symm ⟨e (b : loopCircle), hJX (e (b : loopCircle)).property⟩).2 = q i)
    (havoid : ∀ t ∈ Ioo a b, ∀ k,
      (φ.symm ⟨e (t : loopCircle), hJX (e (t : loopCircle)).property⟩).2 ≠ q k) :
    ∃ (B : Set E) (γ : ℝ → E), IsPLHomeomorphOn γ (Icc 0 1) B ∧ B ⊆ J ∧
      ({γ 0, γ 1} : Set E) ⊆ range (fun m : M => (φ (m, q i) : E)) ∧
      B ∩ (⋃ k, range (fun m : M => (φ (m, q k) : E))) = {γ 0, γ 1} := by
  let g : ℝ → E := fun t => e (t : loopCircle)
  obtain ⟨γ, hγ, hγ0, hγ1⟩ :=
    hJ.exists_isPLHomeomorphOn_Icc_image_circleInterval e hab hba
  have hga : g a ∈ range (fun m : M => (φ (m, q i) : E)) :=
    (product_fiber_mem_iff φ (q i) _).mpr ha
  have hgb : g b ∈ range (fun m : M => (φ (m, q i) : E)) :=
    (product_fiber_mem_iff φ (q i) _).mpr hb
  refine ⟨g '' Icc a b, γ, hγ, ?_, ?_, ?_⟩
  · rintro _ ⟨t, -, rfl⟩
    exact (e _).property
  · intro y hy
    simp only [hγ0, hγ1, mem_insert_iff, mem_singleton_iff] at hy
    rcases hy with rfl | rfl
    · exact hga
    · exact hgb
  · rw [hγ0, hγ1]
    apply Subset.antisymm
    · rintro _ ⟨⟨t, ht, rfl⟩, htf⟩
      by_cases hta : t = a
      · rw [hta]
        exact mem_insert _ _
      by_cases htb : t = b
      · rw [htb]
        exact mem_insert_of_mem _ rfl
      obtain ⟨k, hk⟩ := mem_iUnion.mp htf
      exact (havoid t ⟨lt_of_le_of_ne ht.1 (Ne.symm hta), lt_of_le_of_ne ht.2 htb⟩ k
        ((product_fiber_mem_iff φ (q k) _).mp hk)).elim
    · intro y hy
      rcases mem_insert_iff.mp hy with hy | hy
      · subst y
        exact ⟨⟨a, ⟨le_rfl, hab.le⟩, rfl⟩, mem_iUnion.mpr ⟨i, hga⟩⟩
      · have hy' := mem_singleton_iff.mp hy
        subst y
        exact ⟨⟨b, ⟨hab.le, le_rfl⟩, rfl⟩, mem_iUnion.mpr ⟨i, hgb⟩⟩

theorem exists_returning_arc_of_primitive_longitude
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {ι : Type*} [Finite ι] {J M Q X : Set E}
    (hJ : IsPLSphere 1 J) (hQ : IsPLSphere 1 Q)
    (φ : (M × Q) ≃ₜ X) (hJX : J ⊆ X) (q : ι → Q)
    (hcross : ∀ i x, x ∈ J ∩ range (fun m : M => (φ (m, q i) : E)) →
      HasPLCurveCrossingOnAt X J (range (fun m : M => (φ (m, q i) : E))) x)
    (honto : ∀ x : J, Function.Surjective (FundamentalGroup.map
      (ContinuousMap.snd.comp ((φ.symm : C(X, M × Q)).comp
        (⟨inclusion hJX, continuous_inclusion hJX⟩ : C(J, X)))) x))
    (hmore : ∃ i, (J ∩ range (fun m : M => (φ (m, q i) : E))).Nontrivial) :
    ∃ (i : ι) (B : Set E) (γ : ℝ → E), IsPLHomeomorphOn γ (Icc 0 1) B ∧ B ⊆ J ∧
      ({γ 0, γ 1} : Set E) ⊆ range (fun m : M => (φ (m, q i) : E)) ∧
      B ∩ (⋃ k, range (fun m : M => (φ (m, q k) : E))) = {γ 0, γ 1} := by
  classical
  obtain ⟨eJ⟩ := nonempty_homeomorph_loopCircle_of_isPLSphere_one hJ
  obtain ⟨eQ⟩ := nonempty_homeomorph_loopCircle_of_isPLSphere_one hQ
  let π : C(J, Q) := ContinuousMap.snd.comp ((φ.symm : C(X, M × Q)).comp
    ⟨inclusion hJX, continuous_inclusion hJX⟩)
  let ρ : C(loopCircle, loopCircle) :=
    (eQ.symm : C(Q, loopCircle)).comp (π.comp (eJ : C(loopCircle, J)))
  have hρonto : Function.Surjective (FundamentalGroup.map ρ 0) :=
    surjective_fundamentalGroup_circle_conjugate eJ eQ π honto
  obtain ⟨F, hlift, hperiod⟩ := exists_primitive_real_lift ρ hρonto
  let K : Set loopCircle := eQ ⁻¹' range q
  let P : Set ℝ := ((↑) : ℝ → loopCircle) ⁻¹' K
  have hK : K.Finite := (finite_range q).preimage eQ.injective.injOn
  have hP : ∀ y : ℝ, y + 1 ∈ P ↔ y ∈ P := by
    intro y
    change eQ ((y + 1 : ℝ) : loopCircle) ∈ range q ↔ eQ (y : loopCircle) ∈ range q
    rw [AddCircle.coe_add_period]
  have hfinite : ∀ a b : ℝ, (P ∩ F '' Icc a b).Finite := fun a b =>
    finite_circle_lift_inter_compact hK (isCompact_Icc.image F.continuous)
  have hFproj (t : ℝ) : eQ (F t : loopCircle) = π (eJ (t : loopCircle)) := by
    rw [hlift]
    exact eQ.apply_symm_apply _
  have hno : ∀ t : ℝ, F t ∈ P → ¬ IsLocalMax F t ∧ ¬ IsLocalMin F t := by
    intro t ht
    change eQ (F t : loopCircle) ∈ range q at ht
    obtain ⟨i, hi⟩ := ht
    have hcoord : π (eJ (t : loopCircle)) = q i := (hFproj t).symm.trans hi.symm
    have hfiber : (eJ (t : loopCircle) : E) ∈
        range (fun m : M => (φ (m, q i) : E)) :=
      (product_fiber_mem_iff φ (q i) _).mpr hcoord
    have hc := hcross i _ ⟨(eJ (t : loopCircle)).property, hfiber⟩
    have hn := HasPLCurveCrossingOnAt.not_isLocalExtr_longitude_lift φ hJX eJ eQ
      F F.continuous hFproj hi.symm hc
    exact ⟨fun h => hn (Or.inr h), fun h => hn (Or.inl h)⟩
  have hmoreρ : ∃ x y : loopCircle, x ≠ y ∧ ρ x = ρ y ∧ ρ x ∈ K := by
    obtain ⟨i, p, hp, s, hs, hps⟩ := hmore
    let u : J := ⟨p, hp.1⟩
    let v : J := ⟨s, hs.1⟩
    have hu : π u = q i := (product_fiber_mem_iff φ (q i) _).mp hp.2
    have hv : π v = q i := (product_fiber_mem_iff φ (q i) _).mp hs.2
    refine ⟨eJ.symm u, eJ.symm v, ?_, ?_, ?_⟩
    · intro huv
      exact hps (congrArg Subtype.val (eJ.symm.injective huv))
    · change eQ.symm (π (eJ (eJ.symm u))) = eQ.symm (π (eJ (eJ.symm v)))
      rw [eJ.apply_symm_apply, eJ.apply_symm_apply, hu, hv]
    · change eQ (eQ.symm (π (eJ (eJ.symm u)))) ∈ range q
      rw [eJ.apply_symm_apply, eQ.apply_symm_apply, hu]
      exact mem_range_self i
  obtain ⟨a, b, hab, hba, habρ, haK⟩ := exists_ordered_lifts_of_same_mark ρ hmoreρ
  have haP : F a ∈ P := by
    change (F a : loopCircle) ∈ K
    rwa [hlift]
  have hmod : ∃ k : ℤ, F b - F a = (k : ℝ) :=
    (loopCircle_coe_eq_coe_iff _ _).mp (by rw [hlift, hlift, habρ])
  obtain ⟨c, d, hcd, hdc, heq, hcP, havoid⟩ :=
    exists_periodic_marked_excursion F.continuous hperiod hP hfinite hno hab hba haP hmod
  change eQ (F c : loopCircle) ∈ range q at hcP
  obtain ⟨i, hi⟩ := hcP
  have hc : π (eJ (c : loopCircle)) = q i := (hFproj c).symm.trans hi.symm
  have hd : π (eJ (d : loopCircle)) = q i := by
    rw [← hFproj d, ← heq]
    exact hi.symm
  have hav : ∀ t ∈ Ioo c d, ∀ k, π (eJ (t : loopCircle)) ≠ q k := by
    intro t ht k he
    apply havoid t ht
    change eQ (F t : loopCircle) ∈ range q
    exact ⟨k, ((hFproj t).trans he).symm⟩
  obtain ⟨B, γ, hγ, hBJ, hend, hinter⟩ :=
    exists_returning_arc_of_circle_interval hJ eJ φ hJX q hcd hdc i hc hd hav
  exact ⟨i, B, γ, hγ, hBJ, hend, hinter⟩

end DifferentialGeometry.Topology.PiecewiseLinear
