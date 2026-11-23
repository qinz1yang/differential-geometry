/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
module

public import Mathlib.Analysis.Convex.PathConnected
public import Mathlib.Topology.Order.LocalExtr
public import DifferentialGeometry.Topology.PiecewiseLinear.FaceBallVocabulary
public import DifferentialGeometry.Topology.PiecewiseLinear.PLHeightLevelTopology
public import Mathlib.Analysis.Convex.Contractible
public import DifferentialGeometry.Topology.PiecewiseLinear.PLBallSphere
public import DifferentialGeometry.Topology.PiecewiseLinear.PLBallTopology
public import DifferentialGeometry.Topology.PiecewiseLinear.ExistsGeneralPositionSolidTorusRelative
public import DifferentialGeometry.Topology.PiecewiseLinear.LabelledCell
public import DifferentialGeometry.Topology.PiecewiseLinear.PLCellOn
public import DifferentialGeometry.Topology.PiecewiseLinear.PLCompactModelEmbedding
public import DifferentialGeometry.Topology.PiecewiseLinear.PLCellTopology
public import DifferentialGeometry.Topology.PiecewiseLinear.TorusMeridianReturn

@[expose] public section

section

open Set Topology Filter

namespace DifferentialGeometry.Topology.PiecewiseLinear

universe u v

local notation "E3" => EuclideanSpace ℝ (Fin 3)

theorem HasPLCurveCrossingOnAt.not_isLocalExtrOn_of_level_in_chart
    {M : Type*} [TopologicalSpace M] {S A B U : Set M} {x : M}
    (c : OpenPartialHomeomorph M E3) (hxc : x ∈ c.source) (hxA : x ∈ A)
    (hc : HasPLCurveCrossingOnAt (c '' (S ∩ c.source))
      (c '' (A ∩ c.source)) (c '' (B ∩ c.source)) (c x))
    {f : M → ℝ} (hU : IsOpen U) (hxU : x ∈ U) (hf : ContinuousOn f (S ∩ U))
    (hlevel : ∀ y ∈ S ∩ U, f y = f x ↔ y ∈ B)
    (hopen : 𝓝 (f x) ≤ Filter.map f (𝓝[S] x)) : ¬ IsLocalExtrOn f A x := by
  let V := c.target ∩ c.symm ⁻¹' U
  have hV : IsOpen V := c.isOpen_inter_preimage_symm hU
  have hxV : c x ∈ V := ⟨c.map_source hxc, by rwa [mem_preimage, c.left_inv hxc]⟩
  have hmem (Z : Set M) {z : E3} (hz : z ∈ c '' (Z ∩ c.source)) :
      c.symm z ∈ Z ∩ c.source := by
    obtain ⟨y, hy, rfl⟩ := hz
    rwa [c.left_inv hy.2]
  have htarget (Z : Set M) : c '' (Z ∩ c.source) ⊆ c.target := by
    rintro z ⟨y, hy, rfl⟩
    exact c.map_source hy.2
  have hfc : ContinuousOn (f ∘ c.symm) ((c '' (S ∩ c.source)) ∩ V) :=
    hf.comp (c.continuousOn_symm.mono (fun _ hz => hz.2.1))
      (fun _ hz => ⟨(hmem S hz.1).1, hz.2.2⟩)
  have hlevelc : ∀ z ∈ (c '' (S ∩ c.source)) ∩ V,
      (f ∘ c.symm) z = (f ∘ c.symm) (c x) ↔ z ∈ c '' (B ∩ c.source) := by
    intro z hz
    simp only [Function.comp_apply, c.left_inv hxc]
    rw [hlevel _ ⟨(hmem S hz.1).1, hz.2.2⟩]
    exact ⟨fun h => ⟨c.symm z, ⟨h, c.map_target hz.2.1⟩, c.right_inv hz.2.1⟩,
      fun h => (hmem B h).1⟩
  have hforward : Filter.map c (𝓝[S] x) = 𝓝[c '' (S ∩ c.source)] (c x) := by
    simpa only [inter_comm] using c.map_nhdsWithin_eq hxc S
  have hback : Filter.map c.symm (𝓝[c '' (S ∩ c.source)] (c x)) = 𝓝[S] x := by
    rw [← hforward, Filter.map_map]
    have hcomp : (c.symm ∘ c) =ᶠ[𝓝[S] x] id :=
      (c.eventually_left_inverse hxc).filter_mono nhdsWithin_le_nhds
    rw [Filter.map_congr hcomp, Filter.map_id]
  have hopenc : 𝓝 ((f ∘ c.symm) (c x)) ≤
      Filter.map (f ∘ c.symm) (𝓝[c '' (S ∩ c.source)] (c x)) := by
    rw [← Filter.map_map, hback, Function.comp_apply, c.left_inv hxc]
    exact hopen
  intro hext
  apply hc.not_isLocalExtrOn_of_level hV hxV hfc hlevelc hopenc
  have hext' : IsLocalExtrOn f A (c.symm (c x)) := by rwa [c.left_inv hxc]
  exact hext'.comp_continuousOn c.symm (fun _ hz => (hmem A hz).1)
    (c.continuousOn_symm.mono (htarget A)) ⟨x, ⟨hxA, hxc⟩, rfl⟩

theorem HasPLCurveCrossingOnAt.not_isLocalExtr_lift_in_chart
    {M : Type u} {Y : Type v} [TopologicalSpace M] [TopologicalSpace Y]
    {S A B : Set M} {p : ℝ → A} {t : ℝ}
    (c : OpenPartialHomeomorph M E3) (hpc : (p t : M) ∈ c.source)
    (hc : HasPLCurveCrossingOnAt (c '' (S ∩ c.source))
      (c '' (A ∩ c.source)) (c '' (B ∩ c.source)) (c (p t)))
    (hAS : A ⊆ S) (ρ : S → Y) (hρ : Continuous ρ) (hρopen : IsOpenMap ρ)
    (hp : IsLocalHomeomorph p) (q : ℝ → Y) (hq : IsLocalHomeomorph q)
    (F : ℝ → ℝ) (hF : Continuous F)
    (hlift : ∀ u, ρ ⟨p u, hAS (p u).property⟩ = q (F u))
    (hB : ∀ y : S, ρ y = q (F t) ↔ (y : M) ∈ B) : ¬ IsLocalExtr F t := by
  classical
  let L := hq.localInverseAt (F t)
  let x : S := ⟨p t, hAS (p t).property⟩
  let f : M → ℝ := Function.extend Subtype.val (fun y : S => L (ρ y)) (fun _ => 0)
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
  have hUS : ∀ y : S, (y : M) ∈ U ↔ ρ y ∈ L.source := by
    intro y
    exact Set.ext_iff.mp hUeq y
  have hxU : (x : M) ∈ U := (hUS x).mpr hxL
  have hf : ContinuousOn f (S ∩ U) := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    have hi : Continuous (fun y : (S ∩ U : Set M) => (⟨y, y.property.1⟩ : S)) :=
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
  have hmap : Filter.map f (𝓝[S] (x : M)) = 𝓝 (f x) := by
    rw [← map_nhds_subtype_val x, Filter.map_map]
    have hcomp : f ∘ Subtype.val = L ∘ ρ := funext hfeq
    rw [hcomp, ← Filter.map_map, hρopen.map_nhds_eq hρ.continuousAt,
      L.map_nhds_eq hxL, hfeq]
  have hnot : ¬ IsLocalExtrOn f A (x : M) :=
    HasPLCurveCrossingOnAt.not_isLocalExtrOn_of_level_in_chart c hpc (p t).property hc
      hU hxU hf hlevel hmap.ge
  intro hext
  have hagree : (fun u => f (p u)) =ᶠ[𝓝 t] F := by
    have htarget : L.target ∈ 𝓝 (F t) :=
      L.open_target.mem_nhds hq.self_mem_localInverseAt_target
    filter_upwards [hF.continuousAt.preimage_mem_nhds htarget] with u hu
    rw [hfeq ⟨p u, hAS (p u).property⟩, hlift]
    have hright := L.right_inv hu
    simpa only [L, hq.localInverseAt_symm] using hright
  have hext' : IsLocalExtr (fun u => f (p u)) t := hext.congr hagree.symm
  have hparam : Filter.map (fun u : ℝ => (p u : M)) (𝓝 t) = 𝓝[A] (x : M) := by
    rw [← map_nhds_subtype_val (p t), ← hp.map_nhds_eq t, Filter.map_map]
    rfl
  apply hnot
  rw [IsLocalExtrOn, ← hparam]
  exact hext'

end DifferentialGeometry.Topology.PiecewiseLinear
end

section

open Set Topology
open scoped ContinuousMap

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem exists_returning_arc_of_periodic_longitude_lift
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {ι : Type*} [Finite ι] {J M Q X : Set E} (hJ : IsPLSphere 1 J)
    (φ : (M × Q) ≃ₜ X) (hJX : J ⊆ X) (q : ι → Q)
    (eJ : loopCircle ≃ₜ J) (eQ : loopCircle ≃ₜ Q) (F : C(ℝ, ℝ))
    (hproj : ∀ t : ℝ, eQ (F t : loopCircle) =
      (φ.symm ⟨eJ (t : loopCircle), hJX (eJ (t : loopCircle)).property⟩).2)
    (hperiod : (∀ t, F (t + 1) = F t + 1) ∨ (∀ t, F (t + 1) = F t - 1))
    (hno : ∀ t i, eQ (F t : loopCircle) = q i → ¬ IsLocalExtr F t)
    (hmore : ∃ i, (J ∩ range (fun m : M => (φ (m, q i) : E))).Nontrivial) :
    ∃ (i : ι) (B : Set E) (γ : ℝ → E), IsPLHomeomorphOn γ (Icc 0 1) B ∧ B ⊆ J ∧
      ({γ 0, γ 1} : Set E) ⊆ range (fun m : M => (φ (m, q i) : E)) ∧
      B ∩ (⋃ k, range (fun m : M => (φ (m, q k) : E))) = {γ 0, γ 1} := by
  classical
  let π : C(J, Q) := ContinuousMap.snd.comp ((φ.symm : C(X, M × Q)).comp
    ⟨inclusion hJX, continuous_inclusion hJX⟩)
  let ρ : C(loopCircle, loopCircle) :=
    (eQ.symm : C(Q, loopCircle)).comp (π.comp (eJ : C(loopCircle, J)))
  let K : Set loopCircle := eQ ⁻¹' range q
  let P : Set ℝ := ((↑) : ℝ → loopCircle) ⁻¹' K
  have hK : K.Finite := (finite_range q).preimage eQ.injective.injOn
  have hP : ∀ y : ℝ, y + 1 ∈ P ↔ y ∈ P := by
    intro y
    change eQ ((y + 1 : ℝ) : loopCircle) ∈ range q ↔ eQ (y : loopCircle) ∈ range q
    rw [AddCircle.coe_add_period]
  have hfinite : ∀ a b : ℝ, (P ∩ F '' Icc a b).Finite := fun a b =>
    finite_circle_lift_inter_compact hK (isCompact_Icc.image F.continuous)
  have hlift (t : ℝ) : (F t : loopCircle) = ρ (t : loopCircle) := by
    apply eQ.injective
    exact (hproj t).trans (eQ.apply_symm_apply _).symm
  have hno' : ∀ t : ℝ, F t ∈ P → ¬ IsLocalMax F t ∧ ¬ IsLocalMin F t := by
    intro t ht
    obtain ⟨i, hi⟩ := ht
    exact ⟨fun h => hno t i hi.symm (Or.inr h), fun h => hno t i hi.symm (Or.inl h)⟩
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
    exists_periodic_marked_excursion F.continuous hperiod hP hfinite hno' hab hba haP hmod
  obtain ⟨i, hi⟩ := hcP
  have hc : π (eJ (c : loopCircle)) = q i := (hproj c).symm.trans hi.symm
  have hd : π (eJ (d : loopCircle)) = q i := by
    change (φ.symm ⟨eJ (d : loopCircle), hJX (eJ (d : loopCircle)).property⟩).2 = q i
    rw [← hproj d, ← heq]
    exact hi.symm
  have hav : ∀ t ∈ Ioo c d, ∀ k, π (eJ (t : loopCircle)) ≠ q k := by
    intro t ht k he
    apply havoid t ht
    exact ⟨k, ((hproj t).trans he).symm⟩
  obtain ⟨B, γ, hγ, hBJ, hend, hinter⟩ :=
    exists_returning_arc_of_circle_interval hJ eJ φ hJX q hcd hdc i hc hd hav
  exact ⟨i, B, γ, hγ, hBJ, hend, hinter⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end

open Set Topology
open scoped ContinuousMap

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)

theorem exists_returning_arc_of_primitive_longitude_in_charts
    {N : Type*} [TopologicalSpace N] [T2Space N] [ChartedSpace E3 N]
    {ι : Type*} [Finite ι] {J M Q X P : Set E3} {u : E3 → N}
    (hJ : IsPLSphere 1 J) (hQ : IsPLSphere 1 Q) (hX : IsPolyhedron X)
    (hu : IsPLHomeomorphInto 3 u P) (hXP : X ⊆ P)
    (φ : (M × Q) ≃ₜ X) (hJX : J ⊆ X) (q : ι → Q)
    (hcross : ∀ i x, x ∈ (u '' J) ∩
      (u '' range (fun m : M => (φ (m, q i) : E3))) →
      ∃ c : OpenPartialHomeomorph N E3, x ∈ c.source ∧
        HasPLCurveCrossingOnAt (c '' ((u '' X) ∩ c.source))
          (c '' ((u '' J) ∩ c.source))
          (c '' ((u '' range (fun m : M => (φ (m, q i) : E3))) ∩ c.source)) (c x))
    (honto : ∀ x : J, Function.Surjective (FundamentalGroup.map
      (ContinuousMap.snd.comp ((φ.symm : C(X, M × Q)).comp
        (⟨inclusion hJX, continuous_inclusion hJX⟩ : C(J, X)))) x))
    (hmore : ∃ i, (J ∩ range (fun m : M => (φ (m, q i) : E3))).Nontrivial) :
    ∃ (i : ι) (B : Set E3) (γ : ℝ → E3), IsPLHomeomorphOn γ (Icc 0 1) B ∧ B ⊆ J ∧
      ({γ 0, γ 1} : Set E3) ⊆ range (fun m : M => (φ (m, q i) : E3)) ∧
      B ∩ (⋃ k, range (fun m : M => (φ (m, q k) : E3))) = {γ 0, γ 1} := by
  obtain ⟨eJ⟩ := nonempty_homeomorph_loopCircle_of_isPLSphere_one hJ
  obtain ⟨eQ⟩ := nonempty_homeomorph_loopCircle_of_isPLSphere_one hQ
  let π : C(J, Q) := ContinuousMap.snd.comp ((φ.symm : C(X, M × Q)).comp
    ⟨inclusion hJX, continuous_inclusion hJX⟩)
  let ρ : C(loopCircle, loopCircle) :=
    (eQ.symm : C(Q, loopCircle)).comp (π.comp (eJ : C(loopCircle, J)))
  have hρonto : Function.Surjective (FundamentalGroup.map ρ 0) :=
    surjective_fundamentalGroup_circle_conjugate eJ eQ π honto
  obtain ⟨F, hlift, hperiod⟩ := exists_primitive_real_lift ρ hρonto
  have hproj (t : ℝ) : eQ (F t : loopCircle) = π (eJ (t : loopCircle)) := by
    rw [hlift]
    exact eQ.apply_symm_apply _
  have huX : IsPLHomeomorphInto 3 u X :=
    (hu.isPLOn.mono_of_isPolyhedron hX hXP).isPLHomeomorphInto_of_isCompact
      hX.isCompact (hu.injOn.mono hXP)
  have huJpl := hu.isPLOn.mono_of_isPolyhedron hJ.isPolyhedron (hJX.trans hXP)
  have huJ : IsPLHomeomorphInto 3 u J :=
    huJpl.isPLHomeomorphInto_of_isCompact hJ.isPolyhedron.isCompact
      (hu.injOn.mono (hJX.trans hXP))
  let v := huX.compactModelHomeomorph hX.isCompact
  let w := huJ.compactModelHomeomorph hJ.isPolyhedron.isCompact
  let p : ℝ → u '' J := fun t => w (eJ (t : loopCircle))
  let ψ : (u '' X) → Q := fun y => (φ.symm (v.symm y)).2
  have hp : IsLocalHomeomorph p := w.isLocalHomeomorph.comp
    (eJ.isLocalHomeomorph.comp (AddCircle.isLocalHomeomorph_coe (1 : ℝ)))
  have hψ : Continuous ψ := continuous_snd.comp (φ.symm.continuous.comp v.symm.continuous)
  have hψopen : IsOpenMap ψ := isOpenMap_snd.comp
    (φ.symm.isOpenMap.comp v.symm.isOpenMap)
  have hactualproj (t : ℝ) :
      ψ ⟨p t, (image_mono hJX) (p t).property⟩ = eQ (F t : loopCircle) := by
    change (φ.symm (v.symm
      (v ⟨eJ (t : loopCircle), hJX (eJ (t : loopCircle)).property⟩))).2 = _
    rw [v.symm_apply_apply]
    exact (hproj t).symm
  have hno : ∀ t i, eQ (F t : loopCircle) = q i → ¬ IsLocalExtr F t := by
    intro t i ht
    have hpoint : (eJ (t : loopCircle) : E3) ∈
        range (fun m : M => (φ (m, q i) : E3)) :=
      (product_fiber_mem_iff φ (q i) _).mpr ((hproj t).symm.trans ht)
    obtain ⟨c, hpc, hc⟩ := hcross i (p t)
      ⟨(p t).property, mem_image_of_mem u hpoint⟩
    apply HasPLCurveCrossingOnAt.not_isLocalExtr_lift_in_chart c hpc hc (image_mono hJX)
      ψ hψ hψopen hp (fun r : ℝ => eQ (r : loopCircle))
      (eQ.isLocalHomeomorph.comp (AddCircle.isLocalHomeomorph_coe (1 : ℝ)))
      F F.continuous hactualproj
    intro y
    rw [ht]
    constructor
    · intro hy
      let m := (φ.symm (v.symm y)).1
      have hφ : φ (m, q i) = v.symm y := by
        rw [← hy]
        exact φ.apply_symm_apply _
      refine ⟨(φ (m, q i) : E3), ⟨m, rfl⟩, ?_⟩
      exact congrArg Subtype.val ((congrArg v hφ).trans (v.apply_symm_apply y))
    · rintro ⟨z, ⟨m, hm⟩, hzy⟩
      have hv : v (φ (m, q i)) = y := Subtype.ext ((congrArg u hm).trans hzy)
      have hcoord := congrArg (fun z : u '' X => (φ.symm (v.symm z)).2) hv
      simpa only [v.symm_apply_apply, φ.symm_apply_apply] using hcoord.symm
  exact exists_returning_arc_of_periodic_longitude_lift hJ φ hJX q eJ eQ F hproj
    hperiod hno hmore

end DifferentialGeometry.Topology.PiecewiseLinear
