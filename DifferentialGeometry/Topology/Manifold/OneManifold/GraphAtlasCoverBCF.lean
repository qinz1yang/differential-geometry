import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Topology.Instances.Real.Lemmas
import DifferentialGeometry.Topology.Maps.RelativeInteriorRemoval

set_option autoImplicit false

open Set Function Filter Topology
open scoped ContDiff

namespace DifferentialGeometry.Topology

structure GraphAtlas1_BCF {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] (ι : Type*)
    (Bs : Set H) where
  coord : ι → H →L[ℝ] ℝ
  param : ι → ℝ → H
  dom : ι → Set ℝ
  isOpen_dom : ∀ j, IsOpen (dom j)
  param_smooth : ∀ j, ContDiffOn ℝ ∞ (param j) (dom j)
  coord_param : ∀ j, ∀ b ∈ dom j, coord j (param j b) = b
  piece_relOpen : ∀ j, ∃ V : Set H, IsOpen V ∧ V ∩ Bs = param j '' dom j
  cover : Bs = ⋃ j, param j '' dom j

namespace GraphAtlas1_BCF

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] {ι : Type*} {Bs : Set H}
  (At : GraphAtlas1_BCF ι Bs)

theorem param_mem_BCF {j : ι} {b : ℝ} (hb : b ∈ At.dom j) : At.param j b ∈ Bs :=
  (Set.ext_iff.mp At.cover _).mpr (mem_iUnion.mpr ⟨j, b, hb, rfl⟩)

theorem continuousOn_param_BCF (j : ι) : ContinuousOn (At.param j) (At.dom j) :=
  (At.param_smooth j).continuousOn

theorem image_relOpen_BCF {j : ι} {O : Set ℝ} (hO : IsOpen O) (hOD : O ⊆ At.dom j) :
    ∃ V : Set H, IsOpen V ∧ V ∩ Bs = At.param j '' O := by
  obtain ⟨V, hV, hVB⟩ := At.piece_relOpen j
  refine ⟨V ∩ At.coord j ⁻¹' O, hV.inter (hO.preimage (At.coord j).continuous), ?_⟩
  ext y
  constructor
  · rintro ⟨⟨hyV, hyO⟩, hyB⟩
    obtain ⟨b, hb, rfl⟩ : y ∈ At.param j '' At.dom j := hVB ▸ ⟨hyV, hyB⟩
    have hcb : At.coord j (At.param j b) = b := At.coord_param j b hb
    exact ⟨b, hcb ▸ hyO, rfl⟩
  · rintro ⟨b, hbO, rfl⟩
    have hmem : At.param j b ∈ V ∩ Bs := hVB ▸ mem_image_of_mem _ (hOD hbO)
    refine ⟨⟨hmem.1, ?_⟩, hmem.2⟩
    change At.coord j (At.param j b) ∈ O
    rw [At.coord_param j b (hOD hbO)]
    exact hbO

theorem image_Ioo_subset_relInterior_BCF {j : ι} {a b : ℝ} (hab : Icc a b ⊆ At.dom j)
    {Z : Set H} (hZ : At.param j '' Icc a b ⊆ Z) :
    At.param j '' Ioo a b ⊆ Subtype.val '' interior (Subtype.val ⁻¹' Z : Set Bs) := by
  obtain ⟨V, hV, hVB⟩ := At.image_relOpen_BCF isOpen_Ioo (Ioo_subset_Icc_self.trans hab)
  intro y hy
  have hyVB : y ∈ V ∩ Bs := hVB ▸ hy
  refine mem_image_interior_preimage_val_iff.mpr ⟨hyVB.2, V, hV, hyVB.1, fun z hz => ?_⟩
  obtain ⟨t, ht, rfl⟩ : z ∈ At.param j '' Ioo a b := hVB ▸ hz
  exact hZ ⟨t, Ioo_subset_Icc_self ht, rfl⟩

theorem isCompact_image_Icc_BCF {j : ι} {a b : ℝ} (hab : Icc a b ⊆ At.dom j) :
    IsCompact (At.param j '' Icc a b) :=
  isCompact_Icc.image_of_continuousOn ((At.continuousOn_param_BCF j).mono hab)

theorem endpoints_mem_closure_BCF {j : ι} {a b : ℝ} (hlt : a < b) (hab : Icc a b ⊆ At.dom j) :
    At.param j a ∈ closure (At.param j '' Ioo a b) ∧
      At.param j b ∈ closure (At.param j '' Ioo a b) := by
  have hcl : closure (Ioo a b) = Icc a b := closure_Ioo hlt.ne
  have hcont : ContinuousOn (At.param j) (closure (Ioo a b)) :=
    hcl ▸ (At.continuousOn_param_BCF j).mono hab
  have himg := hcont.image_closure
  rw [hcl] at himg
  exact ⟨himg ⟨a, left_mem_Icc.mpr hlt.le, rfl⟩, himg ⟨b, right_mem_Icc.mpr hlt.le, rfl⟩⟩

theorem exists_interval_cover_BCF {Kset Fset : Set H} (hK : IsCompact Kset) (hKB : Kset ⊆ Bs)
    (hF : Fset.Finite) :
    ∃ (n : ℕ) (c : Fin n → ι) (a b : Fin n → ℝ),
      (∀ r, a r < b r ∧ Icc (a r) (b r) ⊆ At.dom (c r) ∧ At.param (c r) (a r) ∉ Fset ∧
        At.param (c r) (b r) ∉ Fset) ∧
      Kset ⊆ ⋃ r, At.param (c r) '' Ioo (a r) (b r) := by
  have hloc : ∀ y : Kset, ∃ q : ι × ℝ × ℝ, (q.2.1 < q.2.2 ∧ Icc q.2.1 q.2.2 ⊆ At.dom q.1 ∧
      At.param q.1 q.2.1 ∉ Fset ∧ At.param q.1 q.2.2 ∉ Fset) ∧
      (y : H) ∈ At.param q.1 '' Ioo q.2.1 q.2.2 := by
    rintro ⟨y, hy⟩
    obtain ⟨j, b₀, hb₀, rfl⟩ : ∃ j, ∃ b₀ ∈ At.dom j, At.param j b₀ = y := by
      have h1 : y ∈ ⋃ j, At.param j '' At.dom j := (Set.ext_iff.mp At.cover y).mp (hKB hy)
      obtain ⟨j, hj⟩ := mem_iUnion.mp h1
      exact ⟨j, hj⟩
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp (At.isOpen_dom j) b₀ hb₀
    have hFc : (At.coord j '' Fset).Finite := hF.image _
    obtain ⟨a, ⟨ha1, ha2⟩, haF⟩ :=
      ((Set.Ioo_infinite (by linarith : b₀ - ε / 2 < b₀)).sdiff hFc).nonempty
    obtain ⟨b, ⟨hb1, hb2⟩, hbF⟩ :=
      ((Set.Ioo_infinite (by linarith : b₀ < b₀ + ε / 2)).sdiff hFc).nonempty
    have hsub : Icc a b ⊆ At.dom j := fun t ht => hball (by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [ht.1, ht.2])
    refine ⟨(j, a, b), ⟨by simp only; linarith, hsub, fun hmem => haF ?_, fun hmem => hbF ?_⟩,
      b₀, ⟨ha2, hb1⟩, rfl⟩
    · exact ⟨_, hmem, At.coord_param j a (hsub (left_mem_Icc.mpr (by linarith)))⟩
    · exact ⟨_, hmem, At.coord_param j b (hsub (right_mem_Icc.mpr (by linarith)))⟩
  choose q hq hyq using hloc
  have hopen : ∀ y : Kset, ∃ V : Set H, IsOpen V ∧
      V ∩ Bs = At.param (q y).1 '' Ioo (q y).2.1 (q y).2.2 :=
    fun y => At.image_relOpen_BCF isOpen_Ioo (Ioo_subset_Icc_self.trans (hq y).2.1)
  choose V hV hVB using hopen
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover (fun y : Kset => V y) (fun y => hV y)
    (fun y hy => mem_iUnion.mpr ⟨⟨y, hy⟩, ((hVB ⟨y, hy⟩).symm ▸ hyq ⟨y, hy⟩ : y ∈ _ ∩ Bs).1⟩)
  classical
  let e := t.equivFin
  refine ⟨t.card, fun r => (q (e.symm r).1).1, fun r => (q (e.symm r).1).2.1,
    fun r => (q (e.symm r).1).2.2, fun r => hq _, fun y hy => ?_⟩
  obtain ⟨z, hzt, hyz⟩ := mem_iUnion₂.mp (ht hy)
  refine mem_iUnion.mpr ⟨e ⟨z, hzt⟩, ?_⟩
  simp only [Equiv.symm_apply_apply]
  exact hVB z ▸ ⟨hyz, hKB hy⟩

theorem cover_union_spec_BCF {n : ℕ} {c : Fin n → ι} {a b : Fin n → ℝ}
    (hab : ∀ r, a r < b r ∧ Icc (a r) (b r) ⊆ At.dom (c r))
    {Kset Dset : Set H} (hKcov : Kset ⊆ ⋃ r, At.param (c r) '' Ioo (a r) (b r))
    (hDreg : Dset ⊆ closure (Subtype.val '' interior (Subtype.val ⁻¹' Dset : Set Bs)))
    (hKfront : Dset \ Subtype.val '' interior (Subtype.val ⁻¹' Dset : Set Bs) ⊆ Kset) :
    IsCompact (⋃ r, At.param (c r) '' Icc (a r) (b r)) ∧
      (⋃ r, At.param (c r) '' Icc (a r) (b r)) ⊆ Bs ∧
      Kset ⊆ Subtype.val '' interior
        (Subtype.val ⁻¹' (⋃ r, At.param (c r) '' Icc (a r) (b r)) : Set Bs) ∧
      (⋃ r, At.param (c r) '' Icc (a r) (b r)) ∩ Dset ⊆ closure (Subtype.val '' interior
        (Subtype.val ⁻¹' ((⋃ r, At.param (c r) '' Icc (a r) (b r)) ∩ Dset) : Set Bs)) := by
  set K' := ⋃ r, At.param (c r) '' Icc (a r) (b r) with hK'
  have hrel : ∀ r, ∃ V : Set H, IsOpen V ∧ V ∩ Bs = At.param (c r) '' Ioo (a r) (b r) :=
    fun r => At.image_relOpen_BCF isOpen_Ioo (Ioo_subset_Icc_self.trans (hab r).2)
  choose V hV hVB using hrel
  have hVK : ∀ r, V r ∩ Bs ⊆ K' := fun r z hz => by
    rw [hVB r] at hz
    obtain ⟨t, ht, rfl⟩ := hz
    exact mem_iUnion.mpr ⟨r, t, Ioo_subset_Icc_self ht, rfl⟩
  have hkey : ∀ r z, z ∈ V r → z ∈ Subtype.val '' interior (Subtype.val ⁻¹' Dset : Set Bs) →
      z ∈ Subtype.val '' interior (Subtype.val ⁻¹' (K' ∩ Dset) : Set Bs) := by
    intro r z hzV hzD
    obtain ⟨hzB, O, hO, hzO, hOD⟩ := mem_image_interior_preimage_val_iff.mp hzD
    exact mem_image_interior_preimage_val_iff.mpr ⟨hzB, V r ∩ O, (hV r).inter hO, ⟨hzV, hzO⟩,
      fun w hw => ⟨hVK r ⟨hw.1.1, hw.2⟩, hOD ⟨hw.1.2, hw.2⟩⟩⟩
  refine ⟨isCompact_iUnion fun r => At.isCompact_image_Icc_BCF (hab r).2, ?_, ?_, ?_⟩
  · refine iUnion_subset fun r => ?_
    rintro _ ⟨t, ht, rfl⟩
    exact At.param_mem_BCF ((hab r).2 ht)
  · intro y hy
    obtain ⟨r, hr⟩ := mem_iUnion.mp (hKcov hy)
    exact At.image_Ioo_subset_relInterior_BCF (hab r).2
      (subset_iUnion (fun r => At.param (c r) '' Icc (a r) (b r)) r) hr
  · rintro y ⟨hyK, hyD⟩
    rw [_root_.mem_closure_iff]
    intro N hN hyN
    by_cases hyU : ∃ r, y ∈ At.param (c r) '' Ioo (a r) (b r)
    ·
      obtain ⟨r, hr⟩ := hyU
      have hyV : y ∈ V r := ((hVB r).symm ▸ hr : y ∈ V r ∩ Bs).1
      obtain ⟨z, ⟨hzN, hzV⟩, hzD⟩ :=
        _root_.mem_closure_iff.mp (hDreg hyD) (N ∩ V r) (hN.inter (hV r)) ⟨hyN, hyV⟩
      exact ⟨z, hzN, hkey r z hzV hzD⟩
    ·
      have hyKs : y ∉ Kset := fun h => hyU (mem_iUnion.mp (hKcov h))
      have hyD' : y ∈ Subtype.val '' interior (Subtype.val ⁻¹' Dset : Set Bs) := by
        by_contra h
        exact hyKs (hKfront ⟨hyD, h⟩)
      obtain ⟨-, O, hO, hyO, hOD⟩ := mem_image_interior_preimage_val_iff.mp hyD'
      obtain ⟨r, t, ht, rfl⟩ := mem_iUnion.mp hyK
      have hend : t = a r ∨ t = b r := by
        by_contra h
        have h1 : t ≠ a r := fun e => h (Or.inl e)
        have h2 : t ≠ b r := fun e => h (Or.inr e)
        exact hyU ⟨r, t, ⟨lt_of_le_of_ne ht.1 (Ne.symm h1), lt_of_le_of_ne ht.2 h2⟩, rfl⟩
      have hcl : At.param (c r) t ∈ closure (At.param (c r) '' Ioo (a r) (b r)) := by
        rcases hend with rfl | rfl
        · exact (At.endpoints_mem_closure_BCF (hab r).1 (hab r).2).1
        · exact (At.endpoints_mem_closure_BCF (hab r).1 (hab r).2).2
      obtain ⟨z, ⟨hzN, hzO⟩, hzI⟩ :=
        _root_.mem_closure_iff.mp hcl (N ∩ O) (hN.inter hO) ⟨hyN, hyO⟩
      have hzVB : z ∈ V r ∩ Bs := (hVB r).symm ▸ hzI
      exact ⟨z, hzN, hkey r z hzVB.1
        (mem_image_interior_preimage_val_iff.mpr ⟨hzVB.2, O, hO, hzO, hOD⟩)⟩

theorem exists_cover_union_BCF {Kset Fset Dset : Set H} (hK : IsCompact Kset) (hKB : Kset ⊆ Bs)
    (hF : Fset.Finite)
    (hDreg : Dset ⊆ closure (Subtype.val '' interior (Subtype.val ⁻¹' Dset : Set Bs)))
    (hKfront : Dset \ Subtype.val '' interior (Subtype.val ⁻¹' Dset : Set Bs) ⊆ Kset) :
    ∃ (n : ℕ) (c : Fin n → ι) (a b : Fin n → ℝ),
      (∀ r, a r < b r ∧ Icc (a r) (b r) ⊆ At.dom (c r) ∧ At.param (c r) (a r) ∉ Fset ∧
        At.param (c r) (b r) ∉ Fset) ∧
      IsCompact (⋃ r, At.param (c r) '' Icc (a r) (b r)) ∧
      (⋃ r, At.param (c r) '' Icc (a r) (b r)) ⊆ Bs ∧
      Kset ⊆ Subtype.val '' interior
        (Subtype.val ⁻¹' (⋃ r, At.param (c r) '' Icc (a r) (b r)) : Set Bs) ∧
      (⋃ r, At.param (c r) '' Icc (a r) (b r)) ∩ Dset ⊆ closure (Subtype.val '' interior
        (Subtype.val ⁻¹' ((⋃ r, At.param (c r) '' Icc (a r) (b r)) ∩ Dset) : Set Bs)) := by
  obtain ⟨n, c, a, b, hab, hcov⟩ := At.exists_interval_cover_BCF hK hKB hF
  exact ⟨n, c, a, b, hab,
    At.cover_union_spec_BCF (fun r => ⟨(hab r).1, (hab r).2.1⟩) hcov hDreg hKfront⟩

end GraphAtlas1_BCF

def lineGraphAtlas_BCF : GraphAtlas1_BCF Unit (univ : Set ℝ) where
  coord := fun _ => ContinuousLinearMap.id ℝ ℝ
  param := fun _ => id
  dom := fun _ => univ
  isOpen_dom := fun _ => isOpen_univ
  param_smooth := fun _ => contDiffOn_id
  coord_param := fun _ _ _ => rfl
  piece_relOpen := fun _ => ⟨univ, isOpen_univ, by simp⟩
  cover := by simp [iUnion_const]

end DifferentialGeometry.Topology
