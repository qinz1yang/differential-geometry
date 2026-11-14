module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.CutPresentationRecon
import all Mathlib.Geometry.Manifold.LocalDiffeomorph

@[expose] public section

open DifferentialGeometry.Analysis.Calculus

set_option autoImplicit false
noncomputable section
open Set Function Manifold DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry DifferentialGeometry.Topology
  DifferentialGeometry.Topology.Manifold
open scoped Manifold ContDiff
universe u
namespace DifferentialGeometry.RicciFlow.LongTime

variable {M : ConnectedClosedOrientedManifold.{u} 3} (F : CollaredTorusFamily M.Carrier)

def zeroSet : Set M.Carrier := ⋃ i, F.collar i '' (univ ×ˢ {0})

theorem isClosed_zeroSet : IsClosed (zeroSet F) := by
  refine isClosed_iUnion_of_finite fun i => ?_
  have hc : IsCompact (univ ×ˢ ({0} : Set ℝ) : Set (Torus × ℝ)) :=
    isCompact_univ.prod isCompact_singleton
  refine (hc.image_of_continuousOn ?_).isClosed
  refine (F.collar i).toOpenPartialHomeomorph.continuousOn.mono ?_
  change _ ⊆ (F.collar i).source
  rw [F.source_eq]
  rintro ⟨t, s⟩ ⟨-, hs⟩
  have : s = 0 := hs
  subst this
  exact ⟨by norm_num, by norm_num⟩

def interiorImage : TopologicalSpace.Opens M.Carrier :=
  ⟨(zeroSet F)ᶜ, (isClosed_zeroSet F).isOpen_compl⟩

theorem mem_cutCarrier_interior_iff (x : (cutCarrier F).Carrier) :
    x ∈ (cutCarrier F).interior ↔
      ∀ i, (∀ t, x.1 ≠ F.collar i (t, 1/2)) ∧ (∀ t, x.1 ≠ F.collar i (t, -1/2)) := by
  have h1 : x ∈ (cutCarrier F).interior ↔ x ∉ (cutCarrier F).model.boundary
      (cutCarrier F).Carrier := by
    have h2 : x ∈ (cutCarrier F).interior ↔
        x ∈ (cutCarrier F).model.interior (cutCarrier F).Carrier := Iff.rfl
    rw [h2]
    constructor
    · intro h hb
      exact (cutCarrier F).model.disjoint_interior_boundary.le_bot ⟨h, hb⟩
    · intro h
      rcases (cutCarrier F).model.isInteriorPoint_or_isBoundaryPoint x with h' | h'
      · exact h'
      · exact absurd h' h
  rw [h1, cutIncl_boundary_iff_exists_collar_eq]
  push Not
  exact Iff.rfl

theorem sideTorus_not_interior_left (i : Fin F.count) (t : Torus) :
    sideTorus F i neg_one_eq_one_or_eq_neg_one t ∉ (cutCarrier F).interior := by
  intro h
  exact (((mem_cutCarrier_interior_iff F (sideTorus F i neg_one_eq_one_or_eq_neg_one t)).mp h) i).2 t
    (sideTorus_val_left F i t)

theorem sideTorus_not_interior_right (i : Fin F.count) (t : Torus) :
    sideTorus F i one_eq_one_or_eq_neg_one t ∉ (cutCarrier F).interior := by
  intro h
  exact (((mem_cutCarrier_interior_iff F (sideTorus F i one_eq_one_or_eq_neg_one t)).mp h) i).1 t
    (sideTorus_val_right F i t)

theorem rmapK_interior_mem {x : (cutCarrier F).Carrier}
    (hx : x ∈ (cutCarrier F).interior) : rmapK F x ∈ interiorImage F := by
  have hxi := (mem_cutCarrier_interior_iff F x).mp hx
  intro hz
  obtain ⟨i, ⟨t, s⟩, ⟨-, hs⟩, hit⟩ := mem_iUnion.mp hz
  have hs0 : s = 0 := hs
  subst hs0
  replace hit : F.collar i (t, 0) = rmapK F x := hit
  replace hit := hit.symm
  by_cases hxt : ∃ j, x.1 ∈ (F.collar j).target
  · obtain ⟨j, hj⟩ := hxt
    have hq : (F.collar j).symm x.1 ∈ signedCollarSource := by
      have := (F.collar j).map_target hj; rwa [F.source_eq] at this
    have hxq : x.1 = F.collar j ((F.collar j).symm x.1) := ((F.collar j).right_inv hj).symm
    have hge := half_le_abs_of_mem_cut F j hq hxq
    have hR := rmap_collar (x := x) j hq hxq
    have hmemj : F.collar j (((F.collar j).symm x.1).1, rhoHat ((F.collar j).symm x.1).2)
        ∈ (F.collar j).target := by
      have := rhoHat_mem_Ioo hge (abs_lt.mpr ⟨hq.1, hq.2⟩)
      exact collar_mem_target j (q := (((F.collar j).symm x.1).1, rhoHat ((F.collar j).symm x.1).2))
        ⟨this.1, this.2⟩
    have hmemi : F.collar i (t, 0) ∈ (F.collar i).target :=
      collar_mem_target i (q := (t, 0)) ⟨by norm_num, by norm_num⟩
    have hij : j = i := by
      by_contra hne
      have h1 : rmapK F x ∈ (F.collar j).target := by
        change rmap x ∈ _; rw [hR]; exact hmemj
      have h2 : rmapK F x ∈ (F.collar i).target := by rw [hit]; exact hmemi
      exact (Set.disjoint_left.mp (F.disjoint hne)) h1 h2
    subst hij
    have hs1 := rhoHat_mem_Ioo hge (abs_lt.mpr ⟨hq.1, hq.2⟩)
    have hinj := (F.collar j).toOpenPartialHomeomorph.injOn
      (by change _ ∈ (F.collar j).source; rw [F.source_eq]; exact ⟨hs1.1, hs1.2⟩)
      (by change _ ∈ (F.collar j).source; rw [F.source_eq]; exact ⟨by norm_num, by norm_num⟩)
      (show F.collar j (((F.collar j).symm x.1).1, rhoHat ((F.collar j).symm x.1).2) =
        F.collar j (t, 0) from by rw [← hR]; exact hit)
    have e2 : rhoHat ((F.collar j).symm x.1).2 = 0 := (Prod.ext_iff.mp hinj).2
    have e3 : rhoHat (1/2) = 0 := by rw [rhoHat_of_nonneg (by norm_num), rho_half]
    have key : ∀ s : ℝ, ((F.collar j).symm x.1).2 = s →
        x.1 = F.collar j (((F.collar j).symm x.1).1, s) := fun s hs =>
      hxq.trans (congrArg (⇑(F.collar j)) (Prod.ext rfl hs))
    rcases rhoHat_inj hge (s' := 1/2) (by rw [abs_of_pos (by norm_num)]) (e2.trans e3.symm)
      with h3 | ⟨h3, -⟩ | ⟨h3, -⟩
    · exact (hxi j).1 _ (key _ h3)
    · exact (hxi j).1 _ (key _ h3)
    · exact (hxi j).2 _ (key _ h3)
  · push Not at hxt
    have hR : rmapK F x = x.1 := rmap_of_not_mem hxt
    have : x.1 ∈ tubeOpen F i := by
      rw [← hR, hit]
      exact ⟨(t, 0), ⟨trivial, by norm_num, by norm_num⟩, rfl⟩
    exact (mem_compl_iff _ _).mp x.2 (mem_iUnion.mpr ⟨i, this⟩)

def interiorFun (x : (cutCarrier F).interior) : interiorImage F :=
  ⟨rmapK F x.1, rmapK_interior_mem F x.2⟩

theorem interiorFun_injective : Injective (interiorFun F) := by
  intro a b h
  have h' : rmapK F a.1 = rmapK F b.1 := congrArg Subtype.val h
  rcases rmapK_cases F h' with h1 | ⟨i, t, h1, -⟩ | ⟨i, t, -, h1⟩
  · exact Subtype.ext h1
  · exact absurd (h1 ▸ a.2) (sideTorus_not_interior_left F i t)
  · exact absurd (h1 ▸ b.2) (sideTorus_not_interior_left F i t)

theorem interiorFun_surjective : Surjective (interiorFun F) := by
  rintro ⟨y, hy⟩
  obtain ⟨x, hx⟩ := rmapK_surjective F y
  have hxi : x ∈ (cutCarrier F).interior := by
    by_contra hni
    have hb : x ∈ (cutCarrier F).model.boundary (cutCarrier F).Carrier := by
      by_contra hnb
      apply hni
      exact (mem_cutCarrier_interior_iff F x).mpr (fun i => ⟨fun t ht => hnb ((cutIncl_boundary_iff_exists_collar_eq F x).mpr
          ⟨i, Or.inl ⟨t, ht⟩⟩), fun t ht => hnb ((cutIncl_boundary_iff_exists_collar_eq F x).mpr
          ⟨i, Or.inr ⟨t, ht⟩⟩)⟩)
    obtain ⟨i, ⟨t, ht⟩ | ⟨t, ht⟩⟩ := (cutIncl_boundary_iff_exists_collar_eq F x).mp hb
    · have hxe : x = sideTorus F i one_eq_one_or_eq_neg_one t := Subtype.ext (by rw [ht, sideTorus_val_right])
      apply hy
      refine mem_iUnion.mpr ⟨i, (t, 0), ⟨trivial, rfl⟩, ?_⟩
      rw [← hx, hxe]
      exact (rmapK_sideTorus_right F i t).symm
    · have hxe : x = sideTorus F i neg_one_eq_one_or_eq_neg_one t := Subtype.ext (by rw [ht, sideTorus_val_left])
      apply hy
      refine mem_iUnion.mpr ⟨i, (t, 0), ⟨trivial, rfl⟩, ?_⟩
      rw [← hx, hxe]
      exact (rmapK_sideTorus_left F i t).symm
  exact ⟨⟨x, hxi⟩, Subtype.ext hx⟩

def interiorEquiv : (cutCarrier F).interior ≃ interiorImage F :=
  Equiv.ofBijective (interiorFun F) ⟨interiorFun_injective F, interiorFun_surjective F⟩

theorem interiorEquiv_symm_val (z : interiorImage F) (w : (cutCarrier F).Carrier)
    (hw : w ∈ (cutCarrier F).interior) (h : rmapK F w = z.1) :
    ((interiorEquiv F).symm z).1 = w := by
  have : interiorEquiv F ⟨w, hw⟩ = z := Subtype.ext h
  have h2 : (interiorEquiv F).symm z = ⟨w, hw⟩ := (Equiv.symm_apply_eq _).mpr this.symm
  rw [h2]

theorem tubeOpen_subset_slab (i : Fin F.count) : tubeOpen F i ⊆ slab F i :=
  image_mono (prod_mono subset_rfl (fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩))

def kpt {y : M.Carrier} (hy : y ∈ cutSet F) : (cutCarrier F).Carrier := ⟨y, hy⟩

theorem interior_of_not_boundary_param (i : Fin F.count) {q : Torus × ℝ}
    (hq : q ∈ signedCollarSource) (hne : q.2 ≠ 1 / 2 ∧ q.2 ≠ -1 / 2)
    (hK : F.collar i q ∈ cutSet F) :
    kpt F hK ∈ (cutCarrier F).interior := by
  rw [mem_cutCarrier_interior_iff]
  intro j
  have hj : ∀ (t : Torus) (s : ℝ), (s = 1/2 ∨ s = -1/2) → F.collar i q = F.collar j (t, s) → False := by
    intro t s hs he
    have hts : (t, s) ∈ signedCollarSource := by
      rcases hs with rfl | rfl <;> exact ⟨by norm_num, by norm_num⟩
    have hij : i = j := by
      by_contra hne'
      exact (Set.disjoint_left.mp (F.disjoint hne')) (collar_mem_target i hq)
        (he ▸ collar_mem_target j hts)
    subst hij
    have := (F.collar i).toOpenPartialHomeomorph.injOn
      (by change _ ∈ (F.collar i).source; rw [F.source_eq]; exact hq)
      (by change _ ∈ (F.collar i).source; rw [F.source_eq]; exact hts) he
    have h2 : q.2 = s := (Prod.ext_iff.mp this).2
    rcases hs with rfl | rfl
    · exact hne.1 h2
    · exact hne.2 h2
  exact ⟨fun t ht => hj t (1/2) (Or.inl rfl) ht, fun t ht => hj t (-1/2) (Or.inr rfl) ht⟩

theorem gPlus_symm_apply (i : Fin F.count) {q : Torus × ℝ} (hq : q ∈ signedCollarSource) :
    (gPlus F i).symm (F.collar i q) = F.collar i (q.1, Analysis.Calculus.collarStretch q.2) := by
  change F.collar i (phiPlus.symm ((F.collar i).symm (F.collar i q))) = _
  rw [collar_symm_apply i hq]; rfl

theorem gMinus_symm_apply (i : Fin F.count) {q : Torus × ℝ} (hq : q ∈ signedCollarSource) :
    (gMinus F i).symm (F.collar i q) = F.collar i (q.1, -Analysis.Calculus.collarStretch (-q.2)) := by
  change F.collar i (phiMinus.symm ((F.collar i).symm (F.collar i q))) = _
  rw [collar_symm_apply i hq]; rfl

theorem contMDiff_interiorSymm_val :
    ContMDiff (𝓡 3) (𝓡 3) ∞
      (fun z : interiorImage F => (((interiorEquiv F).symm z).1).1) := by
  refine contMDiff_of_locally_contMDiffOn fun z => ?_
  by_cases hs : ∃ i, z.1 ∈ slab F i
  · obtain ⟨i, q, ⟨-, hq1, hq2⟩, hzq⟩ := hs
    have hqs : q ∈ signedCollarSource := ⟨by linarith [hq1], by linarith [hq2]⟩
    have hq0 : q.2 ≠ 0 := by
      intro h0
      apply z.2
      exact mem_iUnion.mpr ⟨i, q, ⟨trivial, h0⟩, hzq⟩
    rcases lt_or_gt_of_ne hq0 with hneg | hpos
    · refine ⟨Subtype.val ⁻¹' (F.collar i '' (univ ×ˢ Ioo (-1 : ℝ) 0)),
        (isOpen_collarImage i le_rfl (by norm_num)).preimage continuous_subtype_val,
        ⟨q, ⟨trivial, hqs.1, hneg⟩, hzq⟩, ?_⟩
      have hG := (gMinus F i).symm.contMDiffOn
      refine (hG.comp contMDiff_subtype_val.contMDiffOn ?_).congr ?_
      · rintro y ⟨q', ⟨-, h1, h2⟩, hyq⟩
        change y.1 ∈ (gMinus F i).target
        rw [gMinus_target]
        exact ⟨q', ⟨trivial, h1, by linarith⟩, hyq⟩
      · rintro y ⟨q', ⟨-, h1, h2⟩, hyq⟩
        have hq' : q' ∈ signedCollarSource := ⟨h1, by linarith⟩
        have hp : (q'.1, -Analysis.Calculus.collarStretch (-q'.2)) ∈ signedCollarSource :=
          ⟨by change -1 < -Analysis.Calculus.collarStretch (-q'.2); linarith [psi_lt_one (show -q'.2 < 1 by linarith)],
           by change -Analysis.Calculus.collarStretch (-q'.2) < 1; linarith [half_le_psi (show 0 ≤ -q'.2 by linarith)]⟩
        have hq3 := half_le_psi (show 0 ≤ -q'.2 by linarith)
        have hq4 := strictMono_psi (show 0 < -q'.2 by linarith)
        rw [psi_zero] at hq4
        have hK : F.collar i (q'.1, -Analysis.Calculus.collarStretch (-q'.2)) ∈ cutSet F :=
          collar_mem_cutSet i hp (by
            change 1/2 ≤ |-Analysis.Calculus.collarStretch (-q'.2)|
            rw [abs_neg, abs_of_nonneg (by linarith)]; exact hq3)
        have hint := interior_of_not_boundary_param F i hp
          ⟨by change -Analysis.Calculus.collarStretch (-q'.2) ≠ 1/2; intro h; linarith,
           by change -Analysis.Calculus.collarStretch (-q'.2) ≠ -1/2; intro h; linarith⟩ hK
        have hR : rmapK F (kpt F hK) = y.1 := by
          refine (rmap_collar (x := (⟨_, hK⟩ : ↥(cutSet F))) i hp rfl).trans ?_
          change F.collar i (q'.1, rhoHat (-Analysis.Calculus.collarStretch (-q'.2))) = _
          rw [rhoHat_of_neg (by linarith), neg_neg, rho_psi, neg_neg, ← hyq]
        have := interiorEquiv_symm_val F y (kpt F hK) hint hR
        change (((interiorEquiv F).symm y).1).1 = _
        rw [this]
        change F.collar i (q'.1, -Analysis.Calculus.collarStretch (-q'.2)) = (gMinus F i).symm y.1
        rw [← hyq, gMinus_symm_apply F i hq']
    · refine ⟨Subtype.val ⁻¹' (F.collar i '' (univ ×ˢ Ioo (0 : ℝ) 1)),
        (isOpen_collarImage i (by norm_num) le_rfl).preimage continuous_subtype_val,
        ⟨q, ⟨trivial, hpos, hqs.2⟩, hzq⟩, ?_⟩
      have hG := (gPlus F i).symm.contMDiffOn
      refine (hG.comp contMDiff_subtype_val.contMDiffOn ?_).congr ?_
      · rintro y ⟨q', ⟨-, h1, h2⟩, hyq⟩
        change y.1 ∈ (gPlus F i).target
        rw [gPlus_target]
        exact ⟨q', ⟨trivial, by linarith, h2⟩, hyq⟩
      · rintro y ⟨q', ⟨-, h1, h2⟩, hyq⟩
        have hq' : q' ∈ signedCollarSource := ⟨by linarith, h2⟩
        have hp : (q'.1, Analysis.Calculus.collarStretch q'.2) ∈ signedCollarSource :=
          ⟨by change -1 < Analysis.Calculus.collarStretch q'.2; linarith [half_le_psi h1.le],
           by change Analysis.Calculus.collarStretch q'.2 < 1; exact psi_lt_one h2⟩
        have hq3 := half_le_psi h1.le
        have hq4 := strictMono_psi h1
        rw [psi_zero] at hq4
        have hK : F.collar i (q'.1, Analysis.Calculus.collarStretch q'.2) ∈ cutSet F :=
          collar_mem_cutSet i hp (by
            change 1/2 ≤ |Analysis.Calculus.collarStretch q'.2|
            rw [abs_of_nonneg (by linarith)]; exact hq3)
        have hint := interior_of_not_boundary_param F i hp
          ⟨by change Analysis.Calculus.collarStretch q'.2 ≠ 1/2; intro h; linarith,
           by change Analysis.Calculus.collarStretch q'.2 ≠ -1/2; intro h; linarith⟩ hK
        have hR : rmapK F (kpt F hK) = y.1 := by
          refine (rmap_collar (x := (⟨_, hK⟩ : ↥(cutSet F))) i hp rfl).trans ?_
          change F.collar i (q'.1, rhoHat (Analysis.Calculus.collarStretch q'.2)) = _
          rw [rhoHat_of_nonneg (by linarith), rho_psi, ← hyq]
        have := interiorEquiv_symm_val F y (kpt F hK) hint hR
        change (((interiorEquiv F).symm y).1).1 = _
        rw [this]
        change F.collar i (q'.1, Analysis.Calculus.collarStretch q'.2) = (gPlus F i).symm y.1
        rw [← hyq, gPlus_symm_apply F i hq']
  · refine ⟨Subtype.val ⁻¹' (⋃ i, slab F i)ᶜ,
      (isClosed_iUnion_of_finite isClosed_slab).isOpen_compl.preimage continuous_subtype_val,
      fun h => hs (mem_iUnion.mp h), ?_⟩
    refine contMDiff_subtype_val.contMDiffOn.congr ?_
    intro y hy
    have hyK : y.1 ∈ cutSet F := by
      intro h
      obtain ⟨i, hi⟩ := mem_iUnion.mp h
      exact hy (mem_iUnion.mpr ⟨i, tubeOpen_subset_slab F i hi⟩)
    have hint : kpt F hyK ∈ (cutCarrier F).interior := by
      rw [mem_cutCarrier_interior_iff]
      intro i
      refine ⟨fun t ht => hy (mem_iUnion.mpr ⟨i, ⟨(t, 1/2), ⟨trivial, by norm_num, by norm_num⟩, ht.symm⟩⟩),
        fun t ht => hy (mem_iUnion.mpr ⟨i, ⟨(t, -1/2), ⟨trivial, by norm_num, by norm_num⟩, ht.symm⟩⟩)⟩
    have hR : rmapK F (kpt F hyK) = y.1 :=
      rmap_eq_val (x := kpt F hyK) (fun i h => hy (mem_iUnion.mpr ⟨i, h⟩))
    exact congrArg Subtype.val (interiorEquiv_symm_val F y (kpt F hyK) hint hR)

theorem contMDiff_interiorSymm :
    ContMDiff (𝓡 3) (cutCarrier F).model ∞ (interiorEquiv F).symm := by
  refine (ContMDiff.subtypeVal_comp_iff (I := 𝓡 3) (I' := (cutCarrier F).model)
    (cutCarrier F).interior (interiorEquiv F).symm).mp ?_
  let _ : ChartedSpace (EuclideanHalfSpace 3) ↥(cutSet F) := (cutAtlas F).toChartedSpace
  have h := (cutAtlas F).contMDiff_iff_subtype_val (J := 𝓡 3)
    (f := fun z : interiorImage F => (((interiorEquiv F).symm z).1 : ↥(cutSet F)))
  exact h.mpr (contMDiff_interiorSymm_val F)

def interiorDiffeomorph : (cutCarrier F).interior ≃ₘ⟮(cutCarrier F).model, 𝓡 3⟯
    interiorImage F where
  toEquiv := interiorEquiv F
  contMDiff_toFun :=
    (ContMDiff.subtypeVal_comp_iff (I := (cutCarrier F).model) (I' := 𝓡 3)
      (interiorImage F) (interiorEquiv F)).mp
      ((contMDiff_rmapK F).comp contMDiff_subtype_val)
  contMDiff_invFun := contMDiff_interiorSymm F

end DifferentialGeometry.RicciFlow.LongTime
