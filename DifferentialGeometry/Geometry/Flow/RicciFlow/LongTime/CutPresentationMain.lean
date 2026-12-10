module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.CutPresentationPairing
public import DifferentialGeometry.Analysis.Calculus.SmoothTransitionStretch
public import DifferentialGeometry.Topology.ThreeManifold.Geometrization.TorusGluingCollar
public import DifferentialGeometry.Topology.ThreeManifold.CompactCarrier.Components
import all Mathlib.Geometry.Manifold.LocalDiffeomorph

@[expose] public section

set_option autoImplicit false
noncomputable section
open DifferentialGeometry.Analysis.Calculus
open Set Function Manifold DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry DifferentialGeometry.Topology
  DifferentialGeometry.Topology.Manifold
open scoped Manifold ContDiff
universe u
namespace DifferentialGeometry.RicciFlow.LongTime

section Reconstruction
section RhoHat

theorem rhoHat_inj {s s' : ℝ} (hs : 1 / 2 ≤ |s|) (hs' : 1 / 2 ≤ |s'|)
    (h : rhoHat s = rhoHat s') : s = s' ∨ (s = 1/2 ∧ s' = -1/2) ∨ (s = -1/2 ∧ s' = 1/2) := by
  have hinj : ∀ a b : ℝ, collarStretchSymm a = collarStretchSymm b → a = b := fun a b hab =>
    strictMono_rho.injective hab
  rcases le_or_gt 0 s with h1 | h1 <;> rcases le_or_gt 0 s' with h2 | h2
  · rw [rhoHat_of_nonneg h1, rhoHat_of_nonneg h2] at h
    exact Or.inl (hinj _ _ h)
  · rw [rhoHat_of_nonneg h1, rhoHat_of_neg h2] at h
    have a1 : 1/2 ≤ s := by rwa [abs_of_nonneg h1] at hs
    have a2 : 1/2 ≤ -s' := by rw [abs_of_neg h2] at hs'; exact hs'
    have b1 := rho_nonneg a1
    have b2 := rho_nonneg a2
    have c1 : collarStretchSymm s = 0 := by linarith
    have c2 : collarStretchSymm (-s') = 0 := by linarith
    have d1 := hinj _ _ (c1.trans rho_half.symm)
    have d2 := hinj _ _ (c2.trans rho_half.symm)
    exact Or.inr (Or.inl ⟨d1, by linarith⟩)
  · rw [rhoHat_of_neg h1, rhoHat_of_nonneg h2] at h
    have a1 : 1/2 ≤ -s := by rw [abs_of_neg h1] at hs; exact hs
    have a2 : 1/2 ≤ s' := by rwa [abs_of_nonneg h2] at hs'
    have b1 := rho_nonneg a1
    have b2 := rho_nonneg a2
    have c1 : collarStretchSymm (-s) = 0 := by linarith
    have c2 : collarStretchSymm s' = 0 := by linarith
    have d1 := hinj _ _ (c1.trans rho_half.symm)
    have d2 := hinj _ _ (c2.trans rho_half.symm)
    exact Or.inr (Or.inr ⟨by linarith, d2⟩)
  · rw [rhoHat_of_neg h1, rhoHat_of_neg h2] at h
    have := hinj _ _ (neg_injective h)
    exact Or.inl (by linarith)

theorem rhoHat_mem_Ioo {s : ℝ} (hs : 1 / 2 ≤ |s|) (hs1 : |s| < 1) :
    -1 < rhoHat s ∧ rhoHat s < 1 := by
  rcases le_or_gt 0 s with h1 | h1
  · rw [rhoHat_of_nonneg h1]
    have : s < 1 := by rwa [abs_of_nonneg h1] at hs1
    exact ⟨neg_one_lt_collarStretchSymm h1, rho_lt_one this⟩
  · rw [rhoHat_of_neg h1]
    have : -s < 1 := by rwa [abs_of_neg h1] at hs1
    have a1 : 1/2 ≤ -s := by rw [abs_of_neg h1] at hs; exact hs
    have := rho_lt_one this
    have := rho_nonneg a1
    constructor <;> linarith [rho_lt_one (show -s < 1 by linarith)]

end RhoHat

variable {M : ConnectedClosedOrientedManifold.{u} 3} (F : CollaredTorusFamily M.Carrier)

theorem rmapK_sideTorus_left (i : Fin F.count) (t : Torus) :
    rmapK F (sideTorus F i neg_one_eq_one_or_eq_neg_one t) = F.collar i (t, 0) := by
  have hq : (t, sideParam (-1) 0) ∈ signedCollarSource :=
    sideParam_mem_source neg_one_eq_one_or_eq_neg_one t le_rfl zero_lt_one
  change rmap (sideTorus F i neg_one_eq_one_or_eq_neg_one t) = _
  rw [rmap_collar i hq rfl]
  have : sideParam (-1) 0 = -(1/2) := by simp [sideParam]
  change F.collar i (t, rhoHat (sideParam (-1) 0)) = _
  rw [this, rhoHat_of_neg (by norm_num), neg_neg,
    show (1/2 : ℝ) = 1/2 from rfl, rho_half]
  simp

theorem rmapK_sideTorus_right (i : Fin F.count) (t : Torus) :
    rmapK F (sideTorus F i one_eq_one_or_eq_neg_one t) = F.collar i (t, 0) := by
  have hq : (t, sideParam 1 0) ∈ signedCollarSource :=
    sideParam_mem_source one_eq_one_or_eq_neg_one t le_rfl zero_lt_one
  change rmap (sideTorus F i one_eq_one_or_eq_neg_one t) = _
  rw [rmap_collar i hq rfl]
  have : sideParam 1 0 = 1/2 := by simp [sideParam]
  change F.collar i (t, rhoHat (sideParam 1 0)) = _
  rw [this, rhoHat_of_nonneg (by norm_num), rho_half]

theorem sideTorus_val_left (i : Fin F.count) (t : Torus) :
    (sideTorus F i neg_one_eq_one_or_eq_neg_one t).1 = F.collar i (t, -1/2) := by
  change F.collar i (t, sideParam (-1) 0) = _
  congr 2; simp [sideParam]; norm_num

theorem sideTorus_val_right (i : Fin F.count) (t : Torus) :
    (sideTorus F i one_eq_one_or_eq_neg_one t).1 = F.collar i (t, 1/2) := by
  change F.collar i (t, sideParam 1 0) = _
  congr 2; simp [sideParam]

theorem rmapK_cases {a b : (cutCarrier F).Carrier} (h : rmapK F a = rmapK F b) :
    a = b ∨ (∃ i t, a = sideTorus F i neg_one_eq_one_or_eq_neg_one t ∧ b = sideTorus F i one_eq_one_or_eq_neg_one t) ∨
      (∃ i t, a = sideTorus F i one_eq_one_or_eq_neg_one t ∧ b = sideTorus F i neg_one_eq_one_or_eq_neg_one t) := by
  have hparam : ∀ (x : (cutCarrier F).Carrier) (i : Fin F.count), x.1 ∈ (F.collar i).target →
      ∃ q : Torus × ℝ, q ∈ signedCollarSource ∧ x.1 = F.collar i q ∧ 1/2 ≤ |q.2| ∧
        rmapK F x = F.collar i (q.1, rhoHat q.2) := by
    intro x i hx
    have hq : (F.collar i).symm x.1 ∈ signedCollarSource := by
      have := (F.collar i).map_target hx; rwa [F.source_eq] at this
    have hxq : x.1 = F.collar i ((F.collar i).symm x.1) := ((F.collar i).right_inv hx).symm
    exact ⟨_, hq, hxq, half_le_abs_of_mem_cut F i hq hxq, rmap_collar i hq hxq⟩
  have hnot : ∀ (x : (cutCarrier F).Carrier), (∀ i, x.1 ∉ (F.collar i).target) →
      rmapK F x = x.1 := fun x hx => rmap_of_not_mem hx
  have hmem : ∀ (i : Fin F.count) {q : Torus × ℝ}, q ∈ signedCollarSource → 1/2 ≤ |q.2| →
      F.collar i (q.1, rhoHat q.2) ∈ (F.collar i).target := by
    intro i q hq hq2
    have := rhoHat_mem_Ioo hq2 (abs_lt.mpr ⟨hq.1, hq.2⟩)
    exact collar_mem_target i (q := (q.1, rhoHat q.2)) ⟨this.1, this.2⟩
  by_cases ha : ∃ i, a.1 ∈ (F.collar i).target <;> by_cases hb : ∃ j, b.1 ∈ (F.collar j).target
  · obtain ⟨i, hi⟩ := ha
    obtain ⟨j, hj⟩ := hb
    obtain ⟨q, hq, hxq, hq2, hRq⟩ := hparam a i hi
    obtain ⟨q', hq', hxq', hq2', hRq'⟩ := hparam b j hj
    have hij : i = j := by
      by_contra hne
      have h1 : rmapK F a ∈ (F.collar i).target := by rw [hRq]; exact hmem i hq hq2
      have h2 : rmapK F a ∈ (F.collar j).target := by rw [h, hRq']; exact hmem j hq' hq2'
      exact (Set.disjoint_left.mp (F.disjoint hne)) h1 h2
    subst hij
    rw [hRq, hRq'] at h
    have hs1 := rhoHat_mem_Ioo hq2 (abs_lt.mpr ⟨hq.1, hq.2⟩)
    have hs2 := rhoHat_mem_Ioo hq2' (abs_lt.mpr ⟨hq'.1, hq'.2⟩)
    have hinj := (F.collar i).toOpenPartialHomeomorph.injOn
      (by change _ ∈ (F.collar i).source; rw [F.source_eq]; exact ⟨hs1.1, hs1.2⟩)
      (by change _ ∈ (F.collar i).source; rw [F.source_eq]; exact ⟨hs2.1, hs2.2⟩) h
    have e1 : q.1 = q'.1 := (Prod.ext_iff.mp hinj).1
    have e2 : rhoHat q.2 = rhoHat q'.2 := (Prod.ext_iff.mp hinj).2
    rcases rhoHat_inj hq2 hq2' e2 with h3 | ⟨h3, h4⟩ | ⟨h3, h4⟩
    · left
      apply Subtype.ext
      rw [hxq, hxq']
      congr 1
      exact Prod.ext e1 h3
    · right; right
      refine ⟨i, q.1, Subtype.ext ?_, Subtype.ext ?_⟩
      · rw [hxq, sideTorus_val_right]; congr 1; exact Prod.ext rfl h3
      · rw [hxq', sideTorus_val_left]; congr 1; exact Prod.ext e1.symm h4
    · right; left
      refine ⟨i, q.1, Subtype.ext ?_, Subtype.ext ?_⟩
      · rw [hxq, sideTorus_val_left]; congr 1; exact Prod.ext rfl h3
      · rw [hxq', sideTorus_val_right]; congr 1; exact Prod.ext e1.symm h4
  · obtain ⟨i, hi⟩ := ha
    obtain ⟨q, hq, hxq, hq2, hRq⟩ := hparam a i hi
    push Not at hb
    exfalso
    have h1 : rmapK F a ∈ (F.collar i).target := by rw [hRq]; exact hmem i hq hq2
    rw [h, hnot b hb] at h1
    exact hb i h1
  · obtain ⟨j, hj⟩ := hb
    obtain ⟨q', hq', hxq', hq2', hRq'⟩ := hparam b j hj
    push Not at ha
    exfalso
    have h1 : rmapK F b ∈ (F.collar j).target := by rw [hRq']; exact hmem j hq' hq2'
    rw [← h, hnot a ha] at h1
    exact ha j h1
  · push Not at ha hb
    left
    apply Subtype.ext
    rw [← hnot a ha, ← hnot b hb]; exact h

theorem rmapK_surjective : Surjective (rmapK F) := by
  intro y
  by_cases hy : ∃ i, y ∈ (F.collar i).target
  · obtain ⟨i, hi⟩ := hy
    set q := (F.collar i).symm y with hqdef
    have hq : q ∈ signedCollarSource := by
      have := (F.collar i).map_target hi; rwa [F.source_eq] at this
    have hyq : y = F.collar i q := ((F.collar i).right_inv hi).symm
    rcases le_or_gt 0 q.2 with h0 | h0
    · have hp : (q.1, Analysis.Calculus.collarStretch q.2) ∈ signedCollarSource :=
        ⟨by change -1 < Analysis.Calculus.collarStretch q.2; linarith [half_le_psi h0],
         by change Analysis.Calculus.collarStretch q.2 < 1; exact psi_lt_one hq.2⟩
      have hK : F.collar i (q.1, Analysis.Calculus.collarStretch q.2) ∈ cutSet F :=
        collar_mem_cutSet i hp (by
          change 1/2 ≤ |Analysis.Calculus.collarStretch q.2|
          rw [abs_of_nonneg (by linarith [half_le_psi h0])]; exact half_le_psi h0)
      refine ⟨⟨_, hK⟩, ?_⟩
      change rmap ⟨_, hK⟩ = y
      rw [rmap_collar i hp rfl]
      change F.collar i (q.1, rhoHat (Analysis.Calculus.collarStretch q.2)) = y
      rw [rhoHat_of_nonneg (by linarith [half_le_psi h0]), rho_psi, hyq]
    · have h1 : 0 ≤ -q.2 := by linarith
      have hp : (q.1, -Analysis.Calculus.collarStretch (-q.2)) ∈ signedCollarSource :=
        ⟨by change -1 < -Analysis.Calculus.collarStretch (-q.2); linarith [psi_lt_one (show -q.2 < 1 by linarith [hq.1])],
         by change -Analysis.Calculus.collarStretch (-q.2) < 1; linarith [half_le_psi h1]⟩
      have hK : F.collar i (q.1, -Analysis.Calculus.collarStretch (-q.2)) ∈ cutSet F :=
        collar_mem_cutSet i hp (by
          change 1/2 ≤ |-Analysis.Calculus.collarStretch (-q.2)|
          rw [abs_neg, abs_of_nonneg (by linarith [half_le_psi h1])]; exact half_le_psi h1)
      refine ⟨⟨_, hK⟩, ?_⟩
      change rmap ⟨_, hK⟩ = y
      rw [rmap_collar i hp rfl]
      change F.collar i (q.1, rhoHat (-Analysis.Calculus.collarStretch (-q.2))) = y
      rw [rhoHat_of_neg (by linarith [half_le_psi h1]), neg_neg, rho_psi, neg_neg, hyq]
  · push Not at hy
    have hK : y ∈ cutSet F := by
      intro h
      obtain ⟨i, hi⟩ := mem_iUnion.mp h
      obtain ⟨q, ⟨-, hq⟩, rfl⟩ := hi
      exact hy i ((F.collar i).map_source (by rw [F.source_eq]; exact univ_prod_Ioo_half_subset_signedCollarSource ⟨trivial, hq⟩))
    refine ⟨⟨y, hK⟩, ?_⟩
    exact rmap_of_not_mem (x := ⟨y, hK⟩) hy

theorem quotient_left_right (i : Fin F.count) (t : Torus) :
    (cutPairing F).quotientMap (sideTorus F i neg_one_eq_one_or_eq_neg_one t) =
      (cutPairing F).quotientMap (sideTorus F i one_eq_one_or_eq_neg_one t) :=
  (cutGluing F).matched_sides_equal i t

theorem rmapK_rel {a b : (cutCarrier F).Carrier}
    (h : (cutPairing F).gluing.rel a b) : rmapK F a = rmapK F b := by
  rcases h with rfl | ⟨i, hx, rfl⟩
  · rfl
  · rcases hx with ⟨t, rfl⟩ | ⟨t, rfl⟩
    · have hf : (cutPairing F).gluing.flip i (sideTorus F i neg_one_eq_one_or_eq_neg_one t) =
          sideTorus F i one_eq_one_or_eq_neg_one t := by
        have h1 := (cutPairing F).gluing.flip_of_mem_left (i := i)
          (x := sideTorus F i neg_one_eq_one_or_eq_neg_one t) ⟨t, rfl⟩
        rw [h1]
        exact congrArg Subtype.val ((cutPairing F).matching_eq i t)
      rw [hf]
      exact (rmapK_sideTorus_left F i t).trans (rmapK_sideTorus_right F i t).symm
    · have hf : (cutPairing F).gluing.flip i (sideTorus F i one_eq_one_or_eq_neg_one t) =
          sideTorus F i neg_one_eq_one_or_eq_neg_one t := by
        have h1 := (cutPairing F).gluing.flip_of_mem_right (i := i)
          (x := sideTorus F i one_eq_one_or_eq_neg_one t) ⟨t, rfl⟩
        rw [h1]
        have h2 := (cutPairing F).matching_eq i t
        have h3 : ((cutPairing F).gluing.attaching i).symm
            ((cutPairing F).rightParam i ((cutPairing F).matching i t)) =
              (cutPairing F).leftParam i t := by
          rw [← h2, Homeomorph.symm_apply_apply]
        exact congrArg Subtype.val h3
      rw [hf]
      exact (rmapK_sideTorus_right F i t).trans (rmapK_sideTorus_left F i t).symm

def reconMap : (cutPairing F).QuotientSpace → M.Carrier :=
  Quotient.lift (rmapK F) (fun _ _ h => rmapK_rel F h)

theorem reconMap_mk (x : (cutCarrier F).Carrier) :
    reconMap F ((cutPairing F).quotientMap x) = rmapK F x := rfl

theorem reconMap_injective : Injective (reconMap F) := by
  intro p q hpq
  induction p using Quotient.inductionOn with
  | h a =>
  induction q using Quotient.inductionOn with
  | h b =>
  rcases rmapK_cases F hpq with rfl | ⟨i, t, rfl, rfl⟩ | ⟨i, t, rfl, rfl⟩
  · rfl
  · exact quotient_left_right F i t
  · exact (quotient_left_right F i t).symm

theorem reconMap_surjective : Surjective (reconMap F) := by
  intro y
  obtain ⟨x, hx⟩ := rmapK_surjective F y
  exact ⟨(cutPairing F).quotientMap x, hx⟩

def cutRecon : (cutPairing F).QuotientSpace ≃ₜ M.Carrier :=
  (Continuous.quotient_lift (contMDiff_rmapK F).continuous _).homeoOfEquivCompactToT2
    (f := Equiv.ofBijective (reconMap F) ⟨reconMap_injective F, reconMap_surjective F⟩)

theorem cutRecon_mk (x : (cutCarrier F).Carrier) :
    cutRecon F ((cutPairing F).quotientMap x) = rmapK F x := rfl

end Reconstruction

section Interior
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

end Interior

section Presentation
variable {M : ConnectedClosedOrientedManifold.{u} 3} (F : CollaredTorusFamily M.Carrier)

theorem cutCarrier_nonempty : Nonempty (cutCarrier F).Carrier := by
  by_cases hc : F.count = 0
  · obtain ⟨y⟩ : Nonempty M.Carrier := inferInstance
    refine ⟨kpt F (y := y) ?_⟩
    intro hy
    obtain ⟨i, -⟩ := mem_iUnion.mp hy
    exact absurd i.2 (by omega)
  · exact ⟨sideTorus F ⟨0, Nat.pos_of_ne_zero hc⟩ one_eq_one_or_eq_neg_one 1⟩

theorem exists_owner (D : (cutCarrier F).Components) {S : Set (cutCarrier F).Carrier}
    (hS : IsPreconnected S) (hne : S.Nonempty) : ∃ j, S ⊆ (D.piece j : Set _) := by
  obtain ⟨p, hp⟩ := hne
  have hp' : p ∈ ⋃ j, (D.piece j : Set (cutCarrier F).Carrier) := by rw [D.covers]; trivial
  obtain ⟨j, hj⟩ := mem_iUnion.mp hp'
  exact ⟨j, hS.subset_isClopen ⟨D.closed j, (D.piece j).isOpen⟩ ⟨p, hp, hj⟩⟩

def cutPresentation (M : ConnectedClosedOrientedManifold.{u} 3)
    (F : CollaredTorusFamily M.Carrier) : DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.TorusPresentation (Geometrization.carrier M) :=
  haveI : Nonempty (cutCarrier F).Carrier := cutCarrier_nonempty F
  let D : (cutCarrier F).Components :=
    (CompactCarrier.nonempty_components_of_nonempty (cutCarrier F)).some
  have hleft : ∀ i : Fin F.count, ∃ j, (cutPairing F).gluing.left i ⊆ (D.piece j : Set _) :=
    fun i => exists_owner F D (isPreconnected_range (continuous_sideTorus F i neg_one_eq_one_or_eq_neg_one))
      ⟨_, ⟨1, rfl⟩⟩
  have hright : ∀ i : Fin F.count, ∃ j, (cutPairing F).gluing.right i ⊆ (D.piece j : Set _) :=
    fun i => exists_owner F D (isPreconnected_range (continuous_sideTorus F i one_eq_one_or_eq_neg_one))
      ⟨_, ⟨1, rfl⟩⟩
  { cutCarrier := cutCarrier F
    components := D
    pairing := cutPairing F
    externalCount := 0
    external := DifferentialGeometry.Topology.ThreeManifold.Geometrization.GraphPresentation.BoundaryTori.empty _
    cutExternal := DifferentialGeometry.Topology.ThreeManifold.Geometrization.GraphPresentation.BoundaryTori.empty _
    external_exhausted := by
      rw [DifferentialGeometry.Topology.ThreeManifold.GraphManifold.closedCarrier_boundary_eq_empty, DifferentialGeometry.Topology.ThreeManifold.Geometrization.GraphPresentation.BoundaryTori.empty_image]
    cut_boundary_exhausted := by
      rw [DifferentialGeometry.Topology.ThreeManifold.Geometrization.GraphPresentation.BoundaryTori.empty_image, Set.union_empty]
      exact (cutGluing F).boundary_exhausted
    external_disjoint := by
      rw [DifferentialGeometry.Topology.ThreeManifold.Geometrization.GraphPresentation.BoundaryTori.empty_image]; exact Set.disjoint_empty _
    reconstruction := cutRecon F
    quotient_smooth := contMDiff_rmapK F
    quotient_oriented := fun x =>
      ⟨(Manifold.differentialEquivOfBijective (cutCarrier F).model (𝓡 3) (rmapK F)
          (rmapK_mfderiv_bijective F) x).toLinearEquiv, fun v => rfl, rmapK_oriented F x⟩
    interiorImage := interiorImage F
    interiorDiffeomorph := interiorDiffeomorph F
    interior_map := fun x => rfl
    seam := F.collar
    seam_source := F.source_eq
    seam_zero := fun i t => (rmapK_sideTorus_left F i t).symm
    seam_positive := fun i t s hs h => by
      have hy : ((t, halfSpacePoint s hs) : Torus × EuclideanHalfSpace 1) ∈ halfCollarSource := h
      have := rmapK_rightCollar F i hy
      exact this.symm
    seam_negative := fun i t s hs h => by
      have hy : ((t, halfSpacePoint (-s) (neg_nonneg.mpr hs)) : Torus × EuclideanHalfSpace 1) ∈
          halfCollarSource := by change -s < 1; linarith
      have := rmapK_leftCollar F i hy
      have e : F.collar i (t, s) =
          F.collar i (t, -((halfSpacePoint (-s) (neg_nonneg.mpr hs)).val 0)) := by
        congr 2; change s = -(-s); ring
      exact e.trans this.symm
    seam_interior := fun i y _ => BoundarylessManifold.isInteriorPoint
    seam_disjoint := F.disjoint
    marked_collar := fun i => i.elim0
    external_seam_disjoint := fun i => i.elim0
    leftPiece := fun i => (hleft i).choose
    rightPiece := fun i => (hright i).choose
    left_owned := fun i => (hleft i).choose_spec
    right_owned := fun i => (hright i).choose_spec
    externalPiece := fun i => i.elim0
    external_owned := fun i => i.elim0 }

theorem cutPresentation_count (M : ConnectedClosedOrientedManifold.{u} 3)
    (F : CollaredTorusFamily M.Carrier) : (cutPresentation M F).pairing.count = F.count := rfl

theorem cutPresentation_seam (M : ConnectedClosedOrientedManifold.{u} 3)
    (F : CollaredTorusFamily M.Carrier) (i : Fin F.count) :
    (cutPresentation M F).seam i = F.collar i := rfl

theorem cutPresentation_cutCarrier (M : ConnectedClosedOrientedManifold.{u} 3)
    (F : CollaredTorusFamily M.Carrier) : (cutPresentation M F).cutCarrier = cutCarrier F := rfl

theorem cutAlongTori (M : ConnectedClosedOrientedManifold.{u} 3)
    (F : CollaredTorusFamily M.Carrier) :
    ∃ (D : DifferentialGeometry.Topology.TorusDecomposition M) (e : Fin F.count ≃ Fin D.boundary.count),
      D.carrier = cutCarrier F ∧
      (∀ i (t : Torus), D.reconstructionAtlas.torusInPrime D.reconstruction (e i) t =
        F.collar i (t, 0)) ∧
      (∀ i, ∀ p ∈ signedCollarSource,
        D.reconstructionAtlas.primeSeam D.reconstruction (e i) p = F.collar i p) :=
  ⟨(cutPresentation M F).toTorusDecomposition, Equiv.refl _, rfl,
    fun i t => (cutPresentation M F).toTorusDecomposition_torusInPrime i t,
    fun i p _ => (cutPresentation M F).toTorusDecomposition_primeSeam i p⟩

end Presentation

end DifferentialGeometry.RicciFlow.LongTime
