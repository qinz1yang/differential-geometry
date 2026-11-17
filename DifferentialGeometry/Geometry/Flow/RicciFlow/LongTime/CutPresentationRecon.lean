module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.CutPresentationPairing
public import DifferentialGeometry.Analysis.Calculus.SmoothTransitionStretch
public import DifferentialGeometry.Topology.ThreeManifold.Geometrization.TorusGluingCollar

@[expose] public section

open DifferentialGeometry.Analysis.Calculus

set_option autoImplicit false
noncomputable section
open Set Function Manifold DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry DifferentialGeometry.Topology
  DifferentialGeometry.Topology.Manifold
open scoped Manifold ContDiff
universe u
namespace DifferentialGeometry.RicciFlow.LongTime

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

theorem continuous_reconMap : Continuous (reconMap F) :=
  Continuous.quotient_lift (contMDiff_rmapK F).continuous _

def cutRecon : (cutPairing F).QuotientSpace ≃ₜ M.Carrier :=
  (continuous_reconMap F).homeoOfEquivCompactToT2
    (f := Equiv.ofBijective (reconMap F) ⟨reconMap_injective F, reconMap_surjective F⟩)

theorem cutRecon_mk (x : (cutCarrier F).Carrier) :
    cutRecon F ((cutPairing F).quotientMap x) = rmapK F x := rfl

end DifferentialGeometry.RicciFlow.LongTime
