module

public import DifferentialGeometry.Topology.Planar.BigonPush

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Metric

namespace DifferentialGeometry.Topology.Planar

theorem isJordanCurve_bigonCurveSet {γ : ℝ → ℝ × ℝ} {c t₁ t₂ : ℝ} (ht : t₁ < t₂)
    (hγc : ContinuousOn γ (Icc t₁ t₂)) (h₁ : (γ t₁).2 = c) (h₂ : (γ t₂).2 = c)
    (hin : ∀ t ∈ Ioo t₁ t₂, c < (γ t).2) (hinj : InjOn γ (Icc t₁ t₂)) :
    Schoenflies.IsJordanCurve (bigonPlaneEquiv '' bigonCurveSet γ t₁ t₂) := by
  set L := bigonPlaneEquiv
  have hlam : 0 < t₂ - t₁ := sub_pos.mpr ht
  have hlin : (fun s : ℝ => t₁ + (t₂ - t₁) * s) '' unitInterval = Icc t₁ t₂ := by
    ext t
    constructor
    · rintro ⟨s, hs, rfl⟩
      exact ⟨by nlinarith [hs.1], by nlinarith [hs.2]⟩
    · intro ht'
      refine ⟨(t - t₁) / (t₂ - t₁), ⟨div_nonneg (by linarith [ht'.1]) hlam.le,
        (div_le_one hlam).mpr (by linarith [ht'.2])⟩, ?_⟩
      field_simp
      ring
  have hne : γ t₁ ≠ γ t₂ := fun h => ht.ne (hinj ⟨le_rfl, ht.le⟩ ⟨ht.le, le_rfl⟩ h)
  have hA : Schoenflies.IsArcBetween (L '' (γ '' Icc t₁ t₂)) (L (γ t₁)) (L (γ t₂)) := by
    refine ⟨fun s => L (γ (t₁ + (t₂ - t₁) * s)), ?_, ?_, ?_, ?_, ?_⟩
    · exact L.continuous.comp_continuousOn (hγc.comp (by fun_prop)
        (fun s hs => hlin ▸ mem_image_of_mem _ hs))
    · intro s hs s' hs' he
      have h1 := hinj (hlin ▸ mem_image_of_mem _ hs) (hlin ▸ mem_image_of_mem _ hs')
        (L.injective he)
      have := mul_left_cancel₀ hlam.ne' (add_left_cancel h1)
      exact this
    · rw [← hlin, image_image, image_image]
    · simp
    · simp
  have hP : Schoenflies.IsArcBetween (L '' segment ℝ (γ t₁) (γ t₂)) (L (γ t₁)) (L (γ t₂)) := by
    rw [segment_eq_image_lineMap]
    refine ⟨fun s => L (AffineMap.lineMap (γ t₁) (γ t₂) s), ?_, ?_, ?_, ?_, ?_⟩
    · exact (L.continuous.comp (AffineMap.lineMap_continuous)).continuousOn
    · intro s _ s' _ he
      have h := L.injective he
      simp only [AffineMap.lineMap_apply_module] at h
      have h' : (s - s') • (γ t₂ - γ t₁) = 0 := by
        rw [sub_smul, smul_sub, smul_sub]
        have := congrArg (fun z => z - ((1 - s') • γ t₁ + s' • γ t₂)) h
        simp only [sub_self] at this
        rw [← this]
        module
      rcases smul_eq_zero.mp h' with h0 | h0
      · linarith
      · exact absurd (sub_eq_zero.mp h0).symm hne
    · rw [image_image]
    · simp
    · simp
  unfold bigonCurveSet
  rw [image_union]
  refine Schoenflies.isJordanCurve_union hA hP ?_
  rintro _ ⟨_, ⟨t, ht', rfl⟩, rfl⟩ ⟨q, hq, hqe⟩
  have hq' : q = γ t := L.injective hqe
  have hseg : segment ℝ (γ t₁) (γ t₂) ⊆ {p : ℝ × ℝ | p.2 = c} := by
    intro p hp
    rw [segment_eq_image_lineMap] at hp
    obtain ⟨s, -, rfl⟩ := hp
    simp only [AffineMap.lineMap_apply_module, mem_ofPred_eq, Prod.snd_add, Prod.smul_snd,
      smul_eq_mul, h₁, h₂]
    ring
  have hq2 : (γ t).2 = c := hq' ▸ hseg hq
  rcases eq_or_lt_of_le ht'.1 with h | h
  · left; rw [← h]
  · rcases eq_or_lt_of_le ht'.2 with h' | h'
    · right; rw [h']
    · exact absurd hq2 (hin t ⟨h, h'⟩).ne'

theorem not_mem_bigonRegion_of_connected {γ : ℝ → ℝ × ℝ} {t₁ t₂ : ℝ}
    (hJ : Schoenflies.IsJordanCurve (bigonPlaneEquiv '' bigonCurveSet γ t₁ t₂))
    {Z : Set (ℝ × ℝ)} (hZ : IsPreconnected Z) (hZJ : Disjoint Z (bigonCurveSet γ t₁ t₂))
    (hZb : ∀ R : ℝ, ∃ z ∈ Z, R < ‖z‖) {x : ℝ × ℝ} (hx : x ∈ Z) :
    x ∉ bigonRegion γ t₁ t₂ := by
  set L := bigonPlaneEquiv
  set C := L '' bigonCurveSet γ t₁ t₂
  have hsep := Schoenflies.jordan_curve_theorem hJ
  have hLZ : IsPreconnected (L '' Z) := hZ.image _ L.continuous.continuousOn
  have hLZC : L '' Z ⊆ Cᶜ := by
    rintro _ ⟨z, hz, rfl⟩ ⟨w, hw, hwz⟩
    exact Set.disjoint_left.mp hZJ hz (L.injective hwz ▸ hw)
  have hunb : ¬ Bornology.IsBounded (L '' Z) := by
    intro hb
    have hZb' : Bornology.IsBounded Z := by
      have := (ContinuousLinearMap.lipschitzWith
        (L.symm : Schoenflies.Plane →L[ℝ] ℝ × ℝ)).isBounded_image hb
      have he : ((L.symm : Schoenflies.Plane →L[ℝ] ℝ × ℝ) : Schoenflies.Plane → ℝ × ℝ) ''
          (L '' Z) = Z := by
        change L.symm '' (L '' Z) = Z
        simp only [image_image, L.symm_apply_apply, image_id']
      rwa [he] at this
    obtain ⟨R, hR⟩ := hZb'.subset_closedBall 0
    obtain ⟨z, hz, hzR⟩ := hZb R
    have := hR hz
    rw [mem_closedBall, dist_zero_right] at this
    linarith
  obtain ⟨W, V, hWV, hSW⟩ := hsep.exists_isRegionPair_subset hLZ
    ⟨L x, mem_image_of_mem L hx⟩ (Set.disjoint_left.mpr fun y hy hyC => hLZC hy hyC)
  have hout : L x ∈ Schoenflies.outside C := by
    rcases hWV with ⟨rfl, -⟩ | ⟨rfl, -⟩
    · exact absurd (hsep.isBounded_inside.subset hSW) hunb
    · exact hSW (mem_image_of_mem L hx)
  change L x ∈ (closure (Schoenflies.inside C))ᶜ
  rw [← hsep.outside_eq_compl_closure_inside]
  exact hout

end DifferentialGeometry.Topology.Planar
