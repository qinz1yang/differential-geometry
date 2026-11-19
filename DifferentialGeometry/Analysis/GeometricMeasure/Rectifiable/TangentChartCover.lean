/-
Copyright (c) 2026 Zhengyang Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhengyang Zhang
-/
module

public import DifferentialGeometry.Analysis.GeometricMeasure.AreaFormula.CoareaPieces
public import DifferentialGeometry.Analysis.GeometricMeasure.Submanifold.TangentSpace

@[expose] public section

noncomputable section

open MeasureTheory Metric Set Filter Topology Module
open scoped ENNReal NNReal

namespace DifferentialGeometry.Analysis.GeometricMeasure.Rectifiable

open DifferentialGeometry.Analysis.GeometricMeasure.AreaFormula

theorem euclideanHausdorffMeasure_image_ball_lt_top_of_contDiff {n m : ℕ}
    {G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} (hG : ContDiff ℝ 1 G)
    (c : EuclideanSpace ℝ (Fin n)) {ρ σ : ℝ} (hσ : 0 < σ)
    (hlow : ∀ v ∈ ball c ρ, ∀ w ∈ ball c ρ, σ * ‖v - w‖ ≤ ‖G v - G w‖) :
    μHE[n] (G '' ball c ρ) < ∞ := by
  have h := (chart_image_measurable_locally_finite m n G (ball c ρ) isOpen_ball hG
    ⟨σ, hσ, hlow⟩).2 (G '' closedBall c ρ) ((isCompact_closedBall c ρ).image hG.continuous)
  rwa [inter_eq_left.2 (image_mono ball_subset_closedBall)] at h

theorem exists_continuousOn_approximateTangent_image_ball {n m : ℕ}
    {G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} (hG : ContDiff ℝ 1 G)
    (c : EuclideanSpace ℝ (Fin n)) {ρ σ : ℝ} (hσ : 0 < σ)
    (hlow : ∀ v ∈ ball c ρ, ∀ w ∈ ball c ρ, σ * ‖v - w‖ ≤ ‖G v - G w‖) :
    ∃ T : EuclideanSpace ℝ (Fin m) → Submodule ℝ (EuclideanSpace ℝ (Fin m)),
      ContinuousOn (fun x => (T x).starProjection) (G '' ball c ρ) ∧
      ∀ x ∈ G '' ball c ρ, HasApproximateTangentSpaceAt n (G '' ball c ρ) x (T x) := by
  have hinj : ∀ v ∈ ball c ρ, Function.Injective (fderiv ℝ G v) := by
    intro v hv s t hst
    have h := chart_fderiv_lower_bound m n G (ball c ρ) σ v isOpen_ball hv
      (hG.differentiable one_ne_zero v) hlow (s - t)
    rw [map_sub, hst, sub_self, norm_zero] at h
    have h0 : ‖s - t‖ ≤ 0 := by nlinarith [norm_nonneg (s - t)]
    exact sub_eq_zero.1 (norm_le_zero_iff.1 h0)
  have hInjOn : InjOn G (ball c ρ) := by
    intro v hv w hw hvw
    have h := hlow v hv w hw
    rw [hvw, sub_self, norm_zero] at h
    have h0 : ‖v - w‖ ≤ 0 := by nlinarith [norm_nonneg (v - w)]
    exact sub_eq_zero.1 (norm_le_zero_iff.1 h0)
  set ψ := Function.invFunOn G (ball c ρ) with hψdef
  have hψG : ∀ v ∈ ball c ρ, ψ (G v) = v := fun v hv => hInjOn.leftInvOn_invFunOn hv
  have hψmaps : MapsTo ψ (G '' ball c ρ) (ball c ρ) := by
    rintro _ ⟨v, hv, rfl⟩
    rw [hψG v hv]
    exact hv
  have hψcont : ContinuousOn ψ (G '' ball c ρ) := by
    have hL : LipschitzOnWith (Real.toNNReal σ⁻¹) ψ (G '' ball c ρ) := by
      rw [lipschitzOnWith_iff_dist_le_mul]
      rintro _ ⟨v, hv, rfl⟩ _ ⟨w, hw, rfl⟩
      rw [hψG v hv, hψG w hw, dist_eq_norm, dist_eq_norm,
        Real.coe_toNNReal _ (inv_nonneg.mpr hσ.le), inv_mul_eq_div, le_div_iff₀ hσ, mul_comm]
      exact hlow v hv w hw
    exact hL.continuousOn
  refine ⟨fun x => LinearMap.range (fderiv ℝ G (ψ x)).toLinearMap, ?_, ?_⟩
  · have hD : ContinuousOn (fun x => fderiv ℝ G (ψ x)) (G '' ball c ρ) :=
      (hG.continuous_fderiv one_ne_zero).comp_continuousOn hψcont
    exact (Submanifold.continuousOn_range_starProjection _ _).comp hD
      (fun x hx => hinj _ (hψmaps hx))
  · rintro x ⟨w, hw, rfl⟩
    simp only [hψG w hw]
    exact chart_approx_tangent m n G (ball c ρ) isOpen_ball hG ⟨σ, hσ, hlow⟩ w hw

theorem exists_c1_immersion_ball_cover_of_countablyRectifiable {n ℓ : ℕ}
    {M : Set (EuclideanSpace ℝ (Fin (n + ℓ)))} (hM : CountablyRectifiable n M) :
    ∃ Z₀ : Set (EuclideanSpace ℝ (Fin (n + ℓ))), MeasurableSet Z₀ ∧ μHE[n] Z₀ = 0 ∧
      ∃ (G : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + ℓ)))
        (c : ℕ → EuclideanSpace ℝ (Fin n)) (r σ : ℕ → ℝ),
        (∀ k, ContDiff ℝ 1 (G k)) ∧ (∀ k, 0 < r k) ∧ (∀ k, 0 < σ k) ∧
        (∀ k, ∀ b ∈ ball (c k) (r k), Function.Injective (fderiv ℝ (G k) b)) ∧
        (∀ k, ∀ b₁ ∈ ball (c k) (r k), ∀ b₂ ∈ ball (c k) (r k),
          σ k * ‖b₁ - b₂‖ ≤ ‖G k b₁ - G k b₂‖) ∧
        M ⊆ Z₀ ∪ ⋃ k, G k '' ball (c k) (r k) := by
  classical
  obtain ⟨M₀, hM₀, F, hF, hcov⟩ := hM
  choose K hK using hF
  choose A Gc _ hAvol hGc hAG using fun j (i : ℕ) =>
    c1_approximation_eucl n (n + ℓ) (F j) (K j) (hK j) (i : ℝ≥0∞)⁻¹
      (ENNReal.inv_pos.2 (ENNReal.natCast_ne_top i))
  have hZ1 : ∀ j, μHE[n] (F j '' ⋂ i, (A j i)ᶜ) = 0 := by
    intro j
    have hvol : volume (⋂ i, (A j i)ᶜ) = 0 := by
      refine le_antisymm (ge_of_tendsto' ENNReal.tendsto_inv_nat_nhds_zero fun i => ?_) zero_le
      exact (measure_mono (iInter_subset _ i)).trans (hAvol j i).le
    refine le_antisymm ?_ zero_le
    calc μHE[n] (F j '' ⋂ i, (A j i)ᶜ) ≤ (K j : ℝ≥0∞) ^ n * μHE[n] (⋂ i, (A j i)ᶜ) :=
          LipschitzOnWith.euclideanHausdorffMeasure_image_le n (hK j).lipschitzOnWith
      _ = 0 := by rw [EuclideanSpace.euclideanHausdorffMeasure_eq_volume, hvol, mul_zero]
  have hZ2 : ∀ j i, μHE[n] (Gc j i '' {y | DifferentiableAt ℝ (Gc j i) y ∧
      ¬ Function.Injective (fderiv ℝ (Gc j i) y)}) = 0 := by
    intro j i
    simpa only [finrank_euclideanSpace_fin] using area_image_criticalSet_eq_zero (Gc j i)
  let L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin (n + ℓ)) :=
    (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n) (m := ℓ)).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.inl ℝ _ _)
  have hLinj : Function.Injective L := by
    intro a b hab
    have h := (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n) (m := ℓ)).symm.injective hab
    exact (Prod.ext_iff.1 h).1
  obtain ⟨r0, hr0, c0, hc0, hlow0⟩ := c1_approximation_local_antilipschitz n (n + ℓ) L 0
    L.contDiff (by rw [L.fderiv]; exact hLinj)
  let q : ℕ → EuclideanSpace ℝ (Fin n) := TopologicalSpace.denseSeq (EuclideanSpace ℝ (Fin n))
  let s : ℕ → ℝ := fun b => 1 / ((b : ℝ) + 1)
  let good : ℕ × ℕ × ℕ × ℕ → Prop := fun t => ∃ σ' : ℝ, 0 < σ' ∧
    ∀ v ∈ ball (q t.2.2.1) (s t.2.2.2), ∀ w ∈ ball (q t.2.2.1) (s t.2.2.2),
      σ' * ‖v - w‖ ≤ ‖Gc t.1 t.2.1 v - Gc t.1 t.2.1 w‖
  have hpiece : ∀ t : ℕ × ℕ × ℕ × ℕ, ∃ (G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + ℓ)))
      (c : EuclideanSpace ℝ (Fin n)) (r σ : ℝ), ContDiff ℝ 1 G ∧ 0 < r ∧ 0 < σ ∧
      (∀ v ∈ ball c r, ∀ w ∈ ball c r, σ * ‖v - w‖ ≤ ‖G v - G w‖) ∧
      (good t → G = Gc t.1 t.2.1 ∧ c = q t.2.2.1 ∧ r = s t.2.2.2) := by
    intro t
    by_cases h : good t
    · obtain ⟨σ', hσ', hl⟩ := h
      exact ⟨Gc t.1 t.2.1, q t.2.2.1, s t.2.2.2, σ', hGc _ _, by positivity, hσ', hl,
        fun _ => ⟨rfl, rfl, rfl⟩⟩
    · exact ⟨L, 0, r0, c0, L.contDiff, hr0, hc0, hlow0, fun h' => absurd h' h⟩
  choose Gp cp rp σp hGp hrp hσp hlowp hgood using hpiece
  let e : ℕ ≃ ℕ × ℕ × ℕ × ℕ := (Denumerable.eqv (ℕ × ℕ × ℕ × ℕ)).symm
  set Z : Set (EuclideanSpace ℝ (Fin (n + ℓ))) := M₀ ∪ (⋃ j, F j '' ⋂ i, (A j i)ᶜ) ∪
    ⋃ j, ⋃ i, Gc j i '' {y | DifferentiableAt ℝ (Gc j i) y ∧
      ¬ Function.Injective (fderiv ℝ (Gc j i) y)} with hZdef
  have hZ : μHE[n] Z = 0 :=
    measure_union_null (measure_union_null hM₀ (measure_iUnion_null hZ1))
      (measure_iUnion_null fun j => measure_iUnion_null (hZ2 j))
  refine ⟨toMeasurable μHE[n] Z, measurableSet_toMeasurable _ _,
    by rw [measure_toMeasurable]; exact hZ, fun k => Gp (e k), fun k => cp (e k),
    fun k => rp (e k), fun k => σp (e k), fun k => hGp (e k), fun k => hrp (e k),
    fun k => hσp (e k), ?_, fun k => hlowp (e k), ?_⟩
  · intro k b hb u u' huu
    have h := chart_fderiv_lower_bound (n + ℓ) n (Gp (e k)) (ball (cp (e k)) (rp (e k)))
      (σp (e k)) b isOpen_ball hb ((hGp (e k)).differentiable one_ne_zero b) (hlowp (e k)) (u - u')
    rw [map_sub, huu, sub_self, norm_zero] at h
    have h0 : ‖u - u'‖ ≤ 0 := by nlinarith [norm_nonneg (u - u'), hσp (e k)]
    exact sub_eq_zero.1 (norm_le_zero_iff.1 h0)
  intro x hx
  have hsub : Z ⊆ toMeasurable μHE[n] Z := subset_toMeasurable _ _
  rcases hcov hx with h | h
  · exact Or.inl (hsub (Or.inl (Or.inl h)))
  obtain ⟨j, y, rfl⟩ := mem_iUnion.1 h
  by_cases hy : ∀ i, y ∉ A j i
  · exact Or.inl (hsub (Or.inl (Or.inr (mem_iUnion.2 ⟨j, y, mem_iInter.2 hy, rfl⟩))))
  push Not at hy
  obtain ⟨i, hi⟩ := hy
  rw [(hAG j i y hi).1]
  by_cases hd : Function.Injective (fderiv ℝ (Gc j i) y)
  · obtain ⟨r, hr, σ', hσ', hl⟩ := c1_approximation_local_antilipschitz n (n + ℓ) (Gc j i) y
      (hGc j i) hd
    obtain ⟨b, hb⟩ := exists_nat_one_div_lt (half_pos hr)
    have hsb : 0 < s b := by positivity
    obtain ⟨a, ha⟩ := Metric.denseRange_iff.1 (TopologicalSpace.denseRange_denseSeq _) y (s b) hsb
    have hball : ball (q a) (s b) ⊆ ball y r := by
      intro v hv
      rw [mem_ball] at hv ⊢
      have := dist_triangle v (q a) y
      rw [dist_comm] at ha
      change dist v (q a) < 1 / ((b : ℝ) + 1) at hv
      change dist (q a) y < 1 / ((b : ℝ) + 1) at ha
      linarith
    have hg : good (j, i, a, b) := ⟨σ', hσ', fun v hv w hw => hl v (hball hv) w (hball hw)⟩
    obtain ⟨h1, h2, h3⟩ := hgood (j, i, a, b) hg
    refine Or.inr (mem_iUnion.2 ⟨e.symm (j, i, a, b), ?_⟩)
    simp only [Equiv.apply_symm_apply]
    rw [h1, h2, h3]
    exact ⟨y, mem_ball.2 ha, rfl⟩
  · exact Or.inl (hsub (Or.inr (mem_iUnion.2 ⟨j, mem_iUnion.2 ⟨i, y,
      ⟨(hGc j i).differentiable one_ne_zero y, hd⟩, rfl⟩⟩)))

theorem exists_tangent_chart_cover_of_countablyRectifiable {n ℓ : ℕ}
    {M : Set (EuclideanSpace ℝ (Fin (n + ℓ)))} (hM : CountablyRectifiable n M) :
    ∃ (N : ℕ → Set (EuclideanSpace ℝ (Fin (n + ℓ))))
      (T : ℕ → EuclideanSpace ℝ (Fin (n + ℓ)) → Submodule ℝ (EuclideanSpace ℝ (Fin (n + ℓ)))),
      (∀ k, MeasurableSet (N k)) ∧ (∀ k, μHE[n] (N k) < ∞) ∧
      (∀ k, ContinuousOn (fun x => (T k x).starProjection) (N k)) ∧
      (∀ k, ∀ x ∈ N k, HasApproximateTangentSpaceAt n (N k) x (T k x)) ∧
      μHE[n] (M \ ⋃ k, N k) = 0 := by
  obtain ⟨Z₀, -, hZ₀, G, c, r, σ, hG, -, hσ, -, hlow, hcov⟩ :=
    exists_c1_immersion_ball_cover_of_countablyRectifiable hM
  choose T hT using fun k =>
    exists_continuousOn_approximateTangent_image_ball (hG k) (c k) (hσ k) (hlow k)
  refine ⟨fun k => G k '' ball (c k) (r k), T, fun k =>
    (chart_image_measurable_locally_finite (n + ℓ) n (G k) (ball (c k) (r k)) isOpen_ball (hG k)
      ⟨σ k, hσ k, hlow k⟩).1,
    fun k => euclideanHausdorffMeasure_image_ball_lt_top_of_contDiff (hG k) (c k) (hσ k) (hlow k),
    fun k => (hT k).1, fun k => (hT k).2, measure_mono_null (fun x hx => ?_) hZ₀⟩
  rcases hcov hx.1 with h | h
  · exact h
  · exact absurd h hx.2

end DifferentialGeometry.Analysis.GeometricMeasure.Rectifiable

end
