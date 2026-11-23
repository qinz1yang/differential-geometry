/-
Copyright (c) 2026 Zhengyang Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhengyang Zhang
-/
module

public import DifferentialGeometry.Analysis.GeometricMeasure.AreaFormula.CoareaPieces
public import DifferentialGeometry.Analysis.GeometricMeasure.Currents.BoundaryLocalization
public import DifferentialGeometry.Analysis.GeometricMeasure.Rectifiable.ChartTangentDifferential
public import DifferentialGeometry.Analysis.GeometricMeasure.Submanifold.TangentSpace
public import DifferentialGeometry.Analysis.GeometricMeasure.Varifold.General
public import DifferentialGeometry.Geometry.Comparison.Volume.Model

@[expose] public section

section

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
end

noncomputable section

open MeasureTheory Metric Set Filter Topology Module
open scoped ENNReal NNReal CompactlySupported

namespace DifferentialGeometry.Analysis.GeometricMeasure.Varifold

open DifferentialGeometry.Analysis.GeometricMeasure.AreaFormula
open DifferentialGeometry.Analysis.GeometricMeasure.Rectifiable
open DifferentialGeometry.Geometry.Riemannian.VolumeComparison

variable {n ℓ : ℕ}

private theorem hasWeightedApproximateTangentSpaceAt_of_inter_ball
    {M : Set (EuclideanSpace ℝ (Fin (n + ℓ)))} {θ : EuclideanSpace ℝ (Fin (n + ℓ)) → ℝ}
    {x c : EuclideanSpace ℝ (Fin (n + ℓ))} {r : ℝ} {P : Submodule ℝ (EuclideanSpace ℝ (Fin (n + ℓ)))}
    (hx : x ∈ ball c r) (h : HasWeightedApproximateTangentSpaceAt n (M ∩ ball c r) θ x P) :
    HasWeightedApproximateTangentSpaceAt n M θ x P := by
  have hnull : μHE[n] (symmDiff (M ∩ ball c r) M ∩ ball c r) = 0 := by
    refine measure_mono_null (fun y hy => ?_) measure_empty
    rw [mem_inter_iff, mem_symmDiff] at hy
    rcases hy with ⟨⟨hy1, hy2⟩ | ⟨hy1, hy2⟩, hy3⟩
    · exact hy2 hy1.1
    · exact hy2 ⟨hy1, hy3⟩
  exact Currents.hasWeightedApproximateTangentSpaceAt_congr_on_open (n + ℓ) n (M ∩ ball c r) M θ θ x
    (ball c r) isOpen_ball hx hnull (Eventually.of_forall fun _ => rfl) rfl P h

private theorem ae_hasWeightedApproximateTangentSpaceAt_of_lipschitzWith_graph
    {W : Set (EuclideanSpace ℝ (Fin (n + ℓ)))} {θ : EuclideanSpace ℝ (Fin (n + ℓ)) → ℝ}
    (hθ : IsLocallyIntegrableMultiplicity n W θ)
    (q : EuclideanSpace ℝ (Fin (n + ℓ)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + ℓ)))
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin ℓ)} {K : ℝ≥0} (hf : LipschitzWith K f) :
    ∀ᵐ x ∂(μHE[n] : Measure (EuclideanSpace ℝ (Fin (n + ℓ)))).restrict W,
      ∀ x' : EuclideanSpace ℝ (Fin n), x = q (EuclideanSpace.finAddEquivProd.symm (x', f x')) →
        HasWeightedApproximateTangentSpaceAt n W θ x (Submodule.span ℝ
          (range fun v => q (EuclideanSpace.finAddEquivProd.symm (v, fderiv ℝ f x' v)))) := by
  classical
  let A : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin ℓ)) →L[ℝ] EuclideanSpace ℝ (Fin (n + ℓ)) :=
    (q.toContinuousLinearEquiv : EuclideanSpace ℝ (Fin (n + ℓ)) ≃L[ℝ] _).toContinuousLinearMap.comp
      (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n) (m := ℓ)).symm.toContinuousLinearMap
  have hA : ∀ p, A p = q (EuclideanSpace.finAddEquivProd.symm p) := fun p => rfl
  have hAinj : Function.Injective A := by
    intro a b hab
    rw [hA, hA] at hab
    exact (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n) (m := ℓ)).symm.injective (q.injective hab)
  choose S G _ hSvol hG hSG using fun i : ℕ =>
    c1_approximation_eucl n ℓ f K hf (i : ℝ≥0∞)⁻¹ (ENNReal.inv_pos.2 (ENNReal.natCast_ne_top i))
  let ψ : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + ℓ)) := fun i w => A (w, G i w)
  have hψ : ∀ i, ContDiff ℝ 1 (ψ i) := fun i => A.contDiff.comp (contDiff_id.prodMk (hG i))
  have hψd : ∀ i w, fderiv ℝ (ψ i) w =
      A.comp ((ContinuousLinearMap.id ℝ _).prod (fderiv ℝ (G i) w)) := by
    intro i w
    exact (A.hasFDerivAt.comp w ((hasFDerivAt_id w).prodMk
      ((hG i).differentiable one_ne_zero w).hasFDerivAt)).fderiv
  have hψinj : ∀ i, ∀ u ∈ (univ : Set (EuclideanSpace ℝ (Fin n))),
      Function.Injective (fderiv ℝ (ψ i) u) := by
    intro i u _ a b hab
    rw [hψd] at hab
    exact (Prod.ext_iff.1 (hAinj hab)).1
  have hchart := fun i => ae_hasWeightedApproximateTangentSpaceAt_and_hasLineDerivAt_chart n ℓ 0 W
    univ θ (fun _ => 0) univ (ψ i) hθ.1 hθ isOpen_univ (subset_univ _)
    (LipschitzWith.const (0 : EuclideanSpace ℝ (Fin 0))).locallyLipschitz.locallyLipschitzOn
    isOpen_univ (hψ i).contDiffOn (hψinj i)
  let Ebad : ℕ → Set (EuclideanSpace ℝ (Fin n)) := fun i => {u | ¬ (u ∈ univ → ψ i u ∈ W →
    HasWeightedApproximateTangentSpaceAt n W θ (ψ i u) (LinearMap.range (fderiv ℝ (ψ i) u).toLinearMap))}
  have hEbad : ∀ i, volume (Ebad i) = 0 := by
    intro i
    refine measure_mono_null (fun u hu => ?_) (ae_iff.1 (hchart i))
    intro h
    exact hu fun h1 h2 => (h h1 h2).1
  let Nbad : Set (EuclideanSpace ℝ (Fin n)) := (⋂ i, (S i)ᶜ) ∪ ⋃ i, Ebad i
  have hNbad : volume Nbad = 0 := by
    refine measure_union_null ?_ (measure_iUnion_null hEbad)
    refine le_antisymm (ge_of_tendsto' ENNReal.tendsto_inv_nat_nhds_zero fun i => ?_) zero_le
    exact (measure_mono (iInter_subset _ i)).trans (hSvol i).le
  let Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + ℓ)) := fun w => A (w, f w)
  have hΦ : LipschitzWith (‖A‖₊ * max 1 K) Φ :=
    A.lipschitzWith.comp (LipschitzWith.id.prodMk hf)
  have hΦnull : μHE[n] (Φ '' Nbad) = 0 := by
    refine le_antisymm ?_ zero_le
    calc μHE[n] (Φ '' Nbad) ≤ ((‖A‖₊ * max 1 K : ℝ≥0) : ℝ≥0∞) ^ n * μHE[n] Nbad :=
          LipschitzOnWith.euclideanHausdorffMeasure_image_le n hΦ.lipschitzOnWith
      _ = 0 := by rw [EuclideanSpace.euclideanHausdorffMeasure_eq_volume, hNbad, mul_zero]
  have hgood : ∀ᵐ x ∂(μHE[n] : Measure (EuclideanSpace ℝ (Fin (n + ℓ)))).restrict W,
      x ∉ Φ '' Nbad :=
    ae_restrict_of_ae (measure_eq_zero_iff_ae_notMem.1 hΦnull)
  filter_upwards [hgood, ae_restrict_mem₀ hθ.1] with x hx hxW x' hxx'
  have hx' : x' ∉ Nbad := fun h => hx ⟨x', h, (hA (x', f x')).trans hxx'.symm⟩
  simp only [Nbad, mem_union, mem_iInter, mem_compl_iff, not_or, not_forall, not_not,
    mem_iUnion, not_exists] at hx'
  obtain ⟨⟨i, hi⟩, hgoodi⟩ := hx'
  have hfi : f x' = G i x' := (hSG i x' hi).1
  have hψx : ψ i x' = x := by
    change A (x', G i x') = x
    rw [hA, ← hfi, hxx']
  have hdi : fderiv ℝ f x' = fderiv ℝ (G i) x' := (hSG i x' hi).2.fderiv
  have htan := hgoodi i
  simp only [Ebad, mem_ofPred_eq, not_not] at htan
  have h := htan (mem_univ _) (by rw [hψx]; exact hxW)
  rw [hψx] at h
  convert h using 1
  rw [hdi, ← Submodule.span_eq (LinearMap.range (fderiv ℝ (ψ i) x').toLinearMap),
    LinearMap.coe_range]
  congr 1
  ext y
  simp only [mem_range, ContinuousLinearMap.coe_coe, hψd, ContinuousLinearMap.coe_comp,
    Function.comp_apply, ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_id', id_eq, hA]

private theorem ae_restrict_of_forall_closedBall_subset
    {U M : Set (EuclideanSpace ℝ (Fin (n + ℓ)))} (hU : IsOpen U) (hMU : M ⊆ U)
    {p : EuclideanSpace ℝ (Fin (n + ℓ)) → Prop}
    (h : ∀ (c : EuclideanSpace ℝ (Fin (n + ℓ))) (r : ℝ), closedBall c r ⊆ U →
      ∀ᵐ x ∂(μHE[n] : Measure (EuclideanSpace ℝ (Fin (n + ℓ)))).restrict (M ∩ ball c r), p x) :
    ∀ᵐ x ∂(μHE[n] : Measure (EuclideanSpace ℝ (Fin (n + ℓ)))).restrict M, p x := by
  classical
  let qd : ℕ → EuclideanSpace ℝ (Fin (n + ℓ)) :=
    TopologicalSpace.denseSeq (EuclideanSpace ℝ (Fin (n + ℓ)))
  let s : ℕ → ℝ := fun b => 1 / ((b : ℝ) + 1)
  let Wp : ℕ × ℕ → Set (EuclideanSpace ℝ (Fin (n + ℓ))) := fun ab =>
    if closedBall (qd ab.1) (s ab.2) ⊆ U then M ∩ ball (qd ab.1) (s ab.2) else ∅
  have hcover : M = ⋃ ab, Wp ab := by
    apply Subset.antisymm
    · intro x hx
      obtain ⟨ε, hε, hεU⟩ := Metric.isOpen_iff.1 hU x (hMU hx)
      obtain ⟨b, hb⟩ := exists_nat_one_div_lt (show 0 < ε / 3 by positivity)
      have hsb : 0 < s b := by positivity
      obtain ⟨a, ha⟩ := Metric.denseRange_iff.1 (TopologicalSpace.denseRange_denseSeq _) x (s b) hsb
      have hsub : closedBall (qd a) (s b) ⊆ U := by
        intro y hy
        apply hεU
        rw [mem_ball]
        rw [mem_closedBall] at hy
        have := dist_triangle y (qd a) x
        rw [dist_comm] at ha
        change dist y (qd a) ≤ 1 / ((b : ℝ) + 1) at hy
        change dist (qd a) x < 1 / ((b : ℝ) + 1) at ha
        linarith
      refine mem_iUnion.2 ⟨(a, b), ?_⟩
      simp only [Wp, hsub, ↓reduceIte]
      exact ⟨hx, mem_ball.2 ha⟩
    · refine iUnion_subset fun ab => ?_
      simp only [Wp]
      split_ifs
      · exact inter_subset_left
      · exact empty_subset _
  have hrestr : (μHE[n] : Measure (EuclideanSpace ℝ (Fin (n + ℓ)))).restrict M =
      (μHE[n] : Measure (EuclideanSpace ℝ (Fin (n + ℓ)))).restrict (⋃ ab, Wp ab) := by
    rw [← hcover]
  rw [hrestr, ae_restrict_iUnion_iff]
  intro ab
  by_cases hab : closedBall (qd ab.1) (s ab.2) ⊆ U
  · simp only [Wp, hab, ↓reduceIte]
    exact h _ _ hab
  · simp only [Wp, hab, ↓reduceIte, Measure.restrict_empty, ae_zero, eventually_bot]

private theorem isLocallyIntegrableMultiplicity_inter_ball
    {U M : Set (EuclideanSpace ℝ (Fin (n + ℓ)))} {θ : EuclideanSpace ℝ (Fin (n + ℓ)) → ℝ}
    (hθ : isLocallyIntegrableMultiplicityOn n U M θ) {c : EuclideanSpace ℝ (Fin (n + ℓ))} {r : ℝ}
    (hcr : closedBall c r ⊆ U) :
    IsLocallyIntegrableMultiplicity n (M ∩ ball c r) θ := by
  obtain ⟨-, hMnull, hpos, hθm, hint⟩ := hθ
  refine ⟨hMnull.inter measurableSet_ball.nullMeasurableSet, fun x hx => hpos x hx.1,
    hθm.mono_measure (Measure.restrict_mono inter_subset_left le_rfl), fun K _ => ?_⟩
  exact (hint _ (isCompact_closedBall _ _) hcr).mono_set
    (fun y hy => ⟨hy.1.1, ball_subset_closedBall hy.1.2⟩)

theorem ae_hasWeightedApproximateTangentSpaceAt_of_lipschitzOnWith_graph
    {U M : Set (EuclideanSpace ℝ (Fin (n + ℓ)))} {θ : EuclideanSpace ℝ (Fin (n + ℓ)) → ℝ}
    (hU : IsOpen U) (hθ : isLocallyIntegrableMultiplicityOn n U M θ)
    (q : EuclideanSpace ℝ (Fin (n + ℓ)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + ℓ)))
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin ℓ)} {R : ℝ} {L : ℝ≥0}
    (hf : LipschitzOnWith L f (closedBall 0 R)) :
    ∀ᵐ x ∂(μHE[n] : Measure (EuclideanSpace ℝ (Fin (n + ℓ)))).restrict M,
      ∀ x' ∈ ball (0 : EuclideanSpace ℝ (Fin n)) R,
        x = q (EuclideanSpace.finAddEquivProd.symm (x', f x')) →
        HasWeightedApproximateTangentSpaceAt n M θ x (Submodule.span ℝ
          (range fun v => q (EuclideanSpace.finAddEquivProd.symm (v, fderiv ℝ f x' v)))) := by
  obtain ⟨g, hg, hfg⟩ := ((PiLp.lipschitzWith_ofLp 2 (fun _ : Fin ℓ => ℝ)).comp_lipschitzOnWith
    hf).extend_pi
  let f' : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin ℓ) := fun w => WithLp.toLp 2 (g w)
  have hf' : LipschitzWith _ f' := (PiLp.lipschitzWith_toLp 2 (fun _ : Fin ℓ => ℝ)).comp hg
  have hff' : EqOn f f' (closedBall 0 R) := by
    intro w hw
    change f w = WithLp.toLp 2 (g w)
    rw [← hfg hw]
    rfl
  refine ae_restrict_of_forall_closedBall_subset hU hθ.1 fun c r hcr => ?_
  have hW := isLocallyIntegrableMultiplicity_inter_ball hθ hcr
  filter_upwards [ae_hasWeightedApproximateTangentSpaceAt_of_lipschitzWith_graph hW q hf',
    ae_restrict_mem₀ hW.1] with x hx hxW x' hx' hxx'
  have hx'c : x' ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) R := ball_subset_closedBall hx'
  have hloc : f =ᶠ[𝓝 x'] f' := by
    filter_upwards [isOpen_ball.mem_nhds hx'] with w hw
    exact hff' (ball_subset_closedBall hw)
  have h := hx x' (by rw [← hff' hx'c]; exact hxx')
  rw [← hloc.fderiv_eq] at h
  exact hasWeightedApproximateTangentSpaceAt_of_inter_ball hxW.2 h

private theorem ae_hasWeightedApproximateTangentSpaceAt_range_fderiv
    {W : Set (EuclideanSpace ℝ (Fin (n + ℓ)))} {θ : EuclideanSpace ℝ (Fin (n + ℓ)) → ℝ}
    (hθ : IsLocallyIntegrableMultiplicity n W θ)
    {G : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + ℓ))}
    {c : ℕ → EuclideanSpace ℝ (Fin n)} {r : ℕ → ℝ} (hG : ∀ k, ContDiff ℝ 1 (G k))
    (hinj : ∀ k, ∀ b ∈ ball (c k) (r k), Function.Injective (fderiv ℝ (G k) b)) :
    ∀ᵐ x ∂(μHE[n] : Measure (EuclideanSpace ℝ (Fin (n + ℓ)))).restrict W,
      ∀ k, ∀ u ∈ ball (c k) (r k), G k u = x →
        HasWeightedApproximateTangentSpaceAt n W θ x
          (LinearMap.range (fderiv ℝ (G k) u).toLinearMap) := by
  have hchart := fun k => ae_hasWeightedApproximateTangentSpaceAt_and_hasLineDerivAt_chart n ℓ 0 W
    univ θ (fun _ => 0) (ball (c k) (r k)) (G k) hθ.1 hθ isOpen_univ (subset_univ _)
    (LipschitzWith.const (0 : EuclideanSpace ℝ (Fin 0))).locallyLipschitz.locallyLipschitzOn
    isOpen_ball (hG k).contDiffOn (hinj k)
  let Ebad : ℕ → Set (EuclideanSpace ℝ (Fin n)) := fun k => {u | ¬ (u ∈ ball (c k) (r k) →
    G k u ∈ W → HasWeightedApproximateTangentSpaceAt n W θ (G k u)
      (LinearMap.range (fderiv ℝ (G k) u).toLinearMap))}
  have hEbad : ∀ k, volume (Ebad k) = 0 := by
    intro k
    refine measure_mono_null (fun u hu => ?_) (ae_iff.1 (hchart k))
    intro h
    exact hu fun h1 h2 => (h h1 h2).1
  have himg : ∀ k, μHE[n] (G k '' (Ebad k ∩ ball (c k) (r k))) = 0 := by
    intro k
    rcases le_or_gt (r k) 0 with hr | hr
    · rw [ball_eq_empty.2 hr, inter_empty, image_empty, measure_empty]
    obtain ⟨v₀, -, hv₀⟩ := (isCompact_closedBall (c k) (r k)).exists_isMaxOn
      (nonempty_closedBall.2 hr.le) ((hG k).continuous_fderiv one_ne_zero).nnnorm.continuousOn
    have hLip : LipschitzOnWith ‖fderiv ℝ (G k) v₀‖₊ (G k) (ball (c k) (r k)) :=
      (convex_ball (c k) (r k)).lipschitzOnWith_of_nnnorm_fderiv_le
        (fun v _ => ((hG k).differentiable one_ne_zero).differentiableAt)
        (fun v hv => hv₀ (ball_subset_closedBall hv))
    refine le_antisymm ?_ zero_le
    calc μHE[n] (G k '' (Ebad k ∩ ball (c k) (r k)))
        ≤ (‖fderiv ℝ (G k) v₀‖₊ : ℝ≥0∞) ^ n * μHE[n] (Ebad k ∩ ball (c k) (r k)) :=
          LipschitzOnWith.euclideanHausdorffMeasure_image_le n (hLip.mono inter_subset_right)
      _ = 0 := by
          rw [EuclideanSpace.euclideanHausdorffMeasure_eq_volume,
            measure_mono_null inter_subset_left (hEbad k), mul_zero]
  have hnull : μHE[n] (⋃ k, G k '' (Ebad k ∩ ball (c k) (r k))) = 0 := measure_iUnion_null himg
  filter_upwards [ae_restrict_of_ae (measure_eq_zero_iff_ae_notMem.1 hnull),
    ae_restrict_mem₀ hθ.1] with x hx hxW k u hu hux
  subst hux
  have hgood : u ∉ Ebad k := fun hb => hx (mem_iUnion.2 ⟨k, u, ⟨hb, hu⟩, rfl⟩)
  simp only [Ebad, mem_ofPred_eq, not_not] at hgood
  exact hgood hu hxW

private theorem ae_hasWeightedApproximateTangentSpaceAt_range_fderiv_of_isOpen
    {U M : Set (EuclideanSpace ℝ (Fin (n + ℓ)))} {θ : EuclideanSpace ℝ (Fin (n + ℓ)) → ℝ}
    (hU : IsOpen U) (hθ : isLocallyIntegrableMultiplicityOn n U M θ)
    {G : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + ℓ))}
    {c : ℕ → EuclideanSpace ℝ (Fin n)} {r : ℕ → ℝ} (hG : ∀ k, ContDiff ℝ 1 (G k))
    (hinj : ∀ k, ∀ b ∈ ball (c k) (r k), Function.Injective (fderiv ℝ (G k) b)) :
    ∀ᵐ x ∂(μHE[n] : Measure (EuclideanSpace ℝ (Fin (n + ℓ)))).restrict M,
      ∀ k, ∀ u ∈ ball (c k) (r k), G k u = x →
        HasWeightedApproximateTangentSpaceAt n M θ x
          (LinearMap.range (fderiv ℝ (G k) u).toLinearMap) := by
  refine ae_restrict_of_forall_closedBall_subset hU hθ.1 fun c' r' hcr => ?_
  have hW := isLocallyIntegrableMultiplicity_inter_ball hθ hcr
  filter_upwards [ae_hasWeightedApproximateTangentSpaceAt_range_fderiv hW hG hinj,
    ae_restrict_mem₀ hW.1] with x hx hxW k u hu hux
  exact hasWeightedApproximateTangentSpaceAt_of_inter_ball hxW.2 (hx k u hu hux)

theorem exists_aestronglyMeasurable_weightedApproximateTangentField
    {U M : Set (EuclideanSpace ℝ (Fin (n + ℓ)))} {θ : EuclideanSpace ℝ (Fin (n + ℓ)) → ℝ}
    (hU : IsOpen U) (hM : CountablyRectifiable n M) (hθ : isLocallyIntegrableMultiplicityOn n U M θ) :
    ∃ T : EuclideanSpace ℝ (Fin (n + ℓ)) → Submodule ℝ (EuclideanSpace ℝ (Fin (n + ℓ))),
      AEStronglyMeasurable (fun x => (T x).starProjection)
          ((μHE[n] : Measure (EuclideanSpace ℝ (Fin (n + ℓ)))).restrict M) ∧
        ∀ᵐ x ∂(μHE[n] : Measure (EuclideanSpace ℝ (Fin (n + ℓ)))).restrict M,
          HasWeightedApproximateTangentSpaceAt n M θ x (T x) := by
  classical
  obtain ⟨Z₀, -, hZ₀, G, c, r, σ, hG, -, hσ, hinj, hlow, hcov⟩ :=
    exists_c1_immersion_ball_cover_of_countablyRectifiable hM
  let N : ℕ → Set (EuclideanSpace ℝ (Fin (n + ℓ))) := fun k => G k '' ball (c k) (r k)
  have hNm : ∀ k, MeasurableSet (N k) := fun k =>
    (chart_image_measurable_locally_finite (n + ℓ) n (G k) (ball (c k) (r k)) isOpen_ball (hG k)
      ⟨σ k, hσ k, hlow k⟩).1
  choose Tk hTkc hTk using fun k =>
    exists_continuousOn_approximateTangent_image_ball (hG k) (c k) (hσ k) (hlow k)
  have hTkeq : ∀ k, ∀ u ∈ ball (c k) (r k),
      Tk k (G k u) = LinearMap.range (fderiv ℝ (G k) u).toLinearMap := fun k u hu =>
    (hTk k (G k u) ⟨u, hu, rfl⟩).unique (chart_approx_tangent (n + ℓ) n (G k) (ball (c k) (r k))
      isOpen_ball (hG k) ⟨σ k, hσ k, hlow k⟩ u hu)
  let T : EuclideanSpace ℝ (Fin (n + ℓ)) → Submodule ℝ (EuclideanSpace ℝ (Fin (n + ℓ))) :=
    fun x => if h : ∃ k, x ∈ N k then Tk (Nat.find h) x else ⊥
  refine ⟨T, ?_, ?_⟩
  · let D : ℕ → Set (EuclideanSpace ℝ (Fin (n + ℓ))) := fun k => N k \ ⋃ j, ⋃ (_ : j < k), N j
    have hDm : ∀ k, MeasurableSet (D k) := fun k =>
      (hNm k).diff (MeasurableSet.iUnion fun j => MeasurableSet.iUnion fun _ => hNm j)
    have hDT : ∀ k, ∀ x ∈ D k, T x = Tk k x := by
      intro k x hx
      have h : ∃ k, x ∈ N k := ⟨k, hx.1⟩
      have hk : Nat.find h = k := by
        rw [Nat.find_eq_iff]
        exact ⟨hx.1, fun j hj hxj => hx.2 (mem_iUnion₂.2 ⟨j, hj, hxj⟩)⟩
      simp only [T, h, ↓reduceDIte, hk]
    have hMsub : M ⊆ Z₀ ∪ ⋃ k, D k := by
      intro x hx
      rcases hcov hx with h | h
      · exact Or.inl h
      · right
        have h' : ∃ k, x ∈ N k := mem_iUnion.1 h
        refine mem_iUnion.2 ⟨Nat.find h', Nat.find_spec h', fun hx' => ?_⟩
        obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.1 hx'
        exact Nat.find_min h' hj hxj
    refine AEStronglyMeasurable.mono_measure ?_ (Measure.restrict_mono hMsub le_rfl)
    rw [aestronglyMeasurable_union_iff, aestronglyMeasurable_iUnion_iff]
    refine ⟨?_, fun k => ?_⟩
    · rw [Measure.restrict_eq_zero.2 hZ₀]
      exact aestronglyMeasurable_zero_measure _
    · refine (((hTkc k).mono sdiff_subset).aestronglyMeasurable (hDm k)).congr ?_
      filter_upwards [ae_restrict_mem (hDm k)] with x hx
      rw [hDT k x hx]
  · filter_upwards [ae_hasWeightedApproximateTangentSpaceAt_range_fderiv_of_isOpen hU hθ hG hinj,
      ae_restrict_of_ae (measure_eq_zero_iff_ae_notMem.1 hZ₀), ae_restrict_mem₀ hθ.2.1]
      with x hx hxZ hxM
    rcases hcov hxM with h | h
    · exact absurd h hxZ
    have h' : ∃ k, x ∈ N k := mem_iUnion.1 h
    obtain ⟨u, hu, hux⟩ := Nat.find_spec h'
    have hP := hx (Nat.find h') u hu hux
    rw [← hTkeq _ u hu, hux] at hP
    simp only [T, h', ↓reduceDIte]
    exact hP

theorem ae_exists_hasWeightedApproximateTangentSpaceAt
    {U M : Set (EuclideanSpace ℝ (Fin (n + ℓ)))} {θ : EuclideanSpace ℝ (Fin (n + ℓ)) → ℝ}
    (hU : IsOpen U) (hM : CountablyRectifiable n M) (hθ : isLocallyIntegrableMultiplicityOn n U M θ) :
    ∀ᵐ x ∂(μHE[n] : Measure (EuclideanSpace ℝ (Fin (n + ℓ)))).restrict M,
      ∃ P : Submodule ℝ (EuclideanSpace ℝ (Fin (n + ℓ))),
        HasWeightedApproximateTangentSpaceAt n M θ x P := by
  obtain ⟨T, -, hT⟩ := exists_aestronglyMeasurable_weightedApproximateTangentField hU hM hθ
  filter_upwards [hT] with x hx
  exact ⟨T x, hx⟩

private theorem euclideanHausdorffMeasure_restrict_submodule_closedBall (hn : 0 < n)
    {P : Submodule ℝ (EuclideanSpace ℝ (Fin (n + ℓ)))} (hP : Module.finrank ℝ P = n) {s : ℝ}
    (hs : 0 ≤ s) :
    ((μHE[n] : Measure (EuclideanSpace ℝ (Fin (n + ℓ)))).restrict (P : Set _))
        (closedBall (0 : EuclideanSpace ℝ (Fin (n + ℓ))) s) =
      ENNReal.ofReal (euclideanUnitBallVolume n * s ^ n) := by
  have hrange : Set.range (P.subtypeₗᵢ : P → EuclideanSpace ℝ (Fin (n + ℓ))) = (P : Set _) := by
    ext x
    simp
  have hpre : (P.subtypeₗᵢ : P → EuclideanSpace ℝ (Fin (n + ℓ))) ⁻¹' closedBall 0 s =
      closedBall (0 : P) s := by
    ext x
    simp [mem_closedBall, dist_eq_norm]
  have h1 : ((μHE[n] : Measure (EuclideanSpace ℝ (Fin (n + ℓ)))).restrict (P : Set _))
      (closedBall (0 : EuclideanSpace ℝ (Fin (n + ℓ))) s) =
      (μHE[n] : Measure P) (closedBall (0 : P) s) := by
    rw [← hrange, ← P.subtypeₗᵢ.isometry.map_euclideanHausdorffMeasure,
      Measure.map_apply P.subtypeₗᵢ.continuous.measurable measurableSet_closedBall, hpre]
  have h2 : (μHE[n] : Measure P) (closedBall (0 : P) s) =
      (volume : Measure P) (closedBall (0 : P) s) := by
    rw [← InnerProductSpace.euclideanHausdorffMeasure_eq_volume (V := P),
      show (μHE[Module.finrank ℝ P] : Measure P) = (μHE[n] : Measure P) from by rw [hP]]
  have h3 : (volume : Measure P) (closedBall (0 : P) s) =
      ENNReal.ofReal (euclideanUnitBallVolume n * s ^ n) := by
    have hPn : 0 < Module.finrank ℝ P := by rw [hP]; exact hn
    let _ : Nontrivial P := Module.nontrivial_of_finrank_pos hPn
    rw [Measure.addHaar_closedBall (μ := (volume : Measure P)) (0 : P) hs, hP]
    have hunit : (volume : Measure P) (ball (0 : P) 1) =
        ENNReal.ofReal (euclideanUnitBallVolume n) := by
      rw [InnerProductSpace.volume_ball, hP]
      simp [euclideanUnitBallVolume]
    rw [hunit, ← ENNReal.ofReal_mul (pow_nonneg hs n)]
    congr 1
    ring
  rw [h1, h2, h3]

private theorem exists_cutoff {ε : ℝ} (hε : 0 < ε) :
    ∃ φ : C_c(EuclideanSpace ℝ (Fin (n + ℓ)), ℝ), (∀ z, 0 ≤ φ z ∧ φ z ≤ 1) ∧
      (∀ z, ‖z‖ ≤ 1 → φ z = 1) ∧ (∀ z, 1 + ε < ‖z‖ → φ z = 0) := by
  have hzero : ∀ z : EuclideanSpace ℝ (Fin (n + ℓ)), 1 + ε < ‖z‖ →
      min 1 (max 0 ((1 + ε - ‖z‖) / ε)) = 0 := by
    intro z hz
    have h : (1 + ε - ‖z‖) / ε ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hε.le
    rw [max_eq_left h, min_eq_right zero_le_one]
  refine ⟨⟨⟨fun z => min 1 (max 0 ((1 + ε - ‖z‖) / ε)),
    continuous_const.min (continuous_const.max ((continuous_const.sub continuous_norm).div_const ε))⟩,
    HasCompactSupport.intro (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin (n + ℓ))) (1 + ε))
      fun z hz => ?_⟩, fun z => ⟨?_, ?_⟩, fun z hz => ?_, fun z hz => hzero z hz⟩
  · rw [mem_closedBall_zero_iff, not_le] at hz
    exact hzero z hz
  · exact le_min zero_le_one (le_max_left _ _)
  · exact min_le_left _ _
  · have h : 1 ≤ (1 + ε - ‖z‖) / ε := by
      rw [le_div_iff₀ hε]
      linarith
    change min 1 (max 0 ((1 + ε - ‖z‖) / ε)) = 1
    rw [max_eq_right (zero_le_one.trans h), min_eq_left h]

private theorem tendsto_ofReal_of_squeeze {Q : ℝ → ℝ≥0∞} {t : ℝ}
    (h : ∀ ε : ℝ, 0 < ε → ∃ (lo hi : ℝ → ℝ) (cl ch : ℝ), Tendsto lo (𝓝[>] 0) (𝓝 cl) ∧
      Tendsto hi (𝓝[>] 0) (𝓝 ch) ∧ t / (1 + ε) ^ n ≤ cl ∧ ch ≤ t * (1 + ε) ^ n ∧
      ∀ᶠ r in 𝓝[>] (0 : ℝ), ENNReal.ofReal (lo r) ≤ Q r ∧ Q r ≤ ENNReal.ofReal (hi r)) :
    Tendsto Q (𝓝[>] 0) (𝓝 (ENNReal.ofReal t)) := by
  rw [tendsto_order]
  constructor
  · intro a ha
    have hcont : Tendsto (fun ε : ℝ => ENNReal.ofReal (t / (1 + ε) ^ n)) (𝓝[>] 0)
        (𝓝 (ENNReal.ofReal t)) := by
      apply ENNReal.tendsto_ofReal
      have h0 : Tendsto (fun ε : ℝ => t / (1 + ε) ^ n) (𝓝 0) (𝓝 (t / (1 + 0) ^ n)) :=
        tendsto_const_nhds.div ((tendsto_const_nhds.add tendsto_id).pow n) (by simp)
      rw [add_zero, one_pow, div_one] at h0
      exact h0.mono_left nhdsWithin_le_nhds
    obtain ⟨ε, hεa, hε⟩ := ((hcont.eventually (lt_mem_nhds ha)).and self_mem_nhdsWithin).exists
    obtain ⟨lo, hi, cl, ch, hlo, -, hcl, -, hev⟩ := h ε hε
    have hacl : a < ENNReal.ofReal cl := hεa.trans_le (ENNReal.ofReal_le_ofReal hcl)
    filter_upwards [hev, (ENNReal.tendsto_ofReal hlo).eventually (lt_mem_nhds hacl)]
      with r hr1 hr2
    exact hr2.trans_le hr1.1
  · intro b hb
    have hcont : Tendsto (fun ε : ℝ => ENNReal.ofReal (t * (1 + ε) ^ n)) (𝓝[>] 0)
        (𝓝 (ENNReal.ofReal t)) := by
      apply ENNReal.tendsto_ofReal
      have h0 : Tendsto (fun ε : ℝ => t * (1 + ε) ^ n) (𝓝 0) (𝓝 (t * (1 + 0) ^ n)) :=
        tendsto_const_nhds.mul ((tendsto_const_nhds.add tendsto_id).pow n)
      rw [add_zero, one_pow, mul_one] at h0
      exact h0.mono_left nhdsWithin_le_nhds
    obtain ⟨ε, hεb, hε⟩ := ((hcont.eventually (gt_mem_nhds hb)).and self_mem_nhdsWithin).exists
    obtain ⟨lo, hi, cl, ch, -, hhi, -, hch, hev⟩ := h ε hε
    have hchb : ENNReal.ofReal ch < b := (ENNReal.ofReal_le_ofReal hch).trans_lt hεb
    filter_upwards [hev, (ENNReal.tendsto_ofReal hhi).eventually (gt_mem_nhds hchb)]
      with r hr1 hr2
    exact hr1.2.trans_lt hr2

private theorem norm_blowUp (y z : EuclideanSpace ℝ (Fin (n + ℓ))) {r : ℝ} (hr : 0 < r) :
    ‖blowUp y r z‖ = ‖z - y‖ / r := by
  rw [blowUp, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hr.le), inv_mul_eq_div]

private theorem tendsto_weight_closedBall_div_of_hasWeightedApproximateTangentSpaceAt (hn : 0 < n)
    {U M : Set (EuclideanSpace ℝ (Fin (n + ℓ)))} {θ : EuclideanSpace ℝ (Fin (n + ℓ)) → ℝ}
    (hU : IsOpen U) (hθ : isLocallyIntegrableMultiplicityOn n U M θ)
    {y : EuclideanSpace ℝ (Fin (n + ℓ))} (hyM : y ∈ M) {P : Submodule ℝ (EuclideanSpace ℝ (Fin (n + ℓ)))}
    (hW : HasWeightedApproximateTangentSpaceAt n M θ y P) :
    Tendsto (fun r : ℝ => ((μHE[n] : Measure (EuclideanSpace ℝ (Fin (n + ℓ)))).restrict M).withDensity
        (fun x => ENNReal.ofReal (θ x)) (closedBall y r) /
          ENNReal.ofReal (euclideanUnitBallVolume n * r ^ n)) (𝓝[>] 0) (𝓝 (ENNReal.ofReal (θ y))) := by
  obtain ⟨hMU, hMnull, hpos, -, hint⟩ := hθ
  have hω : 0 < euclideanUnitBallVolume n := euclideanUnitBallVolume_pos n
  obtain ⟨r₁, hr₁, hr₁U⟩ := Metric.isOpen_iff.1 hU y (hMU hyM)
  have hKU : closedBall y (r₁ / 2) ⊆ U :=
    (closedBall_subset_ball (half_lt_self hr₁)).trans hr₁U
  have hMK : NullMeasurableSet (M ∩ closedBall y (r₁ / 2)) (μHE[n] : Measure (EuclideanSpace ℝ (Fin (n + ℓ)))) :=
    hMnull.inter measurableSet_closedBall.nullMeasurableSet
  set g : EuclideanSpace ℝ (Fin (n + ℓ)) → ℝ := (M ∩ closedBall y (r₁ / 2)).indicator θ with hgdef
  have hgi : Integrable g (μHE[n] : Measure (EuclideanSpace ℝ (Fin (n + ℓ)))) :=
    (hint _ (isCompact_closedBall y _) hKU).integrable_indicator₀ hMK
  have hg0 : ∀ z, 0 ≤ g z := fun z => by
    by_cases hz : z ∈ M ∩ closedBall y (r₁ / 2)
    · rw [hgdef, indicator_of_mem hz]
      exact (hpos z hz.1).le
    · rw [hgdef, indicator_of_notMem hz]
  have hwt : ∀ s, s ≤ r₁ / 2 → ((μHE[n] : Measure (EuclideanSpace ℝ (Fin (n + ℓ)))).restrict M).withDensity
      (fun x => ENNReal.ofReal (θ x)) (closedBall y s) = ∫⁻ z, ENNReal.ofReal
        ((closedBall y s).indicator g z) ∂(μHE[n] : Measure (EuclideanSpace ℝ (Fin (n + ℓ)))) := by
    intro s hs
    rw [withDensity_apply _ measurableSet_closedBall, Measure.restrict_restrict measurableSet_closedBall,
      ← lintegral_indicator₀ (measurableSet_closedBall.nullMeasurableSet.inter hMnull)]
    refine lintegral_congr fun z => ?_
    by_cases hzB : z ∈ closedBall y s
    · by_cases hzM : z ∈ M
      · rw [indicator_of_mem (Set.mem_inter hzB hzM), indicator_of_mem hzB, hgdef,
          indicator_of_mem (Set.mem_inter hzM (closedBall_subset_closedBall hs hzB))]
      · rw [indicator_of_notMem (fun h : z ∈ closedBall y s ∩ M => hzM h.2), indicator_of_mem hzB,
          hgdef, indicator_of_notMem (fun h : z ∈ M ∩ closedBall y (r₁ / 2) => hzM h.1),
          ENNReal.ofReal_zero]
    · rw [indicator_of_notMem (fun h : z ∈ closedBall y s ∩ M => hzB h.1),
        indicator_of_notMem hzB, ENNReal.ofReal_zero]
  refine tendsto_ofReal_of_squeeze (n := n) fun ε hε => ?_
  obtain ⟨φ, hφ01, hφ1, hφ0⟩ := exists_cutoff (n := n) (ℓ := ℓ) hε
  have hε1 : 0 < 1 + ε := by linarith
  have := Rectifiable.regular_euclideanHausdorffMeasure_restrict_submodule hW.1
  have hφi : Integrable φ ((μHE[n] : Measure (EuclideanSpace ℝ (Fin (n + ℓ)))).restrict
      (P : Set (EuclideanSpace ℝ (Fin (n + ℓ))))) :=
    φ.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport
  have hball : ∀ s : ℝ, 0 ≤ s → Integrable
      ((closedBall (0 : EuclideanSpace ℝ (Fin (n + ℓ))) s).indicator (1 : EuclideanSpace ℝ (Fin (n + ℓ)) → ℝ))
      ((μHE[n] : Measure (EuclideanSpace ℝ (Fin (n + ℓ)))).restrict
        (P : Set (EuclideanSpace ℝ (Fin (n + ℓ))))) := fun s hs =>
    (integrableOn_const (by
      rw [euclideanHausdorffMeasure_restrict_submodule_closedBall hn hW.1 hs]
      exact ENNReal.ofReal_ne_top)).integrable_indicator measurableSet_closedBall
  have hPlo : euclideanUnitBallVolume n ≤
      ∫ z in (P : Set (EuclideanSpace ℝ (Fin (n + ℓ)))), φ z ∂(μHE[n] : Measure _) := by
    have hle : (closedBall (0 : EuclideanSpace ℝ (Fin (n + ℓ))) 1).indicator
        (1 : EuclideanSpace ℝ (Fin (n + ℓ)) → ℝ) ≤ φ := fun z => by
      by_cases hz : z ∈ closedBall (0 : EuclideanSpace ℝ (Fin (n + ℓ))) 1
      · rw [indicator_of_mem hz, Pi.one_apply, hφ1 z (mem_closedBall_zero_iff.1 hz)]
      · rw [indicator_of_notMem hz]
        exact (hφ01 z).1
    have h := integral_mono (hball 1 zero_le_one) hφi hle
    rwa [integral_indicator_one measurableSet_closedBall, measureReal_def,
      euclideanHausdorffMeasure_restrict_submodule_closedBall hn hW.1 zero_le_one, one_pow, mul_one,
      ENNReal.toReal_ofReal hω.le] at h
  have hPhi : ∫ z in (P : Set (EuclideanSpace ℝ (Fin (n + ℓ)))), φ z ∂(μHE[n] : Measure _) ≤
      euclideanUnitBallVolume n * (1 + ε) ^ n := by
    have hle : (φ : EuclideanSpace ℝ (Fin (n + ℓ)) → ℝ) ≤
        (closedBall (0 : EuclideanSpace ℝ (Fin (n + ℓ))) (1 + ε)).indicator 1 := fun z => by
      by_cases hz : z ∈ closedBall (0 : EuclideanSpace ℝ (Fin (n + ℓ))) (1 + ε)
      · rw [indicator_of_mem hz, Pi.one_apply]
        exact (hφ01 z).2
      · rw [indicator_of_notMem hz, hφ0 z (by rwa [mem_closedBall_zero_iff, not_le] at hz)]
    have h := integral_mono hφi (hball (1 + ε) hε1.le) hle
    rwa [integral_indicator_one measurableSet_closedBall, measureReal_def,
      euclideanHausdorffMeasure_restrict_submodule_closedBall hn hW.1 hε1.le,
      ENNReal.toReal_ofReal (mul_nonneg hω.le (pow_nonneg hε1.le n))] at h
  have hφc : ∀ r : ℝ, Continuous fun z => φ (blowUp y r z) :=
    fun r => (map_continuous φ).comp (by unfold blowUp; fun_prop)
  have hJi : ∀ r : ℝ, Integrable (fun z => φ (blowUp y r z) * g z)
      (μHE[n] : Measure (EuclideanSpace ℝ (Fin (n + ℓ)))) :=
    fun r => hgi.bdd_mul (hφc r).aestronglyMeasurable (Eventually.of_forall fun z => by
      rw [Real.norm_of_nonneg (hφ01 _).1]; exact (hφ01 _).2)
  have hJ0 : ∀ r : ℝ, ENNReal.ofReal (∫ z, φ (blowUp y r z) * g z
      ∂(μHE[n] : Measure (EuclideanSpace ℝ (Fin (n + ℓ))))) =
      ∫⁻ z, ENNReal.ofReal (φ (blowUp y r z) * g z)
        ∂(μHE[n] : Measure (EuclideanSpace ℝ (Fin (n + ℓ)))) := fun r =>
    ofReal_integral_eq_lintegral_ofReal (hJi r)
      (Eventually.of_forall fun z => mul_nonneg (hφ01 _).1 (hg0 z))
  have hIJ : ∀ r : ℝ, 0 < r → r * (1 + ε) ≤ r₁ / 2 →
      ∫ z in blowUp y r '' M, φ z * θ (y + r • z) ∂(μHE[n] : Measure (EuclideanSpace ℝ (Fin (n + ℓ)))) =
      (r ^ n)⁻¹ * ∫ z, φ (blowUp y r z) * g z ∂(μHE[n] : Measure (EuclideanSpace ℝ (Fin (n + ℓ)))) := by
    intro r hr hrK
    refine (blowup_set_integral_image (n + ℓ) n y r M (fun z => φ z * θ (y + r • z)) hr).trans ?_
    congr 1
    rw [← integral_indicator₀ hMnull]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    have hyz : y + r • blowUp y r z = z := by
      simp only [blowUp, smul_smul, mul_inv_cancel₀ hr.ne', one_smul, add_sub_cancel]
    by_cases hzM : z ∈ M
    · rw [indicator_of_mem hzM]
      dsimp only
      rw [hyz]
      by_cases hzK : z ∈ closedBall y (r₁ / 2)
      · rw [hgdef, indicator_of_mem (Set.mem_inter hzM hzK)]
      · rw [hφ0 _ ?_, zero_mul, zero_mul]
        rw [norm_blowUp y z hr, lt_div_iff₀ hr]
        rw [mem_closedBall, dist_eq_norm, not_le] at hzK
        linarith
    · rw [indicator_of_notMem hzM]
      simp only [hgdef, indicator_of_notMem (fun h : z ∈ M ∩ closedBall y (r₁ / 2) => hzM h.1), mul_zero]
  refine ⟨fun r => (1 + ε)⁻¹ ^ n * (∫ z in blowUp y (r / (1 + ε)) '' M,
      φ z * θ (y + (r / (1 + ε)) • z) ∂(μHE[n] : Measure (EuclideanSpace ℝ (Fin (n + ℓ))))) /
      euclideanUnitBallVolume n,
    fun r => (∫ z in blowUp y r '' M, φ z * θ (y + r • z)
      ∂(μHE[n] : Measure (EuclideanSpace ℝ (Fin (n + ℓ))))) / euclideanUnitBallVolume n,
    (1 + ε)⁻¹ ^ n * (θ y * ∫ z in (P : Set (EuclideanSpace ℝ (Fin (n + ℓ)))), φ z ∂(μHE[n] : Measure _)) /
      euclideanUnitBallVolume n,
    θ y * (∫ z in (P : Set (EuclideanSpace ℝ (Fin (n + ℓ)))), φ z ∂(μHE[n] : Measure _)) /
      euclideanUnitBallVolume n,
    ?_, ?_, ?_, ?_, ?_⟩
  · have hdiv : Tendsto (fun r : ℝ => r / (1 + ε)) (𝓝[>] 0) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have hc : Continuous fun r : ℝ => r / (1 + ε) := by fun_prop
        exact (hc.tendsto' 0 0 (zero_div _)).mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with r hr
        exact div_pos hr hε1
    exact (((hW.2 φ).comp hdiv).const_mul _).div_const _
  · exact (hW.2 φ).div_const _
  · rw [div_le_div_iff₀ (pow_pos hε1 n) hω]
    calc θ y * euclideanUnitBallVolume n
        = (1 + ε)⁻¹ ^ n * (θ y * euclideanUnitBallVolume n) * (1 + ε) ^ n := by
          rw [inv_pow]
          field_simp
      _ ≤ (1 + ε)⁻¹ ^ n * (θ y * ∫ z in (P : Set (EuclideanSpace ℝ (Fin (n + ℓ)))), φ z
            ∂(μHE[n] : Measure _)) * (1 + ε) ^ n := by
          have := hpos y hyM
          gcongr
  · rw [div_le_iff₀ hω]
    have := hpos y hyM
    calc θ y * (∫ z in (P : Set (EuclideanSpace ℝ (Fin (n + ℓ)))), φ z ∂(μHE[n] : Measure _))
        ≤ θ y * (euclideanUnitBallVolume n * (1 + ε) ^ n) := by gcongr
      _ = θ y * (1 + ε) ^ n * euclideanUnitBallVolume n := by ring
  · filter_upwards [Ioo_mem_nhdsGT (show 0 < r₁ / 2 / (1 + ε) by positivity)] with r hr
    obtain ⟨hr0, hrK⟩ := hr
    have hrK' : r * (1 + ε) ≤ r₁ / 2 := ((lt_div_iff₀ hε1).1 hrK).le
    have hrr : r ≤ r₁ / 2 := le_trans (le_mul_of_one_le_right hr0.le (by linarith)) hrK'
    have hr'0 : 0 < r / (1 + ε) := div_pos hr0 hε1
    have hr'K : r / (1 + ε) * (1 + ε) ≤ r₁ / 2 := by
      rw [div_mul_cancel₀ _ hε1.ne']
      exact hrr
    have hωr : 0 < euclideanUnitBallVolume n * r ^ n := mul_pos hω (pow_pos hr0 n)
    constructor
    · rw [hIJ _ hr'0 hr'K, hwt r hrr]
      have hlo : ENNReal.ofReal (∫ z, φ (blowUp y (r / (1 + ε)) z) * g z
          ∂(μHE[n] : Measure (EuclideanSpace ℝ (Fin (n + ℓ))))) ≤
          ∫⁻ z, ENNReal.ofReal ((closedBall y r).indicator g z)
            ∂(μHE[n] : Measure (EuclideanSpace ℝ (Fin (n + ℓ)))) := by
        rw [hJ0]
        refine lintegral_mono fun z => ?_
        by_cases hz : z ∈ closedBall y r
        · rw [indicator_of_mem hz]
          exact ENNReal.ofReal_le_ofReal (mul_le_of_le_one_left (hg0 z) (hφ01 _).2)
        · rw [hφ0 _ ?_, zero_mul, ENNReal.ofReal_zero]
          · exact zero_le
          · rw [norm_blowUp y z hr'0, lt_div_iff₀ hr'0, mul_comm, div_mul_cancel₀ _ hε1.ne']
            rw [mem_closedBall, dist_eq_norm, not_le] at hz
            exact hz
      refine le_trans (le_of_eq ?_) (ENNReal.div_le_div_right hlo _)
      rw [← ENNReal.ofReal_div_of_pos hωr]
      congr 1
      have hscal : (1 + ε)⁻¹ ^ n * ((r / (1 + ε)) ^ n)⁻¹ = (r ^ n)⁻¹ := by
        rw [div_pow, inv_div, inv_pow, ← mul_div_assoc, inv_mul_cancel₀ (pow_ne_zero n hε1.ne'),
          one_div]
      rw [← mul_assoc, hscal, inv_mul_eq_div, div_div, mul_comm (r ^ n)]
    · rw [hIJ r hr0 hrK', hwt r hrr]
      have hhi : ∫⁻ z, ENNReal.ofReal ((closedBall y r).indicator g z)
            ∂(μHE[n] : Measure (EuclideanSpace ℝ (Fin (n + ℓ)))) ≤
          ENNReal.ofReal (∫ z, φ (blowUp y r z) * g z
            ∂(μHE[n] : Measure (EuclideanSpace ℝ (Fin (n + ℓ))))) := by
        rw [hJ0]
        refine lintegral_mono fun z => ?_
        by_cases hz : z ∈ closedBall y r
        · rw [indicator_of_mem hz, hφ1 _ ?_, one_mul]
          rw [norm_blowUp y z hr0, div_le_one hr0]
          rw [mem_closedBall, dist_eq_norm] at hz
          exact hz
        · rw [indicator_of_notMem hz, ENNReal.ofReal_zero]
          exact zero_le
      refine le_trans (ENNReal.div_le_div_right hhi _) (le_of_eq ?_)
      rw [← ENNReal.ofReal_div_of_pos hωr]
      congr 1
      field_simp

theorem hasDimensionalDensityAt_of_hasWeightedApproximateTangentSpaceAt (hn : 0 < n)
    {U M : Set (EuclideanSpace ℝ (Fin (n + ℓ)))} {θ : EuclideanSpace ℝ (Fin (n + ℓ)) → ℝ}
    (hU : IsOpen U) (hθ : isLocallyIntegrableMultiplicityOn n U M θ)
    {y : EuclideanSpace ℝ (Fin (n + ℓ))} (hyM : y ∈ M) {P : Submodule ℝ (EuclideanSpace ℝ (Fin (n + ℓ)))}
    (hW : HasWeightedApproximateTangentSpaceAt n M θ y P) :
    HasDimensionalDensityAt (((μHE[n] : Measure (EuclideanSpace ℝ (Fin (n + ℓ)))).restrict M).withDensity
      (fun x => ENNReal.ofReal (θ x))).toOuterMeasure n (Nat.cast_nonneg n) univ y
      (ENNReal.ofReal (θ y)) := by
  have hvol : realUnitBallVolume (n : ℝ) (Nat.cast_nonneg n) =
      ENNReal.ofReal (euclideanUnitBallVolume n) := by
    rw [realUnitBallVolume_eq, euclideanUnitBallVolume]
    congr 1
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul Real.pi_pos.le]
    congr 2
    ring
  refine (tendsto_weight_closedBall_div_of_hasWeightedApproximateTangentSpaceAt hn hU hθ hyM hW).congr'
    ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  rw [dimensionalDensityQuotient, univ_inter, hvol, ENNReal.rpow_natCast,
    ← ENNReal.ofReal_pow (le_of_lt hr),
    ← ENNReal.ofReal_mul (euclideanUnitBallVolume_pos n).le]
  rfl

theorem ae_hasDimensionalDensityAt_withDensity (hn : 0 < n)
    {U M : Set (EuclideanSpace ℝ (Fin (n + ℓ)))} {θ : EuclideanSpace ℝ (Fin (n + ℓ)) → ℝ}
    (hU : IsOpen U) (hM : CountablyRectifiable n M) (hθ : isLocallyIntegrableMultiplicityOn n U M θ) :
    ∀ᵐ x ∂(μHE[n] : Measure (EuclideanSpace ℝ (Fin (n + ℓ)))).restrict M,
      HasDimensionalDensityAt (((μHE[n] : Measure (EuclideanSpace ℝ (Fin (n + ℓ)))).restrict M).withDensity
        (fun x => ENNReal.ofReal (θ x))).toOuterMeasure n (Nat.cast_nonneg n) univ x
        (ENNReal.ofReal (θ x)) := by
  filter_upwards [ae_exists_hasWeightedApproximateTangentSpaceAt hU hM hθ, ae_restrict_mem₀ hθ.2.1]
    with x hx hxM
  obtain ⟨P, hP⟩ := hx
  exact hasDimensionalDensityAt_of_hasWeightedApproximateTangentSpaceAt hn hU hθ hxM hP

end DifferentialGeometry.Analysis.GeometricMeasure.Varifold

end
