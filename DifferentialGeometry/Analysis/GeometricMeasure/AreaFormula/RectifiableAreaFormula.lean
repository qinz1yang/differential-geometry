/-
Copyright (c) 2026 Zhengyang Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhengyang Zhang
-/
module

public import DifferentialGeometry.Analysis.GeometricMeasure.Rectifiable.ChartTangentDifferential
public import DifferentialGeometry.Analysis.GeometricMeasure.Rectifiable.SubmanifoldCover

@[expose] public section

open Filter MeasureTheory Module Set
open scoped CompactlySupported ENNReal NNReal Topology


namespace DifferentialGeometry.Analysis.GeometricMeasure.AreaFormula

open DifferentialGeometry.Analysis.GeometricMeasure.Submanifold
open DifferentialGeometry.Analysis.GeometricMeasure.Rectifiable


open Classical in
private noncomputable def approxTangentPlane (n : ℕ) {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (M : Set E) (θ : E → ℝ) (x : E) : Submodule ℝ E :=
  if h : ∃ P : Submodule ℝ E, HasWeightedApproximateTangentSpaceAt n M θ x P then h.choose else ⊥

open Classical in
private noncomputable def tangentialDifferential {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (T : Submodule ℝ E) (f : E → F) (x : E) : T →L[ℝ] F :=
  if h : ∃ L : T →L[ℝ] F, HasTangentialDifferentialAt T f x L then h.choose else 0

private theorem approxTangentPlane_eq_of_has {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {M : Set E} {θ : E → ℝ} {x : E} {P : Submodule ℝ E}
    (hθ : θ x ≠ 0) (hP : HasWeightedApproximateTangentSpaceAt n M θ x P) :
    approxTangentPlane n M θ x = P := by
  have hex : ∃ Q : Submodule ℝ E, HasWeightedApproximateTangentSpaceAt n M θ x Q := ⟨P, hP⟩
  unfold approxTangentPlane
  rw [dite_eq_left hex]
  exact HasWeightedApproximateTangentSpaceAt.unique hθ hex.choose_spec hP

private theorem tangentialDifferential_eq_of_has {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    {T : Submodule ℝ E} {f : E → F} {x : E} {L : T →L[ℝ] F}
    (hL : HasTangentialDifferentialAt T f x L) :
    tangentialDifferential T f x = L := by
  have hex : ∃ L' : T →L[ℝ] F, HasTangentialDifferentialAt T f x L' := ⟨L, hL⟩
  unfold tangentialDifferential
  rw [dite_eq_left hex]
  exact ContinuousLinearMap.ext fun τ ↦ (hex.choose_spec τ).unique (hL τ)










private theorem euclideanHausdorffMeasure_image_eq_zero_of_locallyLipschitzOn : ∀ (N P n : ℕ)
    (U Z : Set (EuclideanSpace ℝ (Fin N))) (f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin P)), LocallyLipschitzOn U f → Z ⊆ U → μHE[n] Z = 0 →
    μHE[n] (f '' Z) = 0 := by
  intro N P n U Z f hf hZU hZ
  have hloc : ∀ x ∈ Z, ∃ o : Set (EuclideanSpace ℝ (Fin N)), IsOpen o ∧ x ∈ o ∧
      ∃ K : ℝ≥0, LipschitzOnWith K f (o ∩ U) := by
    intro x hx
    obtain ⟨K, t, ht, hK⟩ := hf (hZU hx)
    obtain ⟨o, ho, hxo, hot⟩ := mem_nhdsWithin.mp ht
    exact ⟨o, ho, hxo, K, hK.mono hot⟩
  choose! o ho hxo K hK using hloc
  obtain ⟨T, hTZ, hTc, hTo⟩ := TopologicalSpace.isOpen_biUnion_countable Z o ho
  have hcover : f '' Z ⊆ ⋃ x ∈ T, f '' (Z ∩ o x) := by
    rintro _ ⟨z, hz, rfl⟩
    have hzT : z ∈ ⋃ x ∈ T, o x := by
      rw [hTo]
      exact mem_biUnion hz (hxo z hz)
    obtain ⟨x, hxT, hzx⟩ := mem_iUnion₂.mp hzT
    exact mem_iUnion₂.mpr ⟨x, hxT, z, ⟨hz, hzx⟩, rfl⟩
  have hpiece : ∀ x ∈ T, μHE[n] (f '' (Z ∩ o x)) = 0 := by
    intro x hx
    have hL : LipschitzOnWith (K x) f (Z ∩ o x) :=
      (hK x (hTZ hx)).mono fun z hz ↦ ⟨hz.2, hZU hz.1⟩
    have h := LipschitzOnWith.euclideanHausdorffMeasure_image_le n hL
    rw [measure_mono_null inter_subset_left hZ, mul_zero] at h
    exact nonpos_iff_eq_zero.mp h
  exact measure_mono_null hcover ((measure_biUnion_null_iff hTc).2 hpiece)











private theorem exists_biLipschitz_chart_cover_of_submanifold_cover : ∀ (n N p : ℕ) (M U N₀ : Set (EuclideanSpace ℝ (Fin N))) (S : ℕ → Set (EuclideanSpace ℝ (Fin N))) (f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin p)), IsOpen U → M ⊆ U → LocallyLipschitzOn U f → (∀ j, IsC1EmbeddedSubmanifold n (S j)) → M ⊆ N₀ ∪ ⋃ j, S j → ∃ (V D : ℕ → Set (EuclideanSpace ℝ (Fin n))) (ψ : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin N)) (K C : ℕ → ℝ≥0), (∀ α, IsOpen (V α) ∧ ContDiffOn ℝ 1 (ψ α) (V α) ∧ (∀ u ∈ V α, Function.Injective (fderiv ℝ (ψ α) u)) ∧ IsCompact (D α) ∧ D α ⊆ V α ∧ LipschitzOnWith (K α) (ψ α) (D α) ∧ (∀ u ∈ D α, ∀ v ∈ D α, dist u v ≤ (C α : ℝ) * dist (ψ α u) (ψ α v)) ∧ LipschitzOnWith (K α) (f ∘ ψ α) (D α)) ∧ M ⊆ N₀ ∪ ⋃ α, ψ α '' D α := by
  intro n N p M U N₀ S f hU hMU hf hS hcov
  classical
  have goodBall : ∀ (V : Set (EuclideanSpace ℝ (Fin n))) (ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin N)), IsOpen V → ContDiffOn ℝ 1 ψ V →
      (∀ u ∈ V, Function.Injective (fderiv ℝ ψ u)) → ∀ u₀ ∈ V, ψ u₀ ∈ U →
      ∃ r > 0, Metric.closedBall u₀ r ⊆ V ∧ ∃ K C : ℝ≥0,
        LipschitzOnWith K ψ (Metric.closedBall u₀ r) ∧
        (∀ u ∈ Metric.closedBall u₀ r, ∀ v ∈ Metric.closedBall u₀ r,
          dist u v ≤ (C : ℝ) * dist (ψ u) (ψ v)) ∧
        LipschitzOnWith K (f ∘ ψ) (Metric.closedBall u₀ r) := by
    intro V ψ hV hψC hInj u₀ hu₀ hx₀
    set A := fderiv ℝ ψ u₀ with hA
    obtain ⟨KA, hKA0, hKA⟩ := LinearMap.exists_antilipschitzWith A.toLinearMap
      (LinearMap.ker_eq_bot.mpr (hInj u₀ hu₀))
    have hKA0' : (0 : ℝ) < KA := by exact_mod_cast hKA0
    set m : ℝ := (KA : ℝ)⁻¹ with hm
    have hm0 : 0 < m := inv_pos.mpr hKA0'
    have hAlow : ∀ w : EuclideanSpace ℝ (Fin n), m * ‖w‖ ≤ ‖A w‖ := by
      intro w
      have h1 : dist w 0 ≤ KA * dist (A.toLinearMap w) (A.toLinearMap 0) := hKA.le_mul_dist w 0
      rw [map_zero, dist_zero_right, dist_zero_right] at h1
      have h2 : ‖w‖ ≤ KA * ‖A w‖ := h1
      rw [hm, inv_mul_le_iff₀ hKA0']
      exact h2
    have hcont : ContinuousOn (fun z ↦ fderiv ℝ ψ z) V :=
      hψC.continuousOn_fderiv_of_isOpen hV le_rfl
    have hcontAt : ContinuousAt (fun z ↦ fderiv ℝ ψ z) u₀ := hcont.continuousAt (hV.mem_nhds hu₀)
    obtain ⟨δ₁, hδ₁, hδ₁'⟩ := Metric.continuousAt_iff.mp hcontAt (m / 2) (half_pos hm0)
    obtain ⟨δ₂, hδ₂, hδ₂'⟩ := Metric.isOpen_iff.mp hV u₀ hu₀
    obtain ⟨Lf, t, ht, hLf⟩ := hf hx₀
    rw [hU.nhdsWithin_eq hx₀] at ht
    obtain ⟨s, hs, hst⟩ := Metric.mem_nhds_iff.mp ht
    have hψcontAt : ContinuousAt ψ u₀ := hψC.continuousOn.continuousAt (hV.mem_nhds hu₀)
    obtain ⟨δ₃, hδ₃, hδ₃'⟩ := Metric.continuousAt_iff.mp hψcontAt s hs
    set r := min (min δ₁ δ₂) δ₃ / 2 with hr
    have hmin0 : 0 < min (min δ₁ δ₂) δ₃ := lt_min (lt_min hδ₁ hδ₂) hδ₃
    have hr0 : 0 < r := by rw [hr]; linarith
    have hrmin : r < min (min δ₁ δ₂) δ₃ := by rw [hr]; linarith
    have hrlt : ∀ u ∈ Metric.closedBall u₀ r,
        dist u u₀ < δ₁ ∧ dist u u₀ < δ₂ ∧ dist u u₀ < δ₃ := by
      intro u hu
      have hu' : dist u u₀ < min (min δ₁ δ₂) δ₃ :=
        lt_of_le_of_lt (Metric.mem_closedBall.mp hu) hrmin
      simp only [lt_min_iff] at hu'
      exact ⟨hu'.1.1, hu'.1.2, hu'.2⟩
    have hBV : Metric.closedBall u₀ r ⊆ V := fun u hu ↦ hδ₂' (Metric.mem_ball.mpr (hrlt u hu).2.1)
    have hdiffB : ∀ z ∈ Metric.closedBall u₀ r, DifferentiableAt ℝ ψ z := fun z hz ↦
      ((hψC.differentiableOn one_ne_zero) z (hBV hz)).differentiableAt (hV.mem_nhds (hBV hz))
    have hMV : ∀ u ∈ Metric.closedBall u₀ r, ∀ v ∈ Metric.closedBall u₀ r,
        ‖(ψ u - A u) - (ψ v - A v)‖ ≤ m / 2 * ‖u - v‖ := by
      intro u hu v hv
      have hg : ∀ z ∈ Metric.closedBall u₀ r, DifferentiableAt ℝ (fun z ↦ ψ z - A z) z :=
        fun z hz ↦ (hdiffB z hz).sub A.differentiableAt
      have hbound : ∀ z ∈ Metric.closedBall u₀ r, ‖fderiv ℝ (fun z ↦ ψ z - A z) z‖ ≤ m / 2 := by
        intro z hz
        rw [fderiv_fun_sub (hdiffB z hz) A.differentiableAt, A.fderiv, ← dist_eq_norm]
        exact (hδ₁' (hrlt z hz).1).le
      exact Convex.norm_image_sub_le_of_norm_fderiv_le hg hbound (convex_closedBall u₀ r) hv hu
    have hupper : ∀ u ∈ Metric.closedBall u₀ r, ∀ v ∈ Metric.closedBall u₀ r,
        dist (ψ u) (ψ v) ≤ (‖A‖ + m / 2) * dist u v := by
      intro u hu v hv
      rw [dist_eq_norm, dist_eq_norm]
      have h1 := hMV u hu v hv
      have h2 : ‖A (u - v)‖ ≤ ‖A‖ * ‖u - v‖ := A.le_opNorm _
      have h3 : ψ u - ψ v = ((ψ u - A u) - (ψ v - A v)) + A (u - v) := by rw [map_sub]; abel
      calc ‖ψ u - ψ v‖ = ‖((ψ u - A u) - (ψ v - A v)) + A (u - v)‖ := by rw [← h3]
        _ ≤ ‖(ψ u - A u) - (ψ v - A v)‖ + ‖A (u - v)‖ := norm_add_le _ _
        _ ≤ m / 2 * ‖u - v‖ + ‖A‖ * ‖u - v‖ := add_le_add h1 h2
        _ = (‖A‖ + m / 2) * ‖u - v‖ := by ring
    have hlower : ∀ u ∈ Metric.closedBall u₀ r, ∀ v ∈ Metric.closedBall u₀ r,
        dist u v ≤ ((2 * KA : ℝ≥0) : ℝ) * dist (ψ u) (ψ v) := by
      intro u hu v hv
      rw [dist_eq_norm, dist_eq_norm]
      have h1 := hMV u hu v hv
      have h2 := hAlow (u - v)
      have h3 : A (u - v) = (ψ u - ψ v) - ((ψ u - A u) - (ψ v - A v)) := by rw [map_sub]; abel
      have h4 : ‖A (u - v)‖ ≤ ‖ψ u - ψ v‖ + m / 2 * ‖u - v‖ := by
        rw [h3]; exact (norm_sub_le _ _).trans (add_le_add le_rfl h1)
      have h5 : m / 2 * ‖u - v‖ ≤ ‖ψ u - ψ v‖ := by linarith
      have hKAeq : (KA : ℝ) * m = 1 := by rw [hm]; exact mul_inv_cancel₀ hKA0'.ne'
      push_cast
      calc ‖u - v‖ = (2 * KA) * (m / 2 * ‖u - v‖) := by
            have : (2 * (KA : ℝ)) * (m / 2 * ‖u - v‖) = ((KA : ℝ) * m) * ‖u - v‖ := by ring
            rw [this, hKAeq, one_mul]
        _ ≤ (2 * KA) * ‖ψ u - ψ v‖ := mul_le_mul_of_nonneg_left h5 (by positivity)
    set K0 : ℝ≥0 := ⟨‖A‖ + m / 2, by positivity⟩ with hK0
    have hK0r : (K0 : ℝ) = ‖A‖ + m / 2 := rfl
    refine ⟨r, hr0, hBV, K0 + Lf * K0, 2 * KA, ?_, hlower, ?_⟩
    · refine LipschitzOnWith.of_dist_le_mul fun u hu v hv ↦ ?_
      calc dist (ψ u) (ψ v) ≤ (‖A‖ + m / 2) * dist u v := hupper u hu v hv
        _ ≤ ((K0 + Lf * K0 : ℝ≥0) : ℝ) * dist u v := by
          push_cast
          rw [hK0r]
          have h0 : 0 ≤ (Lf : ℝ) * (‖A‖ + m / 2) := by positivity
          exact mul_le_mul_of_nonneg_right (by linarith) dist_nonneg
    · refine LipschitzOnWith.of_dist_le_mul fun u hu v hv ↦ ?_
      have hψu : ψ u ∈ t := hst (Metric.mem_ball.mpr (hδ₃' (hrlt u hu).2.2))
      have hψv : ψ v ∈ t := hst (Metric.mem_ball.mpr (hδ₃' (hrlt v hv).2.2))
      calc dist (f (ψ u)) (f (ψ v)) ≤ Lf * dist (ψ u) (ψ v) := hLf.dist_le_mul _ hψu _ hψv
        _ ≤ Lf * ((‖A‖ + m / 2) * dist u v) := by gcongr; exact hupper u hu v hv
        _ ≤ ((K0 + Lf * K0 : ℝ≥0) : ℝ) * dist u v := by
          push_cast
          rw [hK0r]
          have h0 : 0 ≤ (‖A‖ + m / 2) * dist u v := by positivity
          have h1 : (‖A‖ + m / 2 + ↑Lf * (‖A‖ + m / 2)) * dist u v =
              (‖A‖ + m / 2) * dist u v + ↑Lf * ((‖A‖ + m / 2) * dist u v) := by ring
          rw [h1]
          linarith
  have hSflat : ∀ j y, y ∈ S j → ∃ (V : Set (EuclideanSpace ℝ (Fin n)))
      (W : Set (EuclideanSpace ℝ (Fin N))) (ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin N)),
      IsOpen V ∧ IsOpen W ∧ y ∈ W ∧ ContDiffOn ℝ 1 ψ V ∧ InjOn ψ V ∧ ψ '' V = W ∩ S j ∧
        (∀ K : Set (EuclideanSpace ℝ (Fin N)), IsCompact K → K ⊆ W →
          IsCompact (V ∩ ψ ⁻¹' K)) ∧ ∀ x ∈ V, Function.Injective (fderiv ℝ ψ x) := by
    intro j y hy
    obtain ⟨-, h⟩ := hS j
    obtain ⟨V, W, ψ, hyW, hV, hW, hC, hInj, hImg, hProp, hDer⟩ := h y hy
    exact ⟨V, W, ψ, hV, hW, hyW, hC, hInj, hImg, hProp, hDer⟩
  choose! Vc Wc ψc hVc hWc hyW hψC hInjOn hImg hProper hDer using hSflat
  choose T hTS hTc hTU using fun j ↦
    TopologicalSpace.isOpen_biUnion_countable (S j) (Wc j) (fun y hy ↦ hWc j y hy)
  have hgood : ∀ j, ∀ y ∈ S j, ∀ u₀ ∈ Vc j y ∩ ψc j y ⁻¹' U, ∃ r > 0,
      Metric.closedBall u₀ r ⊆ Vc j y ∧ ∃ K C : ℝ≥0,
        LipschitzOnWith K (ψc j y) (Metric.closedBall u₀ r) ∧
        (∀ u ∈ Metric.closedBall u₀ r, ∀ v ∈ Metric.closedBall u₀ r,
          dist u v ≤ (C : ℝ) * dist (ψc j y u) (ψc j y v)) ∧
        LipschitzOnWith K (f ∘ ψc j y) (Metric.closedBall u₀ r) := fun j y hy u₀ hu₀ ↦
    goodBall (Vc j y) (ψc j y) (hVc j y hy) (hψC j y hy) (hDer j y hy) u₀ hu₀.1 hu₀.2
  choose! r hr hrV Kb Cb hKb hCb hfKb using hgood
  choose Q hQO hQc hQU using fun j y ↦
    TopologicalSpace.isOpen_biUnion_countable (Vc j y ∩ ψc j y ⁻¹' U)
      (fun u₀ ↦ Metric.ball u₀ (r j y u₀)) (fun _ _ ↦ Metric.isOpen_ball)
  set I : Set (ℕ × EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin n)) := ⋃ j, ⋃ y ∈ T j, (fun u ↦ (j, y, u)) '' Q j y with hIdef
  have hIc : I.Countable :=
    Set.countable_iUnion fun j ↦ (hTc j).biUnion fun y _ ↦ (hQc j y).image _
  have hImem : ∀ π ∈ I, π.2.1 ∈ T π.1 ∧ π.2.2 ∈ Q π.1 π.2.1 := by
    intro π hπ
    simp only [hIdef, mem_iUnion, mem_image] at hπ
    obtain ⟨j, y, hy, u, hu, rfl⟩ := hπ
    exact ⟨hy, hu⟩
  have hpiece : ∀ π ∈ I, IsOpen (Vc π.1 π.2.1) ∧ ContDiffOn ℝ 1 (ψc π.1 π.2.1) (Vc π.1 π.2.1) ∧
      (∀ u ∈ Vc π.1 π.2.1, Function.Injective (fderiv ℝ (ψc π.1 π.2.1) u)) ∧
      IsCompact (Metric.closedBall π.2.2 (r π.1 π.2.1 π.2.2)) ∧
      Metric.closedBall π.2.2 (r π.1 π.2.1 π.2.2) ⊆ Vc π.1 π.2.1 ∧
      LipschitzOnWith (Kb π.1 π.2.1 π.2.2) (ψc π.1 π.2.1)
        (Metric.closedBall π.2.2 (r π.1 π.2.1 π.2.2)) ∧
      (∀ u ∈ Metric.closedBall π.2.2 (r π.1 π.2.1 π.2.2),
        ∀ v ∈ Metric.closedBall π.2.2 (r π.1 π.2.1 π.2.2),
          dist u v ≤ (Cb π.1 π.2.1 π.2.2 : ℝ) * dist (ψc π.1 π.2.1 u) (ψc π.1 π.2.1 v)) ∧
      LipschitzOnWith (Kb π.1 π.2.1 π.2.2) (f ∘ ψc π.1 π.2.1)
        (Metric.closedBall π.2.2 (r π.1 π.2.1 π.2.2)) := by
    intro π hπ
    obtain ⟨hyT, huQ⟩ := hImem π hπ
    have hy : π.2.1 ∈ S π.1 := hTS π.1 hyT
    have hu : π.2.2 ∈ Vc π.1 π.2.1 ∩ ψc π.1 π.2.1 ⁻¹' U := hQO π.1 π.2.1 huQ
    exact ⟨hVc _ _ hy, hψC _ _ hy, hDer _ _ hy, isCompact_closedBall _ _, hrV _ _ hy _ hu,
      hKb _ _ hy _ hu, hCb _ _ hy _ hu, hfKb _ _ hy _ hu⟩
  have hcovI : ∀ x ∈ M, x ∉ N₀ → ∃ π ∈ I,
      x ∈ ψc π.1 π.2.1 '' Metric.closedBall π.2.2 (r π.1 π.2.1 π.2.2) := by
    intro x hxM hxN
    rcases hcov hxM with hx0 | hx1
    · exact absurd hx0 hxN
    obtain ⟨j, hxj⟩ := mem_iUnion.mp hx1
    have hxW : x ∈ ⋃ y ∈ T j, Wc j y := by
      rw [hTU j]; exact mem_biUnion hxj (hyW j x hxj)
    obtain ⟨y, hyT, hxWy⟩ := mem_iUnion₂.mp hxW
    have hy : y ∈ S j := hTS j hyT
    have hxim : x ∈ ψc j y '' Vc j y := by rw [hImg j y hy]; exact ⟨hxWy, hxj⟩
    obtain ⟨u, huV, rfl⟩ := hxim
    have huO : u ∈ Vc j y ∩ ψc j y ⁻¹' U := ⟨huV, hMU hxM⟩
    have hu' : u ∈ ⋃ u₀ ∈ Q j y, Metric.ball u₀ (r j y u₀) := by
      rw [hQU j y]; exact mem_biUnion huO (Metric.mem_ball_self (hr j y hy u huO))
    obtain ⟨u₀, hu₀Q, huB⟩ := mem_iUnion₂.mp hu'
    refine ⟨(j, y, u₀), ?_, u, Metric.ball_subset_closedBall huB, rfl⟩
    simp only [hIdef, mem_iUnion, mem_image]
    exact ⟨j, y, hyT, u₀, hu₀Q, rfl⟩
  by_cases hIne : I.Nonempty
  · obtain ⟨e, he⟩ := hIc.exists_eq_range hIne
    have heI : ∀ α, e α ∈ I := fun α ↦ by rw [he]; exact mem_range_self α
    refine ⟨fun α ↦ Vc (e α).1 (e α).2.1,
      fun α ↦ Metric.closedBall (e α).2.2 (r (e α).1 (e α).2.1 (e α).2.2),
      fun α ↦ ψc (e α).1 (e α).2.1, fun α ↦ Kb (e α).1 (e α).2.1 (e α).2.2,
      fun α ↦ Cb (e α).1 (e α).2.1 (e α).2.2, fun α ↦ hpiece (e α) (heI α), ?_⟩
    intro x hxM
    by_cases hxN : x ∈ N₀
    · exact Or.inl hxN
    · obtain ⟨π, hπI, hxπ⟩ := hcovI x hxM hxN
      rw [he] at hπI
      obtain ⟨α, rfl⟩ := hπI
      exact Or.inr (mem_iUnion.mpr ⟨α, hxπ⟩)
  · refine ⟨fun _ ↦ ∅, fun _ ↦ ∅, fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 0, fun α ↦ ?_, ?_⟩
    · simp
    · intro x hxM
      by_cases hxN : x ∈ N₀
      · exact Or.inl hxN
      · obtain ⟨π, hπI, -⟩ := hcovI x hxM hxN
        exact absurd ⟨π, hπI⟩ hIne










private theorem areaJacobian_mul_normDet_eq_normDet_comp : ∀ (n N p : ℕ) (M : Set (EuclideanSpace ℝ (Fin N))) (θ : EuclideanSpace ℝ (Fin N) → ℝ) (f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin p)) (ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin N)) (u : EuclideanSpace ℝ (Fin n)), θ (ψ u) ≠ 0 → HasWeightedApproximateTangentSpaceAt n M θ (ψ u) (LinearMap.range (fderiv ℝ ψ u).toLinearMap) → (∀ w : EuclideanSpace ℝ (Fin n), HasLineDerivAt ℝ f (fderiv ℝ (f ∘ ψ) u w) (ψ u) (fderiv ℝ ψ u w)) → approxTangentPlane n M θ (ψ u) = LinearMap.range (fderiv ℝ ψ u).toLinearMap ∧ (∃ L : ↥(LinearMap.range (fderiv ℝ ψ u).toLinearMap) →L[ℝ] EuclideanSpace ℝ (Fin p), HasTangentialDifferentialAt (LinearMap.range (fderiv ℝ ψ u).toLinearMap) f (ψ u) L) ∧ Rectifiable.areaJacobian (tangentialDifferential (approxTangentPlane n M θ (ψ u)) f (ψ u)) * (fderiv ℝ ψ u).toLinearMap.normDet = (fderiv ℝ (f ∘ ψ) u).toLinearMap.normDet := by
  intro n N p M θ f ψ u hθ hW hline
  classical
  have h1 : approxTangentPlane n M θ (ψ u) = LinearMap.range (fderiv ℝ ψ u).toLinearMap := by
    have hex : ∃ P : Submodule ℝ (EuclideanSpace ℝ (Fin N)), HasWeightedApproximateTangentSpaceAt n M θ (ψ u) P :=
      ⟨_, hW⟩
    unfold approxTangentPlane
    rw [dite_eq_left hex]
    exact hex.choose_spec.unique hθ hW
  have hinj : Function.Injective (fderiv ℝ ψ u).toLinearMap := by
    have h := LinearMap.finrank_range_add_finrank_ker (fderiv ℝ ψ u).toLinearMap
    rw [hW.1, finrank_euclideanSpace_fin] at h
    have hk : Module.finrank ℝ (LinearMap.ker (fderiv ℝ ψ u).toLinearMap) = 0 := by omega
    rw [← LinearMap.ker_eq_bot]
    exact Submodule.finrank_eq_zero.mp hk
  set T := LinearMap.range (fderiv ℝ ψ u).toLinearMap
  let e : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] T := LinearEquiv.ofInjective (fderiv ℝ ψ u).toLinearMap hinj
  let L : T →L[ℝ] EuclideanSpace ℝ (Fin p) :=
    LinearMap.toContinuousLinearMap ((fderiv ℝ (f ∘ ψ) u).toLinearMap ∘ₗ e.symm.toLinearMap)
  have hLapp : ∀ τ : T, L τ = fderiv ℝ (f ∘ ψ) u (e.symm τ) := fun τ ↦ rfl
  have heA : ∀ τ : T, fderiv ℝ ψ u (e.symm τ) = (τ : EuclideanSpace ℝ (Fin N)) := fun τ ↦
    congrArg Subtype.val (e.apply_symm_apply τ)
  have hL : HasTangentialDifferentialAt T f (ψ u) L := by
    intro τ
    have := hline (e.symm τ)
    rw [heA τ] at this
    rwa [hLapp τ]
  have hunique : tangentialDifferential T f (ψ u) = L := by
    have hex : ∃ L' : T →L[ℝ] EuclideanSpace ℝ (Fin p), HasTangentialDifferentialAt T f (ψ u) L' := ⟨L, hL⟩
    unfold tangentialDifferential
    rw [dite_eq_left hex]
    refine ContinuousLinearMap.ext fun τ ↦ ?_
    exact (hex.choose_spec τ).unique (hL τ)
  refine ⟨h1, ⟨L, hL⟩, ?_⟩
  rw [h1]
  unfold Rectifiable.areaJacobian
  rw [hunique]
  have hcomp : L.toLinearMap ∘ₗ e.toLinearMap = (fderiv ℝ (f ∘ ψ) u).toLinearMap := by
    refine LinearMap.ext fun w ↦ ?_
    change L (e w) = _
    rw [hLapp]
    simp
  have hcod : e.toLinearMap =
      (fderiv ℝ ψ u).toLinearMap.codRestrict T (fun c ↦ LinearMap.mem_range_self _ c) :=
    LinearMap.ext fun w ↦ Subtype.ext rfl
  have h2 := LinearMap.normDet_comp_of_finrank_eq e.toLinearMap L.toLinearMap
    (by rw [finrank_euclideanSpace_fin, hW.1])
  rw [hcomp, hcod, LinearMap.normDet_codRestrict] at h2
  exact h2.symm


















private theorem lintegral_areaJacobian_on_chart_piece : ∀ (n N p : ℕ) (ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin N)) (f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin p)) (D : Set (EuclideanSpace ℝ (Fin n))) (K C : ℝ≥0) (J : EuclideanSpace ℝ (Fin N) → ℝ) (S : Set (EuclideanSpace ℝ (Fin N))) (h : EuclideanSpace ℝ (Fin N) → ℝ≥0∞), IsCompact D → (∀ u ∈ D, DifferentiableAt ℝ ψ u) → (∀ u ∈ D, Function.Injective (fderiv ℝ ψ u)) → LipschitzOnWith K ψ D → (∀ u ∈ D, ∀ v ∈ D, dist u v ≤ (C : ℝ) * dist (ψ u) (ψ v)) → LipschitzOnWith K (f ∘ ψ) D → S ⊆ ψ '' D → NullMeasurableSet S μHE[n] → (∀ᵐ u ∂(volume : Measure (EuclideanSpace ℝ (Fin n))), u ∈ D → ψ u ∈ S → DifferentiableAt ℝ (f ∘ ψ) u ∧ J (ψ u) * (fderiv ℝ ψ u).toLinearMap.normDet = (fderiv ℝ (f ∘ ψ) u).toLinearMap.normDet) → AEMeasurable h ((μHE[n] : Measure (EuclideanSpace ℝ (Fin N))).restrict S) → (∫⁻ x in S, h x * ENNReal.ofReal (J x) ∂μHE[n] = ∫⁻ y, ∑' x : ↥(S ∩ f ⁻¹' {y}), h x ∂μHE[n]) ∧ AEMeasurable (fun y ↦ ∑' x : ↥(S ∩ f ⁻¹' {y}), h x) (μHE[n] : Measure (EuclideanSpace ℝ (Fin p))) := by
  intro n
  classical
  have normDet_cont : ∀ (F : Type) [NormedAddCommGroup F] [InnerProductSpace ℝ F]
      [FiniteDimensional ℝ F], Continuous (fun L : EuclideanSpace ℝ (Fin n) →L[ℝ] F ↦ L.toLinearMap.normDet) := by
    intro F _ _ _
    have heq : (fun L : EuclideanSpace ℝ (Fin n) →L[ℝ] F ↦ L.toLinearMap.normDet) =
        fun L ↦ Real.sqrt ((ContinuousLinearMap.adjoint L ∘L L).det) := by
      funext L
      rw [← L.normDet_sq]
      simpa only [RCLike.ofReal_real_eq_id, id_eq] using
        (Real.sqrt_sq L.toLinearMap.normDet_nonneg).symm
    rw [heq]
    exact Real.continuous_sqrt.comp (ContinuousLinearMap.continuous_det.comp
      (Continuous.clm_comp ContinuousLinearMap.adjoint.continuous continuous_id))
  have image_cmp : ∀ (F : Type) [NormedAddCommGroup F] [InnerProductSpace ℝ F]
      [MeasurableSpace F] [BorelSpace F] (Φ Γ : EuclideanSpace ℝ (Fin n) → F) (s : Set (EuclideanSpace ℝ (Fin n))) (K : ℝ≥0),
      InjOn Γ s → (∀ x ∈ s, ∀ y ∈ s, dist (Φ x) (Φ y) ≤ K * dist (Γ x) (Γ y)) →
      μHE[n] (Φ '' s) ≤ (K : ℝ≥0∞) ^ n * μHE[n] (Γ '' s) := by
    intro F _ _ _ _ Φ Γ s K hΓ hd
    have hL : LipschitzOnWith K (Φ ∘ Function.invFunOn Γ s) (Γ '' s) := by
      refine LipschitzOnWith.of_dist_le_mul fun _ hx _ hy ↦ ?_
      obtain ⟨x, hx, rfl⟩ := hx
      obtain ⟨y, hy, rfl⟩ := hy
      rw [Function.comp_apply, Function.comp_apply, hΓ.leftInvOn_invFunOn hx,
        hΓ.leftInvOn_invFunOn hy]
      exact hd x hx y hy
    have h1 := LipschitzOnWith.euclideanHausdorffMeasure_image_le n hL
    rwa [image_comp, hΓ.invFunOn_image Subset.rfl] at h1
  have linear_area : ∀ (F : Type) [NormedAddCommGroup F] [InnerProductSpace ℝ F]
      [MeasurableSpace F] [BorelSpace F] (L : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] F) (s : Set (EuclideanSpace ℝ (Fin n))),
      μHE[n] (L '' s) = ENNReal.ofReal L.normDet * volume s := by
    intro F _ _ _ _ L s
    have h1 := L.euclideanHausdorffMeasure_image s
    rwa [InnerProductSpace.euclideanHausdorffMeasure_eq_volume, finrank_euclideanSpace_fin] at h1
  have approx_upper : ∀ (F : Type) [NormedAddCommGroup F] [InnerProductSpace ℝ F]
      [MeasurableSpace F] [BorelSpace F] (G : EuclideanSpace ℝ (Fin n) → F) (L : EuclideanSpace ℝ (Fin n) →L[ℝ] F) (s : Set (EuclideanSpace ℝ (Fin n)))
      (δ K : ℝ≥0), ApproximatesLinearOn G L s δ → AntilipschitzWith K L →
      μHE[n] (G '' s) ≤ ((1 + δ * K : ℝ≥0) : ℝ≥0∞) ^ n *
        (ENNReal.ofReal L.toLinearMap.normDet * volume s) := by
    intro F _ _ _ _ G L s δ K hG hK
    rw [← linear_area F L.toLinearMap s]
    refine image_cmp F G L s _ hK.injective.injOn fun x hx y hy ↦ ?_
    have hb : ‖x - y‖ ≤ K * ‖L x - L y‖ := by
      simpa only [dist_eq_norm] using hK.le_mul_dist x y
    have herr : ‖G x - G y - (L x - L y)‖ ≤ (δ : ℝ) * K * ‖L x - L y‖ := by
      calc ‖G x - G y - (L x - L y)‖ ≤ δ * ‖x - y‖ := by
            simpa only [map_sub] using hG x hx y hy
        _ ≤ δ * (K * ‖L x - L y‖) := mul_le_mul_of_nonneg_left hb δ.2
        _ = (δ : ℝ) * K * ‖L x - L y‖ := by ring
    rw [dist_eq_norm, dist_eq_norm, NNReal.coe_add, NNReal.coe_one, NNReal.coe_mul]
    calc ‖G x - G y‖ ≤ ‖G x - G y - (L x - L y)‖ + ‖L x - L y‖ := norm_le_norm_sub_add _ _
      _ ≤ (δ : ℝ) * K * ‖L x - L y‖ + ‖L x - L y‖ := add_le_add herr le_rfl
      _ = (1 + (δ : ℝ) * K) * ‖L x - L y‖ := by ring
  have approx_lower : ∀ (F : Type) [NormedAddCommGroup F] [InnerProductSpace ℝ F]
      [MeasurableSpace F] [BorelSpace F] (G : EuclideanSpace ℝ (Fin n) → F) (L : EuclideanSpace ℝ (Fin n) →L[ℝ] F) (s : Set (EuclideanSpace ℝ (Fin n)))
      (δ K : ℝ≥0), ApproximatesLinearOn G L s δ → AntilipschitzWith K L → δ * K < 1 →
      ENNReal.ofReal L.toLinearMap.normDet * volume s ≤
        (((1 - δ * K)⁻¹ : ℝ≥0) : ℝ≥0∞) ^ n * μHE[n] (G '' s) := by
    intro F _ _ _ _ G L s δ K hG hK hδ
    have hδR : (δ : ℝ) * K < 1 := hδ
    have hdist : ∀ x ∈ s, ∀ y ∈ s,
        dist (L x) (L y) ≤ ((1 - δ * K)⁻¹ : ℝ≥0) * dist (G x) (G y) := by
      intro x hx y hy
      have hb : ‖x - y‖ ≤ K * ‖L x - L y‖ := by
        simpa only [dist_eq_norm] using hK.le_mul_dist x y
      have herr : ‖G x - G y - (L x - L y)‖ ≤ (δ : ℝ) * K * ‖L x - L y‖ := by
        calc ‖G x - G y - (L x - L y)‖ ≤ δ * ‖x - y‖ := by
              simpa only [map_sub] using hG x hx y hy
          _ ≤ δ * (K * ‖L x - L y‖) := mul_le_mul_of_nonneg_left hb δ.2
          _ = (δ : ℝ) * K * ‖L x - L y‖ := by ring
      have htri : ‖L x - L y‖ ≤ ‖G x - G y‖ + ‖G x - G y - (L x - L y)‖ := by
        simpa only [norm_sub_rev, add_comm] using norm_le_norm_sub_add (L x - L y) (G x - G y)
      rw [dist_eq_norm, dist_eq_norm, NNReal.coe_inv, NNReal.coe_sub hδ.le, NNReal.coe_one,
        NNReal.coe_mul, inv_mul_eq_div, le_div_iff₀ (sub_pos.mpr hδR)]
      calc ‖L x - L y‖ * (1 - δ * K) = ‖L x - L y‖ - δ * K * ‖L x - L y‖ := by ring
        _ ≤ ‖G x - G y‖ := by linarith
    have hGinj : InjOn G s := by
      intro x hx y hy hxy
      apply hK.injective
      apply dist_le_zero.mp
      simpa only [hxy, dist_self, mul_zero] using hdist x hx y hy
    rw [← linear_area F L.toLinearMap s]
    exact image_cmp F L G s _ hGinj hdist
  have approx_radius : ∀ (F : Type) [NormedAddCommGroup F] [InnerProductSpace ℝ F]
      [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] (L : EuclideanSpace ℝ (Fin n) →L[ℝ] F),
      Function.Injective L → ∀ q : ℝ≥0, 1 < q → ∃ δ : ℝ≥0, 0 < δ ∧
        (∀ B : EuclideanSpace ℝ (Fin n) →L[ℝ] F, ‖B - L‖ ≤ δ →
          ENNReal.ofReal B.toLinearMap.normDet ≤ q * ENNReal.ofReal L.toLinearMap.normDet ∧
          ENNReal.ofReal L.toLinearMap.normDet ≤ q * ENNReal.ofReal B.toLinearMap.normDet) ∧
        (∀ (t : Set (EuclideanSpace ℝ (Fin n))) (G : EuclideanSpace ℝ (Fin n) → F), ApproximatesLinearOn G L t δ →
          μHE[n] (G '' t) ≤ q * (ENNReal.ofReal L.toLinearMap.normDet * volume t) ∧
          ENNReal.ofReal L.toLinearMap.normDet * volume t ≤ q * μHE[n] (G '' t)) := by
    intro F _ _ _ _ _ L hL q hq
    obtain ⟨K, -, hK⟩ := L.toLinearMap.exists_antilipschitzWith (LinearMap.ker_eq_bot.mpr hL)
    have hJ : 0 < L.toLinearMap.normDet := lt_of_le_of_ne (LinearMap.normDet_nonneg _)
      (Ne.symm ((L.toLinearMap.normDet_ne_zero_tfae.out 1 5).mpr hL))
    have hqR : (1 : ℝ) < q := hq
    have hmul : L.toLinearMap.normDet < (q : ℝ) * L.toLinearMap.normDet := by
      have := mul_lt_mul_of_pos_right hqR hJ
      rwa [one_mul] at this
    have hnear : ∀ᶠ B : EuclideanSpace ℝ (Fin n) →L[ℝ] F in 𝓝 L,
        B.toLinearMap.normDet < (q : ℝ) * L.toLinearMap.normDet ∧
          L.toLinearMap.normDet < (q : ℝ) * B.toLinearMap.normDet :=
      ((normDet_cont F).continuousAt.eventually_lt continuousAt_const hmul).and
        (continuousAt_const.eventually_lt (continuousAt_const.mul (normDet_cont F).continuousAt) hmul)
    obtain ⟨ε, hε, hnear⟩ := Metric.eventually_nhds_iff.mp hnear
    have h1 : ∀ᶠ δ : ℝ≥0 in 𝓝 0, δ * K < 1 :=
      (continuousAt_id.mul continuousAt_const).eventually_lt continuousAt_const (by simp)
    have h2 : ∀ᶠ δ : ℝ≥0 in 𝓝 0, (1 + δ * K) ^ n < q :=
      ((continuousAt_const.add (continuousAt_id.mul continuousAt_const)).pow _).eventually_lt
        continuousAt_const (by simpa using hq)
    have h3 : ∀ᶠ δ : ℝ≥0 in 𝓝 0, ((1 - δ * K)⁻¹) ^ n < q :=
      (((continuousAt_const.sub (continuousAt_id.mul continuousAt_const)).inv₀
        (by simp)).pow _).eventually_lt continuousAt_const (by simpa using hq)
    have h4 : ∀ᶠ δ : ℝ≥0 in 𝓝 0, (δ : ℝ) < ε :=
      NNReal.continuous_coe.continuousAt.eventually_lt continuousAt_const (by simpa using hε)
    obtain ⟨δ, ⟨⟨⟨hδ1, hδ2⟩, hδ3⟩, hδ4⟩, hδ0⟩ :=
      ((((h1.and h2).and h3).and h4).filter_mono nhdsWithin_le_nhds |>.and
        (self_mem_nhdsWithin : Ioi (0 : ℝ≥0) ∈ 𝓝[>] (0 : ℝ≥0))).exists
    refine ⟨δ, hδ0, fun B hB ↦ ?_, fun t G hG ↦ ⟨?_, ?_⟩⟩
    · obtain ⟨hup, hlow⟩ := hnear (show dist B L < ε by rw [dist_eq_norm]; exact hB.trans_lt hδ4)
      constructor
      · simpa only [ENNReal.ofReal_mul (NNReal.coe_nonneg q), ENNReal.ofReal_coe_nnreal] using
          ENNReal.ofReal_le_ofReal hup.le
      · simpa only [ENNReal.ofReal_mul (NNReal.coe_nonneg q), ENNReal.ofReal_coe_nnreal] using
          ENNReal.ofReal_le_ofReal hlow.le
    · refine (approx_upper F G L t δ K hG hK).trans (mul_le_mul_left ?_ _)
      exact_mod_cast hδ2.le
    · refine (approx_lower F G L t δ K hG hK hδ1).trans (mul_le_mul_left ?_ _)
      exact_mod_cast hδ3.le
  have deriv_density : ∀ (F : Type) [NormedAddCommGroup F] [InnerProductSpace ℝ F]
      (G : EuclideanSpace ℝ (Fin n) → F) (A : EuclideanSpace ℝ (Fin n) →L[ℝ] F) (s : Set (EuclideanSpace ℝ (Fin n))) (δ : ℝ≥0) (G' : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →L[ℝ] F),
      ApproximatesLinearOn G A s δ → MeasurableSet s →
      (∀ x ∈ s, HasFDerivWithinAt G (G' x) s x) →
      ∀ᵐ x ∂(volume.restrict s), ‖G' x - A‖₊ ≤ δ := by
    intro F _ _ G A s δ G' hf hs hf'
    open scoped Pointwise in
    filter_upwards [Besicovitch.ae_tendsto_measure_inter_div (volume : Measure (EuclideanSpace ℝ (Fin n))) s,
      ae_restrict_mem hs]
    intro x hx xs
    apply ContinuousLinearMap.opNorm_le_bound _ δ.2 fun z => ?_
    suffices H : ∀ ε, 0 < ε → ‖(G' x - A) z‖ ≤ (δ + ε) * (‖z‖ + ε) + ‖G' x - A‖ * ε by
      have : Tendsto (fun ε : ℝ => ((δ : ℝ) + ε) * (‖z‖ + ε) + ‖G' x - A‖ * ε) (𝓝[>] 0)
          (𝓝 ((δ + 0) * (‖z‖ + 0) + ‖G' x - A‖ * 0)) :=
        Tendsto.mono_left (Continuous.tendsto (by fun_prop) 0) nhdsWithin_le_nhds
      simp only [add_zero, mul_zero] at this
      apply le_of_tendsto_of_tendsto tendsto_const_nhds this
      filter_upwards [self_mem_nhdsWithin]
      exact H
    intro ε εpos
    have B₁ : ∀ᶠ r in 𝓝[>] (0 : ℝ), (s ∩ ({x} + r • Metric.closedBall z ε)).Nonempty :=
      Measure.eventually_nonempty_inter_smul_of_density_one volume s x hx _
        measurableSet_closedBall (Metric.measure_closedBall_pos volume z εpos).ne'
    obtain ⟨ρ, ρpos, hρ⟩ :
        ∃ ρ > 0, Metric.ball x ρ ∩ s ⊆ {y : EuclideanSpace ℝ (Fin n) | ‖G y - G x - (G' x) (y - x)‖ ≤ ε * ‖y - x‖} :=
      Metric.mem_nhdsWithin_iff.1 ((hf' x xs).isLittleO.bound εpos)
    have B₂ : ∀ᶠ r in 𝓝[>] (0 : ℝ), {x} + r • Metric.closedBall z ε ⊆ Metric.ball x ρ := by
      apply nhdsWithin_le_nhds
      exact eventually_singleton_add_smul_subset Metric.isBounded_closedBall
        (Metric.ball_mem_nhds x ρpos)
    obtain ⟨r, ⟨y, ⟨ys, hy⟩⟩, rρ, rpos⟩ :
        ∃ r : ℝ, (s ∩ ({x} + r • Metric.closedBall z ε)).Nonempty ∧
          {x} + r • Metric.closedBall z ε ⊆ Metric.ball x ρ ∧ 0 < r :=
      (B₁.and (B₂.and self_mem_nhdsWithin)).exists
    obtain ⟨a, az, ya⟩ : ∃ a, a ∈ Metric.closedBall z ε ∧ y = x + r • a := by
      simp only [mem_smul_set, image_add_left, mem_preimage, singleton_add] at hy
      rcases hy with ⟨a, az, ha⟩
      exact ⟨a, az, by simp only [ha, add_neg_cancel_left]⟩
    have norm_a : ‖a‖ ≤ ‖z‖ + ε :=
      calc
        ‖a‖ = ‖z + (a - z)‖ := by simp only [add_sub_cancel]
        _ ≤ ‖z‖ + ‖a - z‖ := norm_add_le _ _
        _ ≤ ‖z‖ + ε := by grw [mem_closedBall_iff_norm.1 az]
    have I : r * ‖(G' x - A) a‖ ≤ r * (δ + ε) * (‖z‖ + ε) :=
      calc
        r * ‖(G' x - A) a‖ = ‖(G' x - A) (r • a)‖ := by
          simp only [map_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg rpos.le]
        _ = ‖G y - G x - A (y - x) - (G y - G x - (G' x) (y - x))‖ := by
          simp only [ya, add_sub_cancel_left, sub_sub_sub_cancel_left, FunLike.coe_sub,
            Pi.sub_apply, map_smul, smul_sub]
        _ ≤ ‖G y - G x - A (y - x)‖ + ‖G y - G x - (G' x) (y - x)‖ := norm_sub_le _ _
        _ ≤ δ * ‖y - x‖ + ε * ‖y - x‖ := (add_le_add (hf _ ys _ xs) (hρ ⟨rρ hy, ys⟩))
        _ = r * (δ + ε) * ‖a‖ := by
          simp only [ya, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg rpos.le]
          ring
        _ ≤ r * (δ + ε) * (‖z‖ + ε) := by gcongr
    calc
      ‖(G' x - A) z‖ = ‖(G' x - A) a + (G' x - A) (z - a)‖ := by
        congr 1
        simp only [FunLike.coe_sub, map_sub, Pi.sub_apply]
        abel
      _ ≤ ‖(G' x - A) a‖ + ‖(G' x - A) (z - a)‖ := norm_add_le _ _
      _ ≤ (δ + ε) * (‖z‖ + ε) + ‖G' x - A‖ * ‖z - a‖ := by
        apply add_le_add
        · rw [mul_assoc] at I; exact (mul_le_mul_iff_right₀ rpos).1 I
        · apply ContinuousLinearMap.le_opNorm
      _ ≤ (δ + ε) * (‖z‖ + ε) + ‖G' x - A‖ * ε := by
        rw [mem_closedBall_iff_norm'] at az
        gcongr
  have area_cmp : ∀ (F : Type) [NormedAddCommGroup F] [InnerProductSpace ℝ F]
      [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] (s : Set (EuclideanSpace ℝ (Fin n))) (G : EuclideanSpace ℝ (Fin n) → F),
      MeasurableSet s → (∀ x ∈ s, DifferentiableAt ℝ G x) →
      (∀ x ∈ s, Function.Injective (fderiv ℝ G x)) → InjOn G s → ∀ q : ℝ≥0, 1 < q →
      μHE[n] (G '' s) ≤ (q : ℝ≥0∞) ^ 2 *
          ∫⁻ x in s, ENNReal.ofReal (fderiv ℝ G x).toLinearMap.normDet ∧
        ∫⁻ x in s, ENNReal.ofReal (fderiv ℝ G x).toLinearMap.normDet ≤
          (q : ℝ≥0∞) ^ 2 * μHE[n] (G '' s) := by
    intro F _ _ _ _ _ s G hs hd hreg hinj q hq
    rcases eq_empty_or_nonempty s with rfl | hsne
    · simp
    classical
    let δ : (EuclideanSpace ℝ (Fin n) →L[ℝ] F) → ℝ≥0 := fun L ↦
      if hL : Function.Injective L then (approx_radius F L hL q hq).choose else 1
    have hδpos : ∀ L, δ L ≠ 0 := by
      intro L
      by_cases hL : Function.Injective L
      · rw [show δ L = (approx_radius F L hL q hq).choose from dite_eq_left hL]
        exact (approx_radius F L hL q hq).choose_spec.1.ne'
      · rw [show δ L = 1 from dite_eq_right hL]
        exact one_ne_zero
    obtain ⟨t, L, hdisj, ht, hcover, happrox, hactual⟩ :=
      exists_partition_approximatesLinearOn_of_hasFDerivWithinAt G s (fderiv ℝ G)
        (fun x hx ↦ (hd x hx).hasFDerivAt.hasFDerivWithinAt) δ hδpos
    have hLreg : ∀ i, Function.Injective (L i) := by
      intro i
      obtain ⟨x, hx, hLx⟩ := hactual hsne i
      rw [hLx]
      exact hreg x hx
    have hseq : s = ⋃ i, s ∩ t i := by
      rw [← inter_iUnion]
      exact (inter_eq_left.mpr hcover).symm
    have hcont : ContinuousOn G s := fun x hx ↦ (hd x hx).continuousAt.continuousWithinAt
    have hsumimage : μHE[n] (G '' s) = ∑' i, μHE[n] (G '' (s ∩ t i)) := by
      conv_lhs => rw [hseq, image_iUnion]
      exact measure_iUnion (fun i j hij ↦ Disjoint.image (Disjoint.mono inter_subset_right
        inter_subset_right (hdisj hij)) hinj inter_subset_left inter_subset_left)
        (fun i ↦ (hs.inter (ht i)).image_of_continuousOn_injOn (hcont.mono inter_subset_left)
          (hinj.mono inter_subset_left))
    have hsumint : ∫⁻ x in s, ENNReal.ofReal (fderiv ℝ G x).toLinearMap.normDet =
        ∑' i, ∫⁻ x in s ∩ t i, ENNReal.ofReal (fderiv ℝ G x).toLinearMap.normDet := by
      conv_lhs => rw [hseq]
      exact lintegral_iUnion (fun i ↦ hs.inter (ht i))
        (pairwise_disjoint_mono hdisj fun _ ↦ inter_subset_right) _
    have hpiece : ∀ i, μHE[n] (G '' (s ∩ t i)) ≤ (q : ℝ≥0∞) ^ 2 *
          ∫⁻ x in s ∩ t i, ENNReal.ofReal (fderiv ℝ G x).toLinearMap.normDet ∧
        ∫⁻ x in s ∩ t i, ENNReal.ofReal (fderiv ℝ G x).toLinearMap.normDet ≤
          (q : ℝ≥0∞) ^ 2 * μHE[n] (G '' (s ∩ t i)) := by
      intro i
      have hδi : δ (L i) = (approx_radius F (L i) (hLreg i) q hq).choose := dite_eq_left (hLreg i)
      obtain ⟨-, hJ, harea⟩ := (approx_radius F (L i) (hLreg i) q hq).choose_spec
      have happ := happrox i
      rw [hδi] at happ
      obtain ⟨hup, hlow⟩ := harea (s ∩ t i) G happ
      have hder := deriv_density F G (L i) (s ∩ t i) _ (fderiv ℝ G) happ (hs.inter (ht i))
        (fun x hx ↦ (hd x hx.1).hasFDerivAt.hasFDerivWithinAt)
      have hJup : ∫⁻ x in s ∩ t i, ENNReal.ofReal (fderiv ℝ G x).toLinearMap.normDet ≤
          q * (ENNReal.ofReal (L i).toLinearMap.normDet * volume (s ∩ t i)) := by
        calc _ ≤ ∫⁻ _ in s ∩ t i, (q : ℝ≥0∞) * ENNReal.ofReal (L i).toLinearMap.normDet := by
              apply lintegral_mono_ae
              filter_upwards [hder] with x hx
              exact (hJ (fderiv ℝ G x) hx).1
          _ = _ := by rw [setLIntegral_const, mul_assoc]
      have hJlow : ENNReal.ofReal (L i).toLinearMap.normDet * volume (s ∩ t i) ≤
          q * ∫⁻ x in s ∩ t i, ENNReal.ofReal (fderiv ℝ G x).toLinearMap.normDet := by
        calc _ = ∫⁻ _ in s ∩ t i, ENNReal.ofReal (L i).toLinearMap.normDet :=
              (setLIntegral_const _ _).symm
          _ ≤ ∫⁻ x in s ∩ t i, (q : ℝ≥0∞) * ENNReal.ofReal (fderiv ℝ G x).toLinearMap.normDet := by
              apply lintegral_mono_ae
              filter_upwards [hder] with x hx
              exact (hJ (fderiv ℝ G x) hx).2
          _ = _ := lintegral_const_mul' _ _ ENNReal.coe_ne_top
      constructor
      · calc _ ≤ q * (ENNReal.ofReal (L i).toLinearMap.normDet * volume (s ∩ t i)) := hup
          _ ≤ q * (q * ∫⁻ x in s ∩ t i, ENNReal.ofReal (fderiv ℝ G x).toLinearMap.normDet) :=
              mul_le_mul_right hJlow _
          _ = _ := by rw [pow_two, mul_assoc]
      · calc _ ≤ q * (ENNReal.ofReal (L i).toLinearMap.normDet * volume (s ∩ t i)) := hJup
          _ ≤ q * (q * μHE[n] (G '' (s ∩ t i))) := mul_le_mul_right hlow _
          _ = _ := by rw [pow_two, mul_assoc]
    rw [hsumimage, hsumint]
    constructor
    · calc _ ≤ ∑' i, (q : ℝ≥0∞) ^ 2 *
            ∫⁻ x in s ∩ t i, ENNReal.ofReal (fderiv ℝ G x).toLinearMap.normDet :=
            ENNReal.tsum_le_tsum fun i ↦ (hpiece i).1
        _ = _ := ENNReal.tsum_mul_left
    · calc _ ≤ ∑' i, (q : ℝ≥0∞) ^ 2 * μHE[n] (G '' (s ∩ t i)) :=
            ENNReal.tsum_le_tsum fun i ↦ (hpiece i).2
        _ = _ := ENNReal.tsum_mul_left
  have area_inj : ∀ (F : Type) [NormedAddCommGroup F] [InnerProductSpace ℝ F]
      [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] (s : Set (EuclideanSpace ℝ (Fin n))) (G : EuclideanSpace ℝ (Fin n) → F),
      MeasurableSet s → (∀ x ∈ s, DifferentiableAt ℝ G x) →
      (∀ x ∈ s, Function.Injective (fderiv ℝ G x)) → InjOn G s →
      μHE[n] (G '' s) = ∫⁻ x in s, ENNReal.ofReal (fderiv ℝ G x).toLinearMap.normDet := by
    intro F _ _ _ _ _ s G hs hd hreg hinj
    have hlim : ∀ a : ℝ≥0∞, Tendsto (fun q : ℝ≥0 ↦ (q : ℝ≥0∞) ^ 2 * a) (𝓝[>] 1) (𝓝 a) := by
      intro a
      have hcoe : Tendsto (fun q : ℝ≥0 ↦ (q : ℝ≥0∞)) (𝓝[>] 1) (𝓝 1) :=
        (ENNReal.tendsto_coe.2 tendsto_id).mono_left nhdsWithin_le_nhds
      simpa only [one_pow, one_mul] using
        ENNReal.Tendsto.mul_const (ENNReal.Tendsto.pow (n := 2) hcoe) (Or.inl (by simp))
    apply le_antisymm
    · apply ge_of_tendsto (hlim _)
      filter_upwards [self_mem_nhdsWithin] with q hq
      exact (area_cmp F s G hs hd hreg hinj q hq).1
    · apply ge_of_tendsto (hlim _)
      filter_upwards [self_mem_nhdsWithin] with q hq
      exact (area_cmp F s G hs hd hreg hinj q hq).2
  have area_inj_weighted : ∀ (F : Type) [NormedAddCommGroup F] [InnerProductSpace ℝ F]
      [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] (s : Set (EuclideanSpace ℝ (Fin n))) (G : EuclideanSpace ℝ (Fin n) → F),
      MeasurableSet s → (∀ x ∈ s, DifferentiableAt ℝ G x) →
      (∀ x ∈ s, Function.Injective (fderiv ℝ G x)) → InjOn G s → ∀ φ : F → ℝ≥0∞, Measurable φ →
      ∫⁻ y in G '' s, φ y ∂μHE[n] =
        ∫⁻ x in s, ENNReal.ofReal (fderiv ℝ G x).toLinearMap.normDet * φ (G x) := by
    intro F _ _ _ _ _ s G hs hd hreg hinj φ hφ
    classical
    have hcont : ContinuousOn G s := fun x hx ↦ (hd x hx).continuousAt.continuousWithinAt
    have hJm : Measurable (fun x ↦ ENNReal.ofReal (fderiv ℝ G x).toLinearMap.normDet) :=
      ENNReal.measurable_ofReal.comp ((normDet_cont F).measurable.comp (measurable_fderiv ℝ G))
    have hGm : AEMeasurable G ((volume.restrict s).withDensity
        (fun x ↦ ENNReal.ofReal (fderiv ℝ G x).toLinearMap.normDet)) :=
      (hcont.aemeasurable hs).mono_ac (withDensity_absolutelyContinuous _ _)
    have hpw : Measurable (s.piecewise G (fun _ ↦ (0 : F))) :=
      hcont.measurable_piecewise continuousOn_const hs
    have hmap : Measure.map G ((volume.restrict s).withDensity
        (fun x ↦ ENNReal.ofReal (fderiv ℝ G x).toLinearMap.normDet)) =
        (μHE[n] : Measure F).restrict (G '' s) := by
      ext T hT
      have hmeas : MeasurableSet (G ⁻¹' T ∩ s) := by
        have h1 : G ⁻¹' T ∩ s = s.piecewise G (fun _ ↦ (0 : F)) ⁻¹' T ∩ s := by
          ext x
          constructor
          · rintro ⟨hxT, hxs⟩
            exact ⟨by rw [mem_preimage, piecewise_eq_of_mem _ _ _ hxs]; exact hxT, hxs⟩
          · rintro ⟨hxT, hxs⟩
            exact ⟨by rw [mem_preimage, piecewise_eq_of_mem _ _ _ hxs] at hxT; exact hxT, hxs⟩
        rw [h1]
        exact (hpw hT).inter hs
      rw [Measure.map_apply_of_aemeasurable hGm hT, Measure.restrict_apply hT, withDensity_apply' _ _,
        Measure.restrict_restrict' hs, ← area_inj F _ G hmeas (fun x hx ↦ hd x hx.2)
          (fun x hx ↦ hreg x hx.2) (hinj.mono inter_subset_right)]
      congr 1
      ext y
      constructor
      · rintro ⟨x, ⟨hxT, hxs⟩, rfl⟩
        exact ⟨hxT, x, hxs, rfl⟩
      · rintro ⟨hyT, x, hxs, rfl⟩
        exact ⟨x, ⟨hyT, hxs⟩, rfl⟩
    rw [← hmap, lintegral_map' hφ.aemeasurable hGm]
    exact lintegral_withDensity_eq_lintegral_mul₀ (μ := volume.restrict s) hJm.aemeasurable
      (g := fun a ↦ φ (G a)) (hφ.comp_aemeasurable (hcont.aemeasurable hs))
  have inj_branches : ∀ (F : Type) [NormedAddCommGroup F] [InnerProductSpace ℝ F]
      [FiniteDimensional ℝ F] (s : Set (EuclideanSpace ℝ (Fin n))) (G : EuclideanSpace ℝ (Fin n) → F), MeasurableSet s →
      (∀ x ∈ s, DifferentiableAt ℝ G x) → (∀ x ∈ s, Function.Injective (fderiv ℝ G x)) →
      ∃ t : ℕ → Set (EuclideanSpace ℝ (Fin n)), (∀ i, MeasurableSet (t i)) ∧ Pairwise (Function.onFun Disjoint t) ∧
        (⋃ i, t i) = s ∧ ∀ i, InjOn G (t i) := by
    intro F _ _ _ s G hs hd hreg
    rcases eq_empty_or_nonempty s with rfl | hsne
    · exact ⟨fun _ ↦ ∅, fun _ ↦ MeasurableSet.empty, fun _ _ _ ↦ disjoint_bot_left,
        iUnion_empty, fun _ ↦ injOn_empty _⟩
    have hchoice : ∀ L : EuclideanSpace ℝ (Fin n) →L[ℝ] F, ∃ δ : ℝ≥0, 0 < δ ∧ (Function.Injective L →
        ∀ (u : Set (EuclideanSpace ℝ (Fin n))) (g : EuclideanSpace ℝ (Fin n) → F), ApproximatesLinearOn g L u δ → InjOn g u) := by
      intro L
      by_cases hL : Function.Injective L
      · obtain ⟨K, -, hK⟩ := L.toLinearMap.exists_antilipschitzWith (LinearMap.ker_eq_bot.mpr hL)
        have hK' : AntilipschitzWith K L := hK
        refine ⟨(K + 1)⁻¹, inv_pos.mpr (add_pos_of_nonneg_of_pos K.2 one_pos), fun _ u g hg ↦ ?_⟩
        intro x hx y hy hxy
        have he : ‖L x - L y‖ ≤ ((K + 1)⁻¹ : ℝ≥0) * ‖x - y‖ := by
          simpa only [map_sub, hxy, sub_self, zero_sub, norm_neg] using hg x hx y hy
        have hb : ‖x - y‖ ≤ K * ‖L x - L y‖ := by
          simpa only [dist_eq_norm] using hK'.le_mul_dist x y
        have hK1 : (K : ℝ) * ((K + 1)⁻¹ : ℝ≥0) < 1 := by
          rw [NNReal.coe_inv, NNReal.coe_add, NNReal.coe_one, ← div_eq_mul_inv,
            div_lt_one (by positivity)]
          exact lt_add_one _
        by_contra hne
        have hp : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
        have h1 : ‖x - y‖ ≤ (K : ℝ) * ((K + 1)⁻¹ : ℝ≥0) * ‖x - y‖ := by
          calc ‖x - y‖ ≤ K * ‖L x - L y‖ := hb
            _ ≤ K * (((K + 1)⁻¹ : ℝ≥0) * ‖x - y‖) := mul_le_mul_of_nonneg_left he K.2
            _ = _ := by ring
        have h2 : (K : ℝ) * ((K + 1)⁻¹ : ℝ≥0) * ‖x - y‖ < ‖x - y‖ := by
          simpa only [one_mul] using mul_lt_mul_of_pos_right hK1 hp
        exact (lt_irrefl _ (h1.trans_lt h2))
      · exact ⟨1, zero_lt_one, fun h ↦ (hL h).elim⟩
    choose δ hpos hδ using hchoice
    obtain ⟨t, L, hdisj, ht, hcover, happrox, hactual⟩ :=
      exists_partition_approximatesLinearOn_of_hasFDerivWithinAt G s (fderiv ℝ G)
        (fun x hx ↦ (hd x hx).hasFDerivAt.hasFDerivWithinAt) δ (fun L ↦ (hpos L).ne')
    refine ⟨fun i ↦ s ∩ t i, fun i ↦ hs.inter (ht i),
      pairwise_disjoint_mono hdisj (fun _ ↦ inter_subset_right), ?_, fun i ↦ ?_⟩
    · rw [← inter_iUnion]
      exact inter_eq_left.mpr hcover
    · obtain ⟨x, hx, heq⟩ := hactual hsne i
      exact hδ (L i) (heq ▸ hreg x hx) _ G (happrox i)
  have area_mult_regular : ∀ (F : Type) [NormedAddCommGroup F] [InnerProductSpace ℝ F]
      [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] (s : Set (EuclideanSpace ℝ (Fin n))) (G : EuclideanSpace ℝ (Fin n) → F)
      (w : EuclideanSpace ℝ (Fin n) → ℝ≥0∞), MeasurableSet s → (∀ x ∈ s, DifferentiableAt ℝ G x) →
      (∀ x ∈ s, Function.Injective (fderiv ℝ G x)) → Measurable w →
      Measurable (fun y ↦ ∑' x : ↥(s ∩ G ⁻¹' {y}), w x) ∧
      ∫⁻ y, (∑' x : ↥(s ∩ G ⁻¹' {y}), w x) ∂μHE[n] =
        ∫⁻ x in s, ENNReal.ofReal (fderiv ℝ G x).toLinearMap.normDet * w x := by
    intro F _ _ _ _ _ s G w hs hd hreg hw
    classical
    obtain ⟨t, ht, hdisj, hcover, hinj⟩ := inj_branches F s G hs hd hreg
    have hts : ∀ i, t i ⊆ s := fun i ↦ hcover ▸ subset_iUnion t i
    have hemb : ∀ i, MeasurableEmbedding ((t i).domRestrict G) := fun i ↦
      ContinuousOn.measurableEmbedding (f := G) (ht i)
        (fun x hx ↦ (hd x (hts i hx)).continuousAt.continuousWithinAt) (hinj i)
    have hbr : ∀ i y, (∑' x : ↥(t i ∩ G ⁻¹' {y}), w x) =
        Function.extend ((t i).domRestrict G) (fun x : t i ↦ w x) (fun _ ↦ 0) y := by
      intro i y
      by_cases hy : ∃ a : t i, (t i).domRestrict G a = y
      · obtain ⟨a, rfl⟩ := hy
        rw [(hemb i).injective.extend_apply]
        exact tsum_eq_single (⟨a.1, a.2, rfl⟩ : ↥(t i ∩ G ⁻¹' {(t i).domRestrict G a}))
          fun b hb ↦ absurd (Subtype.ext (hinj i b.2.1 a.2 (show G b.1 = G a.1 from b.2.2))) hb
      · rw [Function.extend_apply' _ _ _ hy]
        exact ENNReal.tsum_eq_zero.mpr fun b ↦ absurd ⟨⟨b.1, b.2.1⟩, b.2.2⟩ hy
    have hbrm : ∀ i, Measurable (fun y ↦ ∑' x : ↥(t i ∩ G ⁻¹' {y}), w x) := by
      intro i
      simp only [hbr]
      exact (hemb i).measurable_extend (hw.comp measurable_subtype_coe) measurable_const
    have hbri : ∀ i, ∫⁻ y, (∑' x : ↥(t i ∩ G ⁻¹' {y}), w x) ∂μHE[n] =
        ∫⁻ x in t i, ENNReal.ofReal (fderiv ℝ G x).toLinearMap.normDet * w x := by
      intro i
      have hsupp : (Function.support fun y ↦ ∑' x : ↥(t i ∩ G ⁻¹' {y}), w x) ⊆ G '' t i := by
        intro y hy
        by_contra hy'
        apply hy
        exact ENNReal.tsum_eq_zero.mpr fun b ↦ absurd ⟨b.1, b.2.1, b.2.2⟩ hy'
      rw [← setLIntegral_eq_of_support_subset hsupp,
        area_inj_weighted F (t i) G (ht i) (fun x hx ↦ hd x (hts i hx)) (fun x hx ↦ hreg x (hts i hx)) (hinj i)
          _ (hbrm i)]
      refine setLIntegral_congr_fun (ht i) fun x hx ↦ ?_
      congr 1
      exact tsum_eq_single (⟨x, hx, rfl⟩ : ↥(t i ∩ G ⁻¹' {G x}))
        fun b hb ↦ absurd (Subtype.ext (hinj i b.2.1 hx (show G b.1 = G x from b.2.2))) hb
    have hsum : ∀ y, (∑' x : ↥(s ∩ G ⁻¹' {y}), w x) = ∑' i, ∑' x : ↥(t i ∩ G ⁻¹' {y}), w x := by
      intro y
      have he : s ∩ G ⁻¹' {y} = ⋃ i, t i ∩ G ⁻¹' {y} := by
        rw [← iUnion_inter, hcover]
      rw [he]
      exact ENNReal.tsum_biUnion fun i _ j _ hij ↦
        (hdisj hij).mono inter_subset_left inter_subset_left
    simp only [hsum]
    refine ⟨Measurable.tsum hbrm, ?_⟩
    rw [lintegral_tsum fun i ↦ (hbrm i).aemeasurable, ← hcover, lintegral_iUnion ht hdisj]
    exact tsum_congr hbri
  have crit_null : ∀ (F : Type) [NormedAddCommGroup F] [InnerProductSpace ℝ F]
      [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] (Z : Set (EuclideanSpace ℝ (Fin n))) (G : EuclideanSpace ℝ (Fin n) → F),
      MeasurableSet Z → (∀ x ∈ Z, DifferentiableAt ℝ G x) →
      (∀ x ∈ Z, ¬ Function.Injective (fderiv ℝ G x)) → μHE[n] (G '' Z) = 0 := by
    intro F _ _ _ _ _ Z G hZ hd hcrit
    let e := (WithLp.prodContinuousLinearEquiv 2 ℝ F (EuclideanSpace ℝ (Fin n))).symm.toContinuousLinearMap
    obtain ⟨T, hTdef, hTc, hT0⟩ : ∃ T : (EuclideanSpace ℝ (Fin n) →L[ℝ] F) → ℝ → (EuclideanSpace ℝ (Fin n) →L[ℝ] WithLp 2 (F × EuclideanSpace ℝ (Fin n))),
        (∀ L ε, T L ε = e ∘L (L.prod (ε • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))))) ∧
        Continuous (fun p : (EuclideanSpace ℝ (Fin n) →L[ℝ] F) × ℝ ↦ (T p.1 p.2).toLinearMap.normDet) ∧
        (∀ L : EuclideanSpace ℝ (Fin n) →L[ℝ] F, ¬ Function.Injective L → (T L 0).toLinearMap.normDet = 0) := by
      refine ⟨fun L ε ↦ e ∘L (L.prod (ε • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)))), fun _ _ ↦ rfl,
        (normDet_cont (WithLp 2 (F × EuclideanSpace ℝ (Fin n)))).comp (Continuous.clm_comp continuous_const
          ((ContinuousLinearMap.prodₗᵢ ℝ).continuous.comp
            (continuous_fst.prodMk (continuous_snd.smul continuous_const)))), fun L hL ↦ ?_⟩
      by_contra hne
      apply hL
      intro u v huv
      have hinjT := ((e ∘L (L.prod ((0 : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))))).toLinearMap.normDet_ne_zero_tfae.out 1 5).mp hne
      apply hinjT
      refine congrArg e (Prod.ext huv ?_)
      simp
    have hpiece : ∀ Y ⊆ Z, MeasurableSet Y → volume Y ≠ ⊤ → ∀ B : ℝ,
        (∀ x ∈ Y, ‖fderiv ℝ G x‖ ≤ B) → μHE[n] (G '' Y) = 0 := by
      intro Y hYZ hY hYfin B hB
      obtain ⟨C, hC⟩ := ((isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n) →L[ℝ] F) B).prod
        (isCompact_Icc : IsCompact (Icc (-1 : ℝ) 1))).exists_bound_of_continuousOn
          hTc.continuousOn
      have hbound : ∀ ε : ℝ, ε ≠ 0 → μHE[n] (G '' Y) ≤ ((2 : ℝ≥0) : ℝ≥0∞) ^ 2 *
          ∫⁻ x in Y, ENNReal.ofReal (T (fderiv ℝ G x) ε).toLinearMap.normDet := by
        intro ε hε
        have hGε : ∀ x ∈ Y, HasFDerivAt (fun x ↦ e (G x, ε • x)) (T (fderiv ℝ G x) ε) x := by
          intro x hx
          rw [hTdef]
          exact e.hasFDerivAt.comp x
            ((hd x (hYZ hx)).hasFDerivAt.prodMk ((hasFDerivAt_id x).const_smul ε))
        have hinjε : Function.Injective (fun x : EuclideanSpace ℝ (Fin n) ↦ e (G x, ε • x)) := by
          intro u v huv
          have h1 := congrArg (fun z ↦ ((WithLp.prodContinuousLinearEquiv 2 ℝ F (EuclideanSpace ℝ (Fin n))) z).2) huv
          simp only [e, ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply] at h1
          exact smul_right_injective (EuclideanSpace ℝ (Fin n)) hε h1
        have hTinj : ∀ x, Function.Injective (T (fderiv ℝ G x) ε) := by
          intro x u v huv
          rw [hTdef] at huv
          have h1 := congrArg (fun z ↦ ((WithLp.prodContinuousLinearEquiv 2 ℝ F (EuclideanSpace ℝ (Fin n))) z).2) huv
          simp only [e, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
            ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearMap.prod_apply,
            FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.id_apply] at h1
          exact smul_right_injective (EuclideanSpace ℝ (Fin n)) hε h1
        have hproj : μHE[n] (G '' Y) ≤ μHE[n] ((fun x ↦ e (G x, ε • x)) '' Y) := by
          have hp : LipschitzWith 1
              (fun z : WithLp 2 (F × EuclideanSpace ℝ (Fin n)) ↦ (WithLp.prodContinuousLinearEquiv 2 ℝ F (EuclideanSpace ℝ (Fin n)) z).1) :=
            LipschitzWith.of_dist_le_mul fun a b ↦ by simpa using WithLp.dist_fst_le a b
          have h1 := LipschitzOnWith.euclideanHausdorffMeasure_image_le n
            (hp.lipschitzOnWith (s := (fun x ↦ e (G x, ε • x)) '' Y))
          rw [image_image, ENNReal.coe_one, one_pow, one_mul] at h1
          simpa only [e, ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply]
            using h1
        have hc := (area_cmp (WithLp 2 (F × EuclideanSpace ℝ (Fin n))) Y (fun x ↦ e (G x, ε • x)) hY
          (fun x hx ↦ (hGε x hx).differentiableAt)
          (fun x hx ↦ by rw [(hGε x hx).fderiv]; exact hTinj x)
          hinjε.injOn 2 (by norm_num)).1
        refine hproj.trans (hc.trans_eq ?_)
        congr 1
        exact setLIntegral_congr_fun hY fun x hx ↦ by rw [(hGε x hx).fderiv]
      have hmeas : ∀ ε : ℝ, Measurable
          (fun x ↦ ENNReal.ofReal (T (fderiv ℝ G x) ε).toLinearMap.normDet) := fun ε ↦
        ENNReal.measurable_ofReal.comp ((hTc.comp (continuous_id.prodMk continuous_const)).measurable.comp
          (measurable_fderiv ℝ G))
      have hlim : Tendsto (fun ε : ℝ ↦
          ∫⁻ x in Y, ENNReal.ofReal (T (fderiv ℝ G x) ε).toLinearMap.normDet) (𝓝 0) (𝓝 0) := by
        have h1 := tendsto_lintegral_filter_of_dominated_convergence (μ := volume.restrict Y)
          (l := 𝓝 (0 : ℝ))
          (F := fun ε x ↦ ENNReal.ofReal (T (fderiv ℝ G x) ε).toLinearMap.normDet) (f := fun _ ↦ 0)
          (fun _ ↦ ENNReal.ofReal C) (Eventually.of_forall hmeas) ?_ ?_ ?_
        · simpa only [lintegral_zero] using h1
        · filter_upwards [Icc_mem_nhds (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1)]
            with ε hε
          filter_upwards [ae_restrict_mem hY] with x hx
          exact ENNReal.ofReal_le_ofReal ((le_abs_self _).trans (hC ⟨fderiv ℝ G x, ε⟩
            ⟨mem_closedBall_zero_iff.mpr (hB x hx), hε⟩))
        · rw [lintegral_const, Measure.restrict_apply_univ]
          exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hYfin
        · filter_upwards [ae_restrict_mem hY] with x hx
          have h2 : Continuous (fun ε : ℝ ↦
              ENNReal.ofReal (T (fderiv ℝ G x) ε).toLinearMap.normDet) :=
            ENNReal.continuous_ofReal.comp
              (hTc.comp ((continuous_const (y := fderiv ℝ G x)).prodMk continuous_id))
          exact h2.tendsto' 0 0 (by
            show ENNReal.ofReal (T (fderiv ℝ G x) 0).toLinearMap.normDet = 0
            rw [hT0 _ (hcrit x (hYZ hx)), ENNReal.ofReal_zero])
      apply le_antisymm _ bot_le
      have hlim' := ENNReal.Tendsto.const_mul (a := ((2 : ℝ≥0) : ℝ≥0∞) ^ 2)
        (hlim.mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))) (Or.inr (by simp))
      rw [mul_zero] at hlim'
      exact ge_of_tendsto hlim' (eventually_nhdsWithin_of_forall fun ε hε ↦ hbound ε hε)
    let t : ℕ → Set (EuclideanSpace ℝ (Fin n)) := fun k ↦ Z ∩ Metric.closedBall 0 k ∩ {x | ‖fderiv ℝ G x‖ ≤ k}
    have ht : ∀ k, MeasurableSet (t k) := fun k ↦ (hZ.inter measurableSet_closedBall).inter
      (measurableSet_le (measurable_fderiv ℝ G).norm measurable_const)
    have hcover : Z ⊆ ⋃ k, t k := by
      intro x hx
      obtain ⟨k, hk⟩ := exists_nat_gt (max ‖x‖ ‖fderiv ℝ G x‖)
      exact mem_iUnion.mpr ⟨k, ⟨hx, mem_closedBall_zero_iff.mpr ((le_max_left _ _).trans hk.le)⟩,
        (le_max_right _ _).trans hk.le⟩
    apply measure_mono_null (image_mono hcover)
    rw [image_iUnion]
    exact measure_iUnion_null fun k ↦ hpiece (t k) (fun x hx ↦ hx.1.1) (ht k)
      (ne_top_of_le_ne_top measure_closedBall_lt_top.ne (measure_mono fun x hx ↦ hx.1.2)) k
      (fun x hx ↦ hx.2)
  have area_mult : ∀ (F : Type) [NormedAddCommGroup F] [InnerProductSpace ℝ F]
      [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] (A : Set (EuclideanSpace ℝ (Fin n))) (G : EuclideanSpace ℝ (Fin n) → F)
      (K : ℝ≥0) (w : EuclideanSpace ℝ (Fin n) → ℝ≥0∞), NullMeasurableSet A volume → LipschitzOnWith K G A →
      (∀ᵐ x ∂volume, x ∈ A → DifferentiableAt ℝ G x) → AEMeasurable w (volume.restrict A) →
      AEMeasurable (fun y ↦ ∑' x : ↥(A ∩ G ⁻¹' {y}), w x) μHE[n] ∧
      ∫⁻ y, (∑' x : ↥(A ∩ G ⁻¹' {y}), w x) ∂μHE[n] =
        ∫⁻ x in A, ENNReal.ofReal (fderiv ℝ G x).toLinearMap.normDet * w x := by
    intro F _ _ _ _ _ A G K w hA hL hdA hw
    obtain ⟨A₁, hA₁A, hA₁m, hA₁ae⟩ := hA.exists_measurable_subset_ae_eq
    have hJm : Measurable (fun x ↦ (fderiv ℝ G x).toLinearMap.normDet) :=
      (normDet_cont F).measurable.comp (measurable_fderiv ℝ G)
    obtain ⟨R, hRm, hR⟩ : ∃ R : Set (EuclideanSpace ℝ (Fin n)), MeasurableSet R ∧ ∀ x, x ∈ R ↔
        (x ∈ A₁ ∧ DifferentiableAt ℝ G x) ∧ (fderiv ℝ G x).toLinearMap.normDet ≠ 0 :=
      ⟨_, (hA₁m.inter (measurableSet_of_differentiableAt ℝ G)).inter
        (hJm (measurableSet_singleton 0)).compl, fun _ ↦ Iff.rfl⟩
    obtain ⟨Z, hZm, hZ⟩ : ∃ Z : Set (EuclideanSpace ℝ (Fin n)), MeasurableSet Z ∧ ∀ x, x ∈ Z ↔
        (x ∈ A₁ ∧ DifferentiableAt ℝ G x) ∧ (fderiv ℝ G x).toLinearMap.normDet = 0 :=
      ⟨_, (hA₁m.inter (measurableSet_of_differentiableAt ℝ G)).inter
        (hJm (measurableSet_singleton 0)), fun _ ↦ Iff.rfl⟩
    have hgood : ∀ᵐ x ∂volume, x ∈ A → (x ∈ A₁ ∧ DifferentiableAt ℝ G x) ∧ w x = hw.mk w x := by
      filter_upwards [hA₁ae.mem_iff, hdA, (ae_restrict_iff'₀ hA).mp hw.ae_eq_mk]
        with x h1 h2 h3 hx
      exact ⟨⟨h1.mpr hx, h2 hx⟩, h3 hx⟩
    obtain ⟨N, hNA, hN0, hNdef⟩ : ∃ N : Set (EuclideanSpace ℝ (Fin n)), N ⊆ A ∧ volume N = 0 ∧ ∀ x ∈ A, x ∉ N →
        (x ∈ A₁ ∧ DifferentiableAt ℝ G x) ∧ w x = hw.mk w x :=
      ⟨{x | ¬ (x ∈ A → (x ∈ A₁ ∧ DifferentiableAt ℝ G x) ∧ w x = hw.mk w x)},
        fun x hx ↦ (not_imp.mp hx).1, ae_iff.mp hgood, fun x hxA hxN ↦ (not_not.mp hxN) hxA⟩
    have hGN : μHE[n] (G '' N) = 0 := by
      have h1 := LipschitzOnWith.euclideanHausdorffMeasure_image_le n
        (hL.mono hNA)
      rw [EuclideanSpace.euclideanHausdorffMeasure_eq_volume, hN0, mul_zero] at h1
      exact le_antisymm h1 bot_le
    have hGZ := crit_null F Z G hZm (fun x hx ↦ ((hZ x).mp hx).1.2) fun x hx hi ↦
      (LinearMap.normDet_eq_zero_iff_ker_ne_bot.mp ((hZ x).mp hx).2) (LinearMap.ker_eq_bot.mpr hi)
    obtain ⟨hmeasR, hintR⟩ := area_mult_regular F R G (hw.mk w) hRm (fun x hx ↦ ((hR x).mp hx).1.2)
      (fun x hx ↦ LinearMap.ker_eq_bot.mp (not_not.mp fun hk ↦
        ((hR x).mp hx).2 (LinearMap.normDet_eq_zero_iff_ker_ne_bot.mpr hk)))
      hw.measurable_mk
    have hfib : (fun y ↦ ∑' x : ↥(A ∩ G ⁻¹' {y}), w x) =ᵐ[μHE[n]]
        fun y ↦ ∑' x : ↥(R ∩ G ⁻¹' {y}), hw.mk w x := by
      filter_upwards [measure_eq_zero_iff_ae_notMem.mp (measure_union_null hGN hGZ)] with y hy
      have hset : A ∩ G ⁻¹' {y} = R ∩ G ⁻¹' {y} := by
        ext x
        constructor
        · rintro ⟨hxA, hxy⟩
          have hxN := hNdef x hxA fun hxN' ↦ hy (Or.inl ⟨x, hxN', hxy⟩)
          exact ⟨(hR x).mpr ⟨hxN.1, fun h0 ↦ hy (Or.inr ⟨x, (hZ x).mpr ⟨hxN.1, h0⟩, hxy⟩)⟩, hxy⟩
        · rintro ⟨hxR, hxy⟩
          exact ⟨hA₁A ((hR x).mp hxR).1.1, hxy⟩
      rw [hset]
      exact tsum_congr fun x ↦ (hNdef x.1 (hA₁A ((hR x.1).mp x.2.1).1.1)
        fun hxN' ↦ hy (Or.inl ⟨x.1, hxN', x.2.2⟩)).2
    refine ⟨hmeasR.aemeasurable.congr hfib.symm, ?_⟩
    rw [lintegral_congr_ae hfib, hintR, ← inter_eq_left.mpr (fun x hx ↦ hA₁A ((hR x).mp hx).1.1),
      ← setLIntegral_indicator hRm]
    refine lintegral_congr_ae ?_
    filter_upwards [(ae_restrict_iff'₀ hA).mpr hgood] with x hx
    by_cases hxR : x ∈ R
    · rw [indicator_of_mem hxR, hx.2]
    · rw [indicator_of_notMem hxR, not_not.mp fun h0 ↦ hxR ((hR x).mpr ⟨hx.1, h0⟩),
        ENNReal.ofReal_zero, zero_mul]
  intro N p ψ f D K C J S h hD hdiff hinj hψL hanti hgL hSD hS hJ hh
  set B : Set (EuclideanSpace ℝ (Fin n)) := D ∩ ψ ⁻¹' S with hBdef
  have hBD : B ⊆ D := inter_subset_left
  have hψinj : InjOn ψ D := by
    intro u hu v hv huv
    have := hanti u hu v hv
    rw [huv, dist_self, mul_zero] at this
    exact dist_le_zero.mp this
  have hφL : LipschitzOnWith C (Function.invFunOn ψ D) (ψ '' D) := by
    refine LipschitzOnWith.of_dist_le_mul fun y₁ hy₁ y₂ hy₂ ↦ ?_
    obtain ⟨u₁, hu₁, rfl⟩ := hy₁
    obtain ⟨u₂, hu₂, rfl⟩ := hy₂
    rw [hψinj.leftInvOn_invFunOn hu₁, hψinj.leftInvOn_invFunOn hu₂]
    exact hanti u₁ hu₁ u₂ hu₂
  have hpre : ∀ E ⊆ ψ '' D, D ∩ ψ ⁻¹' E = Function.invFunOn ψ D '' E := by
    intro E hE
    ext u
    constructor
    · rintro ⟨huD, huE⟩
      exact ⟨ψ u, huE, hψinj.leftInvOn_invFunOn huD⟩
    · rintro ⟨y, hyE, rfl⟩
      have hy : ∃ a ∈ D, ψ a = y := hE hyE
      refine ⟨Function.invFunOn_mem hy, ?_⟩
      rw [mem_preimage, Function.invFunOn_eq hy]
      exact hyE
  have hnullpre : ∀ E ⊆ ψ '' D, μHE[n] E = 0 →
      (volume : Measure (EuclideanSpace ℝ (Fin n))) (D ∩ ψ ⁻¹' E) = 0 := by
    intro E hE hE0
    rw [hpre E hE, ← EuclideanSpace.euclideanHausdorffMeasure_eq_volume]
    refine le_antisymm ?_ bot_le
    calc μHE[n] (Function.invFunOn ψ D '' E)
        ≤ (C : ℝ≥0∞) ^ n * μHE[n] E :=
          LipschitzOnWith.euclideanHausdorffMeasure_image_le n
            (hφL.mono hE)
      _ = 0 := by rw [hE0, mul_zero]
  have hDc : IsClosed D := hD.isClosed
  have hψtm : Measurable (D.piecewise ψ 0) :=
    ContinuousOn.measurable_piecewise hψL.continuousOn continuous_zero.continuousOn
      hDc.measurableSet
  have hψt_eq : ∀ u ∈ D, D.piecewise ψ 0 u = ψ u := fun u hu ↦ Set.piecewise_eq_of_mem _ _ _ hu
  obtain ⟨S', hS'S, hS'm, hS'ae⟩ := hS.exists_measurable_subset_ae_eq
  have hSS' : μHE[n] (S \ S') = 0 := (ae_eq_set.mp hS'ae).2
  have hBm : NullMeasurableSet B volume := by
    have h1 : MeasurableSet (D ∩ D.piecewise ψ 0 ⁻¹' S') := hDc.measurableSet.inter (hψtm hS'm)
    have h2 : (volume : Measure (EuclideanSpace ℝ (Fin n))) (D ∩ ψ ⁻¹' (S \ S')) = 0 :=
      hnullpre _ (Set.sdiff_subset.trans hSD) hSS'
    have heq : B = (D ∩ D.piecewise ψ 0 ⁻¹' S') ∪ (D ∩ ψ ⁻¹' (S \ S')) := by
      ext u
      simp only [hBdef, mem_inter_iff, mem_preimage, mem_union, Set.mem_sdiff]
      constructor
      · rintro ⟨huD, huS⟩
        by_cases hu' : ψ u ∈ S'
        · exact Or.inl ⟨huD, by rw [hψt_eq u huD]; exact hu'⟩
        · exact Or.inr ⟨huD, huS, hu'⟩
      · rintro (⟨huD, hu'⟩ | ⟨huD, huS, -⟩)
        · rw [hψt_eq u huD] at hu'
          exact ⟨huD, hS'S hu'⟩
        · exact ⟨huD, huS⟩
    rw [heq]
    exact h1.nullMeasurableSet.union (NullMeasurableSet.of_null h2)
  have hE0 : μHE[n] (S ∩ {x | h x ≠ hh.mk h x}) = 0 := by
    have := (ae_restrict_iff'₀ hS).mp hh.ae_eq_mk
    rw [ae_iff] at this
    refine measure_mono_null (fun x hx ↦ ?_) this
    simp only [Set.mem_ofPred_eq, not_imp]
    exact ⟨hx.1, hx.2⟩
  have hbadh : (volume : Measure (EuclideanSpace ℝ (Fin n))) (D ∩ ψ ⁻¹' (S ∩ {x | h x ≠ hh.mk h x})) = 0 :=
    hnullpre _ (inter_subset_left.trans hSD) hE0
  have hhψ : AEMeasurable (fun u ↦ h (ψ u)) (volume.restrict B) := by
    refine ⟨fun u ↦ hh.mk h (D.piecewise ψ 0 u), hh.measurable_mk.comp hψtm, ?_⟩
    refine (ae_restrict_iff'₀ hBm).mpr ?_
    rw [ae_iff]
    refine measure_mono_null (fun u hu ↦ ?_) hbadh
    simp only [Set.mem_ofPred_eq, not_imp] at hu
    obtain ⟨⟨huD, huS⟩, hne⟩ := hu
    rw [hψt_eq u huD] at hne
    exact ⟨huD, huS, hne⟩
  have hJψm : Measurable (fun u ↦ (fderiv ℝ ψ u).toLinearMap.normDet) :=
    (normDet_cont (EuclideanSpace ℝ (Fin N))).measurable.comp (measurable_fderiv ℝ ψ)
  have hJgm : Measurable (fun u ↦ (fderiv ℝ (f ∘ ψ) u).toLinearMap.normDet) :=
    (normDet_cont (EuclideanSpace ℝ (Fin p))).measurable.comp (measurable_fderiv ℝ (f ∘ ψ))
  have hJψpos : ∀ u ∈ D, 0 < (fderiv ℝ ψ u).toLinearMap.normDet := by
    intro u hu
    refine lt_of_le_of_ne (LinearMap.normDet_nonneg _) (Ne.symm ?_)
    intro h0
    exact (LinearMap.normDet_eq_zero_iff_ker_ne_bot.mp h0) (LinearMap.ker_eq_bot.mpr (hinj u hu))
  have hJrel : ∀ᵐ u ∂(volume.restrict B), J (ψ u) * (fderiv ℝ ψ u).toLinearMap.normDet =
      (fderiv ℝ (f ∘ ψ) u).toLinearMap.normDet := by
    refine (ae_restrict_iff'₀ hBm).mpr ?_
    filter_upwards [hJ] with u hu huB
    exact (hu huB.1 huB.2).2
  have hJae : ∀ᵐ u ∂(volume.restrict B), (fderiv ℝ (f ∘ ψ) u).toLinearMap.normDet /
      (fderiv ℝ ψ u).toLinearMap.normDet = J (ψ u) := by
    have hD' : ∀ᵐ u ∂(volume.restrict B), u ∈ B := ae_restrict_mem₀ hBm
    filter_upwards [hJrel, hD'] with u hu huB
    rw [← hu, mul_div_assoc, div_self (hJψpos u huB.1).ne', mul_one]
  have hJψm' : AEMeasurable (fun u ↦ J (ψ u)) (volume.restrict B) :=
    (hJgm.div hJψm).aemeasurable.congr hJae
  have hw : AEMeasurable (fun u ↦ h (ψ u) * ENNReal.ofReal (J (ψ u))) (volume.restrict B) :=
    hhψ.mul (ENNReal.measurable_ofReal.comp_aemeasurable hJψm')
  have A1 := area_mult (EuclideanSpace ℝ (Fin N)) B ψ K (fun u ↦ h (ψ u) * ENNReal.ofReal (J (ψ u))) hBm (hψL.mono hBD)
    (Eventually.of_forall fun u hu ↦ hdiff u hu.1) hw
  have hdg : ∀ᵐ u ∂(volume : Measure (EuclideanSpace ℝ (Fin n))), u ∈ B → DifferentiableAt ℝ (f ∘ ψ) u := by
    filter_upwards [hJ] with u hu huB
    exact (hu huB.1 huB.2).1
  have A2 := area_mult (EuclideanSpace ℝ (Fin p)) B (f ∘ ψ) K (fun u ↦ h (ψ u)) hBm (hgL.mono hBD) hdg hhψ
  have hfib1 : ∀ y, (∑' x : ↥(B ∩ ψ ⁻¹' {y}), h (ψ x) * ENNReal.ofReal (J (ψ x))) =
      S.indicator (fun x ↦ h x * ENNReal.ofReal (J x)) y := by
    intro y
    by_cases hy : y ∈ S
    · rw [indicator_of_mem hy]
      obtain ⟨u, huD, rfl⟩ := hSD hy
      exact tsum_eq_single (⟨u, ⟨huD, hy⟩, rfl⟩ : ↥(B ∩ ψ ⁻¹' {ψ u})) fun b hb ↦
        absurd (Subtype.ext (hψinj b.2.1.1 huD (show ψ b.1 = ψ u from b.2.2))) hb
    · rw [indicator_of_notMem hy]
      exact ENNReal.tsum_eq_zero.mpr fun b ↦
        absurd (show y ∈ S by rw [← (show ψ b.1 = y from b.2.2)]; exact b.2.1.2) hy
  have hfib2 : ∀ y, (∑' x : ↥(B ∩ (f ∘ ψ) ⁻¹' {y}), h (ψ x)) =
      ∑' x : ↥(S ∩ f ⁻¹' {y}), h x := by
    intro y
    have hinj' : Function.Injective (fun b : ↥(B ∩ (f ∘ ψ) ⁻¹' {y}) ↦
        (⟨ψ b.1, b.2.1.2, b.2.2⟩ : ↥(S ∩ f ⁻¹' {y}))) := by
      intro b₁ b₂ hb
      exact Subtype.ext (hψinj b₁.2.1.1 b₂.2.1.1 (congrArg Subtype.val hb))
    have hsurj : Function.Surjective (fun b : ↥(B ∩ (f ∘ ψ) ⁻¹' {y}) ↦
        (⟨ψ b.1, b.2.1.2, b.2.2⟩ : ↥(S ∩ f ⁻¹' {y}))) := by
      rintro ⟨x, hxS, hxf⟩
      obtain ⟨u, huD, rfl⟩ := hSD hxS
      exact ⟨⟨u, ⟨huD, hxS⟩, hxf⟩, rfl⟩
    exact (Equiv.ofBijective _ ⟨hinj', hsurj⟩).tsum_eq (fun x : ↥(S ∩ f ⁻¹' {y}) ↦ h x)
  have hfun : (fun y ↦ ∑' x : ↥(S ∩ f ⁻¹' {y}), h x) =
      fun y ↦ ∑' x : ↥(B ∩ (f ∘ ψ) ⁻¹' {y}), h (ψ x) :=
    funext fun y ↦ (hfib2 y).symm
  refine ⟨?_, by rw [hfun]; exact A2.1⟩
  calc ∫⁻ x in S, h x * ENNReal.ofReal (J x) ∂μHE[n]
      = ∫⁻ y, S.indicator (fun x ↦ h x * ENNReal.ofReal (J x)) y ∂μHE[n] :=
        (lintegral_indicator₀ hS _).symm
    _ = ∫⁻ y, ∑' x : ↥(B ∩ ψ ⁻¹' {y}), h (ψ x) * ENNReal.ofReal (J (ψ x)) ∂μHE[n] :=
        lintegral_congr fun y ↦ (hfib1 y).symm
    _ = ∫⁻ u in B, ENNReal.ofReal (fderiv ℝ ψ u).toLinearMap.normDet *
          (h (ψ u) * ENNReal.ofReal (J (ψ u))) := A1.2
    _ = ∫⁻ u in B, ENNReal.ofReal (fderiv ℝ (f ∘ ψ) u).toLinearMap.normDet * h (ψ u) := by
        apply lintegral_congr_ae
        filter_upwards [hJrel] with u h3
        rw [← h3, mul_comm (J (ψ u)), ENNReal.ofReal_mul (LinearMap.normDet_nonneg _)]
        ring
    _ = ∫⁻ y, ∑' x : ↥(B ∩ (f ∘ ψ) ⁻¹' {y}), h (ψ x) ∂μHE[n] := A2.2.symm
    _ = ∫⁻ y, ∑' x : ↥(S ∩ f ⁻¹' {y}), h x ∂μHE[n] := lintegral_congr hfib2











private theorem lintegral_eq_lintegral_tsum_of_cover : ∀ (X Y : Type) [MeasurableSpace X]
    [MeasurableSpace Y] (μ : Measure X) (ν : Measure Y) (f : X → Y) (g h : X → ℝ≥0∞) (M : Set X)
    (G : ℕ → Set X), NullMeasurableSet M μ → (∀ α, NullMeasurableSet (G α) μ) →
    μ (M \ ⋃ α, G α) = 0 → ν (f '' (M \ ⋃ α, G α)) = 0 →
    (∀ α, ∀ S ⊆ M ∩ G α, NullMeasurableSet S μ →
      (∫⁻ x in S, g x ∂μ = ∫⁻ y, ∑' x : ↥(S ∩ f ⁻¹' {y}), h x ∂ν) ∧
        AEMeasurable (fun y ↦ ∑' x : ↥(S ∩ f ⁻¹' {y}), h x) ν) →
    ∫⁻ x in M, g x ∂μ = ∫⁻ y, ∑' x : ↥(M ∩ f ⁻¹' {y}), h x ∂ν := by
  intro X Y _ _ μ ν f g h M G hM hG hnull himnull H
  let S : ℕ → Set X := fun α ↦ M ∩ disjointed G α
  have hSsub : ∀ α, S α ⊆ M ∩ G α := fun α x hx ↦ ⟨hx.1, disjointed_subset G α hx.2⟩
  have hSmeas : ∀ α, NullMeasurableSet (S α) μ := fun α ↦
    hM.inter (NullMeasurableSet.disjointed hG α)
  have hSdisj : Pairwise (Function.onFun Disjoint S) := fun a b hab ↦
    (show Disjoint (disjointed G a) (disjointed G b) from disjoint_disjointed G hab).mono
      inter_subset_right inter_subset_right
  have hSU : ⋃ α, S α = M ∩ ⋃ α, G α := by
    change ⋃ α, (M ∩ disjointed G α) = M ∩ ⋃ α, G α
    rw [← inter_iUnion, iUnion_disjointed]
  have hMae : M ∩ ⋃ α, G α =ᵐ[μ] M := by
    rw [ae_eq_set]
    refine ⟨?_, ?_⟩
    · rw [sdiff_eq_empty.mpr inter_subset_left, measure_empty]
    · exact measure_mono_null (show M \ (M ∩ ⋃ α, G α) ⊆ M \ ⋃ α, G α from
        fun x hx ↦ ⟨hx.1, fun hG' ↦ hx.2 ⟨hx.1, hG'⟩⟩) hnull
  have hE : ∀ᵐ y ∂ν,
      ∑' α, ∑' x : ↥(S α ∩ f ⁻¹' {y}), h x = ∑' x : ↥(M ∩ f ⁻¹' {y}), h x := by
    rw [ae_iff]
    refine measure_mono_null (fun y hy ↦ ?_) himnull
    rw [mem_ofPred_eq] at hy
    by_contra hy'
    apply hy
    have hset : ⋃ α, (S α ∩ f ⁻¹' {y}) = M ∩ f ⁻¹' {y} := by
      rw [← iUnion_inter, hSU]
      ext x
      simp only [mem_inter_iff, mem_iUnion, mem_preimage, mem_singleton_iff]
      constructor
      · rintro ⟨⟨hxM, _⟩, hfx⟩
        exact ⟨hxM, hfx⟩
      · rintro ⟨hxM, hfx⟩
        refine ⟨⟨hxM, ?_⟩, hfx⟩
        by_contra hxG
        exact hy' ⟨x, ⟨hxM, by simpa [mem_iUnion] using hxG⟩, hfx⟩
    have hdisj : (Set.univ : Set ℕ).PairwiseDisjoint (fun α ↦ S α ∩ f ⁻¹' {y}) := by
      intro a _ b _ hab
      exact (show Disjoint (S a) (S b) from hSdisj hab).mono inter_subset_left inter_subset_left
    rw [← ENNReal.tsum_biUnion hdisj, hset]
  calc ∫⁻ x in M, g x ∂μ = ∫⁻ x in ⋃ α, S α, g x ∂μ := by
        rw [hSU, Measure.restrict_congr_set hMae]
    _ = ∑' α, ∫⁻ x in S α, g x ∂μ := lintegral_iUnion₀ hSmeas hSdisj.aedisjoint g
    _ = ∑' α, ∫⁻ y, ∑' x : ↥(S α ∩ f ⁻¹' {y}), h x ∂ν :=
        tsum_congr fun α ↦ (H α (S α) (hSsub α) (hSmeas α)).1
    _ = ∫⁻ y, ∑' α, ∑' x : ↥(S α ∩ f ⁻¹' {y}), h x ∂ν :=
        (lintegral_tsum fun α ↦ (H α (S α) (hSsub α) (hSmeas α)).2).symm
    _ = ∫⁻ y, ∑' x : ↥(M ∩ f ⁻¹' {y}), h x ∂ν := lintegral_congr_ae hE

















private theorem area_formula_of_countablyRectifiable_aux :
    ∀ (n ℓ ℓ₁ : ℕ) (M U : Set (EuclideanSpace ℝ (Fin (n + ℓ))))
      (θ : EuclideanSpace ℝ (Fin (n + ℓ)) → ℝ)
      (f : EuclideanSpace ℝ (Fin (n + ℓ)) → EuclideanSpace ℝ (Fin (n + ℓ₁))),
    NullMeasurableSet M μHE[n] → CountablyRectifiable n M →
      IsPositiveLocallyIntegrableWeight n M θ → IsOpen U → M ⊆ U → LocallyLipschitzOn U f →
      (∀ᵐ x ∂(μHE[n] : Measure (EuclideanSpace ℝ (Fin (n + ℓ)))), x ∈ M →
          ∃ (P : Submodule ℝ (EuclideanSpace ℝ (Fin (n + ℓ))))
            (L : P →L[ℝ] EuclideanSpace ℝ (Fin (n + ℓ₁))),
            HasWeightedApproximateTangentSpaceAt n M θ x P ∧ HasTangentialDifferentialAt P f x L) ∧
      (∀ A ⊆ M, NullMeasurableSet A μHE[n] →
          ∫⁻ x in A, ENNReal.ofReal (Rectifiable.areaJacobian (tangentialDifferential (approxTangentPlane n M θ x) f x)) ∂μHE[n] =
            ∫⁻ y, ((A ∩ f ⁻¹' {y}).encard : ℝ≥0∞) ∂μHE[n]) ∧
      ∀ h : EuclideanSpace ℝ (Fin (n + ℓ)) → ℝ≥0∞,
        AEMeasurable h ((μHE[n] : Measure (EuclideanSpace ℝ (Fin (n + ℓ)))).restrict M) →
        ∫⁻ x in M, h x * ENNReal.ofReal (Rectifiable.areaJacobian (tangentialDifferential (approxTangentPlane n M θ x) f x)) ∂μHE[n] =
          ∫⁻ y, ∑' x : ↥(M ∩ f ⁻¹' {y}), h x ∂μHE[n] := by
  intro n ℓ ℓ₁ M U θ f hM hrect hθ hU hMU hf
  obtain ⟨N₀, Nj, hN₀, hNj, hMcov⟩ :=
    (countablyRectifiable_iff_submanifold_cover n ℓ M).mp hrect
  obtain ⟨V, D, ψ, K, C, hpc, hMcov'⟩ :=
    exists_biLipschitz_chart_cover_of_submanifold_cover n (n + ℓ) (n + ℓ₁) M U N₀ Nj f hU hMU hf hNj hMcov
  set J : EuclideanSpace ℝ (Fin (n + ℓ)) → ℝ := fun x ↦ Rectifiable.areaJacobian (tangentialDifferential (approxTangentPlane n M θ x) f x)
  have hgood : ∀ α, ∀ᵐ u ∂(volume : Measure (EuclideanSpace ℝ (Fin n))), u ∈ V α → ψ α u ∈ M →
      HasWeightedApproximateTangentSpaceAt n M θ (ψ α u)
        (LinearMap.range (fderiv ℝ (ψ α) u).toLinearMap) ∧
      DifferentiableAt ℝ (f ∘ ψ α) u ∧
      (∃ L : ↥(LinearMap.range (fderiv ℝ (ψ α) u).toLinearMap) →L[ℝ] EuclideanSpace ℝ (Fin (n + ℓ₁)),
        HasTangentialDifferentialAt (LinearMap.range (fderiv ℝ (ψ α) u).toLinearMap) f
          (ψ α u) L) ∧
      J (ψ α u) * (fderiv ℝ (ψ α) u).toLinearMap.normDet =
        (fderiv ℝ (f ∘ ψ α) u).toLinearMap.normDet := by
    intro α
    obtain ⟨hVo, hψC, hψinj, -, -, -, -, -⟩ := hpc α
    filter_upwards [ae_hasWeightedApproximateTangentSpaceAt_and_hasLineDerivAt_chart n ℓ (n + ℓ₁) M U θ f (V α)
      (ψ α) hM hθ hU hMU hf hVo hψC hψinj] with u hu huV huM
    obtain ⟨hA, hB, hC⟩ := hu huV huM
    obtain ⟨-, hL, hjac⟩ :=
      areaJacobian_mul_normDet_eq_normDet_comp n (n + ℓ) (n + ℓ₁) M θ f (ψ α) u
        (hθ.2.1 _ huM).ne' hA hC
    exact ⟨hA, hB, hL, hjac⟩
  have hGmeas : ∀ α, NullMeasurableSet (ψ α '' D α) (μHE[n] : Measure (EuclideanSpace ℝ (Fin (n + ℓ)))) := by
    intro α
    obtain ⟨-, -, -, hDc, -, hLψ, -, -⟩ := hpc α
    exact (hDc.image_of_continuousOn hLψ.continuousOn).isClosed.measurableSet.nullMeasurableSet
  have huncov : ∀ A ⊆ M, μHE[n] (A \ ⋃ α, ψ α '' D α) = 0 := by
    intro A hAM
    refine measure_mono_null (fun x hx ↦ ?_) hN₀
    rcases hMcov' (hAM hx.1) with hx0 | hx1
    · exact hx0
    · exact absurd hx1 hx.2
  have himnull : ∀ A ⊆ M, μHE[n] (f '' (A \ ⋃ α, ψ α '' D α)) = 0 := fun A hAM ↦
    euclideanHausdorffMeasure_image_eq_zero_of_locallyLipschitzOn (n + ℓ) (n + ℓ₁) n U _ f hf
      (fun x hx ↦ hMU (hAM hx.1)) (huncov A hAM)
  have hpiece : ∀ (h : EuclideanSpace ℝ (Fin (n + ℓ)) → ℝ≥0∞) (α : ℕ) (S : Set (EuclideanSpace ℝ (Fin (n + ℓ)))),
      S ⊆ M ∩ ψ α '' D α → NullMeasurableSet S μHE[n] →
      AEMeasurable h ((μHE[n] : Measure (EuclideanSpace ℝ (Fin (n + ℓ)))).restrict S) →
      (∫⁻ x in S, h x * ENNReal.ofReal (J x) ∂μHE[n] =
        ∫⁻ y, ∑' x : ↥(S ∩ f ⁻¹' {y}), h x ∂μHE[n]) ∧
      AEMeasurable (fun y ↦ ∑' x : ↥(S ∩ f ⁻¹' {y}), h x) (μHE[n] : Measure (EuclideanSpace ℝ (Fin (n + ℓ₁)))) := by
    intro h α S hS hSmeas hh
    obtain ⟨hVo, hψC, hψinj, hDc, hDV, hLψ, hanti, hLfψ⟩ := hpc α
    refine lintegral_areaJacobian_on_chart_piece n (n + ℓ) (n + ℓ₁) (ψ α) f (D α) (K α) (C α) J S
      h hDc (fun u hu ↦ ((hψC.differentiableOn one_ne_zero) u (hDV hu)).differentiableAt
        (hVo.mem_nhds (hDV hu))) (fun u hu ↦ hψinj u (hDV hu)) hLψ hanti hLfψ
      (fun x hx ↦ (hS hx).2) hSmeas ?_ hh
    filter_upwards [hgood α] with u hu huD huS
    obtain ⟨-, hB, -, hjac⟩ := hu (hDV huD) (hS huS).1
    exact ⟨hB, hjac⟩
  refine ⟨?_, ?_, ?_⟩
  · choose v hv hvgood using fun α ↦ (hgood α).exists_mem
    rw [ae_iff]
    refine measure_mono_null (t := N₀ ∪ ⋃ α, ψ α '' (D α \ v α)) (fun x hx ↦ ?_) ?_
    · simp only [mem_ofPred_eq, not_imp] at hx
      obtain ⟨hxM, hxbad⟩ := hx
      rcases hMcov' hxM with hx0 | hx1
      · exact Or.inl hx0
      · obtain ⟨α, u, huD, rfl⟩ := mem_iUnion.mp hx1
        by_cases huv : u ∈ v α
        · obtain ⟨hA, -, ⟨L, hL⟩, -⟩ := hvgood α u huv ((hpc α).2.2.2.2.1 huD) hxM
          exact absurd ⟨_, L, hA, hL⟩ hxbad
        · exact Or.inr (mem_iUnion.mpr ⟨α, u, ⟨huD, huv⟩, rfl⟩)
    · refine measure_union_null hN₀ (measure_iUnion_null fun α ↦ le_antisymm ?_ bot_le)
      obtain ⟨-, -, -, -, -, hLψ, -, -⟩ := hpc α
      calc μHE[n] (ψ α '' (D α \ v α))
          ≤ (K α : ℝ≥0∞) ^ n * μHE[n] (D α \ v α) :=
            LipschitzOnWith.euclideanHausdorffMeasure_image_le n
              (hLψ.mono sdiff_subset)
        _ = 0 := by
            rw [EuclideanSpace.euclideanHausdorffMeasure_eq_volume,
              measure_mono_null (fun u hu ↦ hu.2) (mem_ae_iff.mp (hv α)), mul_zero]
  · intro A hAM hA
    have key := lintegral_eq_lintegral_tsum_of_cover (EuclideanSpace ℝ (Fin (n + ℓ))) (EuclideanSpace ℝ (Fin (n + ℓ₁))) μHE[n] μHE[n] f
      (fun x ↦ ENNReal.ofReal (J x)) (fun _ ↦ 1) A (fun α ↦ ψ α '' D α) hA hGmeas
      (huncov A hAM) (himnull A hAM) fun α S hS hSmeas ↦ by
        simpa only [one_mul] using hpiece (fun _ ↦ 1) α S
          (fun x hx ↦ ⟨hAM (hS hx).1, (hS hx).2⟩) hSmeas aemeasurable_const
    simpa only [ENNReal.tsum_set_one] using key
  · intro h hh
    exact lintegral_eq_lintegral_tsum_of_cover (EuclideanSpace ℝ (Fin (n + ℓ))) (EuclideanSpace ℝ (Fin (n + ℓ₁))) μHE[n] μHE[n] f
      (fun x ↦ h x * ENNReal.ofReal (J x)) h M (fun α ↦ ψ α '' D α) hM hGmeas
      (huncov M subset_rfl) (himnull M subset_rfl) fun α S hS hSmeas ↦
        hpiece h α S hS hSmeas (hh.mono_measure (Measure.restrict_mono (fun x hx ↦ (hS hx).1)
          le_rfl))



private noncomputable def canonicalAreaJacobian {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (n : ℕ) (M : Set E) (θ : E → ℝ) (f : E → F) (x : E) : ℝ :=
  Rectifiable.areaJacobian (tangentialDifferential (approxTangentPlane n M θ x) f x)

def IsAreaJacobianSelection {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (n : ℕ) (M : Set E) (θ : E → ℝ) (f : E → F) (J : E → ℝ) : Prop :=
  ∀ᵐ x ∂(μHE[n] : Measure E), x ∈ M →
    ∃ (P : Submodule ℝ E) (L : P →L[ℝ] F),
      HasWeightedApproximateTangentSpaceAt n M θ x P ∧
        HasTangentialDifferentialAt P f x L ∧ J x = Rectifiable.areaJacobian L

private theorem canonicalAreaJacobian_ae_eq {n ℓ ℓ₁ : ℕ}
    {M : Set (EuclideanSpace ℝ (Fin (n + ℓ)))}
    {θ : EuclideanSpace ℝ (Fin (n + ℓ)) → ℝ}
    {f : EuclideanSpace ℝ (Fin (n + ℓ)) → EuclideanSpace ℝ (Fin (n + ℓ₁))}
    (hEx : ∀ᵐ x ∂(μHE[n] : Measure (EuclideanSpace ℝ (Fin (n + ℓ)))), x ∈ M →
      ∃ (P : Submodule ℝ (EuclideanSpace ℝ (Fin (n + ℓ))))
        (L : P →L[ℝ] EuclideanSpace ℝ (Fin (n + ℓ₁))),
        HasWeightedApproximateTangentSpaceAt n M θ x P ∧ HasTangentialDifferentialAt P f x L)
    (hθ : IsPositiveLocallyIntegrableWeight n M θ) :
    IsAreaJacobianSelection n M θ f (canonicalAreaJacobian n M θ f) := by
  unfold IsAreaJacobianSelection
  filter_upwards [hEx] with x hx hxM
  obtain ⟨P, L, hP, hL⟩ := hx hxM
  refine ⟨P, L, hP, hL, ?_⟩
  change Rectifiable.areaJacobian (tangentialDifferential (approxTangentPlane n M θ x) f x) =
    Rectifiable.areaJacobian L
  rw [approxTangentPlane_eq_of_has (hθ.2.1 x hxM).ne' hP,
    tangentialDifferential_eq_of_has hL]

theorem area_formula_ae_hasTangent :
    ∀ (n ℓ ℓ₁ : ℕ) (M U : Set (EuclideanSpace ℝ (Fin (n + ℓ))))
      (θ : EuclideanSpace ℝ (Fin (n + ℓ)) → ℝ)
      (f : EuclideanSpace ℝ (Fin (n + ℓ)) → EuclideanSpace ℝ (Fin (n + ℓ₁))),
    NullMeasurableSet M μHE[n] → CountablyRectifiable n M →
      IsPositiveLocallyIntegrableWeight n M θ → IsOpen U → M ⊆ U → LocallyLipschitzOn U f →
      ∀ᵐ x ∂(μHE[n] : Measure (EuclideanSpace ℝ (Fin (n + ℓ)))), x ∈ M →
        ∃ (P : Submodule ℝ (EuclideanSpace ℝ (Fin (n + ℓ))))
          (L : P →L[ℝ] EuclideanSpace ℝ (Fin (n + ℓ₁))),
          HasWeightedApproximateTangentSpaceAt n M θ x P ∧ HasTangentialDifferentialAt P f x L := by
  intro n ℓ ℓ₁ M U θ f hM hrect hθ hU hMU hf
  exact (area_formula_of_countablyRectifiable_aux n ℓ ℓ₁ M U θ f hM hrect hθ hU hMU hf).1

theorem area_formula_unweighted :
    ∀ (n ℓ ℓ₁ : ℕ) (M U : Set (EuclideanSpace ℝ (Fin (n + ℓ))))
      (θ : EuclideanSpace ℝ (Fin (n + ℓ)) → ℝ)
      (f : EuclideanSpace ℝ (Fin (n + ℓ)) → EuclideanSpace ℝ (Fin (n + ℓ₁))),
    NullMeasurableSet M μHE[n] → CountablyRectifiable n M →
      IsPositiveLocallyIntegrableWeight n M θ → IsOpen U → M ⊆ U → LocallyLipschitzOn U f →
      ∃ J : EuclideanSpace ℝ (Fin (n + ℓ)) → ℝ,
        IsAreaJacobianSelection n M θ f J ∧
        ∀ A ⊆ M, NullMeasurableSet A μHE[n] →
          ∫⁻ x in A, ENNReal.ofReal (J x) ∂μHE[n] =
            ∫⁻ y, ((A ∩ f ⁻¹' {y}).encard : ℝ≥0∞) ∂μHE[n] := by
  intro n ℓ ℓ₁ M U θ f hM hrect hθ hU hMU hf
  obtain ⟨hEx, hArea, -⟩ :=
    area_formula_of_countablyRectifiable_aux n ℓ ℓ₁ M U θ f hM hrect hθ hU hMU hf
  exact ⟨canonicalAreaJacobian n M θ f, canonicalAreaJacobian_ae_eq hEx hθ, hArea⟩

theorem area_formula_weighted :
    ∀ (n ℓ ℓ₁ : ℕ) (M U : Set (EuclideanSpace ℝ (Fin (n + ℓ))))
      (θ : EuclideanSpace ℝ (Fin (n + ℓ)) → ℝ)
      (f : EuclideanSpace ℝ (Fin (n + ℓ)) → EuclideanSpace ℝ (Fin (n + ℓ₁))),
    NullMeasurableSet M μHE[n] → CountablyRectifiable n M →
      IsPositiveLocallyIntegrableWeight n M θ → IsOpen U → M ⊆ U → LocallyLipschitzOn U f →
      ∀ J : EuclideanSpace ℝ (Fin (n + ℓ)) → ℝ,
        IsAreaJacobianSelection n M θ f J →
        ∀ h : EuclideanSpace ℝ (Fin (n + ℓ)) → ℝ≥0∞,
          AEMeasurable h ((μHE[n] : Measure (EuclideanSpace ℝ (Fin (n + ℓ)))).restrict M) →
          ∫⁻ x in M, h x * ENNReal.ofReal (J x) ∂μHE[n] =
            ∫⁻ y, ∑' x : ↥(M ∩ f ⁻¹' {y}), h x ∂μHE[n] := by
  intro n ℓ ℓ₁ M U θ f hM hrect hθ hU hMU hf J hJ h hh
  obtain ⟨hEx, -, hWeight⟩ :=
    area_formula_of_countablyRectifiable_aux n ℓ ℓ₁ M U θ f hM hrect hθ hU hMU hf
  have hJ0 : IsAreaJacobianSelection n M θ f (canonicalAreaJacobian n M θ f) :=
    canonicalAreaJacobian_ae_eq hEx hθ
  have hJe : ∀ᵐ x ∂(μHE[n] : Measure (EuclideanSpace ℝ (Fin (n + ℓ)))), x ∈ M →
      J x = canonicalAreaJacobian n M θ f x := by
    filter_upwards [hJ, hJ0] with x hx₁ hx₂ hxM
    obtain ⟨P₁, L₁, hP₁, hL₁, hJx⟩ := hx₁ hxM
    obtain ⟨P₂, L₂, hP₂, hL₂, hJ0x⟩ := hx₂ hxM
    have hP : P₁ = P₂ :=
      HasWeightedApproximateTangentSpaceAt.unique (hθ.2.1 x hxM).ne' hP₁ hP₂
    subst hP
    have hL : L₁ = L₂ := ContinuousLinearMap.ext fun τ ↦ (hL₁ τ).unique (hL₂ τ)
    rw [hJx, hJ0x, hL]
  have hJeM : J =ᵐ[(μHE[n] : Measure (EuclideanSpace ℝ (Fin (n + ℓ)))).restrict M]
      canonicalAreaJacobian n M θ f :=
    (ae_restrict_iff'₀ hM).2 hJe
  rw [lintegral_congr_ae (by
    filter_upwards [hJeM] with x hx
    rw [hx])]
  exact hWeight h hh

end DifferentialGeometry.Analysis.GeometricMeasure.AreaFormula
