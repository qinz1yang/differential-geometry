/-
Copyright (c) 2026 Zhengyang Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhengyang Zhang
-/
module

public import DifferentialGeometry.Analysis.GeometricMeasure.Rectifiable.ConeTrichotomy
public import DifferentialGeometry.Analysis.GeometricMeasure.Coarea.EilenbergInequality

@[expose] public section

open Filter MeasureTheory Module Set
open scoped CompactlySupported ENNReal NNReal Topology

namespace DifferentialGeometry.Analysis.GeometricMeasure.Rectifiable

open DifferentialGeometry.Analysis.GeometricMeasure.Submanifold
open DifferentialGeometry.Analysis.GeometricMeasure.Coarea

private theorem cone_slab_subset_two_cones : ∀ (N : ℕ) (P : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N)) (s R : ℝ) (S : Set (EuclideanSpace ℝ (Fin N))) (x : EuclideanSpace ℝ (Fin N)), 0 < s → (∃ y ∈ S, ‖P (y - x)‖ < s / 4 * ‖y - x‖) → (∀ y ∈ S, ‖y - x‖ ≤ R) → ∃ h : ℝ, 0 < h ∧ h ≤ R ∧ ∃ x' ∈ S, S ∩ {z | ‖P (z - x)‖ < s * h / 4} ⊆ insert x ({y | ‖P (y - x)‖ < s * ‖y - x‖} ∩ Metric.ball x (3 * h) ∪ {y | ‖P (y - x')‖ < s * ‖y - x'‖} ∩ Metric.ball x' (3 * h)) := by
  intro N P s R S x hs ⟨y₀, hy₀S, hy₀⟩ hR
  set Y : Set (EuclideanSpace ℝ (Fin N)) := {y | y ∈ S ∧ ‖P (y - x)‖ < s / 4 * ‖y - x‖}
  have hy₀Y : y₀ ∈ Y := ⟨hy₀S, hy₀⟩
  have hYpos : ∀ y ∈ Y, 0 < ‖y - x‖ := by
    intro y hy
    refine lt_of_le_of_ne (norm_nonneg _) fun h0 ↦ ?_
    have hc := hy.2
    rw [← h0, mul_zero] at hc
    exact (norm_nonneg _).not_gt hc
  set D : Set ℝ := (fun y ↦ ‖y - x‖) '' Y
  have hDne : D.Nonempty := ⟨_, y₀, hy₀Y, rfl⟩
  have hDbdd : BddAbove D := ⟨R, by rintro _ ⟨y, hy, rfl⟩; exact hR y hy.1⟩
  set h := sSup D
  have hle : ∀ y ∈ Y, ‖y - x‖ ≤ h := fun y hy ↦ le_csSup hDbdd ⟨y, hy, rfl⟩
  have hpos : 0 < h := (hYpos y₀ hy₀Y).trans_le (hle y₀ hy₀Y)
  have hhR : h ≤ R := csSup_le hDne (by rintro _ ⟨y, hy, rfl⟩; exact hR y hy.1)
  obtain ⟨_, ⟨x', hx'Y, rfl⟩, hx'far⟩ :=
    exists_lt_of_lt_csSup hDne (show 3 * h / 4 < h by linarith)
  have hx'le : ‖x' - x‖ ≤ h := hle x' hx'Y
  refine ⟨h, hpos, hhR, x', hx'Y.1, ?_⟩
  rintro z ⟨hzS, hz : ‖P (z - x)‖ < s * h / 4⟩
  rw [Set.mem_insert_iff]
  by_cases hzx : z = x
  · exact Or.inl hzx
  right
  have hzle : ‖z - x‖ ≤ h := by
    by_contra hcon
    have hsh := mul_lt_mul_of_pos_left (not_le.mp hcon) hs
    exact hcon (hle z ⟨hzS, by linarith⟩)
  have hzball : z ∈ Metric.ball x (3 * h) := by
    rw [Metric.mem_ball, dist_eq_norm]
    linarith
  have hzball' : z ∈ Metric.ball x' (3 * h) := by
    rw [Metric.mem_ball, dist_eq_norm]
    have htri := norm_sub_le_norm_sub_add_norm_sub z x x'
    rw [norm_sub_rev x x'] at htri
    linarith
  by_cases hzc : ‖P (z - x')‖ < s * ‖z - x'‖
  · exact Or.inr ⟨hzc, hzball'⟩
  · left
    refine ⟨?_, hzball⟩
    have hsplit : P (z - x') = P (z - x) - P (x' - x) := by
      rw [← map_sub]
      congr 1
      abel
    have hPtri : ‖P (z - x')‖ ≤ ‖P (z - x)‖ + ‖P (x' - x)‖ := by
      rw [hsplit]
      exact norm_sub_le _ _
    have hx'cone : ‖P (x' - x)‖ < s / 4 * ‖x' - x‖ := hx'Y.2
    have hsx' := mul_le_mul_of_nonneg_left hx'le hs.le
    have h1 : s * ‖z - x'‖ < s * (h / 2) := by linarith [not_lt.mp hzc]
    have h2 : ‖z - x'‖ < h / 2 := lt_of_mul_lt_mul_left h1 hs.le
    have h3 : ‖x' - x‖ ≤ ‖z - x'‖ + ‖z - x‖ := by
      have htri := norm_sub_le_norm_sub_add_norm_sub x' z x
      rwa [norm_sub_rev x' z] at htri
    have h4 := mul_lt_mul_of_pos_left (show h / 4 < ‖z - x‖ by linarith) hs
    change ‖P (z - x)‖ < s * ‖z - x‖
    linarith








private theorem tsum_rpow_le_of_disjoint_ball_subspace : ∀ (n N : ℕ) (W : Submodule ℝ (EuclideanSpace ℝ (Fin N))), finrank ℝ W = n → ∀ (ι : Type) (T : Set ι) (w : ι → EuclideanSpace ℝ (Fin N)) (ρ : ι → ℝ) (w₀ : EuclideanSpace ℝ (Fin N)) (R : ℝ), T.Countable → (∀ i ∈ T, w i ∈ W) → w₀ ∈ W → (∀ i ∈ T, 0 < ρ i) → T.PairwiseDisjoint (fun i ↦ Metric.ball (w i) (ρ i)) → (∀ i ∈ T, Metric.ball (w i) (ρ i) ⊆ Metric.ball w₀ R) → ∑' i : T, ENNReal.ofReal (ρ i ^ n) ≤ ENNReal.ofReal (R ^ n) := by
  intro n N W hW ι T w ρ w₀ R hTc hwW hw₀ hρ hdisj hsub
  rcases T.eq_empty_or_nonempty with hT | ⟨i₀, hi₀⟩
  · subst hT; simp
  have hR : 0 < R :=
    dist_nonneg.trans_lt (hsub i₀ hi₀ (Metric.mem_ball_self (hρ i₀ hi₀)))
  obtain ⟨ω, hω0, hωtop, hball⟩ : ∃ ω : ℝ≥0∞, ω ≠ 0 ∧ ω ≠ ⊤ ∧ ∀ v ∈ W, ∀ r : ℝ, 0 < r →
      μHE[n] ((W : Set (EuclideanSpace ℝ (Fin N))) ∩ Metric.ball v r) = ENNReal.ofReal (r ^ n) * ω := by
    subst hW
    refine ⟨(μHE[finrank ℝ W] : Measure W) (Metric.ball 0 1),
      (Metric.measure_ball_pos _ _ one_pos).ne', measure_ball_lt_top.ne, fun v hv r hr ↦ ?_⟩
    have himg : (W : Set (EuclideanSpace ℝ (Fin N))) ∩ Metric.ball v r =
        (Subtype.val : W → EuclideanSpace ℝ (Fin N)) '' Metric.ball (⟨v, hv⟩ : W) r := by
      ext z
      constructor
      · rintro ⟨hzW, hz⟩
        exact ⟨⟨z, hzW⟩, by simpa [Metric.mem_ball, Subtype.dist_eq] using hz, rfl⟩
      · rintro ⟨⟨z, hzW⟩, hz, rfl⟩
        exact ⟨hzW, by simpa [Metric.mem_ball, Subtype.dist_eq] using hz⟩
    rw [himg, isometry_subtype_coe.euclideanHausdorffMeasure_image,
      Measure.addHaar_ball_of_pos _ _ hr]
  have hWclosed : IsClosed (W : Set (EuclideanSpace ℝ (Fin N))) := Submodule.closed_of_finiteDimensional W
  have key : (∑' i : T, ENNReal.ofReal (ρ i ^ n)) * ω ≤ ENNReal.ofReal (R ^ n) * ω := by
    rw [← ENNReal.tsum_mul_right]
    calc ∑' i : T, ENNReal.ofReal (ρ i ^ n) * ω
        = ∑' i : T, μHE[n] ((W : Set (EuclideanSpace ℝ (Fin N))) ∩ Metric.ball (w i) (ρ i)) := by
          congr 1; ext i; rw [hball _ (hwW i i.2) _ (hρ i i.2)]
      _ = μHE[n] (⋃ i ∈ T, (W : Set (EuclideanSpace ℝ (Fin N))) ∩ Metric.ball (w i) (ρ i)) := by
          rw [measure_biUnion hTc]
          · intro i hi j hj hij
            exact Disjoint.mono inter_subset_right inter_subset_right (hdisj hi hj hij)
          · intro i _
            exact hWclosed.measurableSet.inter measurableSet_ball
      _ ≤ μHE[n] ((W : Set (EuclideanSpace ℝ (Fin N))) ∩ Metric.ball w₀ R) :=
          measure_mono (iUnion₂_subset fun i hi ↦ inter_subset_inter_right _ (hsub i hi))
      _ = ENNReal.ofReal (R ^ n) * ω := hball w₀ hw₀ R hR
  exact (ENNReal.mul_le_mul_iff_left hω0 hωtop).1 key










private theorem countablyRectifiable_of_local_coneFree :
    ∀ (n ℓ : ℕ) (W : Submodule ℝ (EuclideanSpace ℝ (Fin (n + ℓ)))), finrank ℝ W = n → ∀ (s r : ℝ), 0 < s → 0 < r →
      ∀ E : Set (EuclideanSpace ℝ (Fin (n + ℓ))), (∀ a ∈ E, ∀ b ∈ E, dist b a < r →
        s * ‖b - a‖ ≤ ‖W.starProjection (b - a)‖) → CountablyRectifiable n E := by
  intro n ℓ W hW s r hs hr E hE
  let d : ℕ → EuclideanSpace ℝ (Fin (n + ℓ)) := TopologicalSpace.denseSeq (EuclideanSpace ℝ (Fin (n + ℓ)))
  let Ek : ℕ → Set (EuclideanSpace ℝ (Fin (n + ℓ))) := fun k ↦ E ∩ Metric.ball (d k) (r / 2)
  have hpiece : ∀ k, ∀ a ∈ Ek k, ∀ b ∈ Ek k,
      s * ‖a - b‖ ≤ ‖W.starProjection a - W.starProjection b‖ := by
    intro k a ha b hb
    have hab : dist a b < r :=
      calc dist a b ≤ dist a (d k) + dist (d k) b := dist_triangle _ _ _
        _ < r / 2 + r / 2 := add_lt_add (Metric.mem_ball.1 ha.2) (Metric.mem_ball'.1 hb.2)
        _ = r := add_halves r
    rw [← map_sub]
    exact hE b hb.1 a ha.1 hab
  have hinj : ∀ k, InjOn W.starProjection (Ek k) := by
    intro k a ha b hb hab
    have h := hpiece k a ha b hb
    rw [hab, sub_self, norm_zero] at h
    have h0 : ‖a - b‖ ≤ 0 := by nlinarith [norm_nonneg (a - b)]
    exact sub_eq_zero.1 (norm_le_zero_iff.1 h0)
  let φ : ℕ → EuclideanSpace ℝ (Fin (n + ℓ)) → EuclideanSpace ℝ (Fin (n + ℓ)) := fun k ↦ Function.invFunOn W.starProjection (Ek k)
  have hφ : ∀ k, ∀ a ∈ Ek k, φ k (W.starProjection a) = a :=
    fun k ↦ (hinj k).leftInvOn_invFunOn
  have hφLip : ∀ k, LipschitzOnWith (Real.toNNReal s⁻¹) (φ k) (W.starProjection '' Ek k) := by
    intro k
    refine LipschitzOnWith.of_dist_le_mul ?_
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    rw [hφ k a ha, hφ k b hb, Real.coe_toNNReal _ (inv_nonneg.2 hs.le), dist_eq_norm,
      dist_eq_norm, inv_mul_eq_div, le_div_iff₀' hs]
    exact hpiece k a ha b hb
  choose G hGLip hGEq using fun k ↦ (hφLip k).extend_finite_dimension
  obtain ⟨ι⟩ : Nonempty (EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] W) :=
    ⟨((stdOrthonormalBasis ℝ W).reindex (finCongr hW)).repr.symm⟩
  let J : EuclideanSpace ℝ (Fin n) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + ℓ)) := W.subtypeₗᵢ.comp ι.toLinearIsometry
  have hJ : ∀ x ∈ W, ∃ u, J u = x := fun x hx ↦ ⟨ι.symm ⟨x, hx⟩, by simp [J]⟩
  refine ⟨∅, measure_empty, fun k ↦ G k ∘ J, fun k ↦ ⟨_, (hGLip k).comp J.lipschitzWith⟩, ?_⟩
  intro a ha
  obtain ⟨k, hk⟩ :=
    (TopologicalSpace.denseRange_denseSeq (EuclideanSpace ℝ (Fin (n + ℓ)))).exists_dist_lt a (half_pos hr)
  have hak : a ∈ Ek k := ⟨ha, hk⟩
  obtain ⟨u, hu⟩ := hJ _ (W.starProjection_apply_mem a)
  refine Or.inr (mem_iUnion.2 ⟨k, u, ?_⟩)
  change G k (J u) = a
  rw [hu, ← hGEq k ⟨a, hak, rfl⟩, hφ k a hak]












private theorem euclideanHausdorffMeasure_ball_le_of_coneMass_le : ∀ (n ℓ : ℕ), 0 < n → ∀ (W : Submodule ℝ (EuclideanSpace ℝ (Fin (n + ℓ)))), finrank ℝ W = n → ∀ (s δ c : ℝ), 0 < s → s < 1 → 0 < δ → 0 ≤ c → ∀ B : Set (EuclideanSpace ℝ (Fin (n + ℓ))), PurelyUnrectifiable n B → (∀ x ∈ B, ∀ r : ℝ, 0 < r → r < δ → μHE[n] (B ∩ ({y | ‖W.starProjection (y - x)‖ < s * ‖y - x‖} ∩ Metric.ball x r)) ≤ ENNReal.ofReal (c * (r * s) ^ n)) → ∀ a : EuclideanSpace ℝ (Fin (n + ℓ)), μHE[n] (B ∩ Metric.ball a (δ / 8)) ≤ ENNReal.ofReal (2 * 15 ^ n * c * δ ^ n) := by
  intro n ℓ hn W hW s δ c hs hs1 hδ hc B hB hH a
  set P : EuclideanSpace ℝ (Fin (n + ℓ)) →L[ℝ] EuclideanSpace ℝ (Fin (n + ℓ)) := W.starProjection
  set B' : Set (EuclideanSpace ℝ (Fin (n + ℓ))) := B ∩ Metric.ball a (δ / 8)
  set B'' : Set (EuclideanSpace ℝ (Fin (n + ℓ))) := {x | x ∈ B' ∧ ∃ y ∈ B', ‖P (y - x)‖ < s / 4 * ‖y - x‖}
  have hE : μHE[n] (B' \ B'') = 0 := by
    apply hB
    · intro x hx
      exact hx.1.1
    · apply countablyRectifiable_of_local_coneFree n ℓ W hW (s / 4) 1 (by positivity) one_pos
      intro x hx y hy _
      exact not_lt.1 fun hlt ↦ hx.2 ⟨hx.1, y, hy.1, hlt⟩
  have hslab : ∀ x, ∃ h : ℝ, ∃ x' : EuclideanSpace ℝ (Fin (n + ℓ)), x ∈ B'' → 0 < h ∧ h ≤ δ / 4 ∧ x' ∈ B' ∧
      B' ∩ {z | ‖P (z - x)‖ < s * h / 4} ⊆ insert x ({y | ‖P (y - x)‖ < s * ‖y - x‖} ∩
        Metric.ball x (3 * h) ∪ {y | ‖P (y - x')‖ < s * ‖y - x'‖} ∩ Metric.ball x' (3 * h)) := by
    intro x
    by_cases hx : x ∈ B''
    · obtain ⟨h, hh, hhδ, x', hx', hsub⟩ :=
        cone_slab_subset_two_cones (n + ℓ) P s (δ / 4) B' x hs hx.2 fun y hy ↦ by
          have h1 : dist y a < δ / 8 := hy.2
          have h2 : dist x a < δ / 8 := hx.1.2
          calc ‖y - x‖ = dist y x := (dist_eq_norm y x).symm
            _ ≤ dist y a + dist x a := dist_triangle_right y x a
            _ ≤ δ / 4 := by linarith
      exact ⟨h, x', fun _ ↦ ⟨hh, hhδ, hx', hsub⟩⟩
    · exact ⟨0, 0, fun h ↦ absurd h hx⟩
  choose h x' hhx using hslab
  have hsingle : ∀ x : EuclideanSpace ℝ (Fin (n + ℓ)), μHE[n] ({x} : Set (EuclideanSpace ℝ (Fin (n + ℓ)))) = 0 := by
    intro x
    rw [Measure.euclideanHausdorffMeasure_def, Measure.smul_apply]
    have := Measure.nullSingletonClass_hausdorff (EuclideanSpace ℝ (Fin (n + ℓ)))
      (show (0 : ℝ) < (n : ℝ) by exact_mod_cast hn)
    simp
  have hmass : ∀ x ∈ B'', μHE[n] (B' ∩ {z | ‖P (z - x)‖ < s * h x / 4}) ≤
      ENNReal.ofReal (2 * 60 ^ n * c) * ENNReal.ofReal ((s * h x / 20) ^ n) := by
    intro x hx
    obtain ⟨hh, hhδ, hx'B, hsub⟩ := hhx x hx
    have hr : 0 < 3 * h x := by linarith
    have hrδ : 3 * h x < δ := by linarith
    have hsub' : B' ∩ {z | ‖P (z - x)‖ < s * h x / 4} ⊆ {x} ∪
        ((B ∩ ({y | ‖W.starProjection (y - x)‖ < s * ‖y - x‖} ∩ Metric.ball x (3 * h x))) ∪
          (B ∩ ({y | ‖W.starProjection (y - x' x)‖ < s * ‖y - x' x‖} ∩
            Metric.ball (x' x) (3 * h x)))) := by
      intro z hz
      have hzB : z ∈ B := hz.1.1
      rcases hsub hz with h1 | h2 | h3
      · exact Or.inl h1
      · exact Or.inr (Or.inl ⟨hzB, h2⟩)
      · exact Or.inr (Or.inr ⟨hzB, h3⟩)
    calc μHE[n] (B' ∩ {z | ‖P (z - x)‖ < s * h x / 4})
        ≤ μHE[n] ({x} ∪
          ((B ∩ ({y | ‖W.starProjection (y - x)‖ < s * ‖y - x‖} ∩ Metric.ball x (3 * h x))) ∪
            (B ∩ ({y | ‖W.starProjection (y - x' x)‖ < s * ‖y - x' x‖} ∩
              Metric.ball (x' x) (3 * h x))))) := measure_mono hsub'
      _ ≤ μHE[n] ({x} : Set (EuclideanSpace ℝ (Fin (n + ℓ)))) +
          (μHE[n] (B ∩ ({y | ‖W.starProjection (y - x)‖ < s * ‖y - x‖} ∩ Metric.ball x (3 * h x))) +
            μHE[n] (B ∩ ({y | ‖W.starProjection (y - x' x)‖ < s * ‖y - x' x‖} ∩
              Metric.ball (x' x) (3 * h x)))) :=
          (measure_union_le _ _).trans (add_le_add le_rfl (measure_union_le _ _))
      _ ≤ 0 + (ENNReal.ofReal (c * (3 * h x * s) ^ n) + ENNReal.ofReal (c * (3 * h x * s) ^ n)) := by
          gcongr
          · rw [hsingle]
          · exact hH x hx.1.1 _ hr hrδ
          · exact hH (x' x) hx'B.1 _ hr hrδ
      _ = ENNReal.ofReal (2 * 60 ^ n * c) * ENNReal.ofReal ((s * h x / 20) ^ n) := by
          rw [zero_add, ← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          rw [div_pow, mul_pow, mul_pow, mul_pow, show (60 : ℝ) ^ n = 3 ^ n * 20 ^ n by
            rw [← mul_pow]; norm_num]
          field_simp
          ring
  have hρ : ∀ x ∈ B'', 0 < s * h x / 20 := fun x hx ↦ by have := (hhx x hx).1; positivity
  obtain ⟨T, hTB, hTdisj, hTcov⟩ := Vitali.exists_disjoint_subfamily_covering_enlargement
    (fun x ↦ Metric.ball (P x) (s * h x / 20)) B'' (fun x ↦ s * h x / 20) 2 one_lt_two
    (fun x hx ↦ (hρ x hx).le) (s * δ / 80)
    (fun x hx ↦ by
      have h1 := (hhx x hx).2.1
      have h2 : s * h x ≤ s * (δ / 4) := mul_le_mul_of_nonneg_left h1 hs.le
      change s * h x / 20 ≤ s * δ / 80
      linarith)
    (fun x hx ↦ Metric.nonempty_ball.2 (hρ x hx))
  have hTc : T.Countable := hTdisj.countable_of_isOpen (fun _ _ ↦ Metric.isOpen_ball)
    (fun x hx ↦ Metric.nonempty_ball.2 (hρ x (hTB hx)))
  have hcov : B'' ⊆ ⋃ t ∈ T, B' ∩ {z | ‖P (z - t)‖ < s * h t / 4} := by
    intro x hx
    obtain ⟨t, htT, ⟨z, hz1, hz2⟩, hle⟩ := hTcov x hx
    have h1 : dist z (P x) < s * h x / 20 := hz1
    have h2 : dist z (P t) < s * h t / 20 := hz2
    have h3 : s * h x / 20 ≤ 2 * (s * h t / 20) := hle
    have hd : dist (P x) (P t) < 3 * (s * h t / 20) :=
      calc dist (P x) (P t) ≤ dist z (P x) + dist z (P t) := dist_triangle_left _ _ _
        _ < s * h x / 20 + s * h t / 20 := add_lt_add h1 h2
        _ ≤ 3 * (s * h t / 20) := by linarith
    have ht := (hhx t (hTB htT)).1
    refine mem_iUnion₂.2 ⟨t, htT, hx.1, ?_⟩
    change ‖P (x - t)‖ < s * h t / 4
    rw [map_sub, ← dist_eq_norm]
    have : 0 < s * h t := mul_pos hs ht
    linarith
  have hpack : ∑' t : T, ENNReal.ofReal ((s * h t / 20) ^ n) ≤ ENNReal.ofReal ((δ / 4) ^ n) :=
    tsum_rpow_le_of_disjoint_ball_subspace n (n + ℓ) W hW (EuclideanSpace ℝ (Fin (n + ℓ))) T (fun x ↦ P x)
      (fun x ↦ s * h x / 20) (P a) (δ / 4) hTc (fun x _ ↦ W.starProjection_apply_mem x)
      (W.starProjection_apply_mem a) (fun x hx ↦ hρ x (hTB hx)) hTdisj
      (fun t ht ↦ by
        apply Metric.ball_subset_ball'
        have h1 : dist (P t) (P a) ≤ dist t a := by
          rw [dist_eq_norm, dist_eq_norm, ← map_sub]
          exact W.norm_starProjection_apply_le _
        have h2 : dist t a < δ / 8 := (hTB ht).1.2
        have h3 : h t ≤ δ / 4 := (hhx t (hTB ht)).2.1
        have h4 : s * h t ≤ 1 * (δ / 4) :=
          mul_le_mul hs1.le h3 (hhx t (hTB ht)).1.le zero_le_one
        change s * h t / 20 + dist (P t) (P a) ≤ δ / 4
        linarith)
  calc μHE[n] (B ∩ Metric.ball a (δ / 8)) = μHE[n] B' := rfl
    _ ≤ μHE[n] B'' + μHE[n] (B' \ B'') := by
        calc μHE[n] B' ≤ μHE[n] (B'' ∪ (B' \ B'')) := measure_mono fun x hx ↦ by
              by_cases hxx : x ∈ B''
              · exact Or.inl hxx
              · exact Or.inr ⟨hx, hxx⟩
          _ ≤ _ := measure_union_le _ _
    _ = μHE[n] B'' := by rw [hE, add_zero]
    _ ≤ μHE[n] (⋃ t ∈ T, B' ∩ {z | ‖P (z - t)‖ < s * h t / 4}) := measure_mono hcov
    _ ≤ ∑' t : T, μHE[n] (B' ∩ {z | ‖P (z - t)‖ < s * h t / 4}) := measure_biUnion_le _ hTc _
    _ ≤ ∑' t : T, ENNReal.ofReal (2 * 60 ^ n * c) * ENNReal.ofReal ((s * h t / 20) ^ n) :=
        ENNReal.tsum_le_tsum fun t ↦ hmass t (hTB t.2)
    _ = ENNReal.ofReal (2 * 60 ^ n * c) * ∑' t : T, ENNReal.ofReal ((s * h t / 20) ^ n) :=
        ENNReal.tsum_mul_left
    _ ≤ ENNReal.ofReal (2 * 60 ^ n * c) * ENNReal.ofReal ((δ / 4) ^ n) := by gcongr
    _ = ENNReal.ofReal (2 * 15 ^ n * c * δ ^ n) := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1
        rw [div_pow, show (60 : ℝ) ^ n = 15 ^ n * 4 ^ n by rw [← mul_pow]; norm_num]
        field_simp











private theorem euclideanHausdorffMeasure_zero_coneDensity_eq_zero : ∀ (n ℓ : ℕ), 0 < n →
    ∀ (W : Submodule ℝ (EuclideanSpace ℝ (Fin (n + ℓ)))), finrank ℝ W = n → ∀ A : Set (EuclideanSpace ℝ (Fin (n + ℓ))),
    PurelyUnrectifiable n A → ∀ δ : ℝ, 0 < δ →
    μHE[n] {a | a ∈ A ∧ ∀ c : ℝ, 0 < c → ∃ ε : ℝ, 0 < ε ∧ ∀ s : ℝ, 0 < s → s < ε →
      ∀ r : ℝ, 0 < r → r < δ →
        μHE[n] (A ∩ ({x | ‖W.starProjection (x - a)‖ < s * ‖x - a‖} ∩ Metric.ball a r)) ≤
          ENNReal.ofReal (c * (r * s) ^ n)} = 0 := by
  intro n ℓ hn W hW A hA δ hδ
  set Z := {a | a ∈ A ∧ ∀ c : ℝ, 0 < c → ∃ ε : ℝ, 0 < ε ∧ ∀ s : ℝ, 0 < s → s < ε →
    ∀ r : ℝ, 0 < r → r < δ →
      μHE[n] (A ∩ ({x | ‖W.starProjection (x - a)‖ < s * ‖x - a‖} ∩ Metric.ball a r)) ≤
        ENNReal.ofReal (c * (r * s) ^ n)}
  have hbound : ∀ c : ℝ, 0 < c → ∀ b : EuclideanSpace ℝ (Fin (n + ℓ)),
      μHE[n] (Z ∩ Metric.ball b (δ / 8)) ≤ ENNReal.ofReal (2 * 15 ^ n * c * δ ^ n) := by
    intro c hc b
    set Zi : ℕ → Set (EuclideanSpace ℝ (Fin (n + ℓ))) := fun i ↦ {a | a ∈ Z ∧ ∀ s : ℝ, 0 < s → s < 1 / (i + 2) →
      ∀ r : ℝ, 0 < r → r < δ →
        μHE[n] (A ∩ ({x | ‖W.starProjection (x - a)‖ < s * ‖x - a‖} ∩ Metric.ball a r)) ≤
          ENNReal.ofReal (c * (r * s) ^ n)}
    have hZiA : ∀ i, Zi i ⊆ A := fun i a ha ↦ ha.1.1
    have hmono : Monotone fun i ↦ Zi i ∩ Metric.ball b (δ / 8) := by
      intro i j hij a ha
      refine ⟨⟨ha.1.1, fun s hs hsj r hr hrδ ↦ ha.1.2 s hs (hsj.trans_le ?_) r hr hrδ⟩, ha.2⟩
      have hij' : (i : ℝ) ≤ j := Nat.cast_le.2 hij
      exact one_div_le_one_div_of_le (by positivity) (by linarith)
    have hunion : (⋃ i, Zi i ∩ Metric.ball b (δ / 8)) = Z ∩ Metric.ball b (δ / 8) := by
      refine Subset.antisymm (iUnion_subset fun i ↦ inter_subset_inter_left _ fun a ha ↦ ha.1) ?_
      rintro a ⟨haZ, hab⟩
      obtain ⟨ε, hε, hεs⟩ := haZ.2 c hc
      obtain ⟨i, hi⟩ := exists_nat_one_div_lt hε
      refine mem_iUnion.2 ⟨i, ⟨haZ, fun s hs hsi r hr hrδ ↦ hεs s hs ?_ r hr hrδ⟩, hab⟩
      calc s < 1 / ((i : ℝ) + 2) := hsi
        _ ≤ 1 / ((i : ℝ) + 1) := one_div_le_one_div_of_le (by positivity) (by linarith)
        _ < ε := hi
    have hZi_bound : ∀ i : ℕ,
        μHE[n] (Zi i ∩ Metric.ball b (δ / 8)) ≤ ENNReal.ofReal (2 * 15 ^ n * c * δ ^ n) := by
      intro i
      have hi0 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
      have hs0 : (0 : ℝ) < 1 / (2 * ((i : ℝ) + 2)) := by positivity
      have hsi : 1 / (2 * ((i : ℝ) + 2)) < 1 / ((i : ℝ) + 2) :=
        one_div_lt_one_div_of_lt (by positivity) (by linarith)
      have hs1 : 1 / (2 * ((i : ℝ) + 2)) < 1 := (div_lt_one (by positivity)).2 (by linarith)
      refine euclideanHausdorffMeasure_ball_le_of_coneMass_le n ℓ hn W hW _ δ c hs0 hs1 hδ hc.le (Zi i)
        (hA.mono (hZiA i)) ?_ b
      intro x hx r hr hrδ
      exact (measure_mono (inter_subset_inter_left _ (hZiA i))).trans (hx.2 _ hs0 hsi r hr hrδ)
    rw [← hunion, hmono.measure_iUnion]
    exact iSup_le hZi_bound
  have hnull : ∀ b : EuclideanSpace ℝ (Fin (n + ℓ)), μHE[n] (Z ∩ Metric.ball b (δ / 8)) = 0 := by
    intro b
    have hlim : Tendsto (fun c : ℝ ↦ ENNReal.ofReal (2 * 15 ^ n * c * δ ^ n)) (𝓝[>] 0) (𝓝 0) := by
      have h : Tendsto (fun c : ℝ ↦ 2 * 15 ^ n * c * δ ^ n) (𝓝 0) (𝓝 0) :=
        (by fun_prop : Continuous fun c : ℝ ↦ 2 * 15 ^ n * c * δ ^ n).tendsto' 0 0 (by simp)
      rw [← ENNReal.ofReal_zero]
      exact (ENNReal.tendsto_ofReal h).mono_left nhdsWithin_le_nhds
    exact le_antisymm
      (ge_of_tendsto hlim (eventually_nhdsWithin_of_forall fun c hc ↦ hbound c hc b)) zero_le
  exact measure_null_of_locally_null Z fun a _ ↦ ⟨Z ∩ Metric.ball a (δ / 8),
    inter_mem_nhdsWithin Z (Metric.ball_mem_nhds a (div_pos hδ (by norm_num))), hnull a⟩







private theorem euclideanHausdorffMeasure_submodule_inter_closedBall : ∀ (n N : ℕ) (W : Submodule ℝ (EuclideanSpace ℝ (Fin N))), finrank ℝ W = n → μHE[n] ((W : Set (EuclideanSpace ℝ (Fin N))) ∩ Metric.closedBall 0 1) < ∞ ∧ ∀ y ∈ W, ∀ ρ : ℝ, 0 ≤ ρ → μHE[n] ((W : Set (EuclideanSpace ℝ (Fin N))) ∩ Metric.closedBall y ρ) = ENNReal.ofReal (ρ ^ n) * μHE[n] ((W : Set (EuclideanSpace ℝ (Fin N))) ∩ Metric.closedBall 0 1) := by
  intro n N W hW
  subst hW
  have himg : ∀ (y : W) (ρ : ℝ), (W : Set (EuclideanSpace ℝ (Fin N))) ∩ Metric.closedBall (y : EuclideanSpace ℝ (Fin N)) ρ =
      Subtype.val '' Metric.closedBall y ρ := by
    intro y ρ
    ext x
    constructor
    · rintro ⟨hxW, hx⟩
      exact ⟨⟨x, hxW⟩, by simpa [Metric.mem_closedBall, Subtype.dist_eq] using hx, rfl⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨z.2, by simpa [Metric.mem_closedBall, Subtype.dist_eq] using hz⟩
  have hmeas : ∀ (y : W) (ρ : ℝ),
      μHE[finrank ℝ W] ((W : Set (EuclideanSpace ℝ (Fin N))) ∩ Metric.closedBall (y : EuclideanSpace ℝ (Fin N)) ρ) =
        (μHE[finrank ℝ W] : Measure W) (Metric.closedBall y ρ) := by
    intro y ρ
    rw [himg, isometry_subtype_coe.euclideanHausdorffMeasure_image]
  have h01 := hmeas 0 1
  simp only [ZeroMemClass.coe_zero] at h01
  refine ⟨?_, ?_⟩
  · rw [h01]
    exact (isCompact_closedBall _ _).measure_lt_top
  · intro y hy ρ hρ
    rw [show y = ((⟨y, hy⟩ : W) : EuclideanSpace ℝ (Fin N)) from rfl, hmeas ⟨y, hy⟩ ρ, h01,
      Measure.addHaar_closedBall' _ _ hρ]










private theorem exists_disjoint_closedBall_covering_ae_submodule : ∀ (n N : ℕ) (W : Submodule ℝ (EuclideanSpace ℝ (Fin N))),
    finrank ℝ W = n → ∀ (ι : Type) (S : Set (EuclideanSpace ℝ (Fin N))) (t : Set ι) (c : ι → EuclideanSpace ℝ (Fin N)) (ρ : ι → ℝ),
      S ⊆ (W : Set (EuclideanSpace ℝ (Fin N))) → (∀ i ∈ t, c i ∈ W ∧ 0 < ρ i) →
        (∀ x ∈ S, ∀ ε : ℝ, 0 < ε → ∃ i ∈ t, c i = x ∧ ρ i ≤ ε) →
          ∃ u ⊆ t, u.Countable ∧
            u.PairwiseDisjoint (fun i ↦ (W : Set (EuclideanSpace ℝ (Fin N))) ∩ Metric.closedBall (c i) (ρ i)) ∧
            μHE[n] (S \ ⋃ i ∈ u, ((W : Set (EuclideanSpace ℝ (Fin N))) ∩ Metric.closedBall (c i) (ρ i))) = 0 := by
  intro n N W hW ι S t c ρ hSW hct hfine
  subst hW
  classical
  set μ : Measure W := μHE[finrank ℝ W]
  let c' : ι → W := fun i ↦ if h : c i ∈ W then ⟨c i, h⟩ else 0
  have hc' : ∀ i ∈ t, (c' i : EuclideanSpace ℝ (Fin N)) = c i := by
    intro i hi
    simp [c', (hct i hi).1]
  let B : ι → Set W := fun i ↦ Metric.closedBall (c' i) (ρ i)
  have himg : ∀ i ∈ t, Subtype.val '' B i = (W : Set (EuclideanSpace ℝ (Fin N))) ∩ Metric.closedBall (c i) (ρ i) := by
    intro i hi
    ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      refine ⟨z.2, ?_⟩
      have : dist z (c' i) ≤ ρ i := hz
      rwa [Subtype.dist_eq, hc' i hi] at this
    · rintro ⟨hxW, hx⟩
      refine ⟨⟨x, hxW⟩, ?_, rfl⟩
      change dist (⟨x, hxW⟩ : W) (c' i) ≤ ρ i
      rwa [Subtype.dist_eq, hc' i hi]
  have hdoub : ∀ i ∈ t, μ (Metric.closedBall (c' i) (3 * ρ i)) ≤
      ((3 ^ finrank ℝ W : ℝ≥0) : ℝ≥0∞) * μ (B i) := by
    intro i hi
    have hρ : 0 ≤ ρ i := (hct i hi).2.le
    rw [Measure.addHaar_closedBall' μ _ (by positivity), Measure.addHaar_closedBall' μ _ hρ,
      mul_pow, ENNReal.ofReal_mul (by positivity), mul_assoc]
    gcongr
    rw [ENNReal.ofReal_pow (by norm_num)]
    simp
  have hint : ∀ i ∈ t, (interior (B i)).Nonempty := fun i hi ↦
    ⟨c' i, Metric.ball_subset_interior_closedBall (Metric.mem_ball_self (hct i hi).2)⟩
  have hclosed : ∀ i ∈ t, IsClosed (B i) := fun i _ ↦ Metric.isClosed_closedBall
  have hfine' : ∀ x ∈ (Subtype.val ⁻¹' S : Set W), ∀ ε > (0 : ℝ), ∃ a ∈ t, ρ a ≤ ε ∧ c' a = x := by
    intro x hx ε hε
    obtain ⟨i, hi, hcx, hρε⟩ := hfine x hx ε hε
    exact ⟨i, hi, hρε, Subtype.ext (by rw [hc' i hi, hcx])⟩
  obtain ⟨u, hut, hu, hdisj, hnull⟩ := Vitali.exists_disjoint_covering_ae μ (Subtype.val ⁻¹' S) t
    (3 ^ finrank ℝ W) ρ c' B (fun i _ ↦ subset_rfl) hdoub hint hclosed hfine'
  refine ⟨u, hut, hu, ?_, ?_⟩
  · intro i hi j hj hij
    simp only [Function.onFun]
    rw [← himg i (hut hi), ← himg j (hut hj)]
    exact (disjoint_image_iff Subtype.val_injective).mpr (hdisj hi hj hij)
  · have hset : S \ ⋃ i ∈ u, ((W : Set (EuclideanSpace ℝ (Fin N))) ∩ Metric.closedBall (c i) (ρ i)) =
        Subtype.val '' ((Subtype.val ⁻¹' S : Set W) \ ⋃ i ∈ u, B i) := by
      ext x
      constructor
      · rintro ⟨hxS, hxU⟩
        refine ⟨⟨x, hSW hxS⟩, ⟨hxS, fun hmem ↦ hxU ?_⟩, rfl⟩
        obtain ⟨i, hi, hiB⟩ := mem_iUnion₂.1 hmem
        exact mem_iUnion₂.2 ⟨i, hi, himg i (hut hi) ▸ ⟨_, hiB, rfl⟩⟩
      · rintro ⟨z, ⟨hzS, hzU⟩, rfl⟩
        refine ⟨hzS, fun hmem ↦ hzU ?_⟩
        obtain ⟨i, hi, hiD⟩ := mem_iUnion₂.1 hmem
        rw [← himg i (hut hi)] at hiD
        obtain ⟨w, hw, hwz⟩ := hiD
        exact mem_iUnion₂.2 ⟨i, hi, Subtype.ext hwz ▸ hw⟩
    rw [hset, isometry_subtype_coe.euclideanHausdorffMeasure_image]
    exact hnull











private theorem euclideanHausdorffMeasure_projection_infinite_coneDensity_eq_zero : ∀ (n ℓ : ℕ), 0 < n → ∀ (W : Submodule ℝ (EuclideanSpace ℝ (Fin (n + ℓ)))), finrank ℝ W = n → ∀ A : Set (EuclideanSpace ℝ (Fin (n + ℓ))), IsCompact A → μHE[n] A < ∞ → ∀ δ : ℝ, 0 < δ → μHE[n] (W.starProjection '' {a | a ∈ A ∧ ∀ K : ℝ, ∀ ε : ℝ, 0 < ε → ∃ s : ℝ, 0 < s ∧ s < ε ∧ ∃ r : ℝ, 0 < r ∧ r < δ ∧ ENNReal.ofReal (K * (r * s) ^ n) ≤ μHE[n] (A ∩ ({x | ‖W.starProjection (x - a)‖ < s * ‖x - a‖} ∩ Metric.ball a r))}) = 0 := by
  intro n ℓ _hn W hW A hA hAfin δ hδ
  set P := W.starProjection
  set A₂ := {a | a ∈ A ∧ ∀ K : ℝ, ∀ ε : ℝ, 0 < ε → ∃ s : ℝ, 0 < s ∧ s < ε ∧ ∃ r : ℝ, 0 < r ∧
    r < δ ∧ ENNReal.ofReal (K * (r * s) ^ n) ≤
      μHE[n] (A ∩ ({x | ‖P (x - a)‖ < s * ‖x - a‖} ∩ Metric.ball a r))}
  set T := P '' A₂
  obtain ⟨hωfin, hball⟩ := euclideanHausdorffMeasure_submodule_inter_closedBall n (n + ℓ) W hW
  set ω := μHE[n] ((W : Set (EuclideanSpace ℝ (Fin (n + ℓ)))) ∩ Metric.closedBall 0 1)
  have hTW : T ⊆ (W : Set (EuclideanSpace ℝ (Fin (n + ℓ)))) := by
    rintro _ ⟨b, -, rfl⟩
    exact W.starProjection_apply_mem b
  have hpre : ∀ y ∈ T, ∃ a, a ∈ A₂ ∧ P a = y := fun y hy ↦ hy
  choose! a ha using hpre
  let X : EuclideanSpace ℝ (Fin (n + ℓ)) → ℝ → ℝ → Set (EuclideanSpace ℝ (Fin (n + ℓ))) := fun b r s ↦
    {x | ‖P (x - b)‖ < s * ‖x - b‖} ∩ Metric.ball b r
  have hXmeas : ∀ b r s, MeasurableSet (A ∩ X b r s) := by
    intro b r s
    refine hA.isClosed.measurableSet.inter (IsOpen.measurableSet ?_)
    refine IsOpen.inter (isOpen_lt ?_ ?_) Metric.isOpen_ball
    · exact (P.continuous.comp (continuous_id.sub continuous_const)).norm
    · exact continuous_const.mul (continuous_id.sub continuous_const).norm
  have hXproj : ∀ y ∈ T, ∀ r s : ℝ, 0 < s → ∀ x ∈ X (a y) r s,
      P x ∈ (W : Set (EuclideanSpace ℝ (Fin (n + ℓ)))) ∩ Metric.closedBall y (r * s) := by
    intro y hy r s hs x hx
    refine ⟨W.starProjection_apply_mem x, ?_⟩
    rw [Metric.mem_closedBall, dist_eq_norm,
      show P x - y = P (x - a y) by rw [map_sub, (ha y hy).2]]
    have h2 : ‖x - a y‖ < r := by simpa [dist_eq_norm] using hx.2
    have h3 : ‖P (x - a y)‖ < s * ‖x - a y‖ := hx.1
    nlinarith [norm_nonneg (x - a y)]
  have key : ∀ K : ℝ, 0 < K → μHE[n] T ≤ ω / ENNReal.ofReal K * μHE[n] A := by
    intro K hK
    let t : Set (EuclideanSpace ℝ (Fin (n + ℓ)) × ℝ × ℝ) := {i | i.1 ∈ T ∧ 0 < i.2.1 ∧ i.2.1 < δ ∧ 0 < i.2.2 ∧
      ENNReal.ofReal (K * (i.2.1 * i.2.2) ^ n) ≤ μHE[n] (A ∩ X (a i.1) i.2.1 i.2.2)}
    have hfine : ∀ x ∈ T, ∀ ε : ℝ, 0 < ε → ∃ i ∈ t, i.1 = x ∧ i.2.1 * i.2.2 ≤ ε := by
      intro x hx ε hε
      obtain ⟨s, hs0, hsε, r, hr0, hrδ, hK'⟩ := (ha x hx).1.2 K (ε / δ) (div_pos hε hδ)
      refine ⟨(x, r, s), ⟨hx, hr0, hrδ, hs0, hK'⟩, rfl, ?_⟩
      have : r * s ≤ δ * (ε / δ) := mul_le_mul hrδ.le hsε.le hs0.le hδ.le
      rwa [mul_div_cancel₀ _ hδ.ne'] at this
    obtain ⟨u, hut, hu, hdisj, hnull⟩ := exists_disjoint_closedBall_covering_ae_submodule n (n + ℓ) W hW
      (EuclideanSpace ℝ (Fin (n + ℓ)) × ℝ × ℝ) T t (fun i ↦ i.1) (fun i ↦ i.2.1 * i.2.2) hTW
      (fun i hi ↦ ⟨hTW hi.1, mul_pos hi.2.1 hi.2.2.2.1⟩) hfine
    let D : EuclideanSpace ℝ (Fin (n + ℓ)) × ℝ × ℝ → Set (EuclideanSpace ℝ (Fin (n + ℓ))) := fun i ↦
      (W : Set (EuclideanSpace ℝ (Fin (n + ℓ)))) ∩ Metric.closedBall i.1 (i.2.1 * i.2.2)
    let Sp : EuclideanSpace ℝ (Fin (n + ℓ)) × ℝ × ℝ → Set (EuclideanSpace ℝ (Fin (n + ℓ))) := fun i ↦ A ∩ X (a i.1) i.2.1 i.2.2
    have hSdisj : u.PairwiseDisjoint Sp := by
      intro i hi j hj hij
      refine Set.disjoint_left.2 fun x hxi hxj ↦ ?_
      have hi' := hut hi
      have hj' := hut hj
      exact Set.disjoint_left.1 (hdisj hi hj hij)
        (hXproj i.1 hi'.1 i.2.1 i.2.2 hi'.2.2.2.1 x hxi.2)
        (hXproj j.1 hj'.1 j.2.1 j.2.2 hj'.2.2.2.1 x hxj.2)
    have hDle : ∀ i ∈ u, μHE[n] (D i) ≤ ω / ENNReal.ofReal K * μHE[n] (Sp i) := by
      intro i hi
      have hi' := hut hi
      have hK1 : ENNReal.ofReal K * ENNReal.ofReal ((i.2.1 * i.2.2) ^ n) ≤ μHE[n] (Sp i) := by
        rw [← ENNReal.ofReal_mul hK.le]
        exact hi'.2.2.2.2
      have hKpos : ENNReal.ofReal K ≠ 0 := by simpa using hK
      calc μHE[n] (D i) = ENNReal.ofReal ((i.2.1 * i.2.2) ^ n) * ω :=
            hball i.1 (hTW hi'.1) _ (mul_pos hi'.2.1 hi'.2.2.2.1).le
        _ = ω / ENNReal.ofReal K * (ENNReal.ofReal K * ENNReal.ofReal ((i.2.1 * i.2.2) ^ n)) := by
            rw [← mul_assoc, ENNReal.div_mul_cancel hKpos ENNReal.ofReal_ne_top, mul_comm]
        _ ≤ ω / ENNReal.ofReal K * μHE[n] (Sp i) := by gcongr
    calc μHE[n] T ≤ μHE[n] (T \ ⋃ i ∈ u, D i) + μHE[n] (⋃ i ∈ u, D i) := by
          refine (measure_mono fun x hx ↦ ?_).trans (measure_union_le _ _)
          by_cases hxU : x ∈ ⋃ i ∈ u, D i
          · exact Or.inr hxU
          · exact Or.inl ⟨hx, hxU⟩
      _ = μHE[n] (⋃ i ∈ u, D i) := by rw [hnull, zero_add]
      _ ≤ ∑' i : u, μHE[n] (D i) := measure_biUnion_le _ hu _
      _ ≤ ∑' i : u, ω / ENNReal.ofReal K * μHE[n] (Sp i) :=
          ENNReal.tsum_le_tsum fun i ↦ hDle i i.2
      _ = ω / ENNReal.ofReal K * ∑' i : u, μHE[n] (Sp i) := ENNReal.tsum_mul_left
      _ = ω / ENNReal.ofReal K * μHE[n] (⋃ i ∈ u, Sp i) := by
          rw [measure_biUnion hu hSdisj fun i _ ↦ hXmeas _ _ _]
      _ ≤ ω / ENNReal.ofReal K * μHE[n] A := by
          gcongr
          exact iUnion₂_subset fun i _ ↦ inter_subset_left
  have hlim : Tendsto (fun K : ℝ ↦ ω / ENNReal.ofReal K * μHE[n] A) atTop (𝓝 0) := by
    have h2 : Tendsto (fun K : ℝ ↦ ω / ENNReal.ofReal K) atTop (𝓝 0) := by
      simpa using ENNReal.Tendsto.const_div ENNReal.tendsto_ofReal_atTop (Or.inr hωfin.ne)
    simpa using ENNReal.Tendsto.mul_const h2 (Or.inr hAfin.ne)
  exact nonpos_iff_eq_zero.mp
    (ge_of_tendsto hlim (by filter_upwards [eventually_gt_atTop 0] with K hK using key K hK))






private theorem euclideanHausdorffMeasure_zero_eq_encard :
    ∀ (N : ℕ) (S : Set (EuclideanSpace ℝ (Fin N))), μHE[0] S = (S.encard : ℝ≥0∞) := by
  intro N S
  rw [Measure.euclideanHausdorffMeasure_zero]
  have hfin : ∀ t : Finset (EuclideanSpace ℝ (Fin N)), μH[0] (t : Set (EuclideanSpace ℝ (Fin N))) = t.card := by
    intro t
    rw [← sum_measure_singleton]
    simp
  rcases S.finite_or_infinite with hS | hS
  · lift S to Finset (EuclideanSpace ℝ (Fin N)) using hS
    rw [hfin, Set.encard_coe_eq_coe_finsetCard]
    rfl
  · rw [Set.encard_eq_top_iff.mpr hS, ENat.toENNReal_top]
    refine ENNReal.eq_top_of_forall_nnreal_le fun r => ?_
    obtain ⟨t, hts, htc⟩ := hS.exists_subset_card_eq ⌈r⌉₊
    calc (r : ℝ≥0∞) ≤ (⌈r⌉₊ : ℝ≥0∞) := by exact_mod_cast Nat.le_ceil r
      _ = μH[0] (t : Set (EuclideanSpace ℝ (Fin N))) := by rw [hfin, htc]
      _ ≤ μH[0] S := measure_mono hts








private theorem exists_lipschitz_chart_eq_fibres_starProjection : ∀ (n ℓ : ℕ) (W : Submodule ℝ (EuclideanSpace ℝ (Fin (n + ℓ)))), finrank ℝ W = n → ∃ f : EuclideanSpace ℝ (Fin (n + ℓ)) → EuclideanSpace ℝ (Fin n), LipschitzWith 1 f ∧ (∀ a b : EuclideanSpace ℝ (Fin (n + ℓ)), f a = f b ↔ W.starProjection a = W.starProjection b) ∧ ∀ S : Set (EuclideanSpace ℝ (Fin (n + ℓ))), μHE[n] (W.starProjection '' S) = volume (f '' S) := by
  intro n ℓ W hW
  let ι : W ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) := ((stdOrthonormalBasis ℝ W).reindex (finCongr hW)).repr
  refine ⟨fun x ↦ ι (W.orthogonalProjectionOnto x), ?_, ?_, ?_⟩
  · have h := ι.lipschitzWith.comp W.lipschitzWith_orthogonalProjectionOnto
    rw [one_mul] at h
    exact h
  · intro a b
    rw [ι.injective.eq_iff, Submodule.starProjection_apply, Submodule.starProjection_apply,
      SetLike.coe_eq_coe]
  · intro S
    have hJ : Isometry (fun y : EuclideanSpace ℝ (Fin n) ↦ ((ι.symm y : W) : EuclideanSpace ℝ (Fin (n + ℓ)))) :=
      isometry_subtype_coe.comp ι.symm.isometry
    have hP : W.starProjection '' S =
        (fun y : EuclideanSpace ℝ (Fin n) ↦ ((ι.symm y : W) : EuclideanSpace ℝ (Fin (n + ℓ)))) ''
          ((fun x ↦ ι (W.orthogonalProjectionOnto x)) '' S) := by
      rw [Set.image_image]
      refine Set.image_congr fun x _ ↦ ?_
      rw [LinearIsometryEquiv.symm_apply_apply, Submodule.starProjection_apply]
    rw [hP, hJ.euclideanHausdorffMeasure_image, EuclideanSpace.euclideanHausdorffMeasure_eq_volume]








private theorem euclideanHausdorffMeasure_projection_infinite_fibre_eq_zero : (∀ (N m k : ℕ), ∃ C : ℝ≥0, ∀ (A : Set (EuclideanSpace ℝ (Fin N))) (f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin m)) (L : ℝ≥0), LipschitzWith L f → ∃ g : EuclideanSpace ℝ (Fin m) → ℝ≥0∞, Measurable g ∧ (∀ y, μHE[k] (A ∩ f ⁻¹' {y}) ≤ g y) ∧ ∫⁻ y, g y ≤ ((C * L ^ m : ℝ≥0) : ℝ≥0∞) * μHE[m + k] A) → ∀ (n ℓ : ℕ) (W : Submodule ℝ (EuclideanSpace ℝ (Fin (n + ℓ)))), finrank ℝ W = n → ∀ A : Set (EuclideanSpace ℝ (Fin (n + ℓ))), μHE[n] A < ∞ → μHE[n] (W.starProjection '' {a | a ∈ A ∧ {b | b ∈ A ∧ W.starProjection b = W.starProjection a}.Infinite}) = 0 := by
  intro hEil n ℓ W hW A hA
  obtain ⟨f, hf, hfib, hvol⟩ := exists_lipschitz_chart_eq_fibres_starProjection n ℓ W hW
  obtain ⟨C, hC⟩ := hEil (n + ℓ) n 0
  obtain ⟨g, hg, hgle, hgint⟩ := hC A f 1 hf
  have hnull : volume {y | ¬g y < ∞} = 0 :=
    ae_iff.mp (ae_lt_top hg
      (ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top hA.ne) hgint))
  rw [hvol]
  refine measure_mono_null ?_ hnull
  rintro _ ⟨a, ⟨-, hinf⟩, rfl⟩
  have hfibre : A ∩ f ⁻¹' {f a} = {b | b ∈ A ∧ W.starProjection b = W.starProjection a} := by
    ext b
    simp [hfib]
  have hfa := hgle (f a)
  rw [hfibre, euclideanHausdorffMeasure_zero_eq_encard, Set.encard_eq_top_iff.mpr hinf,
    ENat.toENNReal_top] at hfa
  exact not_lt.mpr hfa











private theorem forAlmostAllProjections_image_null_of_isCompact_purelyUnrectifiable :
    (∀ (N m k : ℕ), ∃ C : ℝ≥0, ∀ (A : Set (EuclideanSpace ℝ (Fin N))) (f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin m)) (L : ℝ≥0),
      LipschitzWith L f → ∃ g : EuclideanSpace ℝ (Fin m) → ℝ≥0∞, Measurable g ∧
        (∀ y, μHE[k] (A ∩ f ⁻¹' {y}) ≤ g y) ∧
          ∫⁻ y, g y ≤ ((C * L ^ m : ℝ≥0) : ℝ≥0∞) * μHE[m + k] A) →
      ∀ (n ℓ : ℕ), 0 < n → 0 < ℓ → ∀ A : Set (EuclideanSpace ℝ (Fin (n + ℓ))), IsCompact A →
        PurelyUnrectifiable n A → μHE[n] A < ∞ →
          ∀ᵐ P : EuclideanSpace ℝ (Fin (n + ℓ)) →L[ℝ] EuclideanSpace ℝ (Fin (n + ℓ)) ∂grassmannianMeasure (n + ℓ) n,
            μHE[n] (P '' A) = 0 := by
  intro hEil n ℓ hn hℓ A hAc hAu hAfin
  have htri := fun i : ℕ ↦
    ae_coneTrichotomy_forAlmostAllProjections n ℓ hn hℓ A hAc hAfin (1 / ((i : ℝ) + 1))
      Nat.one_div_pos_of_nat
  filter_upwards [ae_all_iff.2 htri, ae_exists_finrank_starProjection (N := n + ℓ) (n := n) (by omega)]
    with P hv hproj
  obtain ⟨W, hW, hPW⟩ := hproj
  rw [hPW] at hv ⊢
  have hPnull : ∀ S : Set (EuclideanSpace ℝ (Fin (n + ℓ))), μHE[n] S = 0 → μHE[n] (W.starProjection '' S) = 0 := by
    intro S hS
    have h := LipschitzOnWith.euclideanHausdorffMeasure_image_le
      (A := S) n W.lipschitzWith_starProjection.lipschitzOnWith
    rwa [hS, mul_zero, nonpos_iff_eq_zero] at h
  have hA1 := fun i : ℕ ↦
    euclideanHausdorffMeasure_zero_coneDensity_eq_zero n ℓ hn W hW A hAu (1 / ((i : ℝ) + 1))
      Nat.one_div_pos_of_nat
  have hA2 := fun i : ℕ ↦
    euclideanHausdorffMeasure_projection_infinite_coneDensity_eq_zero n ℓ hn W hW A hAc hAfin (1 / ((i : ℝ) + 1))
      Nat.one_div_pos_of_nat
  have hA3 := euclideanHausdorffMeasure_projection_infinite_fibre_eq_zero hEil n ℓ W hW A hAfin
  refine measure_mono_null ?_ (measure_union_null (measure_union_null
    (hPnull _ (measure_iUnion_null fun i ↦ measure_union_null (hv i) (hA1 i)))
    (measure_iUnion_null hA2)) hA3)
  rintro _ ⟨a, ha, rfl⟩
  by_contra hcon
  obtain ⟨h12, h3⟩ := not_or.1 hcon
  obtain ⟨h1, h2⟩ := not_or.1 h12
  refine h3 ⟨a, ⟨ha, ?_⟩, rfl⟩
  have hax : ∀ i : ℕ, ∃ b ∈ A, b ≠ a ∧ dist b a < 1 / ((i : ℝ) + 1) ∧
      W.starProjection (b - a) = 0 := by
    intro i
    by_contra hnot
    refine h1 ⟨a, mem_iUnion.2 ⟨i, Or.inl ⟨ha, ?_⟩⟩, rfl⟩
    rintro (h0 | htop | hb)
    · exact h1 ⟨a, mem_iUnion.2 ⟨i, Or.inr ⟨ha, h0⟩⟩, rfl⟩
    · exact h2 (mem_iUnion.2 ⟨i, a, ⟨ha, htop⟩, rfl⟩)
    · exact hnot hb
  intro hfin
  obtain ⟨ε, hε, hball⟩ :=
    Metric.isOpen_iff.1 (hfin.sdiff (t := {a})).isClosed.isOpen_compl a fun h ↦ h.2 rfl
  obtain ⟨i, hi⟩ := exists_nat_one_div_lt hε
  obtain ⟨b, hbA, hba, hdist, hPb⟩ := hax i
  rw [map_sub, sub_eq_zero] at hPb
  exact hball (Metric.mem_ball.2 (hdist.trans hi)) ⟨⟨hbA, hPb⟩, hba⟩









private theorem exists_compact_purelyUnrectifiable_cover : ∀ (n ℓ : ℕ) (Q : Set (EuclideanSpace ℝ (Fin (n + ℓ)))),
    PurelyUnrectifiable n Q →
      (∃ Qj : ℕ → Set (EuclideanSpace ℝ (Fin (n + ℓ))), Q = ⋃ j, Qj j ∧ ∀ j, μHE[n] (Qj j) < ∞) →
        ∃ (Z : Set (EuclideanSpace ℝ (Fin (n + ℓ)))) (K : ℕ → Set (EuclideanSpace ℝ (Fin (n + ℓ)))), μHE[n] Z = 0 ∧
          (∀ i, IsCompact (K i) ∧ PurelyUnrectifiable n (K i) ∧ μHE[n] (K i) < ∞) ∧
            Q ⊆ Z ∪ ⋃ i, K i := by
  rintro n ℓ Q hQ ⟨Qj, rfl, hfin⟩
  have hdec : ∀ j, ∃ R P : Set (EuclideanSpace ℝ (Fin (n + ℓ))), CountablyRectifiable n R ∧ MeasurableSet P ∧
      PurelyUnrectifiable n P ∧ μHE[n] P < ∞ ∧ Qj j ⊆ R ∪ P := by
    intro j
    set B := toMeasurable (μHE[n] : Measure (EuclideanSpace ℝ (Fin (n + ℓ)))) (Qj j)
    have hB : μHE[n] B < ∞ := (measure_toMeasurable (Qj j)).trans_lt (hfin j)
    obtain ⟨R, P', hRP', -, hR, -, hRrect, hP'⟩ :=
      measurable_rectifiable_purelyUnrectifiable_decomposition
        (measurableSet_toMeasurable _ (Qj j)).nullMeasurableSet (fun _ ↦ B)
        (subset_iUnion (fun _ : ℕ ↦ B) 0) (fun _ ↦ hB)
    refine ⟨R, B \ R, hRrect, (measurableSet_toMeasurable _ (Qj j)).diff hR,
      hP'.mono fun x hx ↦ ?_, (measure_mono sdiff_subset).trans_lt hB, fun x hx ↦ ?_⟩
    · have hxRP' : x ∈ R ∪ P' := hRP' ▸ hx.1
      exact hxRP'.resolve_left hx.2
    · by_cases hxR : x ∈ R
      · exact Or.inl hxR
      · exact Or.inr ⟨subset_toMeasurable _ _ hx, hxR⟩
  choose R P hRrect hPmeas hPpure hPfin hcover using hdec
  have hcpt : ∀ j (i : ℕ), ∃ K ⊆ P j, IsCompact K ∧ μHE[n] (P j \ K) < (i : ℝ≥0∞)⁻¹ := by
    intro j i
    have : Fact (μHE[n] (P j) < ∞) := ⟨hPfin j⟩
    obtain ⟨K, hKP, hK, hlt⟩ := (hPmeas j).exists_isCompact_sdiff_lt
      (μ := (μHE[n] : Measure (EuclideanSpace ℝ (Fin (n + ℓ)))).restrict (P j))
      (by rw [Measure.restrict_apply_self]; exact (hPfin j).ne)
      (ENNReal.inv_ne_zero.2 (ENNReal.natCast_ne_top i))
    exact ⟨K, hKP, hK, by rwa [Measure.restrict_eq_self _ sdiff_subset] at hlt⟩
  choose K hKsub hKcpt hKlt using hcpt
  have hnull : ∀ j, μHE[n] (P j \ ⋃ i, K j i) = 0 := by
    intro j
    by_contra h
    obtain ⟨i, hi⟩ := ENNReal.exists_inv_nat_lt h
    exact lt_asymm hi
      ((measure_mono (sdiff_subset_sdiff_right (subset_iUnion (K j) i))).trans_lt (hKlt j i))
  refine ⟨⋃ j, (Qj j ∩ R j) ∪ (P j \ ⋃ i, K j i), fun m ↦ K (Nat.unpair m).1 (Nat.unpair m).2,
    measure_iUnion_null fun j ↦ measure_union_null ?_ (hnull j),
    fun m ↦ ⟨hKcpt _ _, (hPpure _).mono (hKsub _ _), (measure_mono (hKsub _ _)).trans_lt (hPfin _)⟩,
    fun x hx ↦ ?_⟩
  · exact hQ _ (inter_subset_left.trans (subset_iUnion Qj j)) ((hRrect j).mono inter_subset_right)
  · obtain ⟨j, hxj⟩ := mem_iUnion.1 hx
    rcases hcover j hxj with hxR | hxP
    · exact Or.inl (mem_iUnion.2 ⟨j, Or.inl ⟨hxj, hxR⟩⟩)
    by_cases hxK : ∃ i, x ∈ K j i
    · obtain ⟨i, hi⟩ := hxK
      refine Or.inr (mem_iUnion.2 ⟨Nat.pair j i, ?_⟩)
      simpa only [Nat.unpair_pair] using hi
    · exact Or.inl (mem_iUnion.2 ⟨j, Or.inr ⟨hxP, by simpa only [mem_iUnion] using hxK⟩⟩)











theorem besicovitch_federer_projection :
    ∀ (n ℓ : ℕ) (Q : Set (EuclideanSpace ℝ (Fin (n + ℓ)))),
      PurelyUnrectifiable n Q →
      (∃ Qj : ℕ → Set (EuclideanSpace ℝ (Fin (n + ℓ))),
        Q = ⋃ j, Qj j ∧ ∀ j, μHE[n] (Qj j) < ∞) →
      ∀ᵐ P : EuclideanSpace ℝ (Fin (n + ℓ)) →L[ℝ] EuclideanSpace ℝ (Fin (n + ℓ)) ∂grassmannianMeasure (n + ℓ) n,
        μHE[n] (P '' Q) = 0 := by
  intro n ℓ Q hQ hcover
  have hnull : ∀ (P : EuclideanSpace ℝ (Fin (n + ℓ)) →L[ℝ] EuclideanSpace ℝ (Fin (n + ℓ)))
      (S : Set (EuclideanSpace ℝ (Fin (n + ℓ)))), μHE[n] S = 0 → μHE[n] (P '' S) = 0 := by
    intro P S hS
    have h := LipschitzOnWith.euclideanHausdorffMeasure_image_le (A := S) n P.lipschitzWith.lipschitzOnWith
    rw [hS, mul_zero, nonpos_iff_eq_zero] at h
    exact h
  obtain rfl | hn := Nat.eq_zero_or_pos n
  · have hQe : Q = ∅ := by
      refine eq_empty_of_forall_notMem fun x hx ↦ ?_
      have hx0 := hQ {x} (singleton_subset_iff.2 hx) (by
        simpa only [range_const] using countablyRectifiable_range
          (LipschitzWith.const (α := EuclideanSpace ℝ (Fin 0)) x))
      simp at hx0
    exact Eventually.of_forall fun _ ↦ by simp [hQe]
  obtain rfl | hℓ := Nat.eq_zero_or_pos ℓ
  · have hQ0 : μHE[n] Q = 0 := hQ Q Subset.rfl
      ((countablyRectifiable_range
        (LipschitzWith.id (α := EuclideanSpace ℝ (Fin n)))).mono (by simp))
    exact Eventually.of_forall fun P ↦ hnull P Q hQ0
  obtain ⟨Z, K, hZ, hK, hQZK⟩ := exists_compact_purelyUnrectifiable_cover n ℓ Q hQ hcover
  have hKae : ∀ᵐ P : EuclideanSpace ℝ (Fin (n + ℓ)) →L[ℝ] EuclideanSpace ℝ (Fin (n + ℓ)) ∂grassmannianMeasure (n + ℓ) n,
      ∀ i, μHE[n] (P '' K i) = 0 :=
    ae_all_iff.2 fun i ↦ forAlmostAllProjections_image_null_of_isCompact_purelyUnrectifiable
      eilenberg_inequality n ℓ hn hℓ (K i) (hK i).1 (hK i).2.1
      (hK i).2.2
  filter_upwards [hKae] with P hv
  refine measure_mono_null (image_mono hQZK) ?_
  rw [image_union, image_iUnion]
  exact measure_union_null (hnull P Z hZ) (measure_iUnion_null fun i ↦ hv i)



end DifferentialGeometry.Analysis.GeometricMeasure.Rectifiable
