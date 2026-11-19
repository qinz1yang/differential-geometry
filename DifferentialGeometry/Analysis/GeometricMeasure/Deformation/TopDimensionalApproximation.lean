/-
Copyright (c) 2026 Zhengyang Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhengyang Zhang
-/
module
public import DifferentialGeometry.Analysis.GeometricMeasure.Currents.Deformation
public import DifferentialGeometry.Analysis.GeometricMeasure.Integrality.CycleReduction

@[expose] public section

open Filter Function MeasureTheory Metric Set
open scoped ENNReal NNReal _root_.Topology

namespace DifferentialGeometry.Analysis.GeometricMeasure.Deformation

open DifferentialGeometry.Analysis.GeometricMeasure.Currents
open CurrentOn
open DifferentialGeometry.Analysis.GeometricMeasure.Rectifiable

local notation "Eucl " n:max => EuclideanSpace ℝ (Fin n)

private theorem abs_apply_le_mul_mass :
    ∀ (P n : ℕ) (U : Set (Eucl P)) (Y : CurrentOn U n) (ω : TestFormOn U n) (C : ℝ),
      0 < C → (∀ x : Eucl P, euclideanCovectorNorm ((ω : EuclideanForm (Eucl P) n) x) ≤ C) →
      Y.mass ≠ ∞ → |Y ω| ≤ C * Y.mass.toReal := by
  intro P n U Y ω C hC hω hY
  have hmb : Y.massOn U ≤ ENNReal.ofReal Y.mass.toReal := by
    rw [ENNReal.ofReal_toReal hY]
    exact le_rfl
  have h := abs_apply_le_of_massOn_le P n U U Y ω Y.mass.toReal C
    ENNReal.toReal_nonneg hmb (by simpa using ω.property.2) hω
  simpa [mul_comm] using h

private theorem ps_ball_volume_le : ∀ (n : ℕ) (r : ℝ), 0 ≤ r → volume (closedBall (0 : Eucl n) r) ≤ ENNReal.ofReal ((2 * r) ^ n) := by
  intro n r hr
  calc volume (closedBall (0 : Eucl n) r)
      ≤ volume {w : Eucl n | ∀ j, |w j - (0 : Eucl n) j| ≤ r} := by
        refine measure_mono fun x hx j => ?_
        rw [mem_closedBall, dist_zero_right] at hx
        have h := PiLp.norm_apply_le x j
        rw [Real.norm_eq_abs] at h
        simpa using h.trans hx
    _ = ENNReal.ofReal ((2 * r) ^ n) := by
        rw [volume_euclidean_coordinate_cube, ENNReal.ofReal_pow (by linarith)]

private theorem exists_integer_density : ∀ (m : ℕ) (X : CurrentOn (univ : Set (Eucl (m + 1))) (m + 1)), CurrentOn.IsIntegerMultiplicity X → X.mass < ∞ → (∀ (M : Set (Eucl (m + 1))) (θ : Eucl (m + 1) → ℝ) (ξ : Eucl (m + 1) → NVector (Eucl (m + 1)) (m + 1)), IsRectifiableTriple (univ : Set (Eucl (m + 1))) (m + 1) M θ ξ → (∀ ω : TestFormOn (univ : Set (Eucl (m + 1))) (m + 1), X ω = rectifiableCurrentIntegral (m + 1) M θ ξ ω) → X.mass = ∫⁻ x in M, ENNReal.ofReal (θ x) ∂(μHE[m + 1] : Measure (Eucl (m + 1))) ∧ (μHE[m + 1] : Measure (Eucl (m + 1))) (M \ X.support) = 0) → ∃ u : Eucl (m + 1) → ℝ, Measurable u ∧ (∀ x, ∃ k : ℤ, u x = k) ∧ Integrable u ∧ ∫⁻ x, ENNReal.ofReal |u x| = X.mass ∧ (∀ᵐ x ∂(volume : Measure (Eucl (m + 1))), x ∉ X.support → u x = 0) ∧ ∀ ω : TestFormOn (univ : Set (Eucl (m + 1))) (m + 1), X ω = ∫ x, u x * (ω : EuclideanForm (Eucl (m + 1)) (m + 1)) x (fun i => EuclideanSpace.single i (1 : ℝ)) := by
  classical
  intro m X hX hXm hH
  let _ : MeasureSpace (Eucl (m + 1)) := measureSpaceOfInnerProductSpace
  have hvol : (μHE[m + 1] : Measure (Eucl (m + 1))) = volume :=
    EuclideanSpace.euclideanHausdorffMeasure_eq_volume (m + 1)
  obtain ⟨M, θ, ξ, hT, hθ, hXT⟩ := hX
  obtain ⟨hmass, hsupp⟩ := hH M θ ξ hT hXT
  obtain ⟨M', hM'M, hM'm, hM'ae⟩ :=
    (hvol ▸ hT.nullMeasurableSet : NullMeasurableSet M volume).exists_measurable_subset_ae_eq
  have hrM : volume.restrict M' = volume.restrict M := Measure.restrict_congr_set hM'ae
  obtain ⟨Δ, hΔ, hΔτ⟩ : ∃ Δ : Covector (Eucl (m + 1)) (m + 1),
      (∀ (α : Covector (Eucl (m + 1)) (m + 1)) v,
        α v = α (fun i => EuclideanSpace.single i (1 : ℝ)) * Δ v) ∧
      ∀ τ : Fin (m + 1) → Eucl (m + 1), Orthonormal ℝ τ → Δ τ = 1 ∨ Δ τ = -1 := by
    have hdet : ∀ v, wedgeCovectors (m + 1) (fun j => EuclideanSpace.proj j) v =
        (EuclideanSpace.basisFun (Fin (m + 1)) ℝ).toBasis.det v := by
      intro v
      rw [wedgeCovectors_apply_det, Module.Basis.det_apply]
      congr 1
    have hb : ⇑(EuclideanSpace.basisFun (Fin (m + 1)) ℝ).toBasis =
        fun i => EuclideanSpace.single i (1 : ℝ) := by
      funext i; simp
    refine ⟨wedgeCovectors (m + 1) (fun j => EuclideanSpace.proj j), fun α v => ?_,
      fun τ hτ => ?_⟩
    · have := congrArg (fun f => f v) (AlternatingMap.eq_smul_basis_det
        (EuclideanSpace.basisFun (Fin (m + 1)) ℝ).toBasis α.toAlternatingMap)
      simp only [AlternatingMap.smul_apply, ContinuousAlternatingMap.coe_toAlternatingMap,
        smul_eq_mul, hb] at this
      rw [hdet]; exact this
    · rw [hdet]
      have hsp := hτ.linearIndependent.span_eq_top_of_card_eq_finrank (by simp)
      have := OrthonormalBasis.det_to_matrix_orthonormalBasis_real
        (EuclideanSpace.basisFun (Fin (m + 1)) ℝ) (OrthonormalBasis.mk hτ hsp.ge)
      rwa [OrthonormalBasis.coe_mk] at this
  have hor : ∀ᵐ x ∂(volume.restrict M'), ξ x Δ = 1 ∨ ξ x Δ = -1 := by
    have h := hT.orients
    rw [hvol, ← hrM] at h
    filter_upwards [h] with x hx
    obtain ⟨τ, hτ, -, hξ⟩ := hx
    rcases hξ with h | h <;> rw [h]
    · exact hΔτ τ hτ
    · rcases hΔτ τ hτ with h' | h' <;> simp [h']
  have hθm : AEStronglyMeasurable θ (volume.restrict M') := by
    have hU : M' = ⋃ k : ℕ, M' ∩ closedBall 0 k := by
      rw [← inter_iUnion, iUnion_closedBall_nat, inter_univ]
    rw [hU, aestronglyMeasurable_iUnion_iff]
    intro k
    have h := hT.integrableOn _ (isCompact_closedBall 0 k) (subset_univ _)
    rw [hvol] at h
    exact (h.mono_set (inter_subset_inter_left _ hM'M)).1
  have hsm : AEStronglyMeasurable (fun x => ξ x Δ) (volume.restrict M') := by
    have h := hT.aestronglyMeasurable
    rw [hvol, ← hrM] at h
    exact (ContinuousLinearMap.apply ℝ ℝ Δ).continuous.comp_aestronglyMeasurable h
  have hu₀m : AEStronglyMeasurable (M'.indicator (fun x => θ x * ξ x Δ)) volume :=
    (aestronglyMeasurable_indicator_iff hM'm).2 (hθm.mul hsm)
  have hu₀Z : ∀ᵐ x ∂volume, M'.indicator (fun x => θ x * ξ x Δ) x ∈
      Set.range (Int.cast : ℤ → ℝ) := by
    filter_upwards [(ae_restrict_iff' hM'm).1 hor] with x hx
    by_cases hxM : x ∈ M'
    · rw [indicator_of_mem hxM]
      obtain ⟨k, hk⟩ := hθ x (hM'M hxM)
      rcases hx hxM with h1 | h1 <;> rw [h1, hk]
      · exact ⟨k, by simp⟩
      · exact ⟨-k, by simp⟩
    · rw [indicator_of_notMem hxM]; exact ⟨0, by simp⟩
  have hũm : Measurable (hu₀m.mk _) := hu₀m.stronglyMeasurable_mk.measurable
  obtain ⟨u, hu⟩ : ∃ u : Eucl (m + 1) → ℝ, u = fun x =>
      if hu₀m.mk _ x ∈ Set.range (Int.cast : ℤ → ℝ) then hu₀m.mk _ x else 0 := ⟨_, rfl⟩
  have hu_meas : Measurable u := by
    rw [hu]
    exact Measurable.ite (hũm (Set.countable_range _).measurableSet) hũm measurable_const
  have hu_Z : ∀ x, ∃ k : ℤ, u x = k := by
    intro x
    rw [hu]; dsimp only; split_ifs with h
    · obtain ⟨k, hk⟩ := h; exact ⟨k, hk.symm⟩
    · exact ⟨0, by simp⟩
  have hu_ae : u =ᵐ[volume] M'.indicator (fun x => θ x * ξ x Δ) := by
    filter_upwards [hu₀m.ae_eq_mk, hu₀Z] with x h1 h2
    rw [hu]; dsimp only; rw [← h1]; simp only [h2, ite_true]
  have habs : (fun x => ENNReal.ofReal |u x|) =ᵐ[volume]
      M'.indicator (fun x => ENNReal.ofReal (θ x)) := by
    filter_upwards [hu_ae, (ae_restrict_iff' hM'm).1 hor] with x h1 h2
    rw [h1]
    by_cases hxM : x ∈ M'
    · rw [indicator_of_mem hxM, indicator_of_mem hxM]
      rcases h2 hxM with h | h <;> rw [h]
      · rw [mul_one, abs_of_pos (hT.pos x (hM'M hxM))]
      · rw [mul_neg_one, abs_neg, abs_of_pos (hT.pos x (hM'M hxM))]
    · rw [indicator_of_notMem hxM, indicator_of_notMem hxM, abs_zero, ENNReal.ofReal_zero]
  have hlint : ∫⁻ x, ENNReal.ofReal |u x| = X.mass := by
    rw [lintegral_congr_ae habs, lintegral_indicator hM'm, hrM, hmass, hvol]
  have hu_int : Integrable u := by
    refine ⟨hu_meas.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    simp_rw [Real.enorm_eq_ofReal_abs]
    rw [hlint]
    exact hXm
  have hsupp' : ∀ᵐ x ∂volume, x ∉ X.support → u x = 0 := by
    have h0 : volume (M \ X.support) = 0 := hvol ▸ hsupp
    filter_upwards [hu_ae, measure_eq_zero_iff_ae_notMem.1 h0] with x hx1 hx2 hxs
    rw [hx1, indicator_of_notMem fun h => hx2 ⟨hM'M h, hxs⟩]
  refine ⟨u, hu_meas, hu_Z, hu_int, hlint, hsupp', fun ω => ?_⟩
  rw [hXT ω]
  unfold rectifiableCurrentIntegral
  rw [hvol, ← hrM, ← integral_indicator hM'm]
  refine integral_congr_ae ?_
  filter_upwards [hu_ae] with x hx
  rw [hx]
  by_cases hxM : x ∈ M'
  · rw [indicator_of_mem hxM, indicator_of_mem hxM]
    have h : ξ x ((ω : EuclideanForm (Eucl (m + 1)) (m + 1)) x) =
        (ω : EuclideanForm (Eucl (m + 1)) (m + 1)) x
          (fun i => EuclideanSpace.single i (1 : ℝ)) * ξ x Δ := by
      rw [← smul_eq_mul, ← map_smul]; congr 1; ext v
      rw [hΔ ((ω : EuclideanForm (Eucl (m + 1)) (m + 1)) x) v]; rfl
    rw [h]; ring
  · rw [indicator_of_notMem hxM, indicator_of_notMem hxM, zero_mul]

private theorem im_median_exists :
    ∀ {α : Type} [MeasurableSpace α] (μ : Measure α) (F : Set α) (a : ℝ) (u : α → ℝ),
      MeasurableSet F → 0 < a → μ F = ENNReal.ofReal a → Measurable u →
      (∀ x, ∃ k : ℤ, u x = k) →
      ∃ β : ℤ, ENNReal.ofReal (a / 2) ≤ μ (F ∩ {x | u x ≤ β}) ∧
        ENNReal.ofReal (a / 2) ≤ μ (F ∩ {x | (β : ℝ) ≤ u x}) := by
  intro α _ μ F a u hF ha hμF hu hint
  set A : ℤ → Set α := fun k => F ∩ {x | u x ≤ k}
  have hAmeas : ∀ k, MeasurableSet (A k) := fun k => hF.inter (measurableSet_le hu measurable_const)
  have hAmono : Monotone A := fun k l hkl x hx =>
    ⟨hx.1, show u x ≤ (l : ℝ) from (hx.2 : u x ≤ k).trans (Int.cast_le.mpr hkl)⟩
  have hhalf_pos : 0 < ENNReal.ofReal (a / 2) := ENNReal.ofReal_pos.mpr (by linarith)
  have hhalf_lt : ENNReal.ofReal (a / 2) < ENNReal.ofReal a :=
    (ENNReal.ofReal_lt_ofReal_iff ha).mpr (by linarith)
  have hsum : ENNReal.ofReal (a / 2) + ENNReal.ofReal (a / 2) = ENNReal.ofReal a := by
    rw [← ENNReal.ofReal_add (by linarith) (by linarith), add_halves]
  have hUnion : (⋃ k, A k) = F := by
    refine Subset.antisymm (iUnion_subset fun k => inter_subset_left) fun x hx => ?_
    exact mem_iUnion.mpr ⟨⌈u x⌉, hx, show u x ≤ (⌈u x⌉ : ℝ) from Int.le_ceil _⟩
  have hlim_top : Tendsto (μ ∘ A) atTop (𝓝 (ENNReal.ofReal a)) := by
    have := tendsto_measure_iUnion_atTop (μ := μ) hAmono
    rwa [hUnion, hμF] at this
  obtain ⟨k₁, hk₁⟩ := (hlim_top.eventually (lt_mem_nhds hhalf_lt)).exists
  have hBanti : Antitone fun j : ℕ => A (-(j : ℤ)) :=
    fun j j' hjj' => hAmono (neg_le_neg (Int.ofNat_le.mpr hjj'))
  have hInter : (⋂ j : ℕ, A (-(j : ℤ))) = ∅ := by
    refine eq_empty_of_forall_notMem fun x hx => ?_
    have hx' : u x ≤ ((-((1 - ⌊u x⌋).toNat : ℤ) : ℤ) : ℝ) :=
      (mem_iInter.mp hx (1 - ⌊u x⌋).toNat).2
    have hj : -((1 - ⌊u x⌋).toNat : ℤ) < ⌊u x⌋ := by
      have := Int.self_le_toNat (1 - ⌊u x⌋)
      omega
    exact absurd hx' (not_le.mpr ((Int.cast_lt.mpr hj).trans_le (Int.floor_le _)))
  have hlim_bot : Tendsto (μ ∘ fun j : ℕ => A (-(j : ℤ))) atTop (𝓝 0) := by
    have := tendsto_measure_iInter_atTop (μ := μ) (fun j => (hAmeas _).nullMeasurableSet) hBanti
      ⟨0, ne_top_of_le_ne_top (hμF ▸ ENNReal.ofReal_ne_top) (measure_mono inter_subset_left)⟩
    rwa [hInter, measure_empty] at this
  obtain ⟨j₀, hj₀⟩ := (hlim_bot.eventually (gt_mem_nhds hhalf_pos)).exists
  obtain ⟨β, hβK, hβmin⟩ := Int.exists_least_of_bdd
    (P := fun k => ENNReal.ofReal (a / 2) ≤ μ (A k))
    ⟨-(j₀ : ℤ), fun k hk => not_lt.mp fun hlt =>
      lt_irrefl _ ((hk.trans (measure_mono (hAmono hlt.le))).trans_lt hj₀)⟩
    ⟨k₁, hk₁.le⟩
  refine ⟨β, hβK, ?_⟩
  have hβ1 : μ (A (β - 1)) < ENNReal.ofReal (a / 2) := by
    by_contra h
    have := hβmin _ (not_lt.mp h)
    omega
  have hcover : F ⊆ A (β - 1) ∪ (F ∩ {x | (β : ℝ) ≤ u x}) := by
    intro x hx
    obtain ⟨k, hk⟩ := hint x
    rcases le_or_gt k (β - 1) with hkb | hkb
    · exact Or.inl ⟨hx, show u x ≤ ((β - 1 : ℤ) : ℝ) by rw [hk]; exact_mod_cast hkb⟩
    · exact Or.inr ⟨hx, show (β : ℝ) ≤ u x by rw [hk]; exact_mod_cast (show β ≤ k by omega)⟩
  by_contra hlt
  have h1 : μ F ≤ μ (A (β - 1)) + μ (F ∩ {x | (β : ℝ) ≤ u x}) :=
    (measure_mono hcover).trans (measure_union_le _ _)
  have h2 := ENNReal.add_lt_add hβ1 (not_le.mp hlt)
  rw [hsum, ← hμF] at h2
  exact lt_irrefl _ (h1.trans_lt h2)

private theorem im_median_bounds : ∀ {α : Type} [MeasurableSpace α] (μ : Measure α) (F : Set α) (a c : ℝ) (u : α → ℝ), MeasurableSet F → 0 < a → Measurable u → ENNReal.ofReal (a / 2) ≤ μ (F ∩ {x | u x ≤ c}) → ENNReal.ofReal (a / 2) ≤ μ (F ∩ {x | c ≤ u x}) → ENNReal.ofReal (|c| * a) ≤ 2 * ∫⁻ x in F, ENNReal.ofReal |u x| ∂μ ∧ (c ≠ 0 → μ (F ∩ {x | u x ≠ 0}) ≠ 0) := by
  intro α _ μ F a c u hF ha hu hle hge
  obtain ⟨S, hSm, hSF, hSμ, hSabs, hSne⟩ : ∃ S : Set α, MeasurableSet S ∧ S ⊆ F ∧
      ENNReal.ofReal (a / 2) ≤ μ S ∧ (∀ x ∈ S, |c| ≤ |u x|) ∧ (c ≠ 0 → ∀ x ∈ S, u x ≠ 0) := by
    rcases le_or_gt 0 c with hc | hc
    · refine ⟨F ∩ {x | c ≤ u x}, hF.inter (measurableSet_le measurable_const hu),
        inter_subset_left, hge, fun x hx => ?_, fun hc0 x hx => ?_⟩
      · rw [abs_of_nonneg hc]
        exact (show c ≤ u x from hx.2).trans (le_abs_self _)
      · exact ((lt_of_le_of_ne hc (Ne.symm hc0)).trans_le (show c ≤ u x from hx.2)).ne'
    · refine ⟨F ∩ {x | u x ≤ c}, hF.inter (measurableSet_le hu measurable_const),
        inter_subset_left, hle, fun x hx => ?_, fun _ x hx => ?_⟩
      · rw [abs_of_neg hc]
        exact (neg_le_neg (show u x ≤ c from hx.2)).trans (neg_le_abs _)
      · exact ((show u x ≤ c from hx.2).trans_lt hc).ne
  refine ⟨?_, fun hc0 hnull => ?_⟩
  · have hS : ENNReal.ofReal |c| * ENNReal.ofReal (a / 2) ≤ ∫⁻ x in F, ENNReal.ofReal |u x| ∂μ :=
      calc ENNReal.ofReal |c| * ENNReal.ofReal (a / 2) ≤ ENNReal.ofReal |c| * μ S := by gcongr
        _ = ∫⁻ _ in S, ENNReal.ofReal |c| ∂μ := (setLIntegral_const S _).symm
        _ ≤ ∫⁻ x in S, ENNReal.ofReal |u x| ∂μ :=
          setLIntegral_mono' hSm fun x hx => ENNReal.ofReal_le_ofReal (hSabs x hx)
        _ ≤ ∫⁻ x in F, ENNReal.ofReal |u x| ∂μ := lintegral_mono_set hSF
    calc ENNReal.ofReal (|c| * a) = 2 * (ENNReal.ofReal |c| * ENNReal.ofReal (a / 2)) := by
          rw [← ENNReal.ofReal_mul (abs_nonneg c), ← ENNReal.ofReal_ofNat 2,
            ← ENNReal.ofReal_mul zero_le_two]
          congr 1
          ring
      _ ≤ 2 * ∫⁻ x in F, ENNReal.ofReal |u x| ∂μ := by gcongr
  · have hSsub : S ⊆ F ∩ {x | u x ≠ 0} := fun x hx => ⟨hSF hx, hSne hc0 x hx⟩
    have hS0 : μ S = 0 := measure_mono_null hSsub hnull
    have hpos : 0 < ENNReal.ofReal (a / 2) := ENNReal.ofReal_pos.mpr (half_pos ha)
    exact (hpos.trans_le (hSμ.trans_eq hS0)).ne rfl

private theorem im_median_minimizes :
    ∀ {α : Type} [MeasurableSpace α] (μ : Measure α) (F : Set α) (a c₀ : ℝ) (u : α → ℝ),
      MeasurableSet F → 0 < a → μ F = ENNReal.ofReal a → Measurable u → IntegrableOn u F μ →
      ENNReal.ofReal (a / 2) ≤ μ (F ∩ {x | u x ≤ c₀}) →
      ENNReal.ofReal (a / 2) ≤ μ (F ∩ {x | c₀ ≤ u x}) →
      ∀ c : ℝ,
        ∫⁻ x in F, ENNReal.ofReal |u x - c₀| ∂μ ≤ ∫⁻ x in F, ENNReal.ofReal |u x - c| ∂μ := by
  intro α _ μ F a c₀ u hF ha hμF hu _ hle hge c
  have half : ∀ S : Set α, MeasurableSet S → ENNReal.ofReal (a / 2) ≤ μ (F ∩ S) →
      μ (F \ S) ≤ μ (F ∩ S) := by
    intro S hS hS2
    have ha2 : (0 : ℝ) ≤ a / 2 := by linarith
    have hfin : μ (F ∩ S) ≠ ∞ := ne_top_of_le_ne_top (by rw [hμF]; exact ENNReal.ofReal_ne_top)
      (measure_mono inter_subset_left)
    have hsum : μ (F ∩ S) + μ (F \ S) ≤ μ (F ∩ S) + ENNReal.ofReal (a / 2) :=
      calc μ (F ∩ S) + μ (F \ S) = μ F := measure_inter_add_sdiff F hS
        _ = ENNReal.ofReal (a / 2) + ENNReal.ofReal (a / 2) := by
          rw [hμF, ← ENNReal.ofReal_add ha2 ha2, add_halves]
        _ ≤ μ (F ∩ S) + ENNReal.ofReal (a / 2) := by gcongr
    exact ((ENNReal.add_le_add_iff_left hfin).1 hsum).trans hS2
  have key : ∀ (S : Set α) (d : ℝ), MeasurableSet S → 0 ≤ d → μ (F \ S) ≤ μ (F ∩ S) →
      (∀ x ∈ S, |u x - c₀| + d ≤ |u x - c|) → (∀ x ∉ S, |u x - c₀| - d ≤ |u x - c|) →
      ∫⁻ x in F, ENNReal.ofReal |u x - c₀| ∂μ ≤ ∫⁻ x in F, ENNReal.ofReal |u x - c| ∂μ := by
    intro S d hS hd hμS hin hout
    have hin' : ∫⁻ x in F ∩ S, ENNReal.ofReal |u x - c₀| ∂μ + ENNReal.ofReal d * μ (F ∩ S) ≤
        ∫⁻ x in F ∩ S, ENNReal.ofReal |u x - c| ∂μ :=
      calc ∫⁻ x in F ∩ S, ENNReal.ofReal |u x - c₀| ∂μ + ENNReal.ofReal d * μ (F ∩ S)
          = ∫⁻ x in F ∩ S, (ENNReal.ofReal |u x - c₀| + ENNReal.ofReal d) ∂μ := by
            rw [lintegral_add_right _ measurable_const, setLIntegral_const]
        _ ≤ ∫⁻ x in F ∩ S, ENNReal.ofReal |u x - c| ∂μ :=
          setLIntegral_mono' (hF.inter hS) fun x hx => by
            rw [← ENNReal.ofReal_add (abs_nonneg _) hd]
            exact ENNReal.ofReal_le_ofReal (hin x hx.2)
    have hout' : ∫⁻ x in F \ S, ENNReal.ofReal |u x - c₀| ∂μ ≤
        ∫⁻ x in F \ S, ENNReal.ofReal |u x - c| ∂μ + ENNReal.ofReal d * μ (F ∩ S) :=
      calc ∫⁻ x in F \ S, ENNReal.ofReal |u x - c₀| ∂μ
          ≤ ∫⁻ x in F \ S, (ENNReal.ofReal |u x - c| + ENNReal.ofReal d) ∂μ :=
            setLIntegral_mono' (hF.diff hS) fun x hx =>
              (ENNReal.ofReal_le_ofReal (by linarith [hout x hx.2])).trans ENNReal.ofReal_add_le
        _ = ∫⁻ x in F \ S, ENNReal.ofReal |u x - c| ∂μ + ENNReal.ofReal d * μ (F \ S) := by
            rw [lintegral_add_right _ measurable_const, setLIntegral_const]
        _ ≤ ∫⁻ x in F \ S, ENNReal.ofReal |u x - c| ∂μ + ENNReal.ofReal d * μ (F ∩ S) := by
            gcongr
    calc ∫⁻ x in F, ENNReal.ofReal |u x - c₀| ∂μ
        = ∫⁻ x in F ∩ S, ENNReal.ofReal |u x - c₀| ∂μ +
            ∫⁻ x in F \ S, ENNReal.ofReal |u x - c₀| ∂μ :=
          (lintegral_inter_add_sdiff (fun x => ENNReal.ofReal |u x - c₀|) F hS).symm
      _ ≤ ∫⁻ x in F ∩ S, ENNReal.ofReal |u x - c₀| ∂μ +
            (∫⁻ x in F \ S, ENNReal.ofReal |u x - c| ∂μ + ENNReal.ofReal d * μ (F ∩ S)) := by
          gcongr
      _ = (∫⁻ x in F ∩ S, ENNReal.ofReal |u x - c₀| ∂μ + ENNReal.ofReal d * μ (F ∩ S)) +
            ∫⁻ x in F \ S, ENNReal.ofReal |u x - c| ∂μ := by
          ring
      _ ≤ ∫⁻ x in F ∩ S, ENNReal.ofReal |u x - c| ∂μ +
            ∫⁻ x in F \ S, ENNReal.ofReal |u x - c| ∂μ := by
          gcongr
      _ = ∫⁻ x in F, ENNReal.ofReal |u x - c| ∂μ :=
          lintegral_inter_add_sdiff (fun x => ENNReal.ofReal |u x - c|) F hS
  rcases le_or_gt c₀ c with hc | hc
  · have hS : MeasurableSet {x | u x ≤ c₀} := measurableSet_le hu measurable_const
    refine key _ (c - c₀) hS (by linarith) (half _ hS hle) (fun x hx => ?_) (fun x hx => ?_)
    · have hx : u x ≤ c₀ := hx
      rw [abs_of_nonpos (show u x - c₀ ≤ 0 by linarith),
        abs_of_nonpos (show u x - c ≤ 0 by linarith)]
      linarith
    · have hx : c₀ < u x := not_le.1 hx
      rw [abs_of_pos (show 0 < u x - c₀ by linarith)]
      linarith [le_abs_self (u x - c)]
  · have hS : MeasurableSet {x | c₀ ≤ u x} := measurableSet_le measurable_const hu
    refine key _ (c₀ - c) hS (by linarith) (half _ hS hge) (fun x hx => ?_) (fun x hx => ?_)
    · have hx : c₀ ≤ u x := hx
      rw [abs_of_nonneg (show 0 ≤ u x - c₀ by linarith),
        abs_of_nonneg (show 0 ≤ u x - c by linarith)]
      linarith
    · have hx : u x < c₀ := not_le.1 hx
      rw [abs_of_neg (show u x - c₀ < 0 by linarith)]
      linarith [neg_le_abs (u x - c)]

private theorem im_mean_deviation : ∀ {α : Type} [MeasurableSpace α] (μ : Measure α) (F : Set α) (a : ℝ) (u : α → ℝ), MeasurableSet F → 0 < a → μ F = ENNReal.ofReal a → Measurable u → IntegrableOn u F μ → ∫⁻ x in F, ENNReal.ofReal |u x - a⁻¹ * ∫ y in F, u y ∂μ| ∂μ ≤ ENNReal.ofReal a⁻¹ * ∫⁻ x in F, ∫⁻ y in F, ENNReal.ofReal |u x - u y| ∂μ ∂μ := by
  intro α _ μ F a u _ ha hμF _ hint
  have hfin : μ F ≠ ∞ := by rw [hμF]; exact ENNReal.ofReal_ne_top
  have hreal : μ.real F = a := by rw [measureReal_def, hμF, ENNReal.toReal_ofReal ha.le]
  have hainv : 0 < a⁻¹ := inv_pos.mpr ha
  have hpt : ∀ x, ENNReal.ofReal |u x - a⁻¹ * ∫ y in F, u y ∂μ| ≤
      ENNReal.ofReal a⁻¹ * ∫⁻ y in F, ENNReal.ofReal |u x - u y| ∂μ := by
    intro x
    have hc : IntegrableOn (fun _ : α => u x) F μ := integrableOn_const hfin
    have hsub : IntegrableOn (fun y => u x - u y) F μ := hc.sub hint
    have hmean : u x - a⁻¹ * ∫ y in F, u y ∂μ = a⁻¹ * ∫ y in F, (u x - u y) ∂μ := by
      rw [integral_sub hc hint, setIntegral_const, hreal, smul_eq_mul, mul_sub,
        ← mul_assoc, inv_mul_cancel₀ ha.ne', one_mul]
    have habs : |u x - a⁻¹ * ∫ y in F, u y ∂μ| ≤ a⁻¹ * ∫ y in F, |u x - u y| ∂μ := by
      rw [hmean, abs_mul, abs_of_pos hainv]
      exact mul_le_mul_of_nonneg_left abs_integral_le_integral_abs hainv.le
    calc ENNReal.ofReal |u x - a⁻¹ * ∫ y in F, u y ∂μ|
        ≤ ENNReal.ofReal (a⁻¹ * ∫ y in F, |u x - u y| ∂μ) := ENNReal.ofReal_le_ofReal habs
      _ = ENNReal.ofReal a⁻¹ * ENNReal.ofReal (∫ y in F, |u x - u y| ∂μ) :=
          ENNReal.ofReal_mul hainv.le
      _ = ENNReal.ofReal a⁻¹ * ∫⁻ y in F, ENNReal.ofReal |u x - u y| ∂μ := by
          rw [ofReal_integral_eq_lintegral_ofReal hsub.abs
            (Eventually.of_forall fun y => abs_nonneg _)]
  calc ∫⁻ x in F, ENNReal.ofReal |u x - a⁻¹ * ∫ y in F, u y ∂μ| ∂μ
      ≤ ∫⁻ x in F, ENNReal.ofReal a⁻¹ * ∫⁻ y in F, ENNReal.ofReal |u x - u y| ∂μ ∂μ :=
        lintegral_mono hpt
    _ = ENNReal.ofReal a⁻¹ * ∫⁻ x in F, ∫⁻ y in F, ENNReal.ofReal |u x - u y| ∂μ ∂μ :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top

private theorem integer_median : ∀ {α : Type} [MeasurableSpace α] (μ : Measure α) (F : Set α) (a : ℝ) (u : α → ℝ), MeasurableSet F → 0 < a → μ F = ENNReal.ofReal a → Measurable u → (∀ x, ∃ k : ℤ, u x = k) → IntegrableOn u F μ → ∃ β : ℤ, ENNReal.ofReal (|(β : ℝ)| * a) ≤ 2 * ∫⁻ x in F, ENNReal.ofReal |u x| ∂μ ∧ (β ≠ 0 → μ (F ∩ {x | u x ≠ 0}) ≠ 0) ∧ ∫⁻ x in F, ENNReal.ofReal |u x - β| ∂μ ≤ ENNReal.ofReal a⁻¹ * ∫⁻ x in F, ∫⁻ y in F, ENNReal.ofReal |u x - u y| ∂μ ∂μ := by
  intro α _ μ F a u hF ha hμF hu hZ hui
  obtain ⟨β, hle, hge⟩ := im_median_exists μ F a u hF ha hμF hu hZ
  obtain ⟨hM1, hM2⟩ := im_median_bounds μ F a β u hF ha hu hle hge
  refine ⟨β, hM1, fun hβ => hM2 (Int.cast_ne_zero.mpr hβ), ?_⟩
  exact (im_median_minimizes μ F a β u hF ha hμF hu hui hle hge
    (a⁻¹ * ∫ y in F, u y ∂μ)).trans
    (im_mean_deviation μ F a u hF ha hμF hu hui)

private theorem ps_translation_ball :
    ∀ (n : ℕ) (u : Eucl n → ℝ) (Λ : ℝ≥0∞) (r : ℝ), Measurable u →
      (∀ h : Eucl n, ∫⁻ x, ENNReal.ofReal |u (x + h) - u x| ≤ ENNReal.ofReal ‖h‖ * Λ) →
      ∫⁻ x, ∫⁻ y in closedBall x r, ENNReal.ofReal |u x - u y| ≤
        ENNReal.ofReal r * Λ * volume (closedBall (0 : Eucl n) r) := by
  intro n u Λ r hu hΛ
  set B : Set (Eucl n) := closedBall 0 r
  have hBm : MeasurableSet B := measurableSet_closedBall
  have hmem : ∀ x h : Eucl n, x + h ∈ closedBall x r ↔ h ∈ B := by
    intro x h
    simp [B, mem_closedBall, dist_eq_norm]
  have hsub : ∀ x : Eucl n, ∫⁻ y in closedBall x r, ENNReal.ofReal |u x - u y| =
      ∫⁻ h, B.indicator 1 h * ENNReal.ofReal |u (x + h) - u x| := by
    intro x
    rw [← lintegral_indicator measurableSet_closedBall, ← lintegral_add_left_eq_self
      ((closedBall x r).indicator fun y => ENNReal.ofReal |u x - u y|) x]
    refine lintegral_congr fun h => ?_
    by_cases hh : h ∈ B
    · rw [indicator_of_mem ((hmem x h).2 hh), indicator_of_mem hh, Pi.one_apply, one_mul,
        abs_sub_comm]
    · rw [indicator_of_notMem (fun h' => hh ((hmem x h).1 h')), indicator_of_notMem hh, zero_mul]
  have hk : Measurable fun p : Eucl n × Eucl n =>
      B.indicator 1 p.2 * ENNReal.ofReal |u (p.1 + p.2) - u p.1| :=
    ((measurable_one.indicator hBm).comp measurable_snd).mul
      (ENNReal.measurable_ofReal.comp
        (continuous_abs.measurable.comp ((hu.comp measurable_add).sub (hu.comp measurable_fst))))
  calc ∫⁻ x, ∫⁻ y in closedBall x r, ENNReal.ofReal |u x - u y|
      = ∫⁻ x, ∫⁻ h, B.indicator 1 h * ENNReal.ofReal |u (x + h) - u x| :=
        lintegral_congr fun x => hsub x
    _ = ∫⁻ h, ∫⁻ x, B.indicator 1 h * ENNReal.ofReal |u (x + h) - u x| :=
        lintegral_lintegral_swap hk.aemeasurable
    _ = ∫⁻ h, B.indicator 1 h * ∫⁻ x, ENNReal.ofReal |u (x + h) - u x| :=
        lintegral_congr fun h => lintegral_const_mul _
          (ENNReal.measurable_ofReal.comp
            (continuous_abs.measurable.comp ((hu.comp (measurable_add_const h)).sub hu)))
    _ ≤ ∫⁻ h, B.indicator (fun _ => ENNReal.ofReal r * Λ) h := by
        refine lintegral_mono fun h => ?_
        by_cases hh : h ∈ B
        · rw [indicator_of_mem hh, indicator_of_mem hh, Pi.one_apply, one_mul]
          refine (hΛ h).trans ?_
          gcongr
          exact mem_closedBall_zero_iff.1 hh
        · rw [indicator_of_notMem hh, indicator_of_notMem hh, zero_mul]
    _ = ENNReal.ofReal r * Λ * volume (closedBall (0 : Eucl n) r) :=
        lintegral_indicator_const hBm _

private theorem lattice_cubes :
    ∀ (m : ℕ) (ρ : ℝ), 0 < ρ →
      (∀ (F : LatticeFaceIndex (m + 1) (m + 1)) (j : Fin (m + 1)), F.2 j = j) ∧
      (∀ F : LatticeFaceIndex (m + 1) (m + 1), latticeFace ρ F =
        {x : Eucl (m + 1) | ∀ i, ρ * (F.1 i : ℝ) ≤ x i ∧ x i ≤ ρ * ((F.1 i : ℝ) + 1)}) ∧
      (∀ F : LatticeFaceIndex (m + 1) (m + 1), MeasurableSet (latticeFace ρ F)) ∧
      (∀ F : LatticeFaceIndex (m + 1) (m + 1),
        volume (latticeFace ρ F) = ENNReal.ofReal (ρ ^ (m + 1))) ∧
      (∀ F : LatticeFaceIndex (m + 1) (m + 1), ∀ x ∈ latticeFace ρ F, ∀ y ∈ latticeFace ρ F,
        dist x y ≤ Real.sqrt ((m + 1 : ℕ) : ℝ) * ρ) ∧
      (∀ᵐ x ∂(volume : Measure (Eucl (m + 1))), ∀ (i : Fin (m + 1)) (k : ℤ), x i ≠ ρ * k) ∧
      (∀ g : Eucl (m + 1) → ℝ≥0∞, ∫⁻ x, g x =
        ∑' F : LatticeFaceIndex (m + 1) (m + 1), ∫⁻ x in latticeFace ρ F, g x) ∧
      ∀ f : Eucl (m + 1) → ℝ, Integrable f →
        ∫ x, f x = ∑' F : LatticeFaceIndex (m + 1) (m + 1), ∫ x in latticeFace ρ F, f x := by
  intro m ρ hρ
  have ha : ∀ (F : LatticeFaceIndex (m + 1) (m + 1)) (j : Fin (m + 1)), F.2 j = j :=
    fun F _ => F.2.strictMono.apply_eq
  have hb : ∀ F : LatticeFaceIndex (m + 1) (m + 1), latticeFace ρ F =
      {x : Eucl (m + 1) | ∀ i, ρ * (F.1 i : ℝ) ≤ x i ∧ x i ≤ ρ * ((F.1 i : ℝ) + 1)} := by
    intro F
    have hr : ∀ i, i ∈ range F.2 := fun i => ⟨i, ha F i⟩
    ext x
    simp only [latticeFace, mem_ofPred_eq, hr, not_true_eq_false, true_implies, false_implies,
      and_true]
  have hbox : ∀ F : LatticeFaceIndex (m + 1) (m + 1), latticeFace ρ F =
      WithLp.ofLp ⁻¹' Icc (fun i => ρ * (F.1 i : ℝ)) (fun i => ρ * ((F.1 i : ℝ) + 1)) := by
    intro F
    rw [hb F]
    ext x
    simp [Pi.le_def, forall_and]
  have hvol := PiLp.volume_preserving_ofLp (Fin (m + 1))
  have hc : ∀ F : LatticeFaceIndex (m + 1) (m + 1), MeasurableSet (latticeFace ρ F) := by
    intro F
    rw [hbox F]
    exact hvol.measurable measurableSet_Icc
  have hd : ∀ F : LatticeFaceIndex (m + 1) (m + 1),
      volume (latticeFace ρ F) = ENNReal.ofReal (ρ ^ (m + 1)) := by
    intro F
    have hcube : latticeFace ρ F = {w : Eucl (m + 1) | ∀ j, |w j -
        (WithLp.toLp 2 (fun i => ρ * ((F.1 i : ℝ) + 1 / 2)) : Eucl (m + 1)) j| ≤ ρ / 2} := by
      rw [hb F]
      ext x
      simp only [mem_ofPred_eq, abs_le]
      exact forall_congr' fun j => ⟨fun h => ⟨by linarith [h.1], by linarith [h.2]⟩,
        fun h => ⟨by linarith [h.1], by linarith [h.2]⟩⟩
    rw [hcube, volume_euclidean_coordinate_cube, mul_div_cancel₀ ρ two_ne_zero,
      ENNReal.ofReal_pow hρ.le]
  have he : ∀ F : LatticeFaceIndex (m + 1) (m + 1), ∀ x ∈ latticeFace ρ F,
      ∀ y ∈ latticeFace ρ F, dist x y ≤ Real.sqrt ((m + 1 : ℕ) : ℝ) * ρ := by
    intro F x hx y hy
    rw [hb F] at hx hy
    have hcoord : ∀ i, dist (x i) (y i) ^ 2 ≤ ρ ^ 2 := by
      intro i
      refine pow_le_pow_left₀ dist_nonneg ?_ 2
      rw [Real.dist_eq, abs_sub_le_iff]
      constructor <;> linarith [(hx i).1, (hx i).2, (hy i).1, (hy i).2]
    have hsum : ∑ i, dist (x i) (y i) ^ 2 ≤ ((m + 1 : ℕ) : ℝ) * ρ ^ 2 := by
      calc ∑ i, dist (x i) (y i) ^ 2 ≤ ∑ _i : Fin (m + 1), ρ ^ 2 :=
            Finset.sum_le_sum fun i _ => hcoord i
        _ = ((m + 1 : ℕ) : ℝ) * ρ ^ 2 := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [EuclideanSpace.dist_eq]
    calc Real.sqrt (∑ i, dist (x i) (y i) ^ 2) ≤ Real.sqrt (((m + 1 : ℕ) : ℝ) * ρ ^ 2) :=
          Real.sqrt_le_sqrt hsum
      _ = Real.sqrt ((m + 1 : ℕ) : ℝ) * ρ := by
          rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq hρ.le]
  have hf : ∀ᵐ x ∂(volume : Measure (Eucl (m + 1))), ∀ (i : Fin (m + 1)) (k : ℤ), x i ≠ ρ * k := by
    rw [ae_all_iff]
    intro i
    rw [ae_all_iff]
    intro k
    have hnull : (volume : Measure (Eucl (m + 1))) {x | x i = ρ * k} = 0 :=
      hvol.quasiMeasurePreserving.preimage_null
        (Measure.pi_hyperplane (fun _ : Fin (m + 1) => (volume : Measure ℝ)) i (ρ * k))
    rw [ae_iff]
    simpa using hnull
  have hfloor : ∀ (F : LatticeFaceIndex (m + 1) (m + 1)) (x : Eucl (m + 1)),
      x ∈ latticeFace ρ F → (∀ (i : Fin (m + 1)) (k : ℤ), x i ≠ ρ * k) →
        ∀ i, ⌊x i / ρ⌋ = F.1 i := by
    intro F x hx hgood i
    rw [hb F] at hx
    obtain ⟨h1, h2⟩ := hx i
    have h3 : x i ≠ ρ * ((F.1 i + 1 : ℤ) : ℝ) := hgood i (F.1 i + 1)
    push_cast at h3
    have h4 : x i < ρ * ((F.1 i : ℝ) + 1) := lt_of_le_of_ne h2 h3
    rw [Int.floor_eq_iff]
    constructor
    · rw [le_div_iff₀ hρ]
      linarith
    · rw [div_lt_iff₀ hρ]
      linarith
  have hU : (⋃ F : LatticeFaceIndex (m + 1) (m + 1), latticeFace ρ F) = univ := by
    refine eq_univ_of_forall fun x => mem_iUnion.2 ?_
    refine ⟨(fun i => ⌊x i / ρ⌋, OrderEmbedding.ofStrictMono id strictMono_id), ?_⟩
    rw [hb]
    intro i
    constructor
    · have h := Int.floor_le (x i / ρ)
      rw [le_div_iff₀ hρ] at h
      linarith
    · have h := Int.lt_floor_add_one (x i / ρ)
      rw [div_lt_iff₀ hρ] at h
      linarith
  have hbad : (volume : Measure (Eucl (m + 1)))
      {x | ¬ ∀ (i : Fin (m + 1)) (k : ℤ), x i ≠ ρ * k} = 0 := ae_iff.1 hf
  have hdisj : Pairwise (Function.onFun (AEDisjoint (volume : Measure (Eucl (m + 1))))
      fun F : LatticeFaceIndex (m + 1) (m + 1) => latticeFace ρ F) := by
    intro F G hFG
    refine measure_mono_null (fun x hx => ?_) hbad
    intro hgood
    have h2 : F.2 = G.2 := DFunLike.ext _ _ fun j => (ha F j).trans (ha G j).symm
    have h1 : F.1 ≠ G.1 := fun h => hFG (Prod.ext h h2)
    obtain ⟨i, hi⟩ := Function.ne_iff.1 h1
    exact hi ((hfloor F x hx.1 hgood i).symm.trans (hfloor G x hx.2 hgood i))
  refine ⟨ha, hb, hc, hd, he, hf, ?_, ?_⟩
  · intro g
    calc ∫⁻ x, g x = ∫⁻ x in ⋃ F : LatticeFaceIndex (m + 1) (m + 1), latticeFace ρ F, g x := by
          rw [hU, Measure.restrict_univ]
      _ = ∑' F : LatticeFaceIndex (m + 1) (m + 1), ∫⁻ x in latticeFace ρ F, g x :=
          lintegral_iUnion₀ (fun F => (hc F).nullMeasurableSet) hdisj g
  · intro f hfi
    calc ∫ x, f x = ∫ x in ⋃ F : LatticeFaceIndex (m + 1) (m + 1), latticeFace ρ F, f x := by
          rw [hU, Measure.restrict_univ]
      _ = ∑' F : LatticeFaceIndex (m + 1) (m + 1), ∫ x in latticeFace ρ F, f x :=
          integral_iUnion_ae (fun F => (hc F).nullMeasurableSet) hdisj (by
            rw [hU]
            exact hfi.integrableOn)

private theorem density_current : ∀ (m : ℕ) (v : Eucl (m + 1) → ℝ), Integrable v → ∃ T : CurrentOn (univ : Set (Eucl (m + 1))) (m + 1), ∀ ω : TestFormOn (univ : Set (Eucl (m + 1))) (m + 1), T ω = ∫ x, v x * (ω : EuclideanForm (Eucl (m + 1)) (m + 1)) x (fun i => EuclideanSpace.single i (1 : ℝ)) := by
  intro m v hv
  have hcov : ∀ α : Covector (Eucl (m + 1)) (m + 1),
      ‖α (fun i => EuclideanSpace.single i (1 : ℝ))‖ ≤ ‖α‖ := by
    intro α
    calc ‖α (fun i => EuclideanSpace.single i (1 : ℝ))‖
        ≤ ‖α‖ * ∏ i, ‖(EuclideanSpace.single i (1 : ℝ) : Eucl (m + 1))‖ := α.le_opNorm _
      _ = ‖α‖ := by simp
  have hkey : ∀ (η : Eucl (m + 1) → Covector (Eucl (m + 1)) (m + 1)) (B : ℝ),
      Continuous η → (∀ x, ‖η x‖ ≤ B) →
      Integrable (fun x => v x * η x (fun i => EuclideanSpace.single i (1 : ℝ))) ∧
        ‖∫ x, v x * η x (fun i => EuclideanSpace.single i (1 : ℝ))‖ ≤ B * ∫ x, ‖v x‖ := by
    intro η B hη hB
    have hbd : ∀ x, ‖η x (fun i => EuclideanSpace.single i (1 : ℝ))‖ ≤ B :=
      fun x => (hcov _).trans (hB x)
    have hbound : ∀ᵐ x, ‖v x * η x (fun i => EuclideanSpace.single i (1 : ℝ))‖ ≤ B * ‖v x‖ :=
      Eventually.of_forall fun x => by
        rw [norm_mul, mul_comm]
        exact mul_le_mul_of_nonneg_right (hbd x) (norm_nonneg _)
    refine ⟨hv.mul_bdd (hη.eval_const _).aestronglyMeasurable (Eventually.of_forall hbd), ?_⟩
    calc ‖∫ x, v x * η x (fun i => EuclideanSpace.single i (1 : ℝ))‖
        ≤ ∫ x, B * ‖v x‖ := norm_integral_le_of_norm_le (hv.norm.const_mul B) hbound
      _ = B * ∫ x, ‖v x‖ := integral_const_mul B _
  have hintω : ∀ ω : TestFormOn (univ : Set (Eucl (m + 1))) (m + 1),
      Integrable (fun x => v x * (ω : EuclideanForm (Eucl (m + 1)) (m + 1)) x
        (fun i => EuclideanSpace.single i (1 : ℝ))) := by
    intro ω
    have hcont : Continuous (ω : EuclideanForm (Eucl (m + 1)) (m + 1)) :=
      ContDiff.continuous ω.property.1.1
    obtain ⟨B, hB⟩ := hcont.bounded_above_of_compact_support ω.property.1.2
    exact (hkey _ B hcont hB).1
  let T₀ : TestFormOn (univ : Set (Eucl (m + 1))) (m + 1) →ₗ[ℝ] ℝ :=
    { toFun := fun ω => ∫ x, v x * (ω : EuclideanForm (Eucl (m + 1)) (m + 1)) x
        (fun i => EuclideanSpace.single i (1 : ℝ))
      map_add' := by
        intro ω₁ ω₂
        simp only [Submodule.coe_add, Pi.add_apply, ContinuousAlternatingMap.add_apply, mul_add]
        exact integral_add (hintω ω₁) (hintω ω₂)
      map_smul' := by
        intro c ω
        simp only [Submodule.coe_smul, Pi.smul_apply, ContinuousAlternatingMap.smul_apply,
          smul_eq_mul, RingHom.id_apply, mul_left_comm (v _) c]
        exact integral_const_mul c _ }
  refine ⟨⟨T₀, ?_⟩, fun ω => rfl⟩
  intro ωs hconv
  obtain ⟨K, -, -, hsupp, -, hunif⟩ := hconv
  set I := ∫ x, ‖v x‖
  have hI0 : 0 ≤ I := integral_nonneg fun x => norm_nonneg _
  have h0 := Metric.tendstoUniformlyOn_iff.1 (hunif 0)
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hδ : 0 < ε / (I + 1) := div_pos hε (by linarith)
  filter_upwards [h0 _ hδ] with j hj
  have hBj : ∀ y, ‖(ωs j : EuclideanForm (Eucl (m + 1)) (m + 1)) y‖ ≤ ε / (I + 1) := by
    intro y
    by_cases hy : y ∈ K
    · have h1 := hj y hy
      have h2 : iteratedFDeriv ℝ 0
          ((0 : TestFormOn (univ : Set (Eucl (m + 1))) (m + 1)) :
            EuclideanForm (Eucl (m + 1)) (m + 1)) y = 0 := by
        rw [← norm_eq_zero, norm_iteratedFDeriv_zero]
        simp
      rw [h2, dist_zero_left, norm_iteratedFDeriv_zero] at h1
      exact h1.le
    · rw [image_eq_zero_of_notMem_tsupport fun hy' => hy (hsupp j hy'), norm_zero]
      exact hδ.le
  have hcont : Continuous (ωs j : EuclideanForm (Eucl (m + 1)) (m + 1)) :=
    ContDiff.continuous (ωs j).property.1.1
  have hle := (hkey _ _ hcont hBj).2
  rw [Real.dist_eq, sub_zero, ← Real.norm_eq_abs]
  refine lt_of_le_of_lt hle ?_
  rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]
  nlinarith

private theorem locally_constant_im : ∀ (m : ℕ) (T : CurrentOn (univ : Set (Eucl (m + 1))) (m + 1)) (v : Eucl (m + 1) → ℝ), Measurable v → Integrable v → (∀ x, ∃ k : ℤ, v x = k) → (∀ x, v x ≠ 0 → ∀ᶠ y in 𝓝 x, v y = v x) → (∀ ω : TestFormOn (univ : Set (Eucl (m + 1))) (m + 1), T ω = ∫ x, v x * (ω : EuclideanForm (Eucl (m + 1)) (m + 1)) x (fun i => EuclideanSpace.single i (1 : ℝ))) → CurrentOn.IsIntegerMultiplicity T := by
  intro m T v hvm hvi hvZ hvloc hT
  set e : Fin (m + 1) → Eucl (m + 1) := fun i => EuclideanSpace.single i (1 : ℝ)
  set M : Set (Eucl (m + 1)) := {x | v x ≠ 0}
  set θ : Eucl (m + 1) → ℝ := fun x => |v x|
  set ξ : Eucl (m + 1) → NVector (Eucl (m + 1)) (m + 1) :=
    fun x => if 0 < v x then simpleNVector e else -simpleNVector e
  have hvol : (μHE[m + 1] : Measure (Eucl (m + 1))) = volume :=
    EuclideanSpace.euclideanHausdorffMeasure_eq_volume (m + 1)
  have hMopen : IsOpen M := by
    rw [isOpen_iff_mem_nhds]
    intro x hx
    filter_upwards [hvloc x hx] with y hy
    change v y ≠ 0
    rw [hy]
    exact hx
  have hMmeas : MeasurableSet M := hMopen.measurableSet
  have hθξ : ∀ x (α : Covector (Eucl (m + 1)) (m + 1)), θ x * ξ x α = v x * α e := by
    intro x α
    by_cases hpos : 0 < v x
    · simp [θ, ξ, hpos, abs_of_pos hpos]
    · simp [θ, ξ, hpos, abs_of_nonpos (not_lt.mp hpos)]
  have htan : ∀ x ∈ M, HasWeightedApproximateTangentSpaceAt (m + 1) M θ x ⊤ := by
    intro x hx
    refine ⟨by rw [finrank_top, finrank_euclideanSpace_fin], fun f => ?_⟩
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp (hvloc x hx)
    obtain ⟨R, hR, hRsupp⟩ :=
      f.hasCompactSupport.isCompact.isBounded.subset_closedBall_lt 0 (0 : Eucl (m + 1))
    have hsmall : ∀ r ∈ Ioo (0 : ℝ) (δ / (R + 1)), ∀ y, f y ≠ 0 →
        y ∈ blowUp x r '' M ∧ θ (x + r • y) = θ x := by
      intro r hr y hy
      have hyR : ‖y‖ ≤ R := by
        simpa using hRsupp (subset_tsupport _ hy)
      have hdist : dist (x + r • y) x < δ := by
        rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr.1.le]
        calc r * ‖y‖ ≤ r * (R + 1) := mul_le_mul_of_nonneg_left (by linarith) hr.1.le
          _ < δ := (lt_div_iff₀ (by linarith)).mp hr.2
      have hv : v (x + r • y) = v x := hball hdist
      refine ⟨⟨x + r • y, ?_, ?_⟩, ?_⟩
      · change v (x + r • y) ≠ 0
        rw [hv]
        exact hx
      · simp [blowUp, inv_smul_smul₀ hr.1.ne']
      · simp [θ, hv]
    have hconst : ∀ r ∈ Ioo (0 : ℝ) (δ / (R + 1)),
        ∫ y in blowUp x r '' M, f y * θ (x + r • y)
            ∂(μHE[m + 1] : Measure (Eucl (m + 1))) =
          θ x * ∫ y in ((⊤ : Submodule ℝ (Eucl (m + 1))) : Set (Eucl (m + 1))), f y
            ∂(μHE[m + 1] : Measure (Eucl (m + 1))) := by
      intro r hr
      rw [Submodule.top_coe, Measure.restrict_univ, setIntegral_eq_integral_of_forall_compl_eq_zero,
        ← integral_const_mul]
      · congr 1
        funext y
        by_cases hy : f y = 0
        · simp [hy]
        · rw [(hsmall r hr y hy).2, mul_comm]
      · intro y hy
        by_cases hfy : f y = 0
        · simp [hfy]
        · exact absurd (hsmall r hr y hfy).1 hy
    apply tendsto_const_nhds.congr'
    filter_upwards [Ioo_mem_nhdsGT (div_pos hδ (by linarith : (0 : ℝ) < R + 1))] with r hr
    exact (hconst r hr).symm
  have hspan : Submodule.span ℝ (range e) = ⊤ := by
    have h := (EuclideanSpace.basisFun (Fin (m + 1)) ℝ).toBasis.span_eq
    have hcoe : ⇑(EuclideanSpace.basisFun (Fin (m + 1)) ℝ).toBasis = e := by
      funext i
      simp [e]
    rwa [hcoe] at h
  refine ⟨M, θ, ξ, ⟨subset_univ M, hMmeas.nullMeasurableSet, ?_, fun x hx => abs_pos.mpr hx,
    ?_, ?_, ?_⟩, ?_, ?_⟩
  · exact (countablyRectifiable_range
      (LipschitzWith.id : LipschitzWith 1 (id : Eucl (m + 1) → Eucl (m + 1)))).mono
      (by rw [range_id]; exact subset_univ M)
  · intro K _ _
    rw [hvol]
    exact hvi.abs.integrableOn
  · exact (StronglyMeasurable.ite (measurableSet_lt measurable_const hvm)
      stronglyMeasurable_const stronglyMeasurable_const).aestronglyMeasurable
  · refine ae_restrict_of_forall_mem hMmeas fun x hx =>
      ⟨e, EuclideanSpace.orthonormal_single, ?_, ?_⟩
    · rw [hspan]
      exact htan x hx
    · by_cases hpos : 0 < v x
      · left
        simp [ξ, hpos]
      · right
        simp [ξ, hpos]
  · intro x _
    obtain ⟨k, hk⟩ := hvZ x
    exact ⟨k.natAbs, by rw [Nat.cast_natAbs, Int.cast_abs, ← hk]⟩
  · intro ω
    rw [hT ω]
    unfold rectifiableCurrentIntegral
    rw [hvol]
    simp_rw [hθξ]
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
    intro x hx
    have hx0 : v x = 0 := by
      by_contra h
      exact hx h
    simp [hx0]

private theorem lattice_chain : ∀ (m : ℕ) (ρ : ℝ), 0 < ρ → ∀ β : LatticeFaceIndex (m + 1) (m + 1) → ℝ, (∀ F, ∃ k : ℤ, β F = k) → (∑' F, ENNReal.ofReal (|β F| * ρ ^ (m + 1))) < ∞ → ∃ (Pc : CurrentOn (univ : Set (Eucl (m + 1))) (m + 1)) (v : Eucl (m + 1) → ℝ), CurrentOn.IsLatticeChain ρ β Pc ∧ CurrentOn.IsIntegerMultiplicity Pc ∧ Integrable v ∧ (∀ F, ∀ᵐ x ∂((volume : Measure (Eucl (m + 1))).restrict (latticeFace ρ F)), v x = β F) ∧ ∀ ω : TestFormOn (univ : Set (Eucl (m + 1))) (m + 1), Pc ω = ∫ x, v x * (ω : EuclideanForm (Eucl (m + 1)) (m + 1)) x (fun i => EuclideanSpace.single i (1 : ℝ)) := by
  intro m ρ hρ β hβZ hβsum
  obtain ⟨hF2, hQ, hQmeas, hQvol, -, hgood, hlint, hint⟩ :=
    lattice_cubes m ρ hρ
  have hcoord : ∀ i : Fin (m + 1), Continuous fun x : Eucl (m + 1) => x i := fun i => by
    fun_prop
  let α₀ : IncreasingMultiIndex (m + 1) (m + 1) := RelEmbedding.refl _
  have hα₀ : ∀ F : LatticeFaceIndex (m + 1) (m + 1), F.2 = α₀ := fun F =>
    RelEmbedding.ext (hF2 F)
  let G : Set (Eucl (m + 1)) := {x | ∀ (i : Fin (m + 1)) (k : ℤ), x i ≠ ρ * k}
  let z : Eucl (m + 1) → Fin (m + 1) → ℤ := fun x i => ⌊x i / ρ⌋
  let v : Eucl (m + 1) → ℝ := G.indicator fun x => β (z x, α₀)
  have hGmeas : MeasurableSet G := by
    have hG : G = ⋂ (i : Fin (m + 1)) (k : ℤ), {x : Eucl (m + 1) | x i ≠ ρ * k} := by
      ext x
      simp only [G, Set.mem_ofPred_eq, Set.mem_iInter]
    rw [hG]
    exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun k =>
      (isOpen_ne_fun (hcoord i) continuous_const).measurableSet
  have hfloor : Measurable (Int.floor : ℝ → ℤ) := measurable_to_countable' fun k => by
    rw [Int.preimage_floor_singleton]
    exact measurableSet_Ico
  have hzmeas : Measurable z :=
    measurable_pi_iff.mpr fun i => hfloor.comp ((hcoord i).measurable.div_const ρ)
  have hvmeas : Measurable v :=
    ((measurable_of_countable fun w : Fin (m + 1) → ℤ => β (w, α₀)).comp hzmeas).indicator
      hGmeas
  have hvZ : ∀ x, ∃ k : ℤ, v x = k := by
    intro x
    by_cases hx : x ∈ G
    · obtain ⟨k, hk⟩ := hβZ (z x, α₀)
      exact ⟨k, (Set.indicator_of_mem hx _).trans hk⟩
    · exact ⟨0, (Set.indicator_of_notMem hx _).trans Int.cast_zero.symm⟩
  have hval : ∀ (F : LatticeFaceIndex (m + 1) (m + 1)) (x : Eucl (m + 1)),
      x ∈ latticeFace ρ F → x ∈ G → v x = β F := by
    intro F x hxQ hxG
    rw [hQ F] at hxQ
    have hz : z x = F.1 := by
      funext i
      obtain ⟨h1, h2⟩ := hxQ i
      have h1' : ρ * (F.1 i : ℝ) < x i := lt_of_le_of_ne h1 fun h => hxG i (F.1 i) h.symm
      have h2' : x i < ρ * ((F.1 i : ℝ) + 1) := lt_of_le_of_ne h2 fun h =>
        hxG i (F.1 i + 1) (by rw [h, Int.cast_add, Int.cast_one])
      change ⌊x i / ρ⌋ = F.1 i
      rw [Int.floor_eq_iff, le_div_iff₀ hρ, div_lt_iff₀ hρ]
      constructor <;> linarith
    exact (Set.indicator_of_mem hxG _).trans (congrArg β (Prod.ext hz (hα₀ F).symm))
  have hae : ∀ F : LatticeFaceIndex (m + 1) (m + 1),
      ∀ᵐ x ∂((volume : Measure (Eucl (m + 1))).restrict (latticeFace ρ F)), v x = β F := by
    intro F
    filter_upwards [ae_restrict_mem (hQmeas F), ae_restrict_of_ae hgood] with x hxQ hxG
    exact hval F x hxQ hxG
  have hloc : ∀ x, v x ≠ 0 → ∀ᶠ y in 𝓝 x, v y = v x := by
    intro x hx
    have hxG : x ∈ G := by
      by_contra hxG
      exact hx (Set.indicator_of_notMem hxG _)
    have hO : IsOpen {y : Eucl (m + 1) |
        ∀ i, ρ * (z x i : ℝ) < y i ∧ y i < ρ * ((z x i : ℝ) + 1)} := by
      simp only [Set.ofPred_forall, Set.ofPred_and]
      exact isOpen_iInter_of_finite fun i =>
        (isOpen_lt continuous_const (hcoord i)).inter (isOpen_lt (hcoord i) continuous_const)
    have hxO : ∀ i, ρ * (z x i : ℝ) < x i ∧ x i < ρ * ((z x i : ℝ) + 1) := by
      intro i
      have h1 : ((z x i : ℤ) : ℝ) ≤ x i / ρ := Int.floor_le (x i / ρ)
      have h2 : x i / ρ < (z x i : ℝ) + 1 := Int.lt_floor_add_one (x i / ρ)
      rw [le_div_iff₀ hρ] at h1
      rw [div_lt_iff₀ hρ] at h2
      exact ⟨lt_of_le_of_ne (by linarith) fun h => hxG i (z x i) h.symm, by linarith⟩
    filter_upwards [hO.mem_nhds hxO] with y hy
    have hyz : z y = z x := by
      funext i
      obtain ⟨h1, h2⟩ := hy i
      change ⌊y i / ρ⌋ = z x i
      rw [Int.floor_eq_iff, le_div_iff₀ hρ, div_lt_iff₀ hρ]
      constructor <;> linarith
    have hyG : y ∈ G := by
      intro i k hk
      obtain ⟨h1, h2⟩ := hy i
      rw [hk] at h1 h2
      have h3 : z x i < k := by exact_mod_cast lt_of_mul_lt_mul_left h1 hρ.le
      have h4 : k < z x i + 1 := by exact_mod_cast lt_of_mul_lt_mul_left h2 hρ.le
      omega
    change G.indicator (fun x => β (z x, α₀)) y = G.indicator (fun x => β (z x, α₀)) x
    rw [Set.indicator_of_mem hyG, Set.indicator_of_mem hxG, hyz]
  have hcube : ∀ F : LatticeFaceIndex (m + 1) (m + 1),
      ∫⁻ x in latticeFace ρ F, ‖v x‖ₑ = ENNReal.ofReal (|β F| * ρ ^ (m + 1)) := by
    intro F
    calc ∫⁻ x in latticeFace ρ F, ‖v x‖ₑ = ∫⁻ _ in latticeFace ρ F, ‖β F‖ₑ :=
          lintegral_congr_ae (by filter_upwards [hae F] with x hx; rw [hx])
      _ = ‖β F‖ₑ * volume (latticeFace ρ F) := setLIntegral_const _ _
      _ = ENNReal.ofReal (|β F| * ρ ^ (m + 1)) := by
          rw [hQvol F, Real.enorm_eq_ofReal_abs, ENNReal.ofReal_mul (abs_nonneg _)]
  have hvint : Integrable v := by
    refine ⟨hvmeas.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_enorm, hlint fun x => ‖v x‖ₑ, tsum_congr hcube]
    exact hβsum
  obtain ⟨Pc, hPc⟩ := density_current m v hvint
  have hchain : CurrentOn.IsLatticeChain ρ β Pc := by
    intro ω
    have hωcont : Continuous (ω : EuclideanForm (Eucl (m + 1)) (m + 1)) :=
      ContDiff.continuous ω.property.1.1
    have hωecont : Continuous fun x => (ω : EuclideanForm (Eucl (m + 1)) (m + 1)) x
        (fun i => EuclideanSpace.single i (1 : ℝ)) :=
      (continuous_eval_const _).comp hωcont
    have hωecs : HasCompactSupport fun x => (ω : EuclideanForm (Eucl (m + 1)) (m + 1)) x
        (fun i => EuclideanSpace.single i (1 : ℝ)) :=
      ω.property.1.2.comp_left (g := fun c : Covector (Eucl (m + 1)) (m + 1) =>
        c (fun i => EuclideanSpace.single i (1 : ℝ))) rfl
    obtain ⟨C, hC⟩ := hωecont.bounded_above_of_compact_support hωecs
    have hprod : Integrable fun x => v x * (ω : EuclideanForm (Eucl (m + 1)) (m + 1)) x
        (fun i => EuclideanSpace.single i (1 : ℝ)) :=
      hvint.mul_bdd hωecont.aestronglyMeasurable (ae_of_all _ hC)
    rw [hPc ω, hint _ hprod]
    refine tsum_congr fun F => ?_
    rw [latticeFaceIntegral, EuclideanSpace.euclideanHausdorffMeasure_eq_volume,
      ← integral_const_mul]
    simp only [hF2 F]
    exact integral_congr_ae (by filter_upwards [hae F] with x hx; rw [hx])
  exact ⟨Pc, v, hchain,
    locally_constant_im m Pc v hvmeas hvint hvZ hloc hPc, hvint, hae, hPc⟩

private theorem sub_mass : ∀ (m : ℕ) (X Pc : CurrentOn (univ : Set (Eucl (m + 1))) (m + 1)) (u v : Eucl (m + 1) → ℝ), Integrable u → Integrable v → (∀ ω : TestFormOn (univ : Set (Eucl (m + 1))) (m + 1), X ω = ∫ x, u x * (ω : EuclideanForm (Eucl (m + 1)) (m + 1)) x (fun i => EuclideanSpace.single i (1 : ℝ))) → (∀ ω : TestFormOn (univ : Set (Eucl (m + 1))) (m + 1), Pc ω = ∫ x, v x * (ω : EuclideanForm (Eucl (m + 1)) (m + 1)) x (fun i => EuclideanSpace.single i (1 : ℝ))) → ∃ S : CurrentOn (univ : Set (Eucl (m + 1))) (m + 1), (∀ ω, X ω - Pc ω = S ω) ∧ S.mass ≤ ∫⁻ x, ENNReal.ofReal |u x - v x| := by
  intro m X Pc u v hu hv hX hPc
  classical
  have hnorm : ∀ α : Covector (Eucl (m + 1)) (m + 1),
      euclideanCovectorNorm α = |α (fun i => EuclideanSpace.single i (1 : ℝ))| := by
    intro α
    unfold euclideanCovectorNorm
    rw [Finset.sum_eq_single (id : Fin (m + 1) → Fin (m + 1))]
    · rw [ite_eq_left strictMono_id]
      simp only [id, EuclideanSpace.basisFun_apply]
      exact Real.sqrt_sq_eq_abs _
    · intro I _ hI
      rw [ite_eq_right]
      intro h
      exact hI h.eq_id
    · intro h
      exact absurd (Finset.mem_univ _) h
  refine ⟨⟨X.toAlgebraicCurrent - Pc.toAlgebraicCurrent, fun ωs h => by
    simpa using (X.continuous' ωs h).sub (Pc.continuous' ωs h)⟩, fun ω => rfl, ?_⟩
  unfold CurrentOn.mass CurrentOn.massOn
  refine sSup_le ?_
  rintro b ⟨ω, hω, rfl⟩
  set e : Fin (m + 1) → Eucl (m + 1) := fun i => EuclideanSpace.single i (1 : ℝ) with he
  set f : Eucl (m + 1) → ℝ := fun x => (ω : EuclideanForm (Eucl (m + 1)) (m + 1)) x e with hf
  have hbd : ∀ x, |f x| ≤ 1 := fun x => by
    have := hω.2 x
    rwa [hnorm] at this
  have hωc : Continuous (ω : EuclideanForm (Eucl (m + 1)) (m + 1)) :=
    ω.property.1.1.continuous
  have hfc : Continuous f := hωc.eval_const e
  have hfm : AEStronglyMeasurable f volume := hfc.aestronglyMeasurable
  have hbd' : ∀ᵐ x ∂(volume : Measure (Eucl (m + 1))), ‖f x‖ ≤ 1 :=
    Eventually.of_forall (fun x => by simpa [Real.norm_eq_abs] using hbd x)
  have hu' : Integrable (fun x => u x * f x) := hu.mul_bdd hfm hbd'
  have hv' : Integrable (fun x => v x * f x) := hv.mul_bdd hfm hbd'
  have huv : Integrable (fun x => |u x - v x|) := (hu.sub hv).abs
  have key : (X.toAlgebraicCurrent - Pc.toAlgebraicCurrent) ω ≤ ∫ x, |u x - v x| := by
    rw [LinearMap.sub_apply]
    change X ω - Pc ω ≤ _
    rw [hX ω, hPc ω, ← integral_sub hu' hv']
    apply integral_mono (hu'.sub hv') huv
    intro x
    calc u x * f x - v x * f x = (u x - v x) * f x := by ring
      _ ≤ |(u x - v x) * f x| := le_abs_self _
      _ = |u x - v x| * |f x| := abs_mul _ _
      _ ≤ |u x - v x| * 1 := mul_le_mul_of_nonneg_left (hbd x) (abs_nonneg _)
      _ = |u x - v x| := mul_one _
  calc ENNReal.ofReal ((X.toAlgebraicCurrent - Pc.toAlgebraicCurrent) ω)
      ≤ ENNReal.ofReal (∫ x, |u x - v x|) := ENNReal.ofReal_le_ofReal key
    _ = ∫⁻ x, ENNReal.ofReal |u x - v x| :=
      ofReal_integral_eq_lintegral_ofReal huv (Eventually.of_forall (fun x => abs_nonneg _))

private theorem poincare_sum :
    ∀ m : ℕ, ∃ c : ℝ≥0, ∀ (ρ : ℝ), 0 < ρ → ∀ (u : Eucl (m + 1) → ℝ) (Λ : ℝ≥0∞), Measurable u →
      (∀ h : Eucl (m + 1), ∫⁻ x, ENNReal.ofReal |u (x + h) - u x| ≤ ENNReal.ofReal ‖h‖ * Λ) →
      ∑' F : LatticeFaceIndex (m + 1) (m + 1), ENNReal.ofReal (ρ ^ (m + 1))⁻¹ *
          ∫⁻ x in latticeFace ρ F, ∫⁻ y in latticeFace ρ F, ENNReal.ofReal |u x - u y| ≤
        c * ENNReal.ofReal ρ * Λ := by
  intro m
  obtain ⟨s, hs, hs_def⟩ : ∃ s : ℝ, 0 ≤ s ∧ Real.sqrt ((m + 1 : ℕ) : ℝ) = s :=
    ⟨_, Real.sqrt_nonneg _, rfl⟩
  have hC : 0 ≤ (2 * s) ^ (m + 1) * s := by positivity
  refine ⟨NNReal.mk ((2 * s) ^ (m + 1) * s) hC, fun ρ hρ u Λ hu hΛ => ?_⟩
  obtain ⟨-, -, hc, -, he, -, hg, -⟩ := lattice_cubes m ρ hρ
  rw [hs_def] at he
  have hr : 0 ≤ s * ρ := mul_nonneg hs hρ.le
  have hcube : ∀ F : LatticeFaceIndex (m + 1) (m + 1),
      ∫⁻ x in latticeFace ρ F, ∫⁻ y in latticeFace ρ F, ENNReal.ofReal |u x - u y| ≤
        ∫⁻ x in latticeFace ρ F, ∫⁻ y in closedBall x (s * ρ), ENNReal.ofReal |u x - u y| :=
    fun F => setLIntegral_mono' (hc F) fun x hx =>
      lintegral_mono_set fun y hy => mem_closedBall.2 (he F y hy x hx)
  have hinv : 0 ≤ (ρ ^ (m + 1))⁻¹ := by positivity
  have hconst : (ρ ^ (m + 1))⁻¹ * (s * ρ) * (2 * (s * ρ)) ^ (m + 1) =
      (2 * s) ^ (m + 1) * s * ρ := by
    calc (ρ ^ (m + 1))⁻¹ * (s * ρ) * (2 * (s * ρ)) ^ (m + 1)
        = (2 * s) ^ (m + 1) * s * ρ * ((ρ ^ (m + 1))⁻¹ * ρ ^ (m + 1)) := by ring
      _ = (2 * s) ^ (m + 1) * s * ρ := by
        rw [inv_mul_cancel₀ (pow_ne_zero _ hρ.ne'), mul_one]
  calc ∑' F : LatticeFaceIndex (m + 1) (m + 1), ENNReal.ofReal (ρ ^ (m + 1))⁻¹ *
          ∫⁻ x in latticeFace ρ F, ∫⁻ y in latticeFace ρ F, ENNReal.ofReal |u x - u y|
      ≤ ∑' F : LatticeFaceIndex (m + 1) (m + 1), ENNReal.ofReal (ρ ^ (m + 1))⁻¹ *
          ∫⁻ x in latticeFace ρ F, ∫⁻ y in closedBall x (s * ρ), ENNReal.ofReal |u x - u y| :=
        ENNReal.tsum_le_tsum fun F => by gcongr _ * ?_; exact hcube F
    _ = ENNReal.ofReal (ρ ^ (m + 1))⁻¹ *
          ∫⁻ x, ∫⁻ y in closedBall x (s * ρ), ENNReal.ofReal |u x - u y| := by
        rw [ENNReal.tsum_mul_left, hg]
    _ ≤ ENNReal.ofReal (ρ ^ (m + 1))⁻¹ *
          (ENNReal.ofReal (s * ρ) * Λ * ENNReal.ofReal ((2 * (s * ρ)) ^ (m + 1))) := by
        gcongr _ * ?_
        calc ∫⁻ x, ∫⁻ y in closedBall x (s * ρ), ENNReal.ofReal |u x - u y|
            ≤ ENNReal.ofReal (s * ρ) * Λ * volume (closedBall (0 : Eucl (m + 1)) (s * ρ)) :=
              ps_translation_ball (m + 1) u Λ (s * ρ) hu hΛ
          _ ≤ ENNReal.ofReal (s * ρ) * Λ * ENNReal.ofReal ((2 * (s * ρ)) ^ (m + 1)) := by
              gcongr _ * ?_
              exact ps_ball_volume_le (m + 1) (s * ρ) hr
    _ = ENNReal.ofReal ((ρ ^ (m + 1))⁻¹ * (s * ρ) * (2 * (s * ρ)) ^ (m + 1)) * Λ := by
        rw [ENNReal.ofReal_mul (mul_nonneg hinv hr), ENNReal.ofReal_mul hinv]
        ring
    _ = ENNReal.ofReal ((2 * s) ^ (m + 1) * s) * ENNReal.ofReal ρ * Λ := by
        rw [hconst, ENNReal.ofReal_mul hC]
    _ = _ := by rw [ENNReal.ofReal_eq_coe_nnreal hC]

private theorem directional_form :
    ∀ (m : ℕ) (φ : Eucl (m + 1) → ℝ) (h : Eucl (m + 1)),
      ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ → HasCompactSupport φ →
      ∃ ω : TestFormOn (univ : Set (Eucl (m + 1))) m,
        (∀ x, euclideanCovectorNorm ((ω : EuclideanForm (Eucl (m + 1)) m) x) ≤ ‖h‖ * |φ x|) ∧
        ∀ x, ((extDerivTestOn (univ : Set (Eucl (m + 1))) m ω :
            TestFormOn (univ : Set (Eucl (m + 1))) (m + 1)) : EuclideanForm (Eucl (m + 1)) (m + 1))
          x (fun i => EuclideanSpace.single i (1 : ℝ)) = fderiv ℝ φ x h := by
  intro m φ h hφ hcs
  have hcoord : ∀ k i : Fin (m + 1),
      (wedgeCovectors m (fun a => (EuclideanSpace.proj (k.succAbove a) : Eucl (m + 1) →L[ℝ] ℝ)))
        (fun b => EuclideanSpace.single (i.succAbove b) (1 : ℝ)) = if k = i then 1 else 0 := by
    intro k i
    rw [wedgeCovectors_apply_det]
    by_cases hki : k = i
    · subst hki
      rw [ite_eq_left rfl]
      have hM : (Matrix.of fun a b => (EuclideanSpace.proj (k.succAbove a) : Eucl (m + 1) →L[ℝ] ℝ)
          (EuclideanSpace.single (k.succAbove b) (1 : ℝ))) = 1 := by
        ext a b
        simp [Matrix.one_apply]
      rw [hM, Matrix.det_one]
    · rw [ite_eq_right hki]
      obtain ⟨a₀, ha₀⟩ : i ∈ Set.range k.succAbove := by
        rw [Fin.range_succAbove]; exact Ne.symm hki
      apply Matrix.det_eq_zero_of_row_eq_zero a₀
      intro b
      simp [ha₀, (Fin.succAbove_ne i b).symm]
  have hincr : ∀ I : Fin m → Fin (m + 1), StrictMono I → ∃ k : Fin (m + 1), I = k.succAbove := by
    intro I hI
    have hinj := hI.injective
    have hns : ¬ Function.Surjective I := by
      intro hs
      have := Fintype.card_le_of_surjective I hs
      simp at this
    simp only [Function.Surjective, not_forall, not_exists] at hns
    obtain ⟨k, hk⟩ := hns
    refine ⟨k, ?_⟩
    have hsub : Set.range I ⊆ Set.range k.succAbove := by
      rw [Fin.range_succAbove]
      rintro _ ⟨a, rfl⟩
      exact hk a
    have hcard : (Set.range k.succAbove).ncard ≤ (Set.range I).ncard := by
      rw [Set.ncard_range_of_injective hinj,
        Set.ncard_range_of_injective Fin.succAbove_right_injective]
    have heq : Set.range I = Set.range k.succAbove := Set.eq_of_subset_of_ncard_le hsub hcard
    exact (StrictMono.range_inj_of_wellFoundedLT hI (Fin.strictMono_succAbove k)).1 heq
  set α : Covector (Eucl (m + 1)) m := ∑ k : Fin (m + 1), ((-1 : ℝ) ^ (k : ℕ) * h k) •
    wedgeCovectors m (fun a => (EuclideanSpace.proj (k.succAbove a) : Eucl (m + 1) →L[ℝ] ℝ))
    with hα
  have hαe : ∀ i : Fin (m + 1),
      α (fun b => EuclideanSpace.single (i.succAbove b) (1 : ℝ)) = (-1 : ℝ) ^ (i : ℕ) * h i := by
    intro i
    simp only [hα, ContinuousAlternatingMap.sum_apply, ContinuousAlternatingMap.smul_apply,
      smul_eq_mul, hcoord, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true]
  set ω₀ : EuclideanForm (Eucl (m + 1)) m := fun y => φ y • α with hω₀
  have hsmooth : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ω₀ := hφ.smul contDiff_const
  have hcs₀ : HasCompactSupport ω₀ := hcs.smul_right
  have hmem : ω₀ ∈ testFormOnSubmodule (univ : Set (Eucl (m + 1))) m :=
    ⟨⟨hsmooth, hcs₀⟩, subset_univ _⟩
  refine ⟨⟨ω₀, hmem⟩, ?_, ?_⟩
  · intro x
    apply le_of_eq
    change euclideanCovectorNorm (φ x • α) = ‖h‖ * |φ x|
    unfold euclideanCovectorNorm
    have hsum : (∑ I : Fin m → Fin (m + 1),
        if StrictMono I then
          ((φ x • α) (fun i ↦ EuclideanSpace.basisFun (Fin (m + 1)) ℝ (I i))) ^ 2
        else 0) = ∑ k : Fin (m + 1), (φ x) ^ 2 * (h k) ^ 2 := by
      symm
      apply Fintype.sum_of_injective (fun k : Fin (m + 1) => k.succAbove)
        Fin.succAbove_left_injective
      · intro I hI
        rw [ite_eq_right]
        intro hmono
        obtain ⟨k, rfl⟩ := hincr I hmono
        exact hI ⟨k, rfl⟩
      · intro k
        simp only [Fin.strictMono_succAbove, ite_true, EuclideanSpace.basisFun_apply,
          ContinuousAlternatingMap.smul_apply, smul_eq_mul]
        rw [hαe k, mul_pow, mul_pow, ← pow_mul, mul_comm (k : ℕ) 2, pow_mul]
        norm_num
    rw [hsum, ← Finset.mul_sum, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs,
      EuclideanSpace.norm_eq, mul_comm]
    congr 2
    apply Finset.sum_congr rfl
    intro k _
    rw [Real.norm_eq_abs, sq_abs]
  · intro x
    change extDeriv ω₀ x (fun i => EuclideanSpace.single i (1 : ℝ)) = fderiv ℝ φ x h
    have hdiff : DifferentiableAt ℝ ω₀ x := (hsmooth.differentiable (by simp)).differentiableAt
    have hφd : DifferentiableAt ℝ φ x := (hφ.differentiable (by simp)).differentiableAt
    rw [extDeriv_apply hdiff]
    have key : ∀ i : Fin (m + 1),
        (fun y => ω₀ y (i.removeNth (fun j => EuclideanSpace.single j (1 : ℝ)))) =
          fun y => ((-1 : ℝ) ^ (i : ℕ) * h i) * φ y := by
      intro i
      funext y
      change (φ y • α) (fun b => EuclideanSpace.single (i.succAbove b) (1 : ℝ)) = _
      rw [ContinuousAlternatingMap.smul_apply, hαe i, smul_eq_mul, mul_comm]
    have hstep : ∀ i : Fin (m + 1),
        (-1 : ℤ) ^ (i : ℕ) • fderiv ℝ
            (fun y => ω₀ y (i.removeNth (fun j => EuclideanSpace.single j (1 : ℝ)))) x
            (EuclideanSpace.single i (1 : ℝ)) =
          h i * fderiv ℝ φ x (EuclideanSpace.single i (1 : ℝ)) := by
      intro i
      rw [key i, fderiv_const_mul hφd]
      simp only [smul_apply, smul_eq_mul, zsmul_eq_mul]
      push_cast
      rw [← mul_assoc, ← mul_assoc, ← pow_add, ← two_mul, pow_mul]
      norm_num
    rw [Finset.sum_congr rfl (fun i _ => hstep i)]
    conv_rhs => rw [← (EuclideanSpace.basisFun (Fin (m + 1)) ℝ).sum_repr h]
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_smul, EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply, smul_eq_mul]

private theorem translation_dual :
    ∀ (n : ℕ) (u : Eucl n → ℝ) (h : Eucl n) (B : ℝ), Integrable u →
      (∀ φ : Eucl n → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ → HasCompactSupport φ →
        (∀ x, |φ x| ≤ 1) → |∫ x, u x * fderiv ℝ φ x h| ≤ B) →
      ∀ g : Eucl n → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g → HasCompactSupport g →
        (∀ x, |g x| ≤ 1) → |∫ x, (u (x + h) - u x) * g x| ≤ B := by
  intro n u h B hu hB g hg hgc hg1
  have hn : ((⊤ : ℕ∞) : WithTop ℕ∞) ≠ 0 := by simp
  obtain ⟨K, hK⟩ := (hg.continuous_fderiv hn).bounded_above_of_compact_support (hgc.fderiv ℝ)
  have hcont : ∀ t : ℝ, Continuous fun y : Eucl n => g (y - t • h) := fun t =>
    hg.continuous.comp (continuous_id.sub continuous_const)
  have hcont' : ∀ t : ℝ, Continuous fun y : Eucl n => fderiv ℝ g (y - t • h) (-h) := fun t =>
    ((hg.continuous_fderiv hn).comp (continuous_id.sub continuous_const)).clm_apply
      continuous_const
  have hgle : ∀ t : ℝ, ∀ᵐ y ∂(volume : Measure (Eucl n)), ‖g (y - t • h)‖ ≤ 1 := fun t =>
    ae_of_all _ fun y => by rw [Real.norm_eq_abs]; exact hg1 _
  have hderiv : ∀ t : ℝ, HasDerivAt (fun s : ℝ => ∫ y, u y * g (y - s • h))
      (∫ y, u y * fderiv ℝ g (y - t • h) (-h)) t := by
    intro t
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := univ)
      (F := fun s y => u y * g (y - s • h)) (F' := fun s y => u y * fderiv ℝ g (y - s • h) (-h))
      (bound := fun y => ‖u y‖ * (K * ‖h‖)) Filter.univ_mem
      (Filter.Eventually.of_forall fun s => hu.aestronglyMeasurable.mul
        (hcont s).aestronglyMeasurable)
      (hu.mul_bdd (hcont t).aestronglyMeasurable (hgle t))
      (hu.aestronglyMeasurable.mul (hcont' t).aestronglyMeasurable)
      (ae_of_all _ fun y s _ => ?_) (hu.norm.mul_const _) (ae_of_all _ fun y s _ => ?_)).2
    · rw [norm_mul]
      gcongr
      calc ‖fderiv ℝ g (y - s • h) (-h)‖ ≤ K * ‖-h‖ :=
            (fderiv ℝ g (y - s • h)).le_of_opNorm_le (hK _) (-h)
        _ = K * ‖h‖ := by rw [norm_neg]
    · have hline : HasDerivAt (fun s : ℝ => y - s • h) (-h) s := by
        simpa using ((hasDerivAt_id s).smul_const h).const_sub y
      exact ((hg.differentiable hn (y - s • h)).hasFDerivAt.comp_hasDerivAt s hline).const_mul (u y)
  have hbound : ∀ t : ℝ, ‖∫ y, u y * fderiv ℝ g (y - t • h) (-h)‖ ≤ B := by
    intro t
    have hφ := hB (fun y => g (y - t • h)) (hg.comp (contDiff_id.sub contDiff_const))
      (hgc.comp_homeomorph (Homeomorph.subRight (t • h))) (fun y => hg1 _)
    simp only [fderiv_comp_sub] at hφ
    have heq : ∫ y, u y * fderiv ℝ g (y - t • h) (-h) = -∫ y, u y * fderiv ℝ g (y - t • h) h := by
      rw [← integral_neg]
      simp only [map_neg, mul_neg]
    rw [heq, norm_neg, Real.norm_eq_abs]
    exact hφ
  have hmvt := norm_image_sub_le_of_norm_deriv_le_segment_01'
    (f := fun s : ℝ => ∫ y, u y * g (y - s • h))
    (fun t _ => (hderiv t).hasDerivWithinAt) (fun t _ => hbound t)
  have h1 : ∫ y, u y * g (y - (1 : ℝ) • h) = ∫ x, u (x + h) * g x := by
    rw [one_smul, ← integral_add_right_eq_self (μ := volume) (fun y => u y * g (y - h)) h]
    simp only [add_sub_cancel_right]
  have h0 : ∫ y, u y * g (y - (0 : ℝ) • h) = ∫ x, u x * g x := by
    simp only [zero_smul, sub_zero]
  have hint1 : Integrable fun x => u (x + h) * g x := by
    simpa using (hu.comp_add_right h).mul_bdd (hcont 0).aestronglyMeasurable (hgle 0)
  have hint0 : Integrable fun x => u x * g x := by
    simpa using hu.mul_bdd (hcont 0).aestronglyMeasurable (hgle 0)
  have hJ : ∫ x, (u (x + h) - u x) * g x = (∫ x, u (x + h) * g x) - ∫ x, u x * g x := by
    rw [← integral_sub hint1 hint0]
    simp only [sub_mul]
  rw [hJ, ← h1, ← h0, ← Real.norm_eq_abs]
  exact hmvt

private theorem l1d_smooth_sign_sep : ∀ (n : ℕ) (K₁ K₂ : Set (Eucl n)), IsCompact K₁ → IsCompact K₂ → Disjoint K₁ K₂ → ∃ g : Eucl n → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g ∧ HasCompactSupport g ∧ (∀ x, |g x| ≤ 1) ∧ (∀ x ∈ K₁, g x = 1) ∧ (∀ x ∈ K₂, g x = -1) := by
  intro n K₁ K₂ hK₁ hK₂ hd
  obtain ⟨δ, hδ, hdδ⟩ := hd.exists_thickenings hK₁ hK₂.isClosed
  obtain ⟨g₁, hg₁, hr₁, hs₁, he₁⟩ := exists_contDiff_support_eq_eq_one_iff (n := ⊤)
    (isOpen_thickening (δ := δ) (E := K₁)) hK₁.isClosed (self_subset_thickening hδ K₁)
  obtain ⟨g₂, hg₂, hr₂, hs₂, he₂⟩ := exists_contDiff_support_eq_eq_one_iff (n := ⊤)
    (isOpen_thickening (δ := δ) (E := K₂)) hK₂.isClosed (self_subset_thickening hδ K₂)
  have hc : ∀ (K : Set (Eucl n)) (f : Eucl n → ℝ), IsCompact K →
      Function.support f = thickening δ K → HasCompactSupport f := by
    intro K f hK hs
    refine (hK.cthickening (r := δ)).of_isClosed_subset (isClosed_tsupport f) ?_
    rw [tsupport, hs]
    exact closure_thickening_subset_cthickening δ K
  have h01₁ : ∀ x, 0 ≤ g₁ x ∧ g₁ x ≤ 1 := fun x => hr₁ (mem_range_self x)
  have h01₂ : ∀ x, 0 ≤ g₂ x ∧ g₂ x ≤ 1 := fun x => hr₂ (mem_range_self x)
  have hdis : ∀ x, g₁ x = 0 ∨ g₂ x = 0 := by
    intro x
    by_contra h
    rw [not_or] at h
    have h1 : x ∈ Function.support g₁ := h.1
    have h2 : x ∈ Function.support g₂ := h.2
    rw [hs₁] at h1
    rw [hs₂] at h2
    exact Set.disjoint_left.mp hdδ h1 h2
  refine ⟨g₁ - g₂, hg₁.sub hg₂, (hc K₁ g₁ hK₁ hs₁).sub (hc K₂ g₂ hK₂ hs₂), ?_, ?_, ?_⟩
  · intro x
    have a := h01₁ x
    have b := h01₂ x
    rw [Pi.sub_apply, abs_le]
    rcases hdis x with h | h <;> constructor <;> linarith
  · intro x hx
    have h1 : g₁ x = 1 := (he₁ x).1 hx
    have h2 : g₂ x = 0 := by
      rcases hdis x with h | h
      · rw [h1] at h; norm_num at h
      · exact h
    simp [h1, h2]
  · intro x hx
    have h2 : g₂ x = 1 := (he₂ x).1 hx
    have h1 : g₁ x = 0 := by
      rcases hdis x with h | h
      · exact h
      · rw [h2] at h; norm_num at h
    simp [h1, h2]

private theorem l1d_compact_sign_approx : ∀ (n : ℕ) (w : Eucl n → ℝ), Integrable w → ∀ ε : ℝ, 0 < ε → ∃ K₁ K₂ : Set (Eucl n), IsCompact K₁ ∧ IsCompact K₂ ∧ Disjoint K₁ K₂ ∧ ∀ g : Eucl n → ℝ, AEStronglyMeasurable g → (∀ x, |g x| ≤ 1) → (∀ x ∈ K₁, g x = 1) → (∀ x ∈ K₂, g x = -1) → (∫ x, |w x|) < (∫ x, w x * g x) + ε := by
  intro n w hw ε hε
  set v : Eucl n → ℝ := hw.aestronglyMeasurable.mk w with hv_def
  have hv_meas : StronglyMeasurable v := hw.aestronglyMeasurable.stronglyMeasurable_mk
  have hwv : w =ᵐ[volume] v := hw.aestronglyMeasurable.ae_eq_mk
  have hvi : Integrable v := hw.congr hwv
  set ν : Measure (Eucl n) := volume.withDensity (fun x => ENNReal.ofReal |v x|) with hν
  have : IsFiniteMeasure ν := isFiniteMeasure_withDensity_ofReal hvi.abs.hasFiniteIntegral
  set Ap : Set (Eucl n) := {x | 0 < v x} with hAp_def
  set Am : Set (Eucl n) := {x | v x < 0} with hAm_def
  have hAp : MeasurableSet Ap := measurableSet_lt measurable_const hv_meas.measurable
  have hAm : MeasurableSet Am := measurableSet_lt hv_meas.measurable measurable_const
  have hε4 : ENNReal.ofReal (ε / 4) ≠ 0 := (ENNReal.ofReal_pos.mpr (by linarith)).ne'
  obtain ⟨Kp, hKpA, hKp, hKpν⟩ := hAp.exists_isCompact_sdiff_lt (measure_ne_top ν Ap) hε4
  obtain ⟨Km, hKmA, hKm, hKmν⟩ := hAm.exists_isCompact_sdiff_lt (measure_ne_top ν Am) hε4
  have hdisj : Disjoint Kp Km := by
    rw [Set.disjoint_left]
    intro x hp hm
    have h1 : 0 < v x := hKpA hp
    have h2 : v x < 0 := hKmA hm
    linarith
  refine ⟨Kp, Km, hKp, hKm, hdisj, ?_⟩
  intro g hg hg1 hgp hgm
  set S : Set (Eucl n) := (Ap \ Kp) ∪ (Am \ Km) with hS_def
  have hS : MeasurableSet S := (hAp.diff hKp.measurableSet).union (hAm.diff hKm.measurableSet)
  have hpt : ∀ x, |v x| - 2 * S.indicator (fun y => |v y|) x ≤ v x * g x := by
    intro x
    by_cases hx : x ∈ S
    · rw [indicator_of_mem hx]
      have h : |v x * g x| ≤ |v x| := by
        rw [abs_mul]
        exact mul_le_of_le_one_right (abs_nonneg _) (hg1 x)
      linarith [(abs_le.mp h).1]
    · rw [indicator_of_notMem hx]
      have hx' : (0 < v x → x ∈ Kp) ∧ (v x < 0 → x ∈ Km) := by
        constructor
        · intro h
          by_contra hK
          exact hx (Or.inl ⟨h, hK⟩)
        · intro h
          by_contra hK
          exact hx (Or.inr ⟨h, hK⟩)
      rcases lt_trichotomy (v x) 0 with h | h | h
      · rw [hgm x (hx'.2 h), abs_of_neg h]
        linarith
      · rw [h]
        simp
      · rw [hgp x (hx'.1 h), abs_of_pos h]
        linarith
  have hvg : Integrable (fun x => v x * g x) :=
    hvi.mul_bdd hg (Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hg1 x)
  have hind : Integrable (fun x => S.indicator (fun y => |v y|) x) := hvi.abs.indicator hS
  have hlhs : Integrable (fun x => |v x| - 2 * S.indicator (fun y => |v y|) x) :=
    hvi.abs.sub (hind.const_mul 2)
  have hmono := integral_mono hlhs hvg hpt
  rw [integral_sub hvi.abs (hind.const_mul 2), integral_const_mul, integral_indicator hS] at hmono
  have hνS : ν S = ∫⁻ x in S, ENNReal.ofReal |v x| := withDensity_apply _ hS
  have hSint : ∫ x in S, |v x| = (ν S).toReal := by
    rw [hνS, integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun x => abs_nonneg _)
      hvi.abs.aestronglyMeasurable.restrict]
  have hνS_lt : ν S < ENNReal.ofReal (ε / 2) := by
    calc ν S ≤ ν (Ap \ Kp) + ν (Am \ Km) := measure_union_le _ _
      _ < ENNReal.ofReal (ε / 4) + ENNReal.ofReal (ε / 4) := ENNReal.add_lt_add hKpν hKmν
      _ = ENNReal.ofReal (ε / 2) := by
        rw [← ENNReal.ofReal_add (by linarith) (by linarith)]
        ring_nf
  have hSlt : ∫ x in S, |v x| < ε / 2 := by
    rw [hSint]
    exact ENNReal.toReal_lt_of_lt_ofReal hνS_lt
  have h1 : ∫ x, |w x| = ∫ x, |v x| := integral_congr_ae (hwv.fun_comp abs)
  have h2 : ∫ x, w x * g x = ∫ x, v x * g x :=
    integral_congr_ae (hwv.mono fun x hx => by simp only [hx])
  rw [h1, h2]
  linarith

private theorem l1_le_of_smooth_dual : ∀ (n : ℕ) (w : Eucl n → ℝ) (C : ℝ), Integrable w → (∀ g : Eucl n → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g → HasCompactSupport g → (∀ x, |g x| ≤ 1) → ∫ x, w x * g x ≤ C) → ∫ x, |w x| ≤ C := by
  intro n w C hw H
  refine le_of_forall_pos_lt_add fun ε hε => ?_
  obtain ⟨K₁, K₂, hK₁, hK₂, hd, hB⟩ := l1d_compact_sign_approx n w hw ε hε
  obtain ⟨g, hg, hgc, hg1, hgK₁, hgK₂⟩ :=
    l1d_smooth_sign_sep n K₁ K₂ hK₁ hK₂ hd
  have h1 := hB g hg.continuous.aestronglyMeasurable hg1 hgK₁ hgK₂
  have h2 := H g hg hgc hg1
  linarith

private theorem translation_estimate :
    ∀ (m : ℕ) (X : CurrentOn (univ : Set (Eucl (m + 1))) (m + 1))
      (u : Eucl (m + 1) → ℝ), Integrable u →
      (∀ ω : TestFormOn (univ : Set (Eucl (m + 1))) (m + 1), X ω = ∫ x, u x *
        (ω : EuclideanForm (Eucl (m + 1)) (m + 1)) x
          (fun i => EuclideanSpace.single i (1 : ℝ))) →
      ∀ h : Eucl (m + 1),
        ∫⁻ x, ENNReal.ofReal |u (x + h) - u x| ≤ ENNReal.ofReal ‖h‖ * X.boundary.mass := by
  intro m X u hu hX h
  rcases eq_or_ne h 0 with rfl | hh
  · simp
  have hpos : 0 < ‖h‖ := norm_pos_iff.mpr hh
  by_cases hM : X.boundary.mass = ∞
  · rw [hM, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hpos).ne']
    exact le_top
  have hdiv : ∀ φ : Eucl (m + 1) → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ →
      HasCompactSupport φ → (∀ x, |φ x| ≤ 1) →
        |∫ x, u x * fderiv ℝ φ x h| ≤ ‖h‖ * X.boundary.mass.toReal := by
    intro φ hφ hφc hφ1
    obtain ⟨ω, hω, hdω⟩ := directional_form m φ h hφ hφc
    have hval : X.boundary ω = ∫ x, u x * fderiv ℝ φ x h := by
      rw [CurrentOn.boundary_apply, hX]
      exact integral_congr_ae (ae_of_all _ fun x => congrArg (u x * ·) (hdω x))
    rw [← hval]
    refine abs_apply_le_mul_mass (m + 1) m univ X.boundary ω ‖h‖ hpos
      (fun x => ?_) hM
    calc euclideanCovectorNorm ((ω : EuclideanForm (Eucl (m + 1)) m) x)
        ≤ ‖h‖ * |φ x| := hω x
      _ ≤ ‖h‖ * 1 := by gcongr; exact hφ1 x
      _ = ‖h‖ := mul_one _
  have hweak := translation_dual (m + 1) u h _ hu hdiv
  have hw : Integrable (fun x => u (x + h) - u x) := (hu.comp_add_right h).sub hu
  have hL1 : ∫ x, |u (x + h) - u x| ≤ ‖h‖ * X.boundary.mass.toReal :=
    l1_le_of_smooth_dual (m + 1) (fun x => u (x + h) - u x) _ hw
      fun g hg hgc hg1 => (le_abs_self _).trans (hweak g hg hgc hg1)
  calc ∫⁻ x, ENNReal.ofReal |u (x + h) - u x|
      = ENNReal.ofReal (∫ x, |u (x + h) - u x|) :=
        (ofReal_integral_eq_lintegral_ofReal hw.abs (ae_of_all _ fun x => abs_nonneg _)).symm
    _ ≤ ENNReal.ofReal (‖h‖ * X.boundary.mass.toReal) := ENNReal.ofReal_le_ofReal hL1
    _ = ENNReal.ofReal ‖h‖ * X.boundary.mass := by
      rw [ENNReal.ofReal_mul (norm_nonneg h), ENNReal.ofReal_toReal hM]

theorem top_dimensional_approximation : ∀ m : ℕ, ∃ c : ℝ≥0, ∀ X : CurrentOn (univ : Set (Eucl (m + 1))) (m + 1), CurrentOn.IsIntegerMultiplicity X → X.mass < ∞ → X.boundary.mass < ∞ → ∀ ρ : ℝ, 0 < ρ → ∃ (β : LatticeFaceIndex (m + 1) (m + 1) → ℝ) (Pc S : CurrentOn (univ : Set (Eucl (m + 1))) (m + 1)), CurrentOn.IsLatticeChain ρ β Pc ∧ (∀ F, ∃ k : ℤ, β F = k) ∧ (∀ F, β F ≠ 0 → latticeFace ρ F ⊆ cthickening (Real.sqrt ((m + 1 : ℕ) : ℝ) * ρ) X.support) ∧ (∀ F, ENNReal.ofReal (|β F| * ρ ^ (m + 1)) ≤ 2 * X.mass) ∧ CurrentOn.IsIntegerMultiplicity S ∧ (∀ ω, X ω - Pc ω = S ω) ∧ S.mass ≤ c * ENNReal.ofReal ρ * X.boundary.mass := by
  intro m
  obtain ⟨c, hc⟩ := poincare_sum m
  refine ⟨c, fun X hX hXm hXb ρ hρ => ?_⟩
  obtain ⟨u, hum, huZ, huint, humass, husupp, hXu⟩ :=
    exists_integer_density m X hX hXm fun M θ ξ hM hXM => by
      refine ⟨?_, Lipschitz.rectifiable_support_null (m + 1) (m + 1) univ
        X M θ ξ hM hXM⟩
      have h := mass_rectifiableCurrentIntegral (m + 1) (m + 1) univ isOpen_univ X M θ ξ hM hXM univ isOpen_univ
      rwa [inter_univ] at h
  obtain ⟨-, -, hFmeas, hFvol, hFdiam, -, hFsum, -⟩ := lattice_cubes m ρ hρ
  choose b hb1 hb2 hb3 using fun F : LatticeFaceIndex (m + 1) (m + 1) =>
    integer_median volume (latticeFace ρ F) (ρ ^ (m + 1)) u (hFmeas F)
      (pow_pos hρ _) (hFvol F) hum huZ huint.integrableOn
  have hcoef : ∀ F, ENNReal.ofReal (|(b F : ℝ)| * ρ ^ (m + 1)) ≤ 2 * X.mass := fun F =>
    (hb1 F).trans (by rw [← humass]; exact mul_le_mul_right (setLIntegral_le_lintegral _ _) 2)
  have hsum : (∑' F, ENNReal.ofReal (|(b F : ℝ)| * ρ ^ (m + 1))) < ∞ :=
    calc (∑' F, ENNReal.ofReal (|(b F : ℝ)| * ρ ^ (m + 1)))
        ≤ ∑' F, 2 * ∫⁻ x in latticeFace ρ F, ENNReal.ofReal |u x| := ENNReal.tsum_le_tsum hb1
      _ = 2 * X.mass := by
        rw [ENNReal.tsum_mul_left, ← hFsum fun x => ENNReal.ofReal |u x|, humass]
      _ < ∞ := ENNReal.mul_lt_top ENNReal.ofNat_ne_top.lt_top hXm
  obtain ⟨Pc, v, hPc, hPcim, hvint, hvF, hPcv⟩ :=
    lattice_chain m ρ hρ (fun F => (b F : ℝ)) (fun F => ⟨b F, rfl⟩) hsum
  obtain ⟨S, hS, hSmass⟩ := sub_mass m X Pc u v huint hvint hXu hPcv
  have hSim : CurrentOn.IsIntegerMultiplicity S :=
    CurrentOn.IsIntegerMultiplicity.int_linear_comb (m + 1) (m + 1) X Pc S 1 (-1) hX hPcim fun ω => by
      rw [← hS ω]; push_cast; ring
  refine ⟨fun F => (b F : ℝ), Pc, S, hPc, fun F => ⟨b F, rfl⟩, fun F hF => ?_, hcoef, hSim, hS, ?_⟩
  · obtain ⟨p, hpF, hpX⟩ : (latticeFace ρ F ∩ X.support).Nonempty := by
      by_contra hne
      refine hb2 F (Int.cast_ne_zero.1 hF) (measure_mono_null (fun x hx => ?_) (ae_iff.1 husupp))
      exact fun h => hx.2 (h fun hxX => hne ⟨x, hx.1, hxX⟩)
    exact fun x hx => mem_cthickening_of_dist_le x p _ _ hpX (hFdiam F x hx p hpF)
  · calc S.mass ≤ ∫⁻ x, ENNReal.ofReal |u x - v x| := hSmass
      _ = ∑' F, ∫⁻ x in latticeFace ρ F, ENNReal.ofReal |u x - v x| := hFsum _
      _ = ∑' F, ∫⁻ x in latticeFace ρ F, ENNReal.ofReal |u x - b F| := by
        refine tsum_congr fun F => lintegral_congr_ae ?_
        filter_upwards [hvF F] with x hx
        rw [hx]
      _ ≤ ∑' F, ENNReal.ofReal (ρ ^ (m + 1))⁻¹ *
          ∫⁻ x in latticeFace ρ F, ∫⁻ y in latticeFace ρ F, ENNReal.ofReal |u x - u y| :=
        ENNReal.tsum_le_tsum hb3
      _ ≤ c * ENNReal.ofReal ρ * X.boundary.mass :=
        hc ρ hρ u _ hum (translation_estimate m X u huint hXu)

end DifferentialGeometry.Analysis.GeometricMeasure.Deformation
