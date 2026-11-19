/-
Copyright (c) 2026 Zhengyang Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhengyang Zhang
-/
module
public import DifferentialGeometry.Analysis.GeometricMeasure.Monotonicity.Formula
public import DifferentialGeometry.Analysis.GeometricMeasure.Varifold.Density
public import DifferentialGeometry.Analysis.GeometricMeasure.Varifold.RadonConvergence
@[expose] public section

open Set Filter MeasureTheory Metric

open scoped Topology ENNReal CompactlySupported Pointwise

noncomputable section

variable {N n : ℕ} {U : Set (EuclideanSpace ℝ (Fin N))}


namespace DifferentialGeometry.Analysis.Integration.Measure

open DifferentialGeometry.Analysis.GeometricMeasure (isRelCompactOpenIn)

theorem exists_thickening_isRelCompactOpenIn :
    ∀ (N : ℕ) (U W : Set (EuclideanSpace ℝ (Fin N))), IsOpen U → isRelCompactOpenIn W U →
      ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ isRelCompactOpenIn (thickening ρ₀ W) U := by
  intro N U W hU hW
  obtain ⟨-, hWc, hWU⟩ := hW
  obtain ⟨δ, hδ, hδU⟩ := hWc.exists_cthickening_subset_open hU hWU
  have hcl : closure (thickening δ W) ⊆ cthickening δ (closure W) := by
    rw [cthickening_closure]
    exact closure_thickening_subset_cthickening δ W
  exact ⟨δ, hδ, isOpen_thickening, hWc.cthickening.of_isClosed_subset isClosed_closure hcl,
    hcl.trans hδU⟩

theorem ae_of_forall_relCompactOpen_null_exceptional :
    ∀ (N : ℕ) (U : Set (EuclideanSpace ℝ (Fin N))) (μ : Measure (EuclideanSpace ℝ (Fin N))) (P : EuclideanSpace ℝ (Fin N) → Prop),
      IsOpen U → μ Uᶜ = 0 →
      (∀ W : Set (EuclideanSpace ℝ (Fin N)), isRelCompactOpenIn W U →
        ∃ E : Set (EuclideanSpace ℝ (Fin N)), μ E = 0 ∧ ∀ x ∈ W, x ∉ E → P x) →
      ∀ᵐ x ∂μ, P x := by
  intro N U μ P hU hUc hP
  have hr : ∀ x : U, ∃ r : ℝ, 0 < r ∧ closedBall (x : EuclideanSpace ℝ (Fin N)) r ⊆ U := by
    intro x
    obtain ⟨ε, hε, hεU⟩ := Metric.isOpen_iff.1 hU x x.2
    exact ⟨ε / 2, half_pos hε, (closedBall_subset_ball (half_lt_self hε)).trans hεU⟩
  choose r hr0 hrU using hr
  
  have hW : ∀ x : U, isRelCompactOpenIn (ball (x : EuclideanSpace ℝ (Fin N)) (r x)) U := fun x ↦
    ⟨isOpen_ball, (isCompact_closedBall _ _).of_isClosed_subset isClosed_closure
      closure_ball_subset_closedBall, closure_ball_subset_closedBall.trans (hrU x)⟩
  obtain ⟨T, hTc, hTU⟩ := TopologicalSpace.isOpen_iUnion_countable
    (fun x : U ↦ ball (x : EuclideanSpace ℝ (Fin N)) (r x)) fun _ ↦ isOpen_ball
  choose E hE0 hEP using fun x : U ↦ hP _ (hW x)
  rw [ae_iff]
  refine measure_mono_null (t := Uᶜ ∪ ⋃ x ∈ T, E x) ?_
    (measure_union_null hUc ((measure_biUnion_null_iff hTc).2 fun x _ ↦ hE0 x))
  intro y hy
  by_cases hyU : y ∈ U
  · have hyT : y ∈ ⋃ x ∈ T, ball (x : EuclideanSpace ℝ (Fin N)) (r x) := by
      rw [hTU]
      exact mem_iUnion.2 ⟨⟨y, hyU⟩, mem_ball_self (hr0 _)⟩
    obtain ⟨x, hxT, hyx⟩ := mem_iUnion₂.1 hyT
    refine Or.inr (mem_iUnion₂.2 ⟨x, hxT, ?_⟩)
    by_contra hyE
    exact hy (hEP x y hyx hyE)
  · exact Or.inl hyU

theorem measure_bad_interior_exceptional_eq_zero :
    ∀ (N : ℕ) (μ : Measure (EuclideanSpace ℝ (Fin N))) (μs : ℕ → Measure (EuclideanSpace ℝ (Fin N))) (W : Set (EuclideanSpace ℝ (Fin N))) (Bad : ℕ → ℕ → Set (EuclideanSpace ℝ (Fin N))) (C : ℕ) (a b : ℕ → ℝ≥0∞), (∀ O : Set (EuclideanSpace ℝ (Fin N)), IsOpen O → O ⊆ W → μ O ≤ liminf (fun q ↦ μs q O) atTop) → (∀ q k, Bad q k ⊆ W) → liminf a atTop ≠ ∞ → Tendsto b atTop (𝓝 0) → (∀ q k : ℕ, 1 ≤ k → μs q (Bad q k) ≤ (C : ℝ≥0∞) * (k : ℝ≥0∞)⁻¹ * a q + b q) → μ (⋂ k : ℕ, ⋂ (_ : 1 ≤ k), ⋃ i : ℕ, interior (⋂ ℓ : ℕ, ⋂ (_ : i ≤ ℓ), Bad ℓ k)) = 0 := by
  intro N μ μs W Bad C a b hP1 hW hL hb hbad
  have hO_sub : ∀ i k ℓ, i ≤ ℓ → interior (⋂ ℓ' : ℕ, ⋂ (_ : i ≤ ℓ'), Bad ℓ' k) ⊆ Bad ℓ k :=
    fun i k ℓ hℓ ↦ interior_subset.trans (iInter₂_subset ℓ hℓ)
  have hO_mono : ∀ k, Monotone fun i ↦ interior (⋂ ℓ : ℕ, ⋂ (_ : i ≤ ℓ), Bad ℓ k) :=
    fun k i i' hii' ↦ interior_mono (subset_iInter₂ fun ℓ hℓ ↦ iInter₂_subset ℓ (hii'.trans hℓ))
  
  have hstep2 : ∀ i k, 1 ≤ k →
      μ (interior (⋂ ℓ : ℕ, ⋂ (_ : i ≤ ℓ), Bad ℓ k)) ≤
        (C : ℝ≥0∞) * (k : ℝ≥0∞)⁻¹ * liminf a atTop := by
    intro i k hk
    have hc : (C : ℝ≥0∞) * (k : ℝ≥0∞)⁻¹ ≠ ∞ :=
      ENNReal.mul_ne_top (ENNReal.natCast_ne_top C)
        (ENNReal.inv_ne_top.2 (Nat.cast_ne_zero.2 (by omega)))
    calc μ (interior (⋂ ℓ : ℕ, ⋂ (_ : i ≤ ℓ), Bad ℓ k))
        ≤ liminf (fun q ↦ μs q (interior (⋂ ℓ : ℕ, ⋂ (_ : i ≤ ℓ), Bad ℓ k))) atTop :=
          hP1 _ isOpen_interior ((hO_sub i k i le_rfl).trans (hW i k))
      _ ≤ liminf (fun q ↦ (C : ℝ≥0∞) * (k : ℝ≥0∞)⁻¹ * a q + b q) atTop :=
          liminf_le_liminf <| (eventually_ge_atTop i).mono fun q hq ↦
            (measure_mono (hO_sub i k q hq)).trans (hbad q k hk)
      _ = liminf (fun q ↦ (C : ℝ≥0∞) * (k : ℝ≥0∞)⁻¹ * a q) atTop :=
          ENNReal.liminf_add_of_right_tendsto_zero hb _
      _ = (C : ℝ≥0∞) * (k : ℝ≥0∞)⁻¹ * liminf a atTop := ENNReal.liminf_const_mul_of_ne_top hc
  
  have hstep3 : ∀ k : ℕ, 1 ≤ k →
      μ (⋂ k : ℕ, ⋂ (_ : 1 ≤ k), ⋃ i : ℕ, interior (⋂ ℓ : ℕ, ⋂ (_ : i ≤ ℓ), Bad ℓ k)) ≤
        (C : ℝ≥0∞) * (k : ℝ≥0∞)⁻¹ * liminf a atTop := fun k hk ↦
    calc _ ≤ μ (⋃ i : ℕ, interior (⋂ ℓ : ℕ, ⋂ (_ : i ≤ ℓ), Bad ℓ k)) :=
          measure_mono (iInter₂_subset k hk)
      _ = ⨆ i, μ (interior (⋂ ℓ : ℕ, ⋂ (_ : i ≤ ℓ), Bad ℓ k)) := (hO_mono k).measure_iUnion
      _ ≤ _ := iSup_le fun i ↦ hstep2 i k hk
  have hstep4 : Tendsto (fun k : ℕ ↦ (C : ℝ≥0∞) * (k : ℝ≥0∞)⁻¹ * liminf a atTop) atTop (𝓝 0) := by
    have h := ENNReal.Tendsto.mul_const (ENNReal.Tendsto.const_mul ENNReal.tendsto_inv_nat_nhds_zero
      (Or.inr (ENNReal.natCast_ne_top C))) (Or.inr hL)
    rwa [mul_zero, zero_mul] at h
  exact nonpos_iff_eq_zero.1 (ge_of_tendsto hstep4 ((eventually_ge_atTop 1).mono hstep3))

theorem exists_nearby_points_off_bad_sets :
    ∀ (N : ℕ) (W : Set (EuclideanSpace ℝ (Fin N))) (Bad : ℕ → Set (EuclideanSpace ℝ (Fin N))) (x : EuclideanSpace ℝ (Fin N)), IsOpen W → x ∈ W → (∀ i : ℕ, x ∉ interior (⋂ ℓ : ℕ, ⋂ (_ : i ≤ ℓ), Bad ℓ)) → ∃ (q : ℕ → ℕ) (y : ℕ → EuclideanSpace ℝ (Fin N)), Tendsto q atTop atTop ∧ Tendsto y atTop (𝓝 x) ∧ ∀ i, y i ∈ W ∧ y i ∉ Bad (q i) := by
  intro N W Bad x hW hxW hx
  
  have key : ∀ i : ℕ, ∃ ℓ : ℕ, ∃ z : EuclideanSpace ℝ (Fin N),
      i ≤ ℓ ∧ z ∈ W ∧ dist z x < 1 / ((i : ℝ) + 1) ∧ z ∉ Bad ℓ := by
    intro i
    by_contra hcon
    push Not at hcon
    apply hx i
    have hsub : W ∩ ball x (1 / ((i : ℝ) + 1)) ⊆ ⋂ ℓ : ℕ, ⋂ (_ : i ≤ ℓ), Bad ℓ := by
      intro z hz
      simp only [mem_iInter]
      intro ℓ hℓ
      exact hcon ℓ z hℓ hz.1 (mem_ball.1 hz.2)
    exact interior_maximal hsub (hW.inter isOpen_ball) ⟨hxW, mem_ball_self (by positivity)⟩
  choose q y hq hyW hyx hyBad using key
  refine ⟨q, y, ?_, ?_, fun i ↦ ⟨hyW i, hyBad i⟩⟩
  · exact tendsto_atTop_mono hq tendsto_id
  · rw [tendsto_iff_dist_tendsto_zero]
    exact squeeze_zero (fun i ↦ dist_nonneg) (fun i ↦ (hyx i).le)
      tendsto_one_div_add_atTop_nhds_zero_nat

theorem exists_urysohn_integral_sandwich :
    ∀ (N : ℕ) (K O : Set (EuclideanSpace ℝ (Fin N))), IsCompact K → IsOpen O → K ⊆ O → ∃ g : EuclideanSpace ℝ (Fin N) → ℝ, Continuous g ∧ HasCompactSupport g ∧ tsupport g ⊆ O ∧ ∀ ν : Measure (EuclideanSpace ℝ (Fin N)), (∀ L : Set (EuclideanSpace ℝ (Fin N)), IsCompact L → L ⊆ O → ν L ≠ ∞) → ν K ≤ ENNReal.ofReal (∫ x, g x ∂ν) ∧ ENNReal.ofReal (∫ x, g x ∂ν) ≤ ν O := by
  intro N K O hK hO hKO
  obtain ⟨L, hL, hKL, hLO⟩ := exists_compact_between hK hO hKO
  obtain ⟨g, hg1, hg0, hgc, hg01⟩ :=
    exists_continuous_one_zero_of_isCompact hK isOpen_interior.isClosed_compl
      (disjoint_compl_right_iff_subset.mpr hKL)
  have hgL : tsupport g ⊆ L := by
    refine closure_minimal (fun x hx ↦ ?_) hL.isClosed
    by_contra hxL
    exact hx (hg0 fun hx' ↦ hxL (interior_subset hx'))
  refine ⟨g, g.continuous, hgc, hgL.trans hLO, fun ν hν ↦ ?_⟩
  have hint : Integrable g ν := by
    rw [← integrableOn_iff_integrable_of_support_subset ((subset_tsupport g).trans hgL)]
    refine Measure.integrableOn_of_bounded (M := 1) (hν L hL hLO)
      g.continuous.aestronglyMeasurable (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨by linarith [(hg01 x).1], (hg01 x).2⟩
  rw [ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun x ↦ (hg01 x).1)]
  constructor
  · rw [← lintegral_indicator_one hK.isClosed.measurableSet]
    refine lintegral_mono fun x ↦ ?_
    by_cases hx : x ∈ K
    · simp [hx, hg1 hx]
    · simp [hx]
  · rw [← lintegral_indicator_one hO.measurableSet]
    refine lintegral_mono fun x ↦ ?_
    by_cases hx : x ∈ O
    · simpa [hx] using (hg01 x).2
    · simp [hx, image_eq_zero_of_notMem_tsupport fun h ↦ hx (hLO (hgL h))]

theorem measure_open_le_liminf_of_tendsto_integral :
    ∀ (N : ℕ) (U : Set (EuclideanSpace ℝ (Fin N))) (μs : ℕ → Measure (EuclideanSpace ℝ (Fin N))) (μ : Measure (EuclideanSpace ℝ (Fin N))), (∀ (i : ℕ) (K : Set (EuclideanSpace ℝ (Fin N))), IsCompact K → K ⊆ U → μs i K ≠ ∞) → (∀ K : Set (EuclideanSpace ℝ (Fin N)), IsCompact K → K ⊆ U → μ K ≠ ∞) → (∀ g : EuclideanSpace ℝ (Fin N) → ℝ, Continuous g → HasCompactSupport g → tsupport g ⊆ U → Tendsto (fun i ↦ ∫ x, g x ∂(μs i)) atTop (𝓝 (∫ x, g x ∂μ))) → ∀ O : Set (EuclideanSpace ℝ (Fin N)), IsOpen O → O ⊆ U → μ O ≤ liminf (fun i ↦ μs i O) atTop := by
  intro N U μs μ hμs hμ hlim O hO hOU
  obtain ⟨F, hFc, hFO, hFU, hFm⟩ := hO.exists_iUnion_isClosed
  let K : ℕ → Set (EuclideanSpace ℝ (Fin N)) := fun m ↦ F m ∩ closedBall 0 m
  have hKc : ∀ m, IsCompact (K m) := fun m ↦ (isCompact_closedBall 0 m).inter_left (hFc m)
  have hKO : ∀ m, K m ⊆ O := fun m ↦ inter_subset_left.trans (hFO m)
  have hKm : Monotone K := fun a b hab ↦
    inter_subset_inter (hFm hab) (closedBall_subset_closedBall (Nat.cast_le.mpr hab))
  have hKU : ⋃ m, K m = O := by
    refine Subset.antisymm (iUnion_subset hKO) fun x hx ↦ ?_
    rw [← hFU] at hx
    obtain ⟨a, ha⟩ := mem_iUnion.mp hx
    obtain ⟨b, hb⟩ := exists_nat_ge ‖x‖
    refine mem_iUnion.mpr ⟨max a b, hFm (le_max_left a b) ha, ?_⟩
    rw [mem_closedBall, dist_zero_right]
    exact hb.trans (Nat.cast_le.mpr (le_max_right a b))
  have hμO : μ O = ⨆ m, μ (K m) := by
    rw [← hKU]
    exact hKm.measure_iUnion
  rw [hμO]
  refine iSup_le fun m ↦ ?_
  obtain ⟨g, hgc, hgs, hgO, hg⟩ :=
    exists_urysohn_integral_sandwich N (K m) O (hKc m) hO (hKO m)
  have ht : Tendsto (fun i ↦ ENNReal.ofReal (∫ x, g x ∂(μs i))) atTop
      (𝓝 (ENNReal.ofReal (∫ x, g x ∂μ))) :=
    ENNReal.tendsto_ofReal (hlim g hgc hgs (hgO.trans hOU))
  calc μ (K m) ≤ ENNReal.ofReal (∫ x, g x ∂μ) :=
        (hg μ fun L hL hLO ↦ hμ L hL (hLO.trans hOU)).1
    _ = liminf (fun i ↦ ENNReal.ofReal (∫ x, g x ∂(μs i))) atTop := ht.liminf_eq.symm
    _ ≤ liminf (fun i ↦ μs i O) atTop := liminf_le_liminf (Eventually.of_forall fun i ↦
        (hg (μs i) fun L hL hLO ↦ hμs i L hL (hLO.trans hOU)).2)

theorem limsup_measure_compact_le_of_tendsto_integral :
    ∀ (N : ℕ) (U : Set (EuclideanSpace ℝ (Fin N))) (μs : ℕ → Measure (EuclideanSpace ℝ (Fin N))) (μ : Measure (EuclideanSpace ℝ (Fin N))), IsOpen U → (∀ (i : ℕ) (K : Set (EuclideanSpace ℝ (Fin N))), IsCompact K → K ⊆ U → μs i K ≠ ∞) → (∀ K : Set (EuclideanSpace ℝ (Fin N)), IsCompact K → K ⊆ U → μ K ≠ ∞) → (∀ g : EuclideanSpace ℝ (Fin N) → ℝ, Continuous g → HasCompactSupport g → tsupport g ⊆ U → Tendsto (fun i ↦ ∫ x, g x ∂(μs i)) atTop (𝓝 (∫ x, g x ∂μ))) → ∀ K : Set (EuclideanSpace ℝ (Fin N)), IsCompact K → K ⊆ U → limsup (fun i ↦ μs i K) atTop ≤ μ K := by
  intro N U μs μ hU hμs hμ hconv K hK hKU
  obtain ⟨δ, hδ, hδU⟩ := hK.exists_cthickening_subset_open hU hKU
  set r : ℕ → ℝ := fun m ↦ δ / (m + 1)
  have hr_pos : ∀ m, 0 < r m := fun m ↦ div_pos hδ (Nat.cast_add_one_pos m)
  have hr_le : ∀ m, r m ≤ δ := fun m ↦
    div_le_self hδ.le (le_add_of_nonneg_left (Nat.cast_nonneg m))
  have hr_anti : Antitone r := fun m m' hmm' ↦
    div_le_div_of_nonneg_left hδ.le (Nat.cast_add_one_pos m) (by gcongr)
  set O : ℕ → Set (EuclideanSpace ℝ (Fin N)) := fun m ↦ thickening (r m) K
  have hO_open : ∀ m, IsOpen (O m) := fun m ↦ isOpen_thickening
  have hKO : ∀ m, K ⊆ O m := fun m ↦ self_subset_thickening (hr_pos m) K
  have hOU : ∀ m, O m ⊆ U := fun m ↦
    (thickening_subset_cthickening_of_le (hr_le m) K).trans hδU
  have hO_anti : Antitone O := fun m m' h ↦ thickening_mono (hr_anti h) K
  have hO_inter : ⋂ m, O m = K := by
    refine Subset.antisymm (fun x hx ↦ ?_) (subset_iInter hKO)
    rw [mem_iInter] at hx
    have hxcl : x ∈ closure K := by
      rw [closure_eq_iInter_thickening]
      simp only [mem_iInter]
      intro ε hε
      obtain ⟨m, hm⟩ := exists_nat_gt (δ / ε)
      have hrε : r m < ε := by
        rw [div_lt_iff₀ hε] at hm
        change δ / (m + 1) < ε
        rw [div_lt_iff₀ (Nat.cast_add_one_pos m)]
        nlinarith
      exact thickening_mono hrε.le K (hx m)
    rwa [hK.isClosed.closure_eq] at hxcl
  have hO0 : μ (O 0) ≠ ∞ :=
    ne_top_of_le_ne_top (hμ _ hK.cthickening hδU)
      (measure_mono (thickening_subset_cthickening_of_le (hr_le 0) K))
  have htend : Tendsto (fun m ↦ μ (O m)) atTop (𝓝 (μ K)) := by
    have h := tendsto_measure_iInter_atTop (μ := μ)
      (fun m ↦ (hO_open m).measurableSet.nullMeasurableSet) hO_anti ⟨0, hO0⟩
    rwa [hO_inter] at h
  have key : ∀ m, limsup (fun i ↦ μs i K) atTop ≤ μ (O m) := by
    intro m
    obtain ⟨g, hgc, hgcs, hgO, hg⟩ :=
      exists_urysohn_integral_sandwich N K (O m) hK (hO_open m) (hKO m)
    have hfin : ∀ ν : Measure (EuclideanSpace ℝ (Fin N)), (∀ L, IsCompact L → L ⊆ U → ν L ≠ ∞) →
        ∀ L, IsCompact L → L ⊆ O m → ν L ≠ ∞ :=
      fun ν hν L hL hLO ↦ hν L hL (hLO.trans (hOU m))
    have hlim := ENNReal.tendsto_ofReal (hconv g hgc hgcs (hgO.trans (hOU m)))
    calc limsup (fun i ↦ μs i K) atTop
        ≤ limsup (fun i ↦ ENNReal.ofReal (∫ x, g x ∂(μs i))) atTop :=
          limsup_le_limsup (Eventually.of_forall fun i ↦ (hg (μs i) (hfin _ (hμs i))).1)
      _ = ENNReal.ofReal (∫ x, g x ∂μ) := hlim.limsup_eq
      _ ≤ μ (O m) := (hg μ (hfin μ hμ)).2
  exact ge_of_tendsto' htend key

theorem besicovitch_ratio_cover_estimate :
    ∀ N : ℕ, ∃ C : ℕ, ∀ (μ ν : Measure (EuclideanSpace ℝ (Fin N))) (A : Set (EuclideanSpace ℝ (Fin N))) (ρ₀ : ℝ)
      (t : ℝ≥0∞), (∀ x ∈ A, ∃ σ : ℝ, 0 < σ ∧ σ < ρ₀ ∧
        μ (closedBall x σ) ≤ t * ν (closedBall x σ)) →
      μ A ≤ (C : ℝ≥0∞) * t * ν (thickening ρ₀ A) := by
  intro N
  obtain ⟨C, τ, hτ, hC⟩ := HasBesicovitchCovering.no_satelliteConfig (α := EuclideanSpace ℝ (Fin N))
  refine ⟨C, fun μ ν A ρ₀ t h ↦ ?_⟩
  choose σ hσ0 hσρ hσ using h
  obtain ⟨s, hdisj, hcov⟩ := Besicovitch.exist_disjoint_covering_families hτ hC
    { c := ((↑) : A → EuclideanSpace ℝ (Fin N)), r := fun x ↦ σ x x.2, rpos := fun x ↦ hσ0 x x.2,
      r_bound := ρ₀, r_le := fun x ↦ (hσρ x x.2).le }
  set B : A → Set (EuclideanSpace ℝ (Fin N)) := fun x ↦ closedBall (x : EuclideanSpace ℝ (Fin N)) (σ x x.2)
  have hdisj' : ∀ i, (s i).PairwiseDisjoint B := hdisj
  have hcov' : A ⊆ ⋃ i, ⋃ x ∈ s i, B x := fun y hy ↦ by
    have hy' := hcov ⟨⟨y, hy⟩, rfl⟩
    simp only [mem_iUnion] at hy' ⊢
    obtain ⟨i, x, hx, hyx⟩ := hy'
    exact ⟨i, x, hx, ball_subset_closedBall hyx⟩
  have hcount : ∀ i, (s i).Countable := fun i ↦
    (hdisj' i).countable_of_nonempty_interior fun x _ ↦
      ⟨x, ball_subset_interior_closedBall (mem_ball_self (hσ0 x x.2))⟩
  have hsub : ∀ x : A, B x ⊆ thickening ρ₀ A := fun x ↦
    (closedBall_subset_ball (hσρ x x.2)).trans (ball_subset_thickening x.2 ρ₀)
  calc μ A ≤ μ (⋃ i, ⋃ x ∈ s i, B x) := measure_mono hcov'
    _ ≤ ∑ i, μ (⋃ x ∈ s i, B x) := measure_iUnion_fintype_le μ _
    _ ≤ ∑ i, ∑' x : s i, μ (B x) :=
        Finset.sum_le_sum fun i _ ↦ measure_biUnion_le μ (hcount i) B
    _ ≤ ∑ i, ∑' x : s i, t * ν (B x) :=
        Finset.sum_le_sum fun i _ ↦ ENNReal.tsum_le_tsum fun x ↦ hσ _ x.1.2
    _ = ∑ i, t * ν (⋃ x ∈ s i, B x) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [ENNReal.tsum_mul_left,
          measure_biUnion (hcount i) (hdisj' i) fun x _ ↦ measurableSet_closedBall]
    _ ≤ ∑ _i : Fin C, t * ν (thickening ρ₀ A) :=
        Finset.sum_le_sum fun i _ ↦
          mul_le_mul_right (measure_mono (iUnion₂_subset fun x _ ↦ hsub x)) t
    _ = (C : ℝ≥0∞) * t * ν (thickening ρ₀ A) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]

end DifferentialGeometry.Analysis.Integration.Measure

namespace DifferentialGeometry.Analysis.GeometricMeasure

open DifferentialGeometry.Analysis.Integration.Measure
open DifferentialGeometry.Analysis.GeometricMeasure.Varifold
open DifferentialGeometry.Analysis.GeometricMeasure.Monotonicity

namespace Varifold

theorem varifold_weight_integral_tendsto_of_radonConverges :
    ∀ (N n : ℕ) (U : Set (EuclideanSpace ℝ (Fin N))) (Vi : ℕ → Varifold n U) (V : Varifold n U), radonConverges Vi V → ∀ g : EuclideanSpace ℝ (Fin N) → ℝ, Continuous g → HasCompactSupport g → tsupport g ⊆ U → Tendsto (fun i ↦ ∫ x, g x ∂(Vi i).weight) atTop (𝓝 (∫ x, g x ∂V.weight)) := by
  intro N n U Vi V hconv g hg hgc hgU
  let Ω := U ×ˢ (univ : Set (Grassmannian n (EuclideanSpace ℝ (Fin N))))
  let F : C_c(Ω, ℝ) :=
    { toFun := fun z ↦ g z.1.1
      continuous_toFun := hg.comp (continuous_fst.comp continuous_subtype_val)
      hasCompactSupport' := by
        have hK : IsCompact ((Subtype.val : Ω → EuclideanSpace ℝ (Fin N) × Grassmannian n (EuclideanSpace ℝ (Fin N))) ⁻¹'
            (tsupport g ×ˢ (univ : Set (Grassmannian n (EuclideanSpace ℝ (Fin N)))))) :=
          Topology.IsInducing.subtypeVal.isCompact_preimage' (hgc.isCompact.prod isCompact_univ)
            (by
              intro z hz
              exact ⟨⟨z, hgU hz.1, mem_univ _⟩, rfl⟩)
        refine HasCompactSupport.intro hK fun z hz ↦ ?_
        exact image_eq_zero_of_notMem_tsupport fun h ↦ hz ⟨h, mem_univ _⟩ }
  have hdom : ∀ X : Varifold n U, ∫ z, F z ∂X.domainMeasure = ∫ x, g x ∂X.weight := by
    intro X
    rw [Varifold.weight, integral_map measurable_fst.aemeasurable hg.aestronglyMeasurable,
      ← X.map_domainMeasure, (MeasurableEmbedding.subtype_coe
        (X.isOpen_domain.measurableSet.prod MeasurableSet.univ)).integral_map]
    rfl
  simpa only [hdom] using hconv F

theorem weight_portmanteau_of_radonConverges :
    ∀ (N n : ℕ) (U : Set (EuclideanSpace ℝ (Fin N))) (Vi : ℕ → Varifold n U) (V : Varifold n U), radonConverges Vi V → (∀ O : Set (EuclideanSpace ℝ (Fin N)), IsOpen O → O ⊆ U → V.weight O ≤ liminf (fun i ↦ (Vi i).weight O) atTop) ∧ ∀ K : Set (EuclideanSpace ℝ (Fin N)), IsCompact K → K ⊆ U → limsup (fun i ↦ (Vi i).weight K) atTop ≤ V.weight K := by
  intro N n U Vi V hconv
  have hlim := varifold_weight_integral_tendsto_of_radonConverges N n U Vi V hconv
  have hfin : ∀ (X : Varifold n U) (K : Set (EuclideanSpace ℝ (Fin N))), IsCompact K → K ⊆ U →
      X.weight K ≠ ∞ := fun X ↦ X.weight_finite_on_compact
  
  exact ⟨measure_open_le_liminf_of_tendsto_integral N U (fun i ↦ (Vi i).weight)
      V.weight (fun i ↦ hfin (Vi i)) (hfin V) hlim,
    limsup_measure_compact_le_of_tendsto_integral N U (fun i ↦ (Vi i).weight)
      V.weight V.isOpen_domain (fun i ↦ hfin (Vi i)) (hfin V) hlim⟩

end Varifold

namespace Density

theorem variationMeasure_le_liminf_of_radonConverges :
    ∀ (N n : ℕ) (U : Set (EuclideanSpace ℝ (Fin N))) (Vi : ℕ → Varifold n U) (V : Varifold n U),
      radonConverges Vi V → (hi : ∀ i, (Vi i).hasLocallyBoundedFirstVariation) →
      (hbound : ∀ W, isRelCompactOpenIn W U →
        liminf (fun i ↦ (Vi i).totalVariationMeasure (hi i) W) atTop ≠ ∞) →
      V.hasLocallyBoundedFirstVariation ∧
        ∀ (hV : V.hasLocallyBoundedFirstVariation) (W : Set (EuclideanSpace ℝ (Fin N))),
          isRelCompactOpenIn W U →
            V.totalVariationMeasure hV W ≤
              liminf (fun i ↦ (Vi i).totalVariationMeasure (hi i) W) atTop := by
  intro N n U Vi V h hi hbound
  have hnorm : ∀ X : Varifold n U, (hX : X.hasLocallyBoundedFirstVariation) →
      ∀ W, isRelCompactOpenIn W U → X.totalVariationMeasure hX W = X.firstVariationNormOn W := by
    intro X hX W hW
    exact X.totalVariationMeasure_eq_norm hX W hW.1 hW.2
  have hlim : ∀ W, isRelCompactOpenIn W U →
      liminf (fun i ↦ (Vi i).totalVariationMeasure (hi i) W) atTop =
        liminf (fun i ↦ (Vi i).firstVariationNormOn W) atTop := fun W hW ↦
    congrArg (liminf · atTop) (funext fun i ↦ hnorm (Vi i) (hi i) W hW)
  have hV : V.hasLocallyBoundedFirstVariation :=
    h.hasLocallyBoundedFirstVariation fun W hW hWU ↦ by
      rw [← hlim W ⟨hW, hWU⟩]
      exact hbound W ⟨hW, hWU⟩
  refine ⟨hV, fun hV' W hW ↦ ?_⟩
  rw [hnorm V hV' W hW, hlim W hW]
  exact h.firstVariationNormOn_le_liminf W

private theorem weight_closedBall_lower_bound_of_density_ge_one :
    (∀ (N n : ℕ) (U : Set (EuclideanSpace ℝ (Fin N)))
      (V : Varifold n U) (x : EuclideanSpace ℝ (Fin N)) (ρ₀ Λ : ℝ)
      (hV : V.hasLocallyBoundedFirstVariation),
      0 < ρ₀ → ball x ρ₀ ⊆ U → 0 ≤ Λ →
      (∀ ρ : ℝ, 0 < ρ → ρ < ρ₀ → V.totalVariationMeasure hV (closedBall x ρ) ≤
        ENNReal.ofReal Λ * V.weight (closedBall x ρ)) →
      MonotoneOn (fun ρ : ℝ ↦ ENNReal.ofReal (Real.exp (Λ * ρ)) *
          V.weight (closedBall x ρ) / ENNReal.ofReal ρ ^ n) (Ioo 0 ρ₀) ∧
      ∃ θ : ℝ≥0∞,
        MeasureTheory.HasDimensionalDensityAt V.weight.toOuterMeasure (n : ℝ)
          (Nat.cast_nonneg n) Set.univ x θ ∧ θ ≠ ∞ ∧
        ∀ σ ρ : ℝ, 0 < σ → σ ≤ ρ → ρ < ρ₀ →
          θ ≤ ENNReal.ofReal (Real.exp (Λ * σ)) *
            MeasureTheory.dimensionalDensityQuotient V.weight.toOuterMeasure (n : ℝ)
              (Nat.cast_nonneg n) Set.univ x σ ∧
          ENNReal.ofReal (Real.exp (Λ * σ)) *
              MeasureTheory.dimensionalDensityQuotient V.weight.toOuterMeasure (n : ℝ)
                (Nat.cast_nonneg n) Set.univ x σ +
            (MeasureTheory.realUnitBallVolume (n : ℝ) (Nat.cast_nonneg n))⁻¹ *
              normalDefect V x (closedBall x ρ \ closedBall x σ) ≤
          ENNReal.ofReal (Real.exp (Λ * ρ)) *
            MeasureTheory.dimensionalDensityQuotient V.weight.toOuterMeasure (n : ℝ)
              (Nat.cast_nonneg n) Set.univ x ρ) → ∀ (N n : ℕ) (U : Set (EuclideanSpace ℝ (Fin N))) (V : Varifold n U)
      (x : EuclideanSpace ℝ (Fin N)) (ρ₀ Λ : ℝ) (θ : ℝ≥0∞), (hV : V.hasLocallyBoundedFirstVariation) → 0 < ρ₀ →
      ball x ρ₀ ⊆ U → 0 ≤ Λ →
      (∀ ρ : ℝ, 0 < ρ → ρ < ρ₀ →
        V.totalVariationMeasure hV (closedBall x ρ) ≤ ENNReal.ofReal Λ * V.weight (closedBall x ρ)) →
      MeasureTheory.HasDimensionalDensityAt V.weight.toOuterMeasure (n : ℝ) (Nat.cast_nonneg n) Set.univ x θ → 1 ≤ θ → ∀ ρ : ℝ, 0 < ρ → ρ < ρ₀ →
      ENNReal.ofReal (Real.exp (-(Λ * ρ))) * MeasureTheory.realUnitBallVolume (n : ℝ) (Nat.cast_nonneg n) * ENNReal.ofReal ρ ^ n ≤
        V.weight (closedBall x ρ) := by
  intro hMF N n U V x ρ₀ Λ θ hV hρ₀ hU hΛ hδ hθ h1 ρ hρ hρρ₀
  obtain ⟨-, θ', hθ', -, hθ'le⟩ := hMF N n U V x ρ₀ Λ hV hρ₀ hU hΛ hδ
  have hθθ' : θ = θ' := tendsto_nhds_unique hθ hθ'
  have hle : 1 ≤ ENNReal.ofReal (Real.exp (Λ * ρ)) * MeasureTheory.dimensionalDensityQuotient V.weight.toOuterMeasure (n : ℝ) (Nat.cast_nonneg n) Set.univ x ρ :=
    h1.trans (hθθ' ▸ (hθ'le ρ ρ hρ le_rfl hρρ₀).1)
  have hω0 : MeasureTheory.realUnitBallVolume (n : ℝ) (Nat.cast_nonneg n) ≠ 0 := (MeasureTheory.realUnitBallVolume_pos (Nat.cast_nonneg n)).ne'
  have hωtop : MeasureTheory.realUnitBallVolume (n : ℝ) (Nat.cast_nonneg n) ≠ ∞ := ENNReal.ofReal_ne_top
  have hD0 : MeasureTheory.realUnitBallVolume (n : ℝ) (Nat.cast_nonneg n) * ENNReal.ofReal ρ ^ n ≠ 0 :=
    mul_ne_zero hω0 (pow_ne_zero _ (ENNReal.ofReal_pos.2 hρ).ne')
  have hDtop : MeasureTheory.realUnitBallVolume (n : ℝ) (Nat.cast_nonneg n) * ENNReal.ofReal ρ ^ n ≠ ∞ :=
    ENNReal.mul_ne_top hωtop (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
  have hexp : ENNReal.ofReal (Real.exp (-(Λ * ρ))) * ENNReal.ofReal (Real.exp (Λ * ρ)) = 1 := by
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, neg_add_cancel, Real.exp_zero,
      ENNReal.ofReal_one]
  calc ENNReal.ofReal (Real.exp (-(Λ * ρ))) * MeasureTheory.realUnitBallVolume (n : ℝ) (Nat.cast_nonneg n) * ENNReal.ofReal ρ ^ n
      = ENNReal.ofReal (Real.exp (-(Λ * ρ))) * (MeasureTheory.realUnitBallVolume (n : ℝ) (Nat.cast_nonneg n) * ENNReal.ofReal ρ ^ n) * 1 := by
        rw [mul_one, mul_assoc]
    _ ≤ ENNReal.ofReal (Real.exp (-(Λ * ρ))) * (MeasureTheory.realUnitBallVolume (n : ℝ) (Nat.cast_nonneg n) * ENNReal.ofReal ρ ^ n) *
          (ENNReal.ofReal (Real.exp (Λ * ρ)) * MeasureTheory.dimensionalDensityQuotient V.weight.toOuterMeasure (n : ℝ) (Nat.cast_nonneg n) Set.univ x ρ) := by gcongr
    _ = ENNReal.ofReal (Real.exp (-(Λ * ρ))) * ENNReal.ofReal (Real.exp (Λ * ρ)) *
          ((MeasureTheory.realUnitBallVolume (n : ℝ) (Nat.cast_nonneg n) * ENNReal.ofReal ρ ^ n) * MeasureTheory.dimensionalDensityQuotient V.weight.toOuterMeasure (n : ℝ) (Nat.cast_nonneg n) Set.univ x ρ) := by ring
    _ = V.weight (closedBall x ρ) := by
        rw [hexp, one_mul, densityQuotient_eq_inv_mul n V.weight x hρ]
        calc (MeasureTheory.realUnitBallVolume (n : ℝ) (Nat.cast_nonneg n) * ENNReal.ofReal ρ ^ n) *
              ((MeasureTheory.realUnitBallVolume (n : ℝ) (Nat.cast_nonneg n))⁻¹ *
                (V.weight (closedBall x ρ) / ENNReal.ofReal ρ ^ n))
            = ((MeasureTheory.realUnitBallVolume (n : ℝ) (Nat.cast_nonneg n)) *
                (MeasureTheory.realUnitBallVolume (n : ℝ) (Nat.cast_nonneg n))⁻¹) *
              (ENNReal.ofReal ρ ^ n * (V.weight (closedBall x ρ) / ENNReal.ofReal ρ ^ n)) := by
              ring
          _ = 1 * V.weight (closedBall x ρ) := by
              rw [ENNReal.mul_inv_cancel hω0 hωtop, one_mul,
                ENNReal.mul_div_cancel (pow_ne_zero _ (ENNReal.ofReal_pos.2 hρ).ne')
                  (ENNReal.pow_ne_top ENNReal.ofReal_ne_top), one_mul]
          _ = V.weight (closedBall x ρ) := one_mul _

theorem lower_density_ge_one_of_nearby_mass_bounds :
    ∀ (N n : ℕ) (U : Set (EuclideanSpace ℝ (Fin N))) (Vi : ℕ → Varifold n U) (V : Varifold n U)
      (x : EuclideanSpace ℝ (Fin N)) (ρ₀ Λ : ℝ) (q : ℕ → ℕ) (y : ℕ → EuclideanSpace ℝ (Fin N)),
      radonConverges Vi V → 0 < ρ₀ → ball x ρ₀ ⊆ U → Tendsto q atTop atTop →
      Tendsto y atTop (𝓝 x) →
      (∀ i, ∀ ρ : ℝ, 0 < ρ → ρ < ρ₀ →
        ENNReal.ofReal (Real.exp (-(Λ * ρ))) * MeasureTheory.realUnitBallVolume (n : ℝ) (Nat.cast_nonneg n) * ENNReal.ofReal ρ ^ n ≤
          (Vi (q i)).weight (closedBall (y i) ρ)) →
      (∀ ρ : ℝ, 0 < ρ → ρ < ρ₀ →
        ENNReal.ofReal (Real.exp (-(Λ * ρ))) * MeasureTheory.realUnitBallVolume (n : ℝ) (Nat.cast_nonneg n) * ENNReal.ofReal ρ ^ n ≤
          V.weight (closedBall x ρ)) ∧
      1 ≤ liminf (MeasureTheory.dimensionalDensityQuotient V.weight.toOuterMeasure (n : ℝ) (Nat.cast_nonneg n) Set.univ x) (𝓝[>] 0) := by
  intro N n U Vi V x ρ₀ Λ q y hV hρ₀ hU hq hy hmass
  have hω0 : MeasureTheory.realUnitBallVolume (n : ℝ) (Nat.cast_nonneg n) ≠ 0 := (MeasureTheory.realUnitBallVolume_pos (Nat.cast_nonneg n)).ne'
  have hωtop : MeasureTheory.realUnitBallVolume (n : ℝ) (Nat.cast_nonneg n) ≠ ∞ := ENNReal.ofReal_ne_top
  set F : ℝ → ℝ≥0∞ := fun r ↦
    ENNReal.ofReal (Real.exp (-(Λ * r))) * MeasureTheory.realUnitBallVolume (n : ℝ) (Nat.cast_nonneg n) * ENNReal.ofReal r ^ n
  have hE : Continuous fun r : ℝ ↦ ENNReal.ofReal (Real.exp (-(Λ * r))) :=
    ENNReal.continuous_ofReal.comp (by fun_prop)
  have hF : ∀ r : ℝ, Tendsto F (𝓝 r) (𝓝 (F r)) := fun r ↦
    ENNReal.Tendsto.mul (ENNReal.Tendsto.mul_const (hE.tendsto r) (Or.inr hωtop))
      (Or.inr (ENNReal.pow_ne_top ENNReal.ofReal_ne_top))
      (ENNReal.Tendsto.pow (ENNReal.continuous_ofReal.tendsto r))
      (Or.inr (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hωtop))
  have hmassV : ∀ ρ : ℝ, 0 < ρ → ρ < ρ₀ → F ρ ≤ V.weight (closedBall x ρ) := by
    intro ρ hρ hρρ₀
    have hP2 := (weight_portmanteau_of_radonConverges N n U Vi V hV).2
      (closedBall x ρ) (isCompact_closedBall x ρ) ((closedBall_subset_ball hρρ₀).trans hU)
    have hd : Tendsto (fun i ↦ dist (y i) x) atTop (𝓝 0) := tendsto_iff_dist_tendsto_zero.1 hy
    have hr : Tendsto (fun i ↦ ρ - dist (y i) x) atTop (𝓝 ρ) := by
      have h := (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ ρ) atTop (𝓝 ρ)).sub hd
      rwa [sub_zero] at h
    have hle : ∀ᶠ i in atTop, F (ρ - dist (y i) x) ≤ (Vi (q i)).weight (closedBall x ρ) := by
      filter_upwards [hd.eventually (eventually_lt_nhds hρ)] with i hi
      refine (hmass i _ (sub_pos.2 hi) ((sub_le_self ρ dist_nonneg).trans_lt hρρ₀)).trans
        (measure_mono fun z hz ↦ ?_)
      rw [mem_closedBall] at hz ⊢
      linarith [dist_triangle z (y i) x]
    calc F ρ = limsup (fun i ↦ F (ρ - dist (y i) x)) atTop := ((hF ρ).comp hr).limsup_eq.symm
      _ ≤ limsup (fun i ↦ (Vi (q i)).weight (closedBall x ρ)) atTop := limsup_le_limsup hle
      _ ≤ limsup (fun j ↦ (Vi j).weight (closedBall x ρ)) atTop :=
          Tendsto.limsup_comp_le_limsup (u := fun j ↦ (Vi j).weight (closedBall x ρ)) hq
      _ ≤ V.weight (closedBall x ρ) := hP2
  refine ⟨hmassV, ?_⟩
  have hev : ∀ᶠ r in 𝓝[>] (0 : ℝ),
      ENNReal.ofReal (Real.exp (-(Λ * r))) ≤ MeasureTheory.dimensionalDensityQuotient V.weight.toOuterMeasure (n : ℝ) (Nat.cast_nonneg n) Set.univ x r := by
    filter_upwards [Ioo_mem_nhdsGT hρ₀] with r hr
    rw [densityQuotient_eq_inv_mul n V.weight x hr.1, ← ENNReal.div_eq_inv_mul,
      ENNReal.le_div_iff_mul_le (Or.inl hω0) (Or.inl hωtop)]
    rw [ENNReal.le_div_iff_mul_le
      (Or.inl (pow_ne_zero _ (ENNReal.ofReal_pos.2 hr.1).ne'))
      (Or.inl (ENNReal.pow_ne_top ENNReal.ofReal_ne_top))]
    exact hmassV r hr.1 hr.2
  have hlim : Tendsto (fun r : ℝ ↦ ENNReal.ofReal (Real.exp (-(Λ * r)))) (𝓝[>] 0) (𝓝 1) := by
    have h := (hE.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    rwa [mul_zero, neg_zero, Real.exp_zero, ENNReal.ofReal_one] at h
  calc (1 : ℝ≥0∞) = liminf (fun r : ℝ ↦ ENNReal.ofReal (Real.exp (-(Λ * r)))) (𝓝[>] 0) :=
        hlim.liminf_eq.symm
    _ ≤ liminf (MeasureTheory.dimensionalDensityQuotient V.weight.toOuterMeasure (n : ℝ) (Nat.cast_nonneg n) Set.univ x) (𝓝[>] 0) := liminf_le_liminf hev

private theorem lower_density_ge_one_ae_of_radonConverges :
    (∀ (N n : ℕ) (U : Set (EuclideanSpace ℝ (Fin N)))
      (V : Varifold n U) (x : EuclideanSpace ℝ (Fin N)) (ρ₀ Λ : ℝ)
      (hV : V.hasLocallyBoundedFirstVariation),
      0 < ρ₀ → ball x ρ₀ ⊆ U → 0 ≤ Λ →
      (∀ ρ : ℝ, 0 < ρ → ρ < ρ₀ → V.totalVariationMeasure hV (closedBall x ρ) ≤
        ENNReal.ofReal Λ * V.weight (closedBall x ρ)) →
      MonotoneOn (fun ρ : ℝ ↦ ENNReal.ofReal (Real.exp (Λ * ρ)) *
          V.weight (closedBall x ρ) / ENNReal.ofReal ρ ^ n) (Ioo 0 ρ₀) ∧
      ∃ θ : ℝ≥0∞,
        MeasureTheory.HasDimensionalDensityAt V.weight.toOuterMeasure (n : ℝ)
          (Nat.cast_nonneg n) Set.univ x θ ∧ θ ≠ ∞ ∧
        ∀ σ ρ : ℝ, 0 < σ → σ ≤ ρ → ρ < ρ₀ →
          θ ≤ ENNReal.ofReal (Real.exp (Λ * σ)) *
            MeasureTheory.dimensionalDensityQuotient V.weight.toOuterMeasure (n : ℝ)
              (Nat.cast_nonneg n) Set.univ x σ ∧
          ENNReal.ofReal (Real.exp (Λ * σ)) *
              MeasureTheory.dimensionalDensityQuotient V.weight.toOuterMeasure (n : ℝ)
                (Nat.cast_nonneg n) Set.univ x σ +
            (MeasureTheory.realUnitBallVolume (n : ℝ) (Nat.cast_nonneg n))⁻¹ *
              normalDefect V x (closedBall x ρ \ closedBall x σ) ≤
          ENNReal.ofReal (Real.exp (Λ * ρ)) *
            MeasureTheory.dimensionalDensityQuotient V.weight.toOuterMeasure (n : ℝ)
              (Nat.cast_nonneg n) Set.univ x ρ) → ∀ (N n : ℕ) (U : Set (EuclideanSpace ℝ (Fin N))) (Vi : ℕ → Varifold n U) (V : Varifold n U) (B : ℕ → Set (EuclideanSpace ℝ (Fin N))), radonConverges Vi V → (hLB : ∀ i, (Vi i).hasLocallyBoundedFirstVariation) → (∀ W, isRelCompactOpenIn W U → liminf (fun i ↦ (Vi i).totalVariationMeasure (hLB i) W) atTop ≠ ∞) → (∀ i, ∀ y ∈ U \ B i, ∃ θ : ℝ≥0∞, MeasureTheory.HasDimensionalDensityAt (Vi i).weight.toOuterMeasure (n : ℝ) (Nat.cast_nonneg n) Set.univ y θ ∧ 1 ≤ θ) → (∀ W, isRelCompactOpenIn W U → Tendsto (fun i ↦ (Vi i).weight (B i ∩ W)) atTop (𝓝 0)) → ∀ᵐ y ∂V.weight, 1 ≤ liminf (MeasureTheory.dimensionalDensityQuotient V.weight.toOuterMeasure (n : ℝ) (Nat.cast_nonneg n) Set.univ y) (𝓝[>] 0) := by
  intro hMF N n U Vi V B hconv hLB hbound hdens hsmall
  obtain ⟨C, hC⟩ := besicovitch_ratio_cover_estimate N
  have hP1 := (weight_portmanteau_of_radonConverges N n U Vi V hconv).1
  have hU : IsOpen U := V.isOpen_domain
  have hUc : V.weight Uᶜ = 0 := by
    rw [V.weight_apply hU.measurableSet.compl]
    exact V.supported
  refine ae_of_forall_relCompactOpen_null_exceptional N U V.weight
    (fun y ↦ 1 ≤ liminf (MeasureTheory.dimensionalDensityQuotient V.weight.toOuterMeasure (n : ℝ) (Nat.cast_nonneg n) Set.univ y) (𝓝[>] 0)) hU hUc fun W hW ↦ ?_
  obtain ⟨ρ₀, hρ₀, hWt⟩ := exists_thickening_isRelCompactOpenIn N U W hU hW
  have hWU : W ⊆ U := subset_closure.trans hW.2.2
  have hballU : ∀ y ∈ W, ball y ρ₀ ⊆ U := fun y hy ↦
    (ball_subset_thickening hy ρ₀).trans (subset_closure.trans hWt.2.2)
  
  set Bad : ℕ → ℕ → Set (EuclideanSpace ℝ (Fin N)) := fun q k ↦ W \ {y | y ∉ B q ∧ ∀ ρ : ℝ, 0 < ρ → ρ < ρ₀ →
    (Vi q).totalVariationMeasure (hLB q) (closedBall y ρ) ≤ ENNReal.ofReal k * (Vi q).weight (closedBall y ρ)}
  have hcover : ∀ q k : ℕ, 1 ≤ k → (Vi q).weight (Bad q k) ≤
      (C : ℝ≥0∞) * (k : ℝ≥0∞)⁻¹ * (Vi q).totalVariationMeasure (hLB q) (thickening ρ₀ W) +
        (Vi q).weight (B q ∩ W) := by
    intro q k hk
    have hk0 : (k : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    
    have hratio : ∀ x ∈ Bad q k \ B q, ∃ σ : ℝ, 0 < σ ∧ σ < ρ₀ ∧
        (Vi q).weight (closedBall x σ) ≤
          (k : ℝ≥0∞)⁻¹ * (Vi q).totalVariationMeasure (hLB q) (closedBall x σ) := by
      rintro x ⟨⟨-, hxA⟩, hxB⟩
      obtain ⟨σ, hσ, hσρ₀, hlt⟩ : ∃ σ : ℝ, 0 < σ ∧ σ < ρ₀ ∧ ENNReal.ofReal k *
          (Vi q).weight (closedBall x σ) < (Vi q).totalVariationMeasure (hLB q) (closedBall x σ) := by
        by_contra hcon
        push Not at hcon
        exact hxA ⟨hxB, hcon⟩
      rw [ENNReal.ofReal_natCast] at hlt
      exact ⟨σ, hσ, hσρ₀, (ENNReal.mul_le_iff_le_inv hk0 (ENNReal.natCast_ne_top k)).1 hlt.le⟩
    calc (Vi q).weight (Bad q k)
        ≤ (Vi q).weight (Bad q k ∩ B q) + (Vi q).weight (Bad q k \ B q) :=
          measure_le_inter_add_sdiff _ _ _
      _ ≤ (Vi q).weight (B q ∩ W) +
            (C : ℝ≥0∞) * (k : ℝ≥0∞)⁻¹ * (Vi q).totalVariationMeasure (hLB q) (thickening ρ₀ W) := by
          gcongr ?_ + ?_
          · exact measure_mono fun x hx ↦ ⟨hx.2, hx.1.1⟩
          · refine (hC (Vi q).weight ((Vi q).totalVariationMeasure (hLB q)) (Bad q k \ B q) ρ₀ (k : ℝ≥0∞)⁻¹
              hratio).trans ?_
            gcongr
            exact thickening_subset_of_subset ρ₀ (sdiff_subset.trans sdiff_subset)
      _ = _ := add_comm _ _
  refine ⟨_, measure_bad_interior_exceptional_eq_zero N V.weight (fun q ↦ (Vi q).weight)
    W Bad C (fun q ↦ (Vi q).totalVariationMeasure (hLB q) (thickening ρ₀ W)) (fun q ↦ (Vi q).weight (B q ∩ W))
    (fun O hO hOW ↦ hP1 O hO (hOW.trans hWU)) (fun _ _ ↦ sdiff_subset) (hbound _ hWt) (hsmall W hW)
    hcover, fun x hxW hxE ↦ ?_⟩
  obtain ⟨k, -, hxk⟩ : ∃ k : ℕ, 1 ≤ k ∧
      ∀ i : ℕ, x ∉ interior (⋂ ℓ : ℕ, ⋂ (_ : i ≤ ℓ), Bad ℓ k) := by
    by_contra hcon
    push Not at hcon
    exact hxE (mem_iInter₂.2 fun k hk ↦ mem_iUnion.2 (hcon k hk))
  obtain ⟨q, y, hq, hy, hyq⟩ :=
    exists_nearby_points_off_bad_sets N W (fun ℓ ↦ Bad ℓ k) x hW.1 hxW hxk
  have hgood : ∀ i, y i ∉ B (q i) ∧ ∀ ρ : ℝ, 0 < ρ → ρ < ρ₀ →
      (Vi (q i)).totalVariationMeasure (hLB (q i)) (closedBall (y i) ρ) ≤
        ENNReal.ofReal k * (Vi (q i)).weight (closedBall (y i) ρ) := fun i ↦
    not_not.1 fun h ↦ (hyq i).2 ⟨(hyq i).1, h⟩
  have hmass : ∀ i, ∀ ρ : ℝ, 0 < ρ → ρ < ρ₀ →
      ENNReal.ofReal (Real.exp (-((k : ℝ) * ρ))) * MeasureTheory.realUnitBallVolume (n : ℝ) (Nat.cast_nonneg n) * ENNReal.ofReal ρ ^ n ≤
        (Vi (q i)).weight (closedBall (y i) ρ) := fun i ↦ by
    obtain ⟨θ, hθ, h1θ⟩ := hdens (q i) (y i) ⟨hWU (hyq i).1, (hgood i).1⟩
    exact weight_closedBall_lower_bound_of_density_ge_one hMF N n U (Vi (q i)) (y i) ρ₀
      k θ (hLB (q i)) hρ₀ (hballU _ (hyq i).1) (Nat.cast_nonneg k) (hgood i).2 hθ h1θ
  exact (lower_density_ge_one_of_nearby_mass_bounds N n U Vi V x ρ₀ k q y hconv hρ₀
    (hballU x hxW) hq hy hmass).2

theorem density_semicontinuity :
    ∀ (N n : ℕ) (U : Set (EuclideanSpace ℝ (Fin N))) (Vi : ℕ → Varifold n U) (V : Varifold n U)
      (B : ℕ → Set (EuclideanSpace ℝ (Fin N))),
      radonConverges Vi V →
      (hLB : ∀ i, (Vi i).hasLocallyBoundedFirstVariation) →
      (hbound : ∀ W, isRelCompactOpenIn W U →
        liminf (fun i ↦ (Vi i).totalVariationMeasure (hLB i) W) atTop ≠ ∞) →
      (hdens : ∀ i, ∀ y ∈ U \ B i, ∃ θ : ℝ≥0∞,
        MeasureTheory.HasDimensionalDensityAt (Vi i).weight.toOuterMeasure (n : ℝ)
          (Nat.cast_nonneg n) Set.univ y θ ∧ 1 ≤ θ) →
      (hsmall : ∀ W, isRelCompactOpenIn W U →
        Tendsto (fun i ↦ (Vi i).weight (B i ∩ W)) atTop (𝓝 0)) →
      V.hasLocallyBoundedFirstVariation ∧
      (∀ (hV : V.hasLocallyBoundedFirstVariation) (W : Set (EuclideanSpace ℝ (Fin N))),
        isRelCompactOpenIn W U →
          V.totalVariationMeasure hV W ≤
            liminf (fun i ↦ (Vi i).totalVariationMeasure (hLB i) W) atTop) ∧
      ∀ᵐ y ∂V.weight, ∃ θ : ℝ≥0∞,
        MeasureTheory.HasDimensionalDensityAt V.weight.toOuterMeasure (n : ℝ)
          (Nat.cast_nonneg n) Set.univ y θ ∧ 1 ≤ θ := by
  intro N n U Vi V B hconv hLB hbound hdens hsmall
  obtain ⟨hV, hle⟩ :=
    variationMeasure_le_liminf_of_radonConverges N n U Vi V hconv hLB hbound
  refine ⟨hV, fun hV' W hW ↦ hle hV' W hW, ?_⟩
  obtain ⟨Θ, -, hΘ⟩ := ae_exists_hasDensity N n U V hV
  have hlow := lower_density_ge_one_ae_of_radonConverges
    monotonicity_formula N n U Vi V B hconv hLB hbound hdens hsmall
  filter_upwards [hΘ, hlow] with y hy hy'
  have h : Tendsto (MeasureTheory.dimensionalDensityQuotient V.weight.toOuterMeasure (n : ℝ) (Nat.cast_nonneg n) Set.univ y) (𝓝[>] 0) (𝓝 (Θ y)) := hy.2
  exact ⟨Θ y, hy.2, by rwa [h.liminf_eq] at hy'⟩

end Density

end DifferentialGeometry.Analysis.GeometricMeasure
