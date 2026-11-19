/-
Copyright (c) 2026 Zhengyang Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhengyang Zhang
-/
module
public import DifferentialGeometry.Analysis.GeometricMeasure.Currents.BoundaryRectifiability
public import DifferentialGeometry.Analysis.GeometricMeasure.Deformation.TopDimensionalApproximation

@[expose] public section

open Filter Function MeasureTheory Metric Set
open scoped ENNReal NNReal _root_.Topology

namespace DifferentialGeometry.Analysis.GeometricMeasure.FlatConvergence

open DifferentialGeometry.Analysis.GeometricMeasure.Currents
open CurrentOn
open DifferentialGeometry.Analysis.GeometricMeasure.Rectifiable

local notation "Eucl " n:max => EuclideanSpace ℝ (Fin n)

private theorem slicing_theorem :
  ∀ (P m : ℕ) (U : Set (Eucl P)), IsOpen U → ∀ T : CurrentOn U (m + 1),
    (∀ W, IsCompactlyContainedOpen W U → T.massOn W < ∞ ∧ T.boundary.massOn W < ∞) →
    ∀ (f : Eucl P → ℝ) (L : ℝ≥0), LipschitzOnWith L f U →
    ∃ S : ℝ → CurrentOn U m,
      (∀ t, CurrentOn.IsSlice T f t (S t)) ∧
      (∀ t, (S t).support ⊆ T.support ∩ {x | f x = t}) ∧
      (CurrentOn.IsIntegerMultiplicity T → ∀ᵐ t ∂(volume : Measure ℝ), CurrentOn.IsIntegerMultiplicity (S t)) ∧
      ∀ W, IsOpen W → W ⊆ U →
      ∀ LW : ℝ≥0, (∀ᵐ x ∂(volume : Measure (Eucl P)), x ∈ W → ‖fderiv ℝ f x‖₊ ≤ LW) →
      ∀ a b : ℝ, a < b →
        ∀ R : CurrentOn U (m + 1), CurrentOn.IsRestriction T {x | x ∈ U ∧ a < f x ∧ f x < b} R →
          ∃ g : ℝ → ℝ≥0∞, Measurable g ∧ (∀ t ∈ Ioo a b, (S t).massOn W ≤ g t) ∧
            ∫⁻ t in Ioo a b, g t ≤ (LW : ℝ≥0∞) * R.massOn W := by
  intro P m U hU T hT f L hf
  choose S hS using Slicing.exists_slice P m U hU T hT f L hf
  exact ⟨S, hS, fun t => Slicing.support_slice_subset P m U hU T f L hf t (S t) (hS t),
    fun hIM => by
      filter_upwards [Slicing.integer_multiplicity_ae P m U hU T hT f L hf hIM] with t ht
      exact ht (S t) (hS t),
    Slicing.mass_bound P m U hU T hT f L hf S hS⟩

private theorem euclideanCovectorNorm_smul : ∀ (P q : ℕ) (c : ℝ) (α : Covector (Eucl P) q), euclideanCovectorNorm (c • α) = |c| * euclideanCovectorNorm α := by
  intro P q c α
  unfold euclideanCovectorNorm
  rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul (sq_nonneg c), Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun I _ => ?_
  split_ifs
  · simp only [ContinuousAlternatingMap.smul_apply, smul_eq_mul, mul_pow]
  · simp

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

private theorem cutoff :
    ∀ (P : ℕ) (U K : Set (Eucl P)), IsOpen U → IsCompact K → K ⊆ U →
      ∃ (χ : Eucl P → ℝ) (N : Set (Eucl P)), ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ ∧
        (∀ x, 0 ≤ χ x ∧ χ x ≤ 1) ∧ HasCompactSupport χ ∧ tsupport χ ⊆ U ∧ IsOpen N ∧ K ⊆ N ∧
        ∀ x ∈ N, χ x = 1 := by
  intro P U K hU hK hKU
  obtain ⟨L, hL, hKL, hLU⟩ := exists_compact_between hK hU hKU
  obtain ⟨L₁, hL₁, hKL₁, hL₁L⟩ := exists_compact_between hK isOpen_interior hKL
  obtain ⟨f, hf, hfr, hfs, hf1⟩ :=
    exists_contDiff_support_eq_eq_one_iff (n := (⊤ : ℕ∞)) isOpen_interior hL₁.isClosed hL₁L
  have htsupp : tsupport f ⊆ L :=
    closure_minimal (hfs.symm ▸ interior_subset) hL.isClosed
  refine ⟨f, interior L₁, hf, fun x => hfr (mem_range_self x), ?_, htsupp.trans hLU,
    isOpen_interior, hKL₁, fun x hx => (hf1 x).mp (interior_subset hx)⟩
  exact hL.of_isClosed_subset (isClosed_tsupport _) htsupp

private theorem smul_testForm :
    ∀ (P q : ℕ) (V W : Set (Eucl P)) (χ : Eucl P → ℝ), ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ →
      tsupport χ ⊆ W → ∃ L : TestFormOn V q →ₗ[ℝ] TestFormOn W q, ∀ (ω : TestFormOn V q)
        (x : Eucl P), (L ω : EuclideanForm (Eucl P) q) x =
          χ x • (ω : EuclideanForm (Eucl P) q) x := by
  intro P q V W χ hχ hχW
  have hmem : ∀ ω : TestFormOn V q,
      (fun x => χ x • (ω : EuclideanForm (Eucl P) q) x) ∈ TestFormOn W q := by
    intro ω
    obtain ⟨⟨hs, hc⟩, -⟩ := ω.property
    refine ⟨⟨hχ.smul hs, ?_⟩, (tsupport_smul_subset_left _ _).trans hχW⟩
    exact hc.of_isClosed_subset (isClosed_tsupport _) (tsupport_smul_subset_right _ _)
  refine ⟨{ toFun := fun ω => ⟨_, hmem ω⟩, map_add' := ?_, map_smul' := ?_ }, fun ω x => rfl⟩
  · intro a b
    apply Subtype.ext
    funext x
    change χ x • ((a : EuclideanForm (Eucl P) q) x + (b : EuclideanForm (Eucl P) q) x) = _
    rw [smul_add]
    rfl
  · intro c a
    apply Subtype.ext
    funext x
    change χ x • (c • (a : EuclideanForm (Eucl P) q) x) =
      c • (χ x • (a : EuclideanForm (Eucl P) q) x)
    rw [smul_comm]

private theorem apply_eq_of_eqOn : ∀ (P q : ℕ) (V K N : Set (Eucl P)) (Z : CurrentOn V q), IsOpen N → K ⊆ N → (∀ ω : TestFormOn V q, Disjoint (tsupport (ω : EuclideanForm (Eucl P) q)) K → Z ω = 0) → ∀ ω η : TestFormOn V q, (∀ x ∈ N, (η : EuclideanForm (Eucl P) q) x = (ω : EuclideanForm (Eucl P) q) x) → Z η = Z ω := by
  intro P q V K N Z hN hKN hZ ω η hηω
  have hsupp : tsupport ((η - ω : TestFormOn V q) : EuclideanForm (Eucl P) q) ⊆ Nᶜ := by
    apply closure_minimal _ hN.isClosed_compl
    intro x hx hxN
    apply hx
    change (η : EuclideanForm (Eucl P) q) x - (ω : EuclideanForm (Eucl P) q) x = 0
    rw [hηω x hxN, sub_self]
  have h0 : Z (η - ω) = 0 :=
    hZ _ (Disjoint.mono_left hsupp (disjoint_compl_left.mono_right hKN))
  have h1 : Z (η - ω) = Z η - Z ω := Z.toAlgebraicCurrent.map_sub η ω
  rw [h1] at h0
  exact sub_eq_zero.mp h0

private theorem nested_subseq :
    ∀ (Q : ℕ → ℕ → ℕ → Prop),
      (∀ r : ℕ, ∀ J : Set ℕ, J.Infinite → ∃ J' ⊆ J, J'.Infinite ∧ ∀ i ∈ J', ∀ j ∈ J', Q r i j) →
        ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ r : ℕ, Q r (φ r) (φ (r + 1)) := by
  intro Q h
  choose F hFsub hFinf hFQ using h
  let J : ℕ → {A : Set ℕ // A.Infinite} := fun r =>
    Nat.rec (motive := fun _ => {A : Set ℕ // A.Infinite}) ⟨Set.univ, Set.infinite_univ⟩
      (fun r A => ⟨F r A.1 A.2, hFinf r A.1 A.2⟩) r
  choose g hgJ hgm using fun r => (J (r + 1)).2.exists_gt
  let φ : ℕ → ℕ := fun r => Nat.rec (motive := fun _ => ℕ) (g 0 0) (fun r m => g (r + 1) m) r
  have hφJ : ∀ r, φ r ∈ (J (r + 1)).1 := by
    intro r
    cases r with
    | zero => exact hgJ 0 0
    | succ s => exact hgJ (s + 1) (φ s)
  refine ⟨φ, strictMono_nat_of_lt_succ fun r => hgm (r + 1) (φ r), fun r => ?_⟩
  exact hFQ r (J r).1 (J r).2 (φ r) (hφJ r) (φ (r + 1))
    (hFsub (r + 1) (J (r + 1)).1 (J (r + 1)).2 (hφJ (r + 1)))

private theorem telescope_limit :
    ∀ (P n : ℕ) (U : Set (Eucl P)) (Tr : ℕ → CurrentOn U n) (T : CurrentOn U n)
      (R : ℕ → CurrentOn U (n + 1)) (S : ℕ → CurrentOn U n)
      (X : CurrentOn U (n + 1)) (Y : CurrentOn U n) (ℓ : ℕ),
      (∀ r ω, Tr r ω - Tr (r + 1) ω = (R r).boundary ω + S r ω) → WeaklyConvergesOn Tr T →
      (∀ η, HasSum (fun k => R (ℓ + k) η) (X η)) → (∀ ω, HasSum (fun k => S (ℓ + k) ω) (Y ω)) →
      ∀ ω, Tr ℓ ω - T ω = X.boundary ω + Y ω := by
  intro P n U Tr T R S X Y ℓ hstep hweak hX hY ω
  have htel : ∀ N : ℕ, Tr ℓ ω - Tr (ℓ + N) ω =
      ∑ k ∈ Finset.range N, ((R (ℓ + k)).boundary ω + S (ℓ + k) ω) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, ← ih, ← hstep (ℓ + N) ω]
      exact (sub_add_sub_cancel _ _ _).symm
  have hleft : Tendsto (fun N => Tr ℓ ω - Tr (ℓ + N) ω) atTop (𝓝 (Tr ℓ ω - T ω)) :=
    tendsto_const_nhds.sub
      ((hweak ω).comp (tendsto_atTop_mono (fun N => Nat.le_add_left N ℓ) tendsto_id))
  have hright : Tendsto (fun N => ∑ k ∈ Finset.range N, ((R (ℓ + k)).boundary ω + S (ℓ + k) ω))
      atTop (𝓝 (X.boundary ω + Y ω)) :=
    ((hX (extDerivTestOn U n ω)).add (hY ω)).tendsto_sum_nat
  exact tendsto_nhds_unique (hleft.congr htel) hright

private theorem restrictDomain_mass_le :
    ∀ (P k : ℕ) (U W : Set (Eucl P)) (hWU : W ⊆ U) (Y : CurrentOn U k),
      (Y.restrictDomain hWU).mass ≤ Y.mass := by
  intro P k U W hWU Y
  refine sSup_le ?_
  rintro _ ⟨ω, hω, rfl⟩
  exact Y.le_massOn (omega := testFormInclusion hWU k ω) ⟨hω.1.trans hWU, hω.2⟩

private theorem cutoff_current : ∀ (P q : ℕ) (U : Set (Eucl P)) (χ : Eucl P → ℝ), ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ → tsupport χ ⊆ U → (∀ x, |χ x| ≤ 1) → ∀ X : CurrentOn U q, X.mass ≠ ∞ → ∃ Y : CurrentOn (univ : Set (Eucl P)) q, ∀ (ω : TestFormOn (univ : Set (Eucl P)) q) (η : TestFormOn U q), (∀ x, (η : EuclideanForm (Eucl P) q) x = χ x • (ω : EuclideanForm (Eucl P) q) x) → Y ω = X η := by
  intro P q U χ hχ hχU hχ1 X hX
  obtain ⟨L, hL⟩ := smul_testForm P q (univ : Set (Eucl P)) U χ hχ hχU
  refine ⟨⟨X.toAlgebraicCurrent.comp L, ?_⟩, ?_⟩
  · intro ωs hωs
    obtain ⟨_, -, -, -, hsmall⟩ := tendsto_zero_testForm_iff P q univ ωs hωs
    rw [Metric.tendsto_atTop]
    intro ε hε
    set μX := X.mass.toReal
    have hμ0 : 0 ≤ μX := ENNReal.toReal_nonneg
    have hδ : 0 < ε / (μX + 1) := by positivity
    obtain ⟨j₀, hj₀⟩ := eventually_atTop.mp (hsmall (ε / (μX + 1)) hδ)
    refine ⟨j₀, fun j hj => ?_⟩
    rw [Real.dist_eq, sub_zero]
    have hbound : ∀ x, euclideanCovectorNorm
        ((L (ωs j) : EuclideanForm (Eucl P) q) x) ≤ ε / (μX + 1) := by
      intro x
      rw [hL, euclideanCovectorNorm_smul]
      calc |χ x| * euclideanCovectorNorm ((ωs j : EuclideanForm (Eucl P) q) x)
          ≤ 1 * (ε / (μX + 1)) :=
            mul_le_mul (hχ1 x) (hj₀ j hj x) (euclideanCovectorNorm_nonneg _) zero_le_one
        _ = ε / (μX + 1) := one_mul _
    have hY := abs_apply_le_mul_mass P q U X (L (ωs j)) _ hδ hbound hX
    change |X (L (ωs j))| < ε
    calc |X (L (ωs j))| ≤ ε / (μX + 1) * μX := hY
      _ < ε := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
        nlinarith
  · intro ω η hη
    change X (L ω) = X η
    congr 1
    exact Subtype.ext (funext fun x => by rw [hL, hη])

private theorem mass_le_restrictDomain : ∀ (P q : ℕ) (U K : Set (Eucl P)), IsOpen U → IsCompact K → K ⊆ U → ∀ Z : CurrentOn (univ : Set (Eucl P)) q, (∀ ω : TestFormOn (univ : Set (Eucl P)) q, Disjoint (tsupport (ω : EuclideanForm (Eucl P) q)) K → Z ω = 0) → Z.mass ≤ (Z.restrictDomain (subset_univ U)).mass := by
  intro P q U K hU hK hKU Z hZ
  obtain ⟨χ, N, hχ, hχ01, -, hχU, hN, hKN, hχN⟩ := cutoff P U K hU hK hKU
  obtain ⟨L, hL⟩ := smul_testForm P q univ U χ hχ hχU
  refine sSup_le ?_
  rintro r ⟨ω, hω, rfl⟩
  have hadm : L ω ∈ massAdmissibleOn U q U := by
    refine ⟨(L ω).property.2, fun x => ?_⟩
    rw [hL, euclideanCovectorNorm_smul, abs_of_nonneg (hχ01 x).1]
    exact (mul_le_of_le_one_left (euclideanCovectorNorm_nonneg _) (hχ01 x).2).trans (hω.2 x)
  have hval : Z ω = Z.restrictDomain (subset_univ U) (L ω) := by
    rw [CurrentOn.restrictDomain_apply]
    refine (apply_eq_of_eqOn P q univ K N Z hN hKN hZ ω
      (testFormInclusion (subset_univ U) q (L ω)) fun x hx => ?_).symm
    rw [testFormInclusion_coe, hL, hχN x hx, one_smul]
  change ENNReal.ofReal (Z ω) ≤ _
  rw [hval]
  exact (Z.restrictDomain (subset_univ U)).le_massOn hadm

private theorem ext_isIntegerMultiplicity : ∀ (P q : ℕ) (U K : Set (Eucl P)), IsOpen U → IsCompact K → K ⊆ U → ∀ Z : CurrentOn (univ : Set (Eucl P)) q, (∀ ω : TestFormOn (univ : Set (Eucl P)) q, Disjoint (tsupport (ω : EuclideanForm (Eucl P) q)) K → Z ω = 0) → CurrentOn.IsIntegerMultiplicity (Z.restrictDomain (subset_univ U)) → CurrentOn.IsIntegerMultiplicity Z := by
  intro P q U K hU hK hKU Z hZ hIM
  obtain ⟨M, θ, ξ, htri, hθN, hrep⟩ := hIM
  have hZUv : ∀ ω : TestFormOn U q, Disjoint (tsupport (ω : EuclideanForm (Eucl P) q)) K →
      (Z.restrictDomain (subset_univ U)) ω = 0 := fun ω hω => hZ _ hω
  have hsptU : (Z.restrictDomain (subset_univ U)).support ⊆ K :=
    Integrality.support_subset_of_eq_zero P q U K _ hU hK.isClosed hZUv
  have hnull : (μHE[q] : Measure (Eucl P)) (M \ K) = 0 :=
    measure_mono_null (sdiff_subset_sdiff_right hsptU)
      (Lipschitz.rectifiable_support_null P q U _ M θ ξ htri hrep)
  have hae : (M ∩ K : Set (Eucl P)) =ᵐ[(μHE[q] : Measure (Eucl P))] M := by
    rw [ae_eq_set]
    constructor
    · exact measure_mono_null (fun x hx => (hx.2 hx.1.1).elim) measure_empty
    · simpa [sdiff_inter_self_eq_sdiff] using hnull
  have hrestr : (μHE[q] : Measure (Eucl P)).restrict (M ∩ K) =
      (μHE[q] : Measure (Eucl P)).restrict M := Measure.restrict_congr_set hae
  have hsymm : (μHE[q] : Measure (Eucl P)) (symmDiff M (M ∩ K) ∩ univ) = 0 := by
    refine measure_mono_null (fun x hx => ?_) hnull
    rcases hx.1 with ⟨hxM, hxMK⟩ | ⟨hxMK, hxM⟩
    · exact ⟨hxM, fun hxK => hxMK ⟨hxM, hxK⟩⟩
    · exact absurd hxMK.1 hxM
  have htri' : IsRectifiableTriple (univ : Set (Eucl P)) q (M ∩ K) θ ξ :=
    { subset := subset_univ _
      nullMeasurableSet := htri.nullMeasurableSet.inter hK.isClosed.measurableSet.nullMeasurableSet
      countablyRectifiable := htri.countablyRectifiable.mono inter_subset_left
      pos := fun x hx => htri.pos x hx.1
      integrableOn := fun K'' _ _ =>
        (htri.integrableOn K hK hKU).mono_set inter_subset_left
      aestronglyMeasurable := by rw [hrestr]; exact htri.aestronglyMeasurable
      orients := by
        rw [hrestr]
        filter_upwards [htri.orients] with x hx
        obtain ⟨τ, hτ, htan, hξ⟩ := hx
        exact ⟨τ, hτ, hasWeightedApproximateTangentSpaceAt_congr_on_open P q M (M ∩ K) θ θ x univ isOpen_univ
          (mem_univ x) hsymm (ae_of_all _ fun _ => rfl) rfl _ htan, hξ⟩ }
  refine ⟨M ∩ K, θ, ξ, htri', fun x hx => hθN x hx.1, fun ω => ?_⟩
  obtain ⟨χ, N, hχs, -, -, hχU, hN, hKN, hχN⟩ := cutoff P U K hU hK hKU
  obtain ⟨L, hL⟩ := smul_testForm P q (univ : Set (Eucl P)) U χ hχs hχU
  have h1 : Z ω = Z (testFormInclusion (subset_univ U) q (L ω)) :=
    (apply_eq_of_eqOn P q univ K N Z hN hKN hZ ω _ (fun x hx => by
      change (L ω : EuclideanForm (Eucl P) q) x = _
      rw [hL, hχN x hx, one_smul])).symm
  rw [h1, ← CurrentOn.restrictDomain_apply, hrep]
  unfold rectifiableCurrentIntegral
  rw [← hrestr]
  apply setIntegral_congr_fun₀ htri'.nullMeasurableSet
  intro x hx
  change θ x * ξ x ((L ω : EuclideanForm (Eucl P) q) x) = _
  rw [hL, hχN x (hKN hx.2), one_smul]

private theorem restrictDomain_mass_im :
    ∀ (P k : ℕ) (U W : Set (Eucl P)) (hWU : W ⊆ U), IsOpen W →
      ∀ Y : CurrentOn U k, (Y.restrictDomain hWU).mass ≤ Y.mass ∧
        (CurrentOn.IsIntegerMultiplicity Y → CurrentOn.IsIntegerMultiplicity (Y.restrictDomain hWU)) := by
  intro P k U W hWU hW Y
  exact ⟨restrictDomain_mass_le P k U W hWU Y,
    Integrality.isIntegerMultiplicity_restrictDomain P k U W hWU hW Y⟩

private theorem extend_to_univ : ∀ (P m : ℕ) (U K : Set (Eucl P)), IsOpen U → IsCompact K → K ⊆ U → ∀ X : CurrentOn U (m + 1), X.support ⊆ K → X.mass ≠ ∞ → ∃ Y : CurrentOn (univ : Set (Eucl P)) (m + 1), Y.restrictDomain (subset_univ U) = X ∧ Y.support ⊆ K ∧ Y.mass ≤ X.mass ∧ Y.boundary.mass ≤ X.boundary.mass ∧ (CurrentOn.IsIntegerMultiplicity X → CurrentOn.IsIntegerMultiplicity Y) ∧ (CurrentOn.IsIntegerMultiplicity X.boundary → CurrentOn.IsIntegerMultiplicity Y.boundary) := by
  intro P m U K hU hK hKU X hXK hXm
  have hXv : ∀ ω : TestFormOn U (m + 1),
      Disjoint (tsupport (ω : EuclideanForm (Eucl P) (m + 1))) K → X ω = 0 := fun ω hω =>
    CurrentOn.apply_eq_zero_of_disjoint_support P (m + 1) U X ω (hω.mono_right hXK)
  obtain ⟨χ, N, hχ, hχ01, -, hχU, hN, hKN, hχN⟩ := cutoff P U K hU hK hKU
  obtain ⟨L, hL⟩ := smul_testForm P (m + 1) univ U χ hχ hχU
  obtain ⟨LU, hLU⟩ := smul_testForm P (m + 1) U U χ hχ hχU
  obtain ⟨Y, hY⟩ := cutoff_current P (m + 1) U χ hχ hχU
    (fun x => abs_le.2 ⟨by linarith [(hχ01 x).1], (hχ01 x).2⟩) X hXm
  have hres : Y.restrictDomain (subset_univ U) = X := by
    ext ω
    rw [CurrentOn.restrictDomain_apply,
      hY (testFormInclusion (subset_univ U) (m + 1) ω) (LU ω) (hLU ω)]
    exact apply_eq_of_eqOn P (m + 1) U K N X hN hKN hXv ω (LU ω)
      fun x hx => by rw [hLU, hχN x hx, one_smul]
  have hYv : ∀ ω : TestFormOn (univ : Set (Eucl P)) (m + 1),
      Disjoint (tsupport (ω : EuclideanForm (Eucl P) (m + 1))) K → Y ω = 0 := by
    intro ω hω
    rw [hY ω (L ω) (hL ω)]
    refine hXv (L ω) (hω.mono_left ?_)
    rw [show (L ω : EuclideanForm (Eucl P) (m + 1)) =
      fun x => χ x • (ω : EuclideanForm (Eucl P) (m + 1)) x from funext (hL ω)]
    exact tsupport_smul_subset_right _ _
  have hbYv : ∀ ω : TestFormOn (univ : Set (Eucl P)) m,
      Disjoint (tsupport (ω : EuclideanForm (Eucl P) m)) K → Y.boundary ω = 0 := fun ω hω =>
    hYv _ (hω.mono_left (tsupport_extDeriv_subset _))
  have hbres : Y.boundary.restrictDomain (subset_univ U) = X.boundary := by
    rw [← hres]
    rfl
  refine ⟨Y, hres, Integrality.support_subset_of_eq_zero P (m + 1) univ K Y isOpen_univ
    hK.isClosed hYv, ?_, ?_, fun hX => ?_, fun hX => ?_⟩
  · rw [← hres]
    exact mass_le_restrictDomain P (m + 1) U K hU hK hKU Y hYv
  · rw [← hbres]
    exact mass_le_restrictDomain P m U K hU hK hKU Y.boundary hbYv
  · rw [← hres] at hX
    exact ext_isIntegerMultiplicity P (m + 1) U K hU hK hKU Y hYv hX
  · rw [← hbres] at hX
    exact ext_isIntegerMultiplicity P m U K hU hK hKU Y.boundary hbYv hX

private theorem face_integral_pos : ∀ (n N : ℕ) (ρ : ℝ) (F : LatticeFaceIndex n N) (g : Eucl N → ℝ) (p : Eucl N), 0 < ρ → Continuous g → (∀ x, 0 ≤ g x) → 0 < g p → (∀ i : Fin N, (i ∈ range F.2 → ρ * (F.1 i : ℝ) < p i ∧ p i < ρ * ((F.1 i : ℝ) + 1)) ∧ (i ∉ range F.2 → p i = ρ * (F.1 i : ℝ))) → 0 < ∫ x in latticeFace ρ F, g x ∂(μHE[n] : Measure (Eucl N)) := by
  intro n N ρ F g p hρ hg hg0 hgp hp
  rw [setIntegral_latticeFace_eq_cube N n ρ F g]
  set ι : (Fin n → ℝ) → Eucl N := fun s =>
    ∑ l, (ρ * (F.1 l : ℝ)) • EuclideanSpace.single l (1 : ℝ) +
      ∑ j, s j • EuclideanSpace.single (F.2 j) (1 : ℝ) with hι
  have hιc : Continuous ι := by
    rw [hι]
    fun_prop
  have hcoord : ∀ (s : Fin n → ℝ) (l : Fin N),
      ι s l = ρ * (F.1 l : ℝ) + ∑ j, if l = F.2 j then s j else 0 := by
    intro s l
    simp [hι, Pi.single_apply]
  set s₀ : Fin n → ℝ := fun j => p (F.2 j) - ρ * (F.1 (F.2 j) : ℝ) with hs₀
  have hιs₀ : ι s₀ = p := by
    ext l
    rw [hcoord]
    by_cases hl : l ∈ range F.2
    · obtain ⟨j, rfl⟩ := hl
      simp [hs₀, F.2.injective.eq_iff]
    · have hne : ∀ j, l ≠ F.2 j := fun j h => hl ⟨j, h.symm⟩
      simp [hne, (hp l).2 hl]
  have hs₀mem : s₀ ∈ Set.pi univ (fun _ => Ioo (0 : ℝ) ρ) := by
    intro j _
    obtain ⟨h1, h2⟩ := (hp (F.2 j)).1 ⟨j, rfl⟩
    constructor <;> simp only [hs₀] <;> linarith
  have hh : Continuous fun s => g (ι s) := hg.comp hιc
  rw [setIntegral_pos_iff_support_of_nonneg_ae (ae_of_all _ fun s => hg0 _)
    (hh.continuousOn.integrableOn_compact isCompact_Icc)]
  have hopen : IsOpen (Function.support (fun s => g (ι s)) ∩ Set.pi univ (fun _ => Ioo (0 : ℝ) ρ)) :=
    hh.isOpen_support.inter (isOpen_set_pi finite_univ fun _ _ => isOpen_Ioo)
  have hne : (Function.support (fun s => g (ι s)) ∩ Set.pi univ (fun _ => Ioo (0 : ℝ) ρ)).Nonempty :=
    ⟨s₀, by simp only [Function.mem_support, hιs₀]; exact hgp.ne', hs₀mem⟩
  calc (0 : ℝ≥0∞) < volume (Function.support (fun s => g (ι s)) ∩ Set.pi univ (fun _ => Ioo (0 : ℝ) ρ)) :=
        hopen.measure_pos volume hne
    _ ≤ volume (Function.support (fun s => g (ι s)) ∩ Icc (0 : Fin n → ℝ) (fun _ => ρ)) := by
        refine measure_mono (inter_subset_inter_right _ fun s hs => ⟨fun j => ?_, fun j => ?_⟩)
        · exact (hs j (mem_univ j)).1.le
        · exact (hs j (mem_univ j)).2.le

private theorem local_isolating_form : ∀ (n N : ℕ) (ρ : ℝ) (F₀ : LatticeFaceIndex n N) (x : Eucl N) (W : Set (Eucl N)), 0 < ρ → x ∈ latticeFace ρ F₀ → IsOpen W → x ∈ W → ∃ ω : TestFormOn (univ : Set (Eucl N)) n, tsupport (ω : EuclideanForm (Eucl N) n) ⊆ W ∧ (∀ F : LatticeFaceIndex n N, F ≠ F₀ → latticeFaceIntegral ρ F (ω : EuclideanForm (Eucl N) n) = 0) ∧ 0 < latticeFaceIntegral ρ F₀ (ω : EuclideanForm (Eucl N) n) := by
  intro n N ρ F₀ x W hρ hx hW hxW
  obtain ⟨z, α⟩ := F₀
  set c : Eucl N := WithLp.toLp 2 (fun i => if i ∈ range α then ρ * ((z i : ℝ) + 1 / 2)
    else ρ * (z i : ℝ)) with hc
  have hcont : Continuous fun t : ℝ => x + t • (c - x) := by fun_prop
  have h0 : (0 : ℝ) ∈ (fun t : ℝ => x + t • (c - x)) ⁻¹' W := by simpa using hxW
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (hW.preimage hcont) 0 h0
  set t : ℝ := min (ε / 2) 1 with ht
  have ht0 : 0 < t := lt_min (half_pos hε) one_pos
  have ht1 : t ≤ 1 := min_le_right _ _
  have htε : t < ε := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)
  set p : Eucl N := x + t • (c - x) with hp
  have hpW : p ∈ W :=
    hball (by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht0]; exact htε)
  have hpcoord : ∀ i, p i = x i + t * (c i - x i) := fun i => by simp [hp]
  have hpK : ∀ i : Fin N, (i ∈ range α → ρ * ((z i : ℝ) + t / 2) ≤ p i ∧
      p i ≤ ρ * ((z i : ℝ) + 1 - t / 2)) ∧ (i ∉ range α → p i = ρ * (z i : ℝ)) := by
    intro i
    constructor
    · intro hi
      obtain ⟨h1, h2⟩ := (hx i).1 hi
      have hci : c i = ρ * ((z i : ℝ) + 1 / 2) := by
        simp only [hc, PiLp.toLp_apply, hi, ↓reduceIte]
      rw [hpcoord, hci]
      constructor <;> nlinarith
    · intro hi
      have hci : c i = ρ * (z i : ℝ) := by
        simp only [hc, PiLp.toLp_apply, hi, ↓reduceIte]
      rw [hpcoord, hci, (hx i).2 hi]
      ring
  have hpopen : ∀ i : Fin N, (i ∈ range α → ρ * (z i : ℝ) < p i ∧ p i < ρ * ((z i : ℝ) + 1)) ∧
      (i ∉ range α → p i = ρ * (z i : ℝ)) := by
    intro i
    refine ⟨fun hi => ?_, (hpK i).2⟩
    obtain ⟨h1, h2⟩ := (hpK i).1 hi
    constructor <;> nlinarith
  obtain ⟨ψ, hψW, hψc, hψs, hψr, hψp⟩ :=
    exists_contDiff_tsupport_subset (n := (⊤ : ℕ∞)) (hW.mem_nhds hpW)
  obtain ⟨φ, hφs, hφc, hφ01, hφ1, hφ0⟩ :=
    Isoperimetric.lattice_face_cutoff n N ρ (t / 2) z α hρ (half_pos ht0)
  obtain ⟨hηα, hηne, -⟩ := Isoperimetric.coord_covector_eval n N α
  set η : Covector (Eucl N) n := wedgeCovectors n (fun i => EuclideanSpace.proj (α i))
  have hgs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun y => ψ y * φ y) := hψs.mul hφs
  have hgc : HasCompactSupport (fun y => ψ y * φ y) := hψc.mul_right
  obtain ⟨ω, hωx⟩ : ∃ ω : TestFormOn (univ : Set (Eucl N)) n,
      ∀ y, (ω : EuclideanForm (Eucl N) n) y = (ψ y * φ y) • η :=
    ⟨⟨fun y => (ψ y * φ y) • η, ⟨hgs.smul contDiff_const, hgc.smul_right (f' := fun _ => η)⟩,
      subset_univ _⟩, fun _ => rfl⟩
  have hωv : ∀ y (v : Fin n → Eucl N), (ω : EuclideanForm (Eucl N) n) y v = ψ y * φ y * η v :=
    fun y v => by rw [hωx, ContinuousAlternatingMap.smul_apply, smul_eq_mul]
  refine ⟨ω, ?_, ?_, ?_⟩
  · have hω : (ω : EuclideanForm (Eucl N) n) = fun y => (ψ y * φ y) • η := funext hωx
    rw [hω]
    exact (tsupport_smul_subset_left _ _).trans (tsupport_mul_subset_left.trans hψW)
  · rintro ⟨z', α'⟩ hF
    rw [latticeFaceIntegral]
    by_cases hα : α' = α
    · have hz : z' ≠ z := fun h => hF (by rw [h, hα])
      refine setIntegral_eq_zero_of_forall_eq_zero fun y hy => ?_
      rw [hωv, hφ0 z' hz y (by rwa [hα] at hy), mul_zero, zero_mul]
    · simp only [hωv, hηne α' hα, mul_zero, integral_zero]
  · have hval : latticeFaceIntegral ρ ((z, α) : LatticeFaceIndex n N)
          (ω : EuclideanForm (Eucl N) n) =
        ∫ y in latticeFace ρ ((z, α) : LatticeFaceIndex n N), ψ y * φ y
          ∂(μHE[n] : Measure (Eucl N)) := by
      simp only [latticeFaceIntegral, hωv, hηα, mul_one]
    rw [hval]
    refine face_integral_pos n N ρ (z, α) (fun y => ψ y * φ y) p hρ
      hgs.continuous (fun y => mul_nonneg (hψr ⟨y, rfl⟩).1 (hφ01 y).1) ?_ hpopen
    rw [hψp, hφ1 p hpK, one_mul]
    exact one_pos

private theorem lattice_chain_coeff : ∀ (m N : ℕ) (ρ : ℝ) (β : LatticeFaceIndex (m + 1) N → ℝ) (Pc : CurrentOn (univ : Set (Eucl N)) (m + 1)), 0 < ρ → CurrentOn.IsLatticeChain ρ β Pc → ∀ F : LatticeFaceIndex (m + 1) N, β F ≠ 0 → latticeFace ρ F ⊆ Pc.support ∧ ENNReal.ofReal (|β F| * ρ ^ (m + 1)) ≤ Pc.mass := by
  intro m N ρ β Pc hρ hPc F hF
  refine ⟨fun x hx => ?_, Isoperimetric.lattice_chain_mass_ge m N ρ β Pc hρ hPc F⟩
  by_contra hxs
  have hxz : x ∈ Pc.zeroRegion := by
    by_contra h
    exact hxs ⟨mem_univ x, h⟩
  obtain ⟨W, ⟨⟨hWo, -, -⟩, hWv⟩, hxW⟩ := hxz
  obtain ⟨ω, hωW, hoff, hpos⟩ :=
    local_isolating_form (m + 1) N ρ F x W hρ hx hWo hxW
  have h1 : Pc ω = 0 := hWv ω hωW
  have h2 : Pc ω = β F * latticeFaceIntegral ρ F (ω : EuclideanForm (Eucl N) (m + 1)) := by
    rw [hPc ω, tsum_eq_single F fun G hG => by rw [hoff G hG, mul_zero]]
  exact mul_ne_zero hF hpos.ne' (h2 ▸ h1)

private theorem lattice_coeff_finite :
    ∀ (n N : ℕ) (ρ : ℝ), 0 < ρ → ∀ (Y : Set (Eucl N)), Bornology.IsBounded Y → ∀ A : ℝ,
      {β : LatticeFaceIndex n N → ℝ | (∀ F, ∃ k : ℤ, β F = k) ∧
        ∀ F, β F ≠ 0 → latticeFace ρ F ⊆ Y ∧ |β F| ≤ A}.Finite := by
  intro n N ρ hρ Y hY A
  obtain ⟨R, hR⟩ := hY.subset_closedBall 0
  have hS : {F : LatticeFaceIndex n N | latticeFace ρ F ⊆ Y}.Finite := by
    refine ((Set.Finite.pi fun _ : Fin N => Set.finite_Icc (-⌈R / ρ⌉) ⌈R / ρ⌉).prod
      Set.finite_univ).subset ?_
    rintro ⟨z, α⟩ hF
    refine ⟨fun i _ => ?_, Set.mem_univ _⟩
    have hv : (WithLp.toLp 2 fun i => ρ * (z i : ℝ) : Eucl N) ∈ latticeFace ρ (z, α) :=
      fun j => ⟨fun _ => ⟨le_rfl, mul_le_mul_of_nonneg_left (by linarith) hρ.le⟩, fun _ => rfl⟩
    have hi := (PiLp.norm_apply_le _ i).trans (mem_closedBall_zero_iff.mp (hR (hF hv)))
    rw [PiLp.toLp_apply, Real.norm_eq_abs, abs_mul, abs_of_pos hρ] at hi
    have hz : |(z i : ℝ)| ≤ R / ρ := by
      rw [le_div_iff₀ hρ]
      linarith
    have hc := Int.le_ceil (R / ρ)
    obtain ⟨h1, h2⟩ := abs_le.mp hz
    constructor
    · have : ((-⌈R / ρ⌉ : ℤ) : ℝ) ≤ z i := by push_cast; linarith
      exact_mod_cast this
    · have : (z i : ℝ) ≤ ((⌈R / ρ⌉ : ℤ) : ℝ) := by linarith
      exact_mod_cast this
  have hV : {x : ℝ | (∃ k : ℤ, x = k) ∧ |x| ≤ |A|}.Finite := by
    refine ((Set.finite_Icc (-⌈|A|⌉) ⌈|A|⌉).image fun k : ℤ => (k : ℝ)).subset ?_
    rintro x ⟨⟨k, rfl⟩, hx⟩
    have hc := Int.le_ceil |A|
    obtain ⟨h1, h2⟩ := abs_le.mp hx
    refine ⟨k, ⟨?_, ?_⟩, rfl⟩
    · have : ((-⌈|A|⌉ : ℤ) : ℝ) ≤ k := by push_cast; linarith
      exact_mod_cast this
    · have : (k : ℝ) ≤ ((⌈|A|⌉ : ℤ) : ℝ) := by linarith
      exact_mod_cast this
  have := hS.to_subtype
  refine Set.Finite.of_finite_image
    (f := fun β (F : {F : LatticeFaceIndex n N | latticeFace ρ F ⊆ Y}) => β F) ?_ ?_
  · refine (Set.Finite.pi' fun _ => hV).subset ?_
    rintro _ ⟨β, ⟨hint, hsupp⟩, rfl⟩ F
    dsimp only
    refine ⟨hint F, ?_⟩
    by_cases h : β F = 0
    · rw [h, abs_zero]
      exact abs_nonneg A
    · exact (hsupp F h).2.trans (le_abs_self A)
  · rintro β ⟨-, hsupp⟩ β' ⟨-, hsupp'⟩ h
    funext F
    by_cases hF : latticeFace ρ F ⊆ Y
    · exact congrFun h ⟨F, hF⟩
    · have h0 : β F = 0 := by
        by_contra h'
        exact hF (hsupp F h').1
      have h0' : β' F = 0 := by
        by_contra h'
        exact hF (hsupp' F h').1
      rw [h0, h0']

private theorem flat_sub :
    ∀ (P n : ℕ) (U : Set (Eucl P)), IsOpen U →
      ∀ (R₁ R₂ : CurrentOn U (n + 1)) (S₁ S₂ : CurrentOn U n),
      CurrentOn.IsIntegerMultiplicity R₁ → CurrentOn.IsIntegerMultiplicity R₂ → CurrentOn.IsIntegerMultiplicity S₁ →
      CurrentOn.IsIntegerMultiplicity S₂ →
      ∃ (R : CurrentOn U (n + 1)) (S : CurrentOn U n),
        CurrentOn.IsIntegerMultiplicity R ∧ CurrentOn.IsIntegerMultiplicity S ∧
        (∀ ω, R.boundary ω + S ω = (R₁.boundary ω + S₁ ω) - (R₂.boundary ω + S₂ ω)) ∧
        R.mass + S.mass ≤ (R₁.mass + S₁.mass) + (R₂.mass + S₂.mass) := by
  intro P n U hU R₁ R₂ S₁ S₂ hR₁ hR₂ hS₁ hS₂
  have hdiff : ∀ (k : ℕ) (Z₁ Z₂ : CurrentOn U k), ∃ Z : CurrentOn U k,
      ∀ ω, Z ω = Z₁ ω - Z₂ ω := fun k Z₁ Z₂ =>
    ⟨{ toAlgebraicCurrent := Z₁.toAlgebraicCurrent - Z₂.toAlgebraicCurrent
       continuous' := fun ωs h => by
         simpa using (Z₁.continuous' ωs h).sub (Z₂.continuous' ωs h) }, fun ω => rfl⟩
  have hmass : ∀ (k : ℕ) (Z₁ Z₂ Z : CurrentOn U k), (∀ ω, Z ω = Z₁ ω - Z₂ ω) →
      Z.mass ≤ Z₁.mass + Z₂.mass := by
    intro k Z₁ Z₂ Z hZ
    refine sSup_le ?_
    rintro r ⟨ω, hω, rfl⟩
    have hneg : -ω ∈ massAdmissibleOn U k U := by
      refine ⟨(-ω).property.2, fun x => ?_⟩
      change euclideanCovectorNorm (-(ω : EuclideanForm (Eucl P) k) x) ≤ 1
      rw [euclideanCovectorNorm_neg]
      exact hω.2 x
    have hZ₂ : Z₂ (-ω) = -Z₂ ω := map_neg Z₂.toAlgebraicCurrent ω
    calc ENNReal.ofReal (Z ω) = ENNReal.ofReal (Z₁ ω + Z₂ (-ω)) := by
          rw [hZ ω, hZ₂, sub_eq_add_neg]
      _ ≤ ENNReal.ofReal (Z₁ ω) + ENNReal.ofReal (Z₂ (-ω)) := ENNReal.ofReal_add_le
      _ ≤ Z₁.mass + Z₂.mass := add_le_add (Z₁.le_massOn hω) (Z₂.le_massOn hneg)
  obtain ⟨R, hR⟩ := hdiff (n + 1) R₁ R₂
  obtain ⟨S, hS⟩ := hdiff n S₁ S₂
  refine ⟨R, S, Integrality.isIntegerMultiplicity_int_linear_comb P (n + 1) U hU R₁ R₂ R 1 (-1) hR₁ hR₂ fun ω => ?_,
    Integrality.isIntegerMultiplicity_int_linear_comb P n U hU S₁ S₂ S 1 (-1) hS₁ hS₂ fun ω => ?_, fun ω => ?_, ?_⟩
  · rw [hR ω]
    push_cast
    ring
  · rw [hS ω]
    push_cast
    ring
  · rw [CurrentOn.boundary_apply, CurrentOn.boundary_apply,
      CurrentOn.boundary_apply, hR, hS]
    ring
  · calc R.mass + S.mass ≤ (R₁.mass + R₂.mass) + (S₁.mass + S₂.mass) :=
          add_le_add (hmass _ R₁ R₂ R hR) (hmass _ S₁ S₂ S hS)
      _ = (R₁.mass + S₁.mass) + (R₂.mass + S₂.mass) := add_add_add_comm _ _ _ _

private theorem flat_to_weak :
    ∀ (P n : ℕ) (U : Set (Eucl P)), IsOpen U → ∀ (T : CurrentOn U n)
      (Tj : ℕ → CurrentOn U n),
      (∀ W, IsCompactlyContainedOpen W U → Tendsto (fun j => CurrentOn.flatDistance W (Tj j) T) atTop (𝓝 0)) →
      WeaklyConvergesOn Tj T := by
  intro P n U hU T Tj hflat ω
  have hbdd : ∀ {k : ℕ} (η : TestFormOn U k), ∃ C : ℝ, 0 ≤ C ∧
      ∀ x, euclideanCovectorNorm ((η : EuclideanForm (Eucl P) k) x) ≤ C := by
    intro k η
    have hη : Continuous (η : EuclideanForm (Eucl P) k) := η.property.1.1.continuous
    have hηs : HasCompactSupport (η : EuclideanForm (Eucl P) k) := η.property.1.2
    have hcont : Continuous fun x =>
        euclideanCovectorNorm ((η : EuclideanForm (Eucl P) k) x) := by
      unfold euclideanCovectorNorm
      refine Real.continuous_sqrt.comp (continuous_finsetSum _ fun I _ => ?_)
      exact Continuous.if_const _ (((continuous_eval_const _).comp hη).pow 2) continuous_const
    have hsupp : HasCompactSupport fun x =>
        euclideanCovectorNorm ((η : EuclideanForm (Eucl P) k) x) :=
      HasCompactSupport.comp_left (g := euclideanCovectorNorm) hηs
        (euclideanCovectorNorm_zero P k)
    obtain ⟨C, hC⟩ := hcont.bounded_above_of_compact_support hsupp
    refine ⟨max C 0, le_max_right _ _, fun x => ?_⟩
    have hx := hC x
    rw [Real.norm_of_nonneg (euclideanCovectorNorm_nonneg _)] at hx
    exact hx.trans (le_max_left _ _)
  have hωs : HasCompactSupport (ω : EuclideanForm (Eucl P) n) := ω.property.1.2
  have hωU : tsupport (ω : EuclideanForm (Eucl P) n) ⊆ U := ω.property.2
  obtain ⟨Wseq, hWseq, hcover⟩ := exists_compactlyContainedOpen_exhaustion P U hU
  obtain ⟨i, hi⟩ := hcover _ hωs.isCompact hωU
  have hdi : tsupport ((extDerivTestOn U n ω : TestFormOn U (n + 1)) :
      EuclideanForm (Eucl P) (n + 1)) ⊆ Wseq i :=
    (tsupport_extDeriv_subset (ω : EuclideanForm (Eucl P) n)).trans hi
  obtain ⟨C₀, hC₀, hω⟩ := hbdd ω
  obtain ⟨C₁, hC₁, hdω⟩ := hbdd (extDerivTestOn U n ω)
  have hC : 0 < C₀ + C₁ + 1 := by linarith
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hδ : 0 < ε / (C₀ + C₁ + 1) := div_pos hε hC
  filter_upwards [(tendsto_order.1 (hflat (Wseq i) (hWseq i))).2 _ (ENNReal.ofReal_pos.2 hδ)]
    with j hj
  obtain ⟨R, hR⟩ := iInf_lt_iff.1 hj
  obtain ⟨S, hS⟩ := iInf_lt_iff.1 hR
  obtain ⟨⟨-, -, hdec⟩, hlt⟩ := iInf_lt_iff.1 hS
  have hR₁ := abs_apply_le_of_massOn_le P (n + 1) U (Wseq i) R
    (extDerivTestOn U n ω) _ C₁ hδ.le (le_add_self.trans hlt.le) hdi hdω
  have hS₁ := abs_apply_le_of_massOn_le P n U (Wseq i) S ω _ C₀ hδ.le
    (le_self_add.trans hlt.le) hi hω
  rw [Real.dist_eq, hdec ω, CurrentOn.boundary_apply]
  calc |R (extDerivTestOn U n ω) + S ω|
      ≤ |R (extDerivTestOn U n ω)| + |S ω| := abs_add_le _ _
    _ ≤ ε / (C₀ + C₁ + 1) * C₁ + ε / (C₀ + C₁ + 1) * C₀ := add_le_add hR₁ hS₁
    _ = ε / (C₀ + C₁ + 1) * (C₀ + C₁ + 1) - ε / (C₀ + C₁ + 1) := by ring
    _ < ε / (C₀ + C₁ + 1) * (C₀ + C₁ + 1) := by linarith
    _ = ε := div_mul_cancel₀ ε hC.ne'

private theorem flat_localization : ∀ (P m : ℕ) (U : Set (Eucl P)), IsOpen U → ∀ (T : CurrentOn U (m + 1)) (Tj : ℕ → CurrentOn U (m + 1)), CurrentOn.IsIntegerMultiplicity T → (∀ j, CurrentOn.IsIntegerMultiplicity (Tj j)) → (∀ W, IsCompactlyContainedOpen W U → (⨆ j, ((Tj j).massOn W + (Tj j).boundary.massOn W)) < ∞) → WeaklyConvergesOn Tj T → ∀ W, IsCompactlyContainedOpen W U → ∃ (ψ : ℕ → ℕ) (K : Set (Eucl P)) (B : ℝ≥0∞) (T' : CurrentOn U (m + 1)) (T'j : ℕ → CurrentOn U (m + 1)), StrictMono ψ ∧ IsCompact K ∧ K ⊆ U ∧ B ≠ ∞ ∧ (∀ j, CurrentOn.IsIntegerMultiplicity (T'j j)) ∧ (∀ j, CurrentOn.IsIntegerMultiplicity (T'j j).boundary) ∧ (∀ j, (T'j j).support ⊆ K) ∧ (∀ j, (T'j j).mass + (T'j j).boundary.mass ≤ B) ∧ WeaklyConvergesOn T'j T' ∧ ∀ (j : ℕ) (R : CurrentOn U (m + 1 + 1)) (S : CurrentOn U (m + 1)), CurrentOn.IsIntegerMultiplicity R → CurrentOn.IsIntegerMultiplicity S → (∀ ω, T'j j ω - T' ω = R.boundary ω + S ω) → CurrentOn.flatDistance W (Tj (ψ j)) T ≤ S.massOn W + R.massOn W := by
  have aux_representation_unique : ∀ (P n : ℕ) (U : Set (Eucl P)), IsOpen U → ∀ (X : CurrentOn U n) (μ₁ μ₂ : Measure (Eucl P)) (v₁ v₂ : Eucl P → NVector (Eucl P) n), CurrentOn.IsMeasureRepresentation X μ₁ v₁ → CurrentOn.IsMeasureRepresentation X μ₂ v₂ → ∀ A : Set (Eucl P), MeasurableSet A → ∀ ω : TestFormOn U n, ∫ x in A, v₁ x ((ω : EuclideanForm (Eucl P) n) x) ∂μ₁ = ∫ x in A, v₂ x ((ω : EuclideanForm (Eucl P) n) x) ∂μ₂ := by
    have aux_covector_expansion : ∀ (P k : ℕ) (α : Covector (Eucl P) k), α = ∑ β : IncreasingMultiIndex k P, euclideanCovectorCoordinate α β • wedgeCovectors k (fun j => EuclideanSpace.proj (β j)) := by
      intro P k α
      classical
      set e : (Fin k → Fin P) → Fin k → Eucl P := fun v j => EuclideanSpace.single (v j) 1
      set R : Covector (Eucl P) k := ∑ β : IncreasingMultiIndex k P,
        euclideanCovectorCoordinate α β • wedgeCovectors k (fun j => EuclideanSpace.proj (β j)) with hR
      have hK : ∀ β γ : IncreasingMultiIndex k P,
          wedgeCovectors k (fun j => EuclideanSpace.proj (β j)) (e γ) = if β = γ then 1 else 0 := by
        intro β γ
        rw [wedgeCovectors_apply_det]
        split_ifs with hβγ
        · subst hβγ
          convert Matrix.det_one (n := Fin k) (R := ℝ)
          ext i j
          simp [e, Matrix.one_apply, PiLp.single_apply, β.injective.eq_iff]
        · obtain ⟨j₀, hj₀⟩ : ∃ j₀, ∀ i, γ j₀ ≠ β i := by
            by_contra! h
            apply hβγ
            symm
            rw [← OrderEmbedding.range_inj_of_wellFoundedLT]
            have hsub : Set.range γ ⊆ Set.range β := by
              rintro _ ⟨j, rfl⟩
              obtain ⟨i, hi⟩ := h j
              exact ⟨i, hi.symm⟩
            refine Set.eq_of_subset_of_ncard_le hsub ?_ (Set.finite_range β)
            rw [Set.ncard_range_of_injective β.injective, Set.ncard_range_of_injective γ.injective]
          exact Matrix.det_eq_zero_of_column_eq_zero j₀ fun i => by
            simp [e, PiLp.single_apply, (hj₀ i).symm]
      have h1 : ∀ γ : IncreasingMultiIndex k P, R (e γ) = α (e γ) := by
        intro γ
        rw [hR, ContinuousAlternatingMap.sum_apply]
        simp only [ContinuousAlternatingMap.smul_apply, hK, smul_eq_mul, mul_ite, mul_one, mul_zero,
          Finset.sum_ite_eq', Finset.mem_univ, ite_true]
        rfl
      have h2 : ∀ v : Fin k → Fin P, Function.Injective v → R (e v) = α (e v) := by
        intro v hv
        have hsm : StrictMono (v ∘ Tuple.sort v) :=
          (Tuple.monotone_sort v).strictMono_of_injective (hv.comp (Tuple.sort v).injective)
        have hγ := h1 (OrderEmbedding.ofStrictMono _ hsm)
        have heq : e (OrderEmbedding.ofStrictMono _ hsm) = e v ∘ Tuple.sort v := rfl
        rw [heq, ← ContinuousAlternatingMap.coe_toAlternatingMap R,
          ← ContinuousAlternatingMap.coe_toAlternatingMap α, AlternatingMap.map_perm,
          AlternatingMap.map_perm] at hγ
        exact smul_left_cancel _ hγ
      symm
      apply ContinuousAlternatingMap.toAlternatingMap_injective
      refine Module.Basis.ext_alternating (EuclideanSpace.basisFun (Fin P) ℝ).toBasis fun v hv => ?_
      simp only [OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply,
        ContinuousAlternatingMap.coe_toAlternatingMap]
      exact h2 v hv
    have aux_integrableOn_apply : ∀ (P k : ℕ) (U : Set (Eucl P)), IsOpen U → ∀ (μ : Measure (Eucl P)) (v : Eucl P → NVector (Eucl P) k), (∀ ω : TestFormOn U k, Integrable (fun x => v x ((ω : EuclideanForm (Eucl P) k) x)) μ) → ∀ L : Set (Eucl P), IsCompact L → L ⊆ U → ∀ c : Covector (Eucl P) k, IntegrableOn (fun x => v x c) L μ := by
      intro P k U hU μ v hv L hL hLU c
      obtain ⟨δ, hδ, hδU⟩ := hL.exists_cthickening_subset_open hU hLU
      obtain ⟨χ, hχ, -, hχs, hχ1⟩ := exists_contDiff_support_eq_eq_one_iff (n := (⊤ : ℕ∞))
        (isOpen_thickening (δ := δ) (E := L)) hL.isClosed (self_subset_thickening hδ L)
      have hχt : tsupport χ ⊆ cthickening δ L := by
        rw [tsupport, hχs]
        exact closure_thickening_subset_cthickening δ L
      let ω : EuclideanForm (Eucl P) k := fun x => χ x • c
      have hωt : tsupport ω ⊆ tsupport χ := tsupport_smul_subset_left χ fun _ => c
      have hω : ω ∈ TestFormOn U k := by
        refine ⟨⟨hχ.smul contDiff_const, ?_⟩, hωt.trans (hχt.trans hδU)⟩
        exact hL.cthickening.of_isClosed_subset (isClosed_tsupport _) (hωt.trans hχt)
      have h4 : Integrable (fun x => χ x * v x c) μ := by
        simpa [ω, map_smul, smul_eq_mul] using hv ⟨ω, hω⟩
      refine (h4.integrableOn (s := L)).congr_fun (fun x hx => ?_) hL.isClosed.measurableSet
      simp [(hχ1 x).1 hx]
    have aux_smooth_to_bounded : ∀ (P : ℕ) (μ₁ μ₂ : Measure (Eucl P)) (g₁ g₂ : Eucl P → ℝ), Integrable g₁ μ₁ → Integrable g₂ μ₂ → ∀ O : Set (Eucl P), IsOpen O → (∀ φ : Eucl P → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ O → ∫ x, φ x * g₁ x ∂μ₁ = ∫ x, φ x * g₂ x ∂μ₂) → ∀ h : Eucl P → ℝ, Measurable h → (∃ C : ℝ, ∀ x, |h x| ≤ C) → (∀ x, x ∉ O → h x = 0) → ∫ x, h x * g₁ x ∂μ₁ = ∫ x, h x * g₂ x ∂μ₂ := by
      intro P μ₁ μ₂ g₁ g₂ hg₁ hg₂ O hO H h hh ⟨C, hC⟩ hhO
      have split : ∀ (μ : Measure (Eucl P)) (g : Eucl P → ℝ), Integrable g μ →
          ∀ f : Eucl P → ℝ, Measurable f → ∀ D : ℝ, (∀ x, |f x| ≤ D) →
            ∫ x, f x ∂(μ.withDensity fun x => ENNReal.ofReal (g x)) -
              ∫ x, f x ∂(μ.withDensity fun x => ENNReal.ofReal (-g x)) = ∫ x, f x * g x ∂μ := by
        intro μ g hg f hf D hD
        have hb : ∀ {ρ : Measure (Eucl P)}, ∀ᵐ x ∂ρ, ‖f x‖ ≤ D :=
          Eventually.of_forall fun x => by simpa [Real.norm_eq_abs] using hD x
        have hmax : ∀ t : ℝ, ENNReal.ofReal (max t 0) = ENNReal.ofReal t := by
          intro t
          rcases le_total t 0 with ht | ht
          · rw [max_eq_right ht, ENNReal.ofReal_zero, ENNReal.ofReal_of_nonpos ht]
          · rw [max_eq_left ht]
        have hpos : ∀ u : Eucl P → ℝ, Integrable u μ →
            ∫ x, f x ∂(μ.withDensity fun x => ENNReal.ofReal (u x)) = ∫ x, max (u x) 0 * f x ∂μ := by
          intro u hu
          have : IsFiniteMeasure (μ.withDensity fun x => ENNReal.ofReal (u x)) :=
            isFiniteMeasure_withDensity_ofReal hu.2
          have hρ : AEMeasurable (fun x => ENNReal.ofReal (u x)) μ :=
            ENNReal.measurable_ofReal.comp_aemeasurable hu.aemeasurable
          have e₁ : ∫⁻ x, ENNReal.ofReal (f x) ∂(μ.withDensity fun x => ENNReal.ofReal (u x)) =
              ∫⁻ x, ENNReal.ofReal (max (u x) 0 * f x) ∂μ := by
            rw [lintegral_withDensity_eq_lintegral_mul₀ hρ hf.ennreal_ofReal.aemeasurable]
            refine lintegral_congr fun x => ?_
            rw [Pi.mul_apply, ENNReal.ofReal_mul (le_max_right _ _), hmax]
          have e₂ : ∫⁻ x, ENNReal.ofReal (-f x) ∂(μ.withDensity fun x => ENNReal.ofReal (u x)) =
              ∫⁻ x, ENNReal.ofReal (-(max (u x) 0 * f x)) ∂μ := by
            have hnf : AEMeasurable (fun x => ENNReal.ofReal (-f x)) μ :=
              hf.neg.ennreal_ofReal.aemeasurable
            rw [lintegral_withDensity_eq_lintegral_mul₀ hρ hnf]
            refine lintegral_congr fun x => ?_
            rw [Pi.mul_apply, ← mul_neg, ENNReal.ofReal_mul (le_max_right _ _), hmax]
          rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part
              (Integrable.of_bound hf.aestronglyMeasurable D hb),
            integral_eq_lintegral_pos_part_sub_lintegral_neg_part
              (hu.pos_part.mul_bdd hf.aestronglyMeasurable hb), e₁, e₂]
        rw [hpos g hg, hpos (fun x => -g x) hg.neg,
          ← integral_sub (hg.pos_part.mul_bdd hf.aestronglyMeasurable hb)
            (hg.neg_part.mul_bdd hf.aestronglyMeasurable hb)]
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        have := max_zero_sub_max_neg_zero_eq_self (g x)
        simp only
        linear_combination (f x) * this
      set m₁ : Measure (Eucl P) := (μ₁.withDensity fun x => ENNReal.ofReal (g₁ x)) +
        μ₂.withDensity fun x => ENNReal.ofReal (-g₂ x) with hm₁
      set m₂ : Measure (Eucl P) := (μ₁.withDensity fun x => ENNReal.ofReal (-g₁ x)) +
        μ₂.withDensity fun x => ENNReal.ofReal (g₂ x) with hm₂
      have : IsFiniteMeasure (μ₁.withDensity fun x => ENNReal.ofReal (g₁ x)) :=
        isFiniteMeasure_withDensity_ofReal hg₁.2
      have : IsFiniteMeasure (μ₁.withDensity fun x => ENNReal.ofReal (-g₁ x)) :=
        isFiniteMeasure_withDensity_ofReal hg₁.neg.2
      have : IsFiniteMeasure (μ₂.withDensity fun x => ENNReal.ofReal (g₂ x)) :=
        isFiniteMeasure_withDensity_ofReal hg₂.2
      have : IsFiniteMeasure (μ₂.withDensity fun x => ENNReal.ofReal (-g₂ x)) :=
        isFiniteMeasure_withDensity_ofReal hg₂.neg.2
      have : IsFiniteMeasure m₁ := by rw [hm₁]; infer_instance
      have : IsFiniteMeasure m₂ := by rw [hm₂]; infer_instance
      have star : ∀ f : Eucl P → ℝ, Measurable f → ∀ D : ℝ, (∀ x, |f x| ≤ D) →
          ∫ x, f x ∂m₁ - ∫ x, f x ∂m₂ = ∫ x, f x * g₁ x ∂μ₁ - ∫ x, f x * g₂ x ∂μ₂ := by
        intro f hf D hD
        have hb : ∀ {ρ : Measure (Eucl P)}, ∀ᵐ x ∂ρ, ‖f x‖ ≤ D :=
          Eventually.of_forall fun x => by simpa [Real.norm_eq_abs] using hD x
        have i : ∀ (ρ : Measure (Eucl P)) [IsFiniteMeasure ρ], Integrable f ρ :=
          fun ρ _ => Integrable.of_bound hf.aestronglyMeasurable D hb
        rw [hm₁, hm₂, integral_add_measure (i _) (i _), integral_add_measure (i _) (i _),
          ← split μ₁ g₁ hg₁ f hf D hD, ← split μ₂ g₂ hg₂ f hf D hD]
        ring
      have agree : ∀ φ : Eucl P → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ O →
          ∫ x, φ x ∂m₁ = ∫ x, φ x ∂m₂ := by
        intro φ hφ hφc hφO
        obtain ⟨D, hD⟩ := hφ.continuous.bounded_above_of_compact_support hφc
        have := star φ hφ.continuous.measurable D fun x => by simpa [Real.norm_eq_abs] using hD x
        rw [H φ hφ hφc hφO, sub_self, sub_eq_zero] at this
        exact this
      have le_of_agree : ∀ (ρ₁ ρ₂ : Measure (Eucl P)) [IsFiniteMeasure ρ₁] [IsFiniteMeasure ρ₂],
          (∀ φ : Eucl P → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ O →
            ∫ x, φ x ∂ρ₁ = ∫ x, φ x ∂ρ₂) →
          ∀ V : Set (Eucl P), IsOpen V → V ⊆ O → ρ₁ V ≤ ρ₂ V := by
        intro ρ₁ ρ₂ _ _ hρ V hV hVO
        rw [hV.measure_eq_iSup_isCompact ρ₁]
        refine iSup_le fun K => iSup_le fun hKV => iSup_le fun hK => ?_
        obtain ⟨V', hV'o, hKV', hV'V, hV'c⟩ := exists_open_between_and_isCompact_closure hK hV hKV
        obtain ⟨φ, hφs, hφr, hφsupp, hφ1⟩ := exists_contDiff_support_eq_eq_one_iff (n := (⊤ : ℕ∞))
          hV'o hK.isClosed hKV'
        have hφ01 : ∀ x, φ x ∈ Icc (0 : ℝ) 1 := fun x => hφr (mem_range_self x)
        have hφK : ∀ x ∈ K, φ x = 1 := fun x hx => (hφ1 x).1 hx
        have hφts : tsupport φ ⊆ closure V' := by rw [tsupport, hφsupp]
        have hφc : HasCompactSupport φ := hV'c.of_isClosed_subset (isClosed_tsupport _) hφts
        have hφV : tsupport φ ⊆ V := hφts.trans hV'V
        have hφi : ∀ (ρ : Measure (Eucl P)) [IsFiniteMeasure ρ], Integrable φ ρ := by
          intro ρ _
          refine Integrable.of_bound hφs.continuous.aestronglyMeasurable 1
            (Eventually.of_forall fun x => ?_)
          rw [Real.norm_eq_abs, abs_le]
          exact ⟨by linarith only [(hφ01 x).1], (hφ01 x).2⟩
        have h₁ : ρ₁.real K ≤ ∫ x, φ x ∂ρ₁ := by
          rw [← integral_indicator_one hK.measurableSet]
          refine integral_mono ((integrable_const (1 : ℝ)).indicator hK.measurableSet) (hφi ρ₁)
            fun x => ?_
          by_cases hx : x ∈ K
          · simp [Set.indicator_of_mem hx, hφK x hx]
          · simp [Set.indicator_of_notMem hx, (hφ01 x).1]
        have h₂ : ∫ x, φ x ∂ρ₂ ≤ ρ₂.real V := by
          rw [← integral_indicator_one hV.measurableSet]
          refine integral_mono (hφi ρ₂) ((integrable_const (1 : ℝ)).indicator hV.measurableSet)
            fun x => ?_
          by_cases hx : x ∈ V
          · simp [Set.indicator_of_mem hx, (hφ01 x).2]
          · have : φ x = 0 := image_eq_zero_of_notMem_tsupport fun hx' => hx (hφV hx')
            simp [Set.indicator_of_notMem hx, this]
        have := h₁.trans ((hρ φ hφs hφc (hφV.trans hVO)).le.trans h₂)
        exact (ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)).1 this
      have eq_open : ∀ V : Set (Eucl P), IsOpen V → V ⊆ O → m₁ V = m₂ V := fun V hV hVO =>
        le_antisymm (le_of_agree m₁ m₂ agree V hV hVO)
          (le_of_agree m₂ m₁ (fun φ hφ hφc hφO => (agree φ hφ hφc hφO).symm) V hV hVO)
      have hrestr : m₁.restrict O = m₂.restrict O := by
        refine ext_of_generate_finite {s | IsOpen s} BorelSpace.measurable_eq isPiSystem_isOpen
          (fun s hs => ?_) ?_
        · have hs' : IsOpen s := hs
          rw [Measure.restrict_apply hs'.measurableSet, Measure.restrict_apply hs'.measurableSet]
          exact eq_open _ (hs'.inter hO) inter_subset_right
        · rw [Measure.restrict_apply_univ, Measure.restrict_apply_univ]
          exact eq_open O hO subset_rfl
      have hint : ∫ x, h x ∂m₁ = ∫ x, h x ∂m₂ := by
        rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (μ := m₁) hhO,
          ← setIntegral_eq_integral_of_forall_compl_eq_zero (μ := m₂) hhO, hrestr]
      have := star h hh C hC
      rw [hint, sub_self] at this
      exact sub_eq_zero.1 this.symm
    have aux_representation_unique_general :
        ∀ (P k : ℕ) (U : Set (Eucl P)), IsOpen U → ∀ (μ₁ μ₂ : Measure (Eucl P))
          (v₁ v₂ : Eucl P → NVector (Eucl P) k),
          (∀ ω : TestFormOn U k,
            Integrable (fun x => v₁ x ((ω : EuclideanForm (Eucl P) k) x)) μ₁) →
          (∀ ω : TestFormOn U k,
            Integrable (fun x => v₂ x ((ω : EuclideanForm (Eucl P) k) x)) μ₂) →
          ∀ W : Set (Eucl P), IsOpen W →
          (∀ ω : TestFormOn U k, tsupport (ω : EuclideanForm (Eucl P) k) ⊆ W →
            ∫ x, v₁ x ((ω : EuclideanForm (Eucl P) k) x) ∂μ₁ =
              ∫ x, v₂ x ((ω : EuclideanForm (Eucl P) k) x) ∂μ₂) →
          ∀ A : Set (Eucl P), MeasurableSet A → ∀ ω : TestFormOn U k,
            tsupport (ω : EuclideanForm (Eucl P) k) ⊆ W →
            ∫ x in A, v₁ x ((ω : EuclideanForm (Eucl P) k) x) ∂μ₁ =
              ∫ x in A, v₂ x ((ω : EuclideanForm (Eucl P) k) x) ∂μ₂ := by
      intro P k U hU μ₁ μ₂ v₁ v₂ hint₁ hint₂ W hW heq A hA ω hωW
      have hωs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (ω : EuclideanForm (Eucl P) k) :=
        ω.property.1.1
      have hωc : HasCompactSupport (ω : EuclideanForm (Eucl P) k) := ω.property.1.2
      obtain ⟨O, hO, hωO, hOUW, hOc⟩ := exists_open_between_and_isCompact_closure hωc.isCompact
        (hU.inter hW) (subset_inter ω.property.2 hωW)
      have hOU : closure O ⊆ U := hOUW.trans inter_subset_left
      have hOW : closure O ⊆ W := hOUW.trans inter_subset_right
      have hOm : MeasurableSet (closure O) := isClosed_closure.measurableSet
      have hωz : ∀ x, x ∉ O → (ω : EuclideanForm (Eucl P) k) x = 0 :=
        fun x hx => image_eq_zero_of_notMem_tsupport fun h => hx (hωO h)
      let dx : IncreasingMultiIndex k P → Covector (Eucl P) k :=
        fun β => wedgeCovectors k fun j => EuclideanSpace.proj (β j)
      let g : (Eucl P → NVector (Eucl P) k) → IncreasingMultiIndex k P → Eucl P → ℝ :=
        fun v β => (closure O).indicator fun x => v x (dx β)
      have hg : ∀ (μ : Measure (Eucl P)) (v : Eucl P → NVector (Eucl P) k),
          (∀ ω : TestFormOn U k,
            Integrable (fun x => v x ((ω : EuclideanForm (Eucl P) k) x)) μ) →
          ∀ β, Integrable (g v β) μ := fun μ v hv β =>
        (aux_integrableOn_apply P k U hU μ v hv (closure O) hOc hOU
          (dx β)).integrable_indicator hOm
      have hsmooth : ∀ β, ∀ φ : Eucl P → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ →
          HasCompactSupport φ → tsupport φ ⊆ O →
          ∫ x, φ x * g v₁ β x ∂μ₁ = ∫ x, φ x * g v₂ β x ∂μ₂ := by
        intro β φ hφ hφc hφO
        have hφs : tsupport (fun x => φ x • dx β) ⊆ closure O :=
          (tsupport_smul_subset_left φ fun _ => dx β).trans (hφO.trans subset_closure)
        let η : TestFormOn U k := ⟨fun x => φ x • dx β,
          ⟨⟨hφ.smul contDiff_const, hφc.smul_right⟩, hφs.trans hOU⟩⟩
        have hη : ∀ (v : Eucl P → NVector (Eucl P) k) (x : Eucl P),
            v x ((η : EuclideanForm (Eucl P) k) x) = φ x * g v β x := by
          intro v x
          change v x (φ x • dx β) = φ x * (closure O).indicator (fun x => v x (dx β)) x
          rw [map_smul, smul_eq_mul]
          by_cases hx : x ∈ closure O
          · rw [indicator_of_mem hx]
          · rw [indicator_of_notMem hx,
              image_eq_zero_of_notMem_tsupport fun h => hx (subset_closure (hφO h)), zero_mul,
              mul_zero]
        simp_rw [← hη]
        exact heq η (hφs.trans hOW)
      have hbdd : ∀ β, ∀ h : Eucl P → ℝ, Measurable h → (∃ C : ℝ, ∀ x, |h x| ≤ C) →
          (∀ x, x ∉ O → h x = 0) → ∫ x, h x * g v₁ β x ∂μ₁ = ∫ x, h x * g v₂ β x ∂μ₂ :=
        fun β => aux_smooth_to_bounded P μ₁ μ₂ _ _ (hg μ₁ v₁ hint₁ β)
          (hg μ₂ v₂ hint₂ β) O hO (hsmooth β)
      let a : IncreasingMultiIndex k P → Eucl P → ℝ := fun β =>
        A.indicator fun x => euclideanCovectorCoordinate ((ω : EuclideanForm (Eucl P) k) x) β
      have hac : ∀ β, Continuous fun x =>
          euclideanCovectorCoordinate ((ω : EuclideanForm (Eucl P) k) x) β := fun β =>
        hωs.continuous.eval_const _
      have ham : ∀ β, Measurable (a β) := fun β => (hac β).measurable.indicator hA
      have hab : ∀ β, ∃ C : ℝ, ∀ x, ‖a β x‖ ≤ C := by
        intro β
        obtain ⟨C, hC⟩ := (hac β).bounded_above_of_compact_support
          (hωc.comp_left (g := fun α => euclideanCovectorCoordinate α β) rfl)
        exact ⟨C, fun x => (norm_indicator_le_norm_self _ x).trans (hC x)⟩
      have ha0 : ∀ β x, x ∉ O → a β x = 0 := by
        intro β x hx
        simp [a, euclideanCovectorCoordinate, hωz x hx]
      have hpt : ∀ (v : Eucl P → NVector (Eucl P) k) (x : Eucl P),
          A.indicator (fun x => v x ((ω : EuclideanForm (Eucl P) k) x)) x =
            ∑ β, a β x * g v β x := by
        intro v x
        by_cases hxO : x ∈ closure O
        · by_cases hxA : x ∈ A
          · simp only [a, g, indicator_of_mem hxA, indicator_of_mem hxO]
            conv_lhs => rw [aux_covector_expansion P k
              ((ω : EuclideanForm (Eucl P) k) x)]
            simp only [map_sum, map_smul, smul_eq_mul, dx]
          · simp [a, indicator_of_notMem hxA]
        · simp [g, hxO, hωz x fun h => hxO (subset_closure h)]
      have hsum : ∀ (μ : Measure (Eucl P)) (v : Eucl P → NVector (Eucl P) k),
          (∀ ω : TestFormOn U k,
            Integrable (fun x => v x ((ω : EuclideanForm (Eucl P) k) x)) μ) →
          ∫ x in A, v x ((ω : EuclideanForm (Eucl P) k) x) ∂μ =
            ∑ β, ∫ x, a β x * g v β x ∂μ := by
        intro μ v hv
        rw [← integral_indicator hA]
        calc ∫ x, A.indicator (fun x => v x ((ω : EuclideanForm (Eucl P) k) x)) x ∂μ
            = ∫ x, ∑ β, a β x * g v β x ∂μ := integral_congr_ae (Eventually.of_forall (hpt v))
          _ = ∑ β, ∫ x, a β x * g v β x ∂μ := integral_finsetSum _ fun β _ => by
              obtain ⟨C, hC⟩ := hab β
              exact (hg μ v hv β).bdd_mul (ham β).aestronglyMeasurable (Eventually.of_forall hC)
      rw [hsum μ₁ v₁ hint₁, hsum μ₂ v₂ hint₂]
      refine Finset.sum_congr rfl fun β _ => hbdd β (a β) (ham β) ?_ (ha0 β)
      obtain ⟨C, hC⟩ := hab β
      exact ⟨C, fun x => (Real.norm_eq_abs (a β x)).symm.le.trans (hC x)⟩
    intro P n U hU X μ₁ μ₂ v₁ v₂ h₁ h₂ A hA ω
    exact aux_representation_unique_general P n U hU μ₁ μ₂ v₁ v₂ (fun ω => (h₁ ω).1) (fun ω => (h₂ ω).1) univ isOpen_univ
      (fun ω _ => (h₁ ω).2.symm.trans (h₂ ω).2) A hA ω (subset_univ _)
  have aux_tau_current : ∀ (P n : ℕ) (U : Set (Eucl P)), IsOpen U → ∀ (M : Set (Eucl P)) (θ : Eucl P → ℝ) (ξ : Eucl P → NVector (Eucl P) n), IsRectifiableTriple U n M θ ξ → (∃ Y : CurrentOn U n, ∀ ω : TestFormOn U n, Y ω = rectifiableCurrentIntegral n M θ ξ ω) ∧ ∀ X : CurrentOn U n, (∀ ω : TestFormOn U n, X ω = rectifiableCurrentIntegral n M θ ξ ω) → CurrentOn.IsMeasureRepresentation X ((μHE[n] : Measure (Eucl P)).restrict M) (fun x => θ x • ξ x) := by
    clear * -
    intro P n U hU M θ ξ hM
    set H : Measure (Eucl P) := (μHE[n] : Measure (Eucl P)) with hHdef
    have hξ : ∀ᵐ x ∂(H.restrict M), ∀ α : Covector (Eucl P) n, |ξ x α| ≤ ‖α‖ := by
      filter_upwards [hM.orients] with x hx α
      obtain ⟨τ, hτ, -, hξx⟩ := hx
      have hτn : ∀ i, ‖τ i‖ = 1 := hτ.1
      have hb : |α τ| ≤ ‖α‖ := by
        have := α.le_opNorm τ
        simpa [hτn, Real.norm_eq_abs] using this
      rcases hξx with h | h
      · rw [h, simpleNVector_apply]; exact hb
      · rw [h, neg_apply, simpleNVector_apply, abs_neg]; exact hb
    have hdom : ∀ (ω : TestFormOn U n) (K : Set (Eucl P)) (c : ℝ), IsCompact K → K ⊆ U →
        tsupport (ω : EuclideanForm (Eucl P) n) ⊆ K →
        (∀ x ∈ K, ‖(ω : EuclideanForm (Eucl P) n) x‖ ≤ c) →
        Integrable (fun x => θ x * ξ x ((ω : EuclideanForm (Eucl P) n) x)) (H.restrict M) ∧
        |∫ x in M, θ x * ξ x ((ω : EuclideanForm (Eucl P) n) x) ∂H| ≤ c * ∫ x in M ∩ K, θ x ∂H := by
      intro ω K c hK hKU hsupp hc
      have hθK : IntegrableOn θ (M ∩ K) H := hM.integrableOn K hK hKU
      have hKm : MeasurableSet K := hK.isClosed.measurableSet
      have hzero : ∀ x, x ∉ K → θ x * ξ x ((ω : EuclideanForm (Eucl P) n) x) = 0 := by
        intro x hx
        rw [image_eq_zero_of_notMem_tsupport (fun h => hx (hsupp h)), map_zero, mul_zero]
      have hrestr : (H.restrict M).restrict K = H.restrict (M ∩ K) := by
        rw [Measure.restrict_restrict hKm, inter_comm]
      have hmeas : AEStronglyMeasurable (fun x => θ x * ξ x ((ω : EuclideanForm (Eucl P) n) x))
          (H.restrict (M ∩ K)) := by
        have h1 : AEStronglyMeasurable θ (H.restrict (M ∩ K)) := hθK.aestronglyMeasurable
        have h2 : AEStronglyMeasurable ξ (H.restrict (M ∩ K)) :=
          hM.aestronglyMeasurable.mono_measure (Measure.restrict_mono inter_subset_left le_rfl)
        have : SecondCountableTopologyEither (Eucl P) (Covector (Eucl P) n) :=
          secondCountableTopologyEither_of_left _ _
        have h3 : AEStronglyMeasurable (fun x => (ω : EuclideanForm (Eucl P) n) x)
            (H.restrict (M ∩ K)) := (ω.2.1.1.continuous).aestronglyMeasurable
        exact h1.mul (isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable (h2.prodMk h3))
      have hbound : ∀ᵐ x ∂(H.restrict (M ∩ K)),
          ‖θ x * ξ x ((ω : EuclideanForm (Eucl P) n) x)‖ ≤ c * θ x := by
        have hξK : ∀ᵐ x ∂(H.restrict (M ∩ K)), ∀ α : Covector (Eucl P) n, |ξ x α| ≤ ‖α‖ :=
          ae_restrict_of_ae_restrict_of_subset inter_subset_left hξ
        filter_upwards [hξK, ae_restrict_mem₀ (hM.nullMeasurableSet.inter hKm.nullMeasurableSet)]
          with x hx hxMK
        have hθpos : 0 < θ x := hM.pos x hxMK.1
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos hθpos, mul_comm c]
        exact mul_le_mul_of_nonneg_left ((hx _).trans (hc x hxMK.2)) hθpos.le
      have hintK : Integrable (fun x => θ x * ξ x ((ω : EuclideanForm (Eucl P) n) x))
          (H.restrict (M ∩ K)) := Integrable.mono' (hθK.const_mul c) hmeas hbound
      have hint : Integrable (fun x => θ x * ξ x ((ω : EuclideanForm (Eucl P) n) x))
          (H.restrict M) := by
        apply IntegrableOn.integrable_of_forall_notMem_eq_zero (s := K)
        · rw [IntegrableOn, hrestr]; exact hintK
        · exact hzero
      refine ⟨hint, ?_⟩
      have hsplit : ∫ x in M, θ x * ξ x ((ω : EuclideanForm (Eucl P) n) x) ∂H =
          ∫ x in M ∩ K, θ x * ξ x ((ω : EuclideanForm (Eucl P) n) x) ∂H := by
        have h0 : ∫ x in M \ K, θ x * ξ x ((ω : EuclideanForm (Eucl P) n) x) ∂H = 0 :=
          setIntegral_eq_zero_of_forall_eq_zero (fun x hx => hzero x hx.2)
        rw [← integral_inter_add_sdiff hKm hint, h0, add_zero]
      rw [hsplit, ← Real.norm_eq_abs]
      calc ‖∫ x in M ∩ K, θ x * ξ x ((ω : EuclideanForm (Eucl P) n) x) ∂H‖
          ≤ ∫ x in M ∩ K, c * θ x ∂H := norm_integral_le_of_norm_le (hθK.const_mul c) hbound
        _ = c * ∫ x in M ∩ K, θ x ∂H := integral_const_mul c _
    have hint : ∀ ω : TestFormOn U n,
        Integrable (fun x => θ x * ξ x ((ω : EuclideanForm (Eucl P) n) x)) (H.restrict M) := by
      intro ω
      obtain ⟨c, hc⟩ := ω.2.1.2.exists_bound_of_continuous ω.2.1.1.continuous
      exact (hdom ω _ c ω.2.1.2 ω.2.2 subset_rfl (fun x _ => hc x)).1
    refine ⟨?_, ?_⟩
    · let L : TestFormOn U n →ₗ[ℝ] ℝ :=
        { toFun := fun ω => rectifiableCurrentIntegral n M θ ξ ω
          map_add' := by
            intro ω η
            unfold rectifiableCurrentIntegral
            rw [← integral_add (hint ω) (hint η)]
            congr 1
            funext x
            simp [mul_add]
          map_smul' := by
            intro c ω
            unfold rectifiableCurrentIntegral
            rw [RingHom.id_apply, smul_eq_mul, ← integral_const_mul]
            congr 1
            funext x
            simp only [Submodule.coe_smul, Pi.smul_apply, map_smul, smul_eq_mul]
            ring }
      refine ⟨⟨L, fun ωs hωs => ?_⟩, fun ω => rfl⟩
      obtain ⟨K, hK, hKU, hsupp, -, hunif⟩ := hωs
      have hu := Metric.tendstoUniformlyOn_iff.1 (hunif 0)
      set I : ℝ := ∫ x in M ∩ K, θ x ∂H with hIdef
      have hI : 0 ≤ I := by
        apply integral_nonneg_of_ae
        filter_upwards [ae_restrict_mem₀ (hM.nullMeasurableSet.inter hK.isClosed.measurableSet.nullMeasurableSet)] with x hx
        exact (hM.pos x hx.1).le
      rw [Metric.tendsto_atTop]
      intro ε hε
      have hε' : 0 < ε / (I + 1) := div_pos hε (add_pos_of_nonneg_of_pos hI one_pos)
      obtain ⟨N, hN⟩ := eventually_atTop.1 (hu _ hε')
      refine ⟨N, fun j hj => ?_⟩
      have hcj : ∀ x ∈ K, ‖((ωs j : TestFormOn U n) : EuclideanForm (Eucl P) n) x‖ ≤ ε / (I + 1) := by
        intro x hx
        have := hN j hj x hx
        rw [dist_comm, dist_eq_norm] at this
        simpa [norm_iteratedFDeriv_zero] using this.le
      have hb := (hdom (ωs j) K (ε / (I + 1)) hK hKU (hsupp j) hcj).2
      rw [Real.dist_eq, sub_zero]
      calc |L (ωs j)| = |∫ x in M, θ x * ξ x (((ωs j : TestFormOn U n) : EuclideanForm (Eucl P) n) x) ∂H| := rfl
        _ ≤ ε / (I + 1) * I := hb
        _ < ε := by
          rw [div_mul_eq_mul_div, div_lt_iff₀ (add_pos_of_nonneg_of_pos hI one_pos)]
          exact mul_lt_mul_of_pos_left (lt_add_one I) hε
    · intro X hX ω
      refine ⟨?_, ?_⟩
      · simpa using hint ω
      · rw [hX ω]
        unfold rectifiableCurrentIntegral
        simp [hHdef]
  have aux_tau_restriction : ∀ (P n : ℕ) (U : Set (Eucl P)), IsOpen U → ∀ (X : CurrentOn U n) (M : Set (Eucl P)) (θ : Eucl P → ℝ) (ξ : Eucl P → NVector (Eucl P) n) (A : Set (Eucl P)), IsRectifiableTriple U n M θ ξ → (∀ ω : TestFormOn U n, X ω = rectifiableCurrentIntegral n M θ ξ ω) → MeasurableSet A → (∀ᵐ x ∂((μHE[n] : Measure (Eucl P)).restrict (M ∩ A)), ∀ Q : Submodule ℝ (Eucl P), HasWeightedApproximateTangentSpaceAt n M θ x Q → HasWeightedApproximateTangentSpaceAt n (M ∩ A) θ x Q) → IsRectifiableTriple U n (M ∩ A) θ ξ ∧ ∃ Y : CurrentOn U n, CurrentOn.IsRestriction X A Y ∧ ∀ ω : TestFormOn U n, Y ω = rectifiableCurrentIntegral n (M ∩ A) θ ξ ω := by
    clear * - aux_tau_current
    intro P n U hU X M θ ξ A hM hX hA htan
    have htri : IsRectifiableTriple U n (M ∩ A) θ ξ :=
      { subset := inter_subset_left.trans hM.subset
        nullMeasurableSet := hM.nullMeasurableSet.inter hA.nullMeasurableSet
        countablyRectifiable := hM.countablyRectifiable.mono inter_subset_left
        pos := fun x hx => hM.pos x hx.1
        integrableOn := fun K hK hKU =>
          (hM.integrableOn K hK hKU).mono_set (fun x hx => ⟨hx.1.1, hx.2⟩)
        aestronglyMeasurable :=
          hM.aestronglyMeasurable.mono_measure (Measure.restrict_mono inter_subset_left le_rfl)
        orients := by
          have h1 := ae_restrict_of_ae_restrict_of_subset (inter_subset_left (t := A)) hM.orients
          filter_upwards [h1, htan] with x hx hxt
          obtain ⟨τ, hτ, htang, hξx⟩ := hx
          exact ⟨τ, hτ, hxt _ htang, hξx⟩ }
    refine ⟨htri, ?_⟩
    obtain ⟨⟨Y, hY⟩, -⟩ := aux_tau_current P n U hU (M ∩ A) θ ξ htri
    have hrep := (aux_tau_current P n U hU M θ ξ hM).2 X hX
    refine ⟨Y, ⟨hA, _, _, hrep, fun ω => ?_⟩, hY⟩
    rw [hY ω, Measure.restrict_restrict hA, inter_comm A M]
    unfold rectifiableCurrentIntegral
    simp
  have aux_slice_boundary : ∀ (P m : ℕ) (U : Set (Eucl P)), IsOpen U → ∀ (X : CurrentOn U (m + 1)) (M : Set (Eucl P)) (θ : Eucl P → ℝ) (ξ : Eucl P → NVector (Eucl P) (m + 1)) (M' : Set (Eucl P)) (θ' : Eucl P → ℝ) (ξ' : Eucl P → NVector (Eucl P) m) (f : Eucl P → ℝ) (t : ℝ) (S : CurrentOn U m) (Y : CurrentOn U (m + 1)), IsRectifiableTriple U (m + 1) M θ ξ → (∀ ω : TestFormOn U (m + 1), X ω = rectifiableCurrentIntegral (m + 1) M θ ξ ω) → IsRectifiableTriple U m M' θ' ξ' → (∀ ω : TestFormOn U m, X.boundary ω = rectifiableCurrentIntegral m M' θ' ξ' ω) → CurrentOn.IsSlice X f t S → (∀ ω : TestFormOn U (m + 1), Y ω = rectifiableCurrentIntegral (m + 1) (M ∩ {x | t ≤ f x}) θ ξ ω) → ∀ ω : TestFormOn U m, Y.boundary ω = rectifiableCurrentIntegral m (M' ∩ {x | t ≤ f x}) θ' ξ' ω - S ω := by
    clear * - aux_tau_current aux_representation_unique
    intro P m U hU X M θ ξ M' θ' ξ' f t S Y hM hX hM' hX' hslice hY ω
    obtain ⟨A, B, hA, hB, hS⟩ := hslice
    set E : Set (Eucl P) := {x | x ∈ U ∧ f x < t} with hEdef
    have hEm : MeasurableSet E := hA.1
    have hformula : ∀ (k : ℕ) (Z Z' : CurrentOn U k) (N : Set (Eucl P)) (ϑ : Eucl P → ℝ)
        (ζ : Eucl P → NVector (Eucl P) k), IsRectifiableTriple U k N ϑ ζ →
        (∀ ω, Z ω = rectifiableCurrentIntegral k N ϑ ζ ω) → CurrentOn.IsRestriction Z E Z' →
        ∀ ω, Z' ω = rectifiableCurrentIntegral k (N ∩ E) ϑ ζ ω := by
      intro k Z Z' N ϑ ζ hN hZ hZ' ω
      obtain ⟨-, μ, v, hrep, hZ'eq⟩ := hZ'
      have hrep' := (aux_tau_current P k U hU N ϑ ζ hN).2 Z hZ
      rw [hZ'eq ω, aux_representation_unique P k U hU Z μ _ v _ hrep hrep' E hEm ω,
        Measure.restrict_restrict hEm, inter_comm E N]
      unfold rectifiableCurrentIntegral
      simp
    have hsplit : ∀ (k : ℕ) (N : Set (Eucl P)) (ϑ : Eucl P → ℝ) (ζ : Eucl P → NVector (Eucl P) k)
        (ω : TestFormOn U k), IsRectifiableTriple U k N ϑ ζ →
        rectifiableCurrentIntegral k N ϑ ζ ω = rectifiableCurrentIntegral k (N ∩ E) ϑ ζ ω + rectifiableCurrentIntegral k (N ∩ {x | t ≤ f x}) ϑ ζ ω := by
      intro k N ϑ ζ ω hN
      obtain ⟨⟨Z, hZ⟩, hrep⟩ := aux_tau_current P k U hU N ϑ ζ hN
      have hint : IntegrableOn (fun x => ϑ x * ζ x ((ω : EuclideanForm (Eucl P) k) x)) N
          (μHE[k] : Measure (Eucl P)) := by
        simpa [IntegrableOn] using ((hrep Z hZ) ω).1
      have hset : N \ E = N ∩ {x | t ≤ f x} := by
        ext x
        constructor
        · rintro ⟨hxN, hxE⟩
          exact ⟨hxN, not_lt.1 fun h => hxE ⟨hN.subset hxN, h⟩⟩
        · rintro ⟨hxN, hx⟩
          exact ⟨hxN, fun h => (not_lt.2 hx) h.2⟩
      unfold rectifiableCurrentIntegral
      rw [← hset]
      exact (integral_inter_add_sdiff hEm hint).symm
    have hAf := hformula (m + 1) X A M θ ξ hM hX hA
    have hBf := hformula m X.boundary B M' θ' ξ' hM' hX' hB
    have hXAY : ∀ η : TestFormOn U (m + 1), X η = A η + Y η := by
      intro η
      rw [hX η, hAf η, hY η]
      exact hsplit (m + 1) M θ ξ η hM
    have h1 : Y.boundary ω = X.boundary ω - A.boundary ω := by
      simp only [CurrentOn.boundary_apply]
      rw [hXAY]
      ring
    rw [h1, hS ω, hX' ω, hBf ω, hsplit m M' θ' ξ' ω hM']
    ring
  have aux_helly_selection : ∀ (F : ℕ → ℝ → ℝ≥0∞) (C : ℝ≥0∞), C ≠ ∞ → (∀ j, Antitone (F j)) → (∀ j t, F j t ≤ C) → ∃ (ψ : ℕ → ℕ) (D : Set ℝ), StrictMono ψ ∧ D.Countable ∧ ∀ s, s ∉ D → ∀ ε : ℝ≥0∞, 0 < ε → ∀ a, a < s → ∃ q₁ q₂ : ℝ, a < q₁ ∧ q₁ < s ∧ s < q₂ ∧ ∀ᶠ j in atTop, F (ψ j) q₁ ≤ F (ψ j) q₂ + ε := by
    clear * -
    intro F C hC hanti hle
    obtain ⟨G, ψ, hψ, hG⟩ := CompactSpace.tendsto_subseq (fun j (q : ℚ) => F j (q : ℝ))
    have hGq : ∀ q : ℚ, Tendsto (fun j => F (ψ j) (q : ℝ)) atTop (𝓝 (G q)) := fun q =>
      ((continuous_apply q).tendsto G).comp hG
    have hGanti : ∀ q r : ℚ, q ≤ r → G r ≤ G q := fun q r hqr =>
      le_of_tendsto_of_tendsto' (hGq r) (hGq q) (fun j => hanti _ (by exact_mod_cast hqr))
    have hGle : ∀ q, G q ≤ C := fun q => le_of_tendsto' (hGq q) (fun j => hle _ _)
    set H : ℝ → ℝ≥0∞ := fun t => ⨅ q : {q : ℚ // (q : ℝ) < t}, G q with hHdef
    have hHle : ∀ (t : ℝ) (q : ℚ), (q : ℝ) < t → H t ≤ G q := fun t q hq =>
      iInf_le (fun q : {q : ℚ // (q : ℝ) < t} => G q) ⟨q, hq⟩
    have hGleH : ∀ q : ℚ, G q ≤ H q := fun q =>
      le_iInf fun r => hGanti r q (by exact_mod_cast r.2.le)
    have hHanti : Antitone H := by
      intro t t' htt'
      exact le_iInf fun q => hHle t' q (lt_of_lt_of_le q.2 htt')
    refine ⟨ψ, {t | ¬ContinuousAt H t}, hψ, hHanti.countable_not_continuousAt, ?_⟩
    intro s hs ε hε a has
    have hcont : ContinuousAt H s := not_not.1 hs
    set ε' : ℝ≥0∞ := min ε 1 with hε'eq
    have hε'pos : 0 < ε' := lt_min hε one_pos
    have hε'ne : ε' ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _)
    set η : ℝ≥0∞ := ε' / 2 / 2 with hηdef
    have hηpos : 0 < η := ENNReal.div_pos (ENNReal.div_pos hε'pos.ne' ENNReal.ofNat_ne_top).ne' ENNReal.ofNat_ne_top
    have hηsum : η + η + (η + η) = ε' := by
      rw [hηdef, ENNReal.add_halves, ENNReal.add_halves]
    obtain ⟨q₀, hq₀⟩ := exists_rat_lt s
    have hHs : H s ≠ ∞ := ne_top_of_le_ne_top hC ((hHle s q₀ hq₀).trans (hGle q₀))
    have hnear := (ENNReal.tendsto_nhds hHs).1 hcont η hηpos
    obtain ⟨r, hr, hrH⟩ := Metric.eventually_nhds_iff.1 hnear
    obtain ⟨q₁, hq₁a, hq₁s⟩ := exists_rat_btwn (max_lt has (show s - r < s by linarith only [hr]))
    obtain ⟨q₂, hq₂s, hq₂r⟩ := exists_rat_btwn (show s < s + r / 2 by linarith only [hr])
    obtain ⟨q₃, hq₂q₃, hq₃r⟩ := exists_rat_btwn (show (q₂ : ℝ) < s + r by linarith only [hq₂r, hr])
    have hq₁d : dist (q₁ : ℝ) s < r := by
      rw [Real.dist_eq, abs_lt]; constructor <;> linarith only [le_max_right a (s - r), hq₁a, hq₁s, hr]
    have hq₃d : dist (q₃ : ℝ) s < r := by
      rw [Real.dist_eq, abs_lt]; constructor <;> linarith only [hq₂q₃, hq₂s, hq₃r, hr]
    have hG1 : G q₁ ≤ H s + η := (hGleH q₁).trans (hrH hq₁d).2
    have hG2 : H s ≤ G q₂ + η := by
      have h1 : H s - η ≤ H q₃ := (hrH hq₃d).1
      have h2 : H q₃ ≤ G q₂ := hHle q₃ q₂ hq₂q₃
      exact tsub_le_iff_right.1 (h1.trans h2)
    refine ⟨q₁, q₂, lt_of_le_of_lt (le_max_left _ _) hq₁a, hq₁s, hq₂s, ?_⟩
    have hGq₁ne : G q₁ ≠ ∞ := ne_top_of_le_ne_top hC (hGle q₁)
    have hGq₂ne : G q₂ ≠ ∞ := ne_top_of_le_ne_top hC (hGle q₂)
    have hev1 := (ENNReal.tendsto_nhds hGq₁ne).1 (hGq q₁) η hηpos
    have hev2 := (ENNReal.tendsto_nhds hGq₂ne).1 (hGq q₂) η hηpos
    filter_upwards [hev1, hev2] with j hj1 hj2
    have hb1 : F (ψ j) q₁ ≤ G q₁ + η := hj1.2
    have hb2 : G q₂ ≤ F (ψ j) q₂ + η := tsub_le_iff_right.1 hj2.1
    calc F (ψ j) q₁ ≤ G q₁ + η := hb1
      _ ≤ H s + η + η := by gcongr
      _ ≤ G q₂ + η + η + η := by gcongr
      _ ≤ F (ψ j) q₂ + η + η + η + η := by gcongr
      _ = F (ψ j) q₂ + ε' := by rw [← hηsum]; ring
      _ ≤ F (ψ j) q₂ + ε := by gcongr; exact min_le_left ε 1
  have aux_fatou_level : ∀ (g : ℕ → ℝ → ℝ≥0∞) (a b : ℝ) (C : ℝ≥0∞) (D : Set ℝ), a < b → C ≠ ∞ → (∀ j, Measurable (g j)) → (∀ j, ∫⁻ t in Ioo a b, g j t ≤ C) → D.Countable → ∃ (s : ℝ) (L : ℝ≥0∞) (ψ : ℕ → ℕ), s ∈ Ioo a b ∧ s ∉ D ∧ L ≠ ∞ ∧ StrictMono ψ ∧ ∀ k, g (ψ k) s ≤ L := by
    clear * -
    intro g a b C D hab hC hg hint hD
    set h : ℝ → ℝ≥0∞ := fun t => liminf (fun j => g j t) atTop with hhdef
    have hhm : Measurable h := Measurable.liminf hg
    have hfatou : ∫⁻ t in Ioo a b, h t ≤ C := by
      calc ∫⁻ t in Ioo a b, h t ≤ liminf (fun j => ∫⁻ t in Ioo a b, g j t) atTop :=
            lintegral_liminf_le hg
        _ ≤ C := Filter.liminf_le_of_frequently_le' (Frequently.of_forall hint)
    have hae : ∀ᵐ t ∂(volume.restrict (Ioo a b)), h t < ∞ :=
      ae_lt_top hhm (ne_top_of_le_ne_top hC hfatou)
    have hgood : ∃ s, s ∈ Ioo a b ∧ s ∉ D ∧ h s < ∞ := by
      by_contra hcon
      push Not at hcon
      have hsub : Ioo a b ⊆ D ∪ {t | ¬ h t < ∞} := by
        intro t ht
        by_cases htD : t ∈ D
        · exact Or.inl htD
        · exact Or.inr (fun hlt => (not_lt.2 (hcon t ht htD)) hlt)
      have h1 : volume.restrict (Ioo a b) {t | ¬ h t < ∞} = 0 := by
        rw [← ae_iff] ; exact hae
      have h2 : volume.restrict (Ioo a b) (Ioo a b) = 0 := by
        apply measure_mono_null hsub
        apply measure_union_null
        · exact Measure.restrict_le_self.absolutelyContinuous (hD.measure_zero volume)
        · exact h1
      rw [Measure.restrict_apply_self, Real.volume_Ioo] at h2
      have : (0 : ℝ) < b - a := sub_pos.2 hab
      simp [ENNReal.ofReal_eq_zero] at h2
      linarith
    obtain ⟨s, hs, hsD, hsfin⟩ := hgood
    refine ⟨s, h s + 1, ?_⟩
    have hL : h s + 1 ≠ ∞ := ENNReal.add_ne_top.2 ⟨hsfin.ne, ENNReal.one_ne_top⟩
    have hlt : h s < h s + 1 := ENNReal.lt_add_right hsfin.ne one_ne_zero
    have hfreq : ∃ᶠ j in atTop, g j s < h s + 1 := frequently_lt_of_liminf_lt (by isBoundedDefault) hlt
    obtain ⟨ψ, hψ, hψg⟩ := extraction_of_frequently_atTop hfreq
    exact ⟨ψ, hs, hsD, hL, hψ, fun k => (hψg k).le⟩
  have aux_localized_weak_convergence : ∀ (P n : ℕ) (U : Set (Eucl P)), IsOpen U → ∀ (X : ℕ → CurrentOn U n) (X₀ : CurrentOn U n) (M : ℕ → Set (Eucl P)) (θ : ℕ → Eucl P → ℝ) (ξ : ℕ → Eucl P → NVector (Eucl P) n) (M₀ : Set (Eucl P)) (θ₀ : Eucl P → ℝ) (ξ₀ : Eucl P → NVector (Eucl P) n) (φ : Eucl P → ℝ) (s : ℝ) (Y : ℕ → CurrentOn U n) (Y₀ : CurrentOn U n), (∀ k, IsRectifiableTriple U n (M k) (θ k) (ξ k)) → (∀ k (ω : TestFormOn U n), X k ω = rectifiableCurrentIntegral n (M k) (θ k) (ξ k) ω) → IsRectifiableTriple U n M₀ θ₀ ξ₀ → (∀ ω : TestFormOn U n, X₀ ω = rectifiableCurrentIntegral n M₀ θ₀ ξ₀ ω) → WeaklyConvergesOn X X₀ → Continuous φ → (∀ ε : ℝ≥0∞, 0 < ε → ∃ q, q < s ∧ (∀ᶠ k in atTop, ∫⁻ x in M k ∩ {x | q < φ x ∧ φ x < s}, ENNReal.ofReal (θ k x) ∂(μHE[n] : Measure (Eucl P)) ≤ ε) ∧ ∫⁻ x in M₀ ∩ {x | q < φ x ∧ φ x < s}, ENNReal.ofReal (θ₀ x) ∂(μHE[n] : Measure (Eucl P)) ≤ ε) → (∀ k (ω : TestFormOn U n), Y k ω = rectifiableCurrentIntegral n (M k ∩ {x | s ≤ φ x}) (θ k) (ξ k) ω) → (∀ ω : TestFormOn U n, Y₀ ω = rectifiableCurrentIntegral n (M₀ ∩ {x | s ≤ φ x}) θ₀ ξ₀ ω) → WeaklyConvergesOn Y Y₀ := by
    clear * - aux_tau_current
    intro P n U hU X X₀ M θ ξ M₀ θ₀ ξ₀ φ s Y Y₀ hM hX hM₀ hX₀ hconv hφ hconc hY hY₀ ω
    set H : Measure (Eucl P) := (μHE[n] : Measure (Eucl P)) with hHdef
    obtain ⟨c₀, hc₀⟩ := ω.2.1.2.exists_bound_of_continuous ω.2.1.1.continuous
    set c : ℝ := max c₀ 0 with hcdef
    have hc : ∀ x, ‖(ω : EuclideanForm (Eucl P) n) x‖ ≤ c := fun x => (hc₀ x).trans (le_max_left _ _)
    have hc0 : 0 ≤ c := le_max_right _ _
    have key : ∀ (q : ℝ) (χ : Eucl P → ℝ), (∀ x, χ x ∈ Icc (0 : ℝ) 1) → (∀ x, s ≤ φ x → χ x = 1) →
        (∀ x, φ x ≤ q → χ x = 0) → ∀ (χω : TestFormOn U n),
        (∀ x, (χω : EuclideanForm (Eucl P) n) x = χ x • (ω : EuclideanForm (Eucl P) n) x) →
        ∀ (N : Set (Eucl P)) (ϑ : Eucl P → ℝ) (ζ : Eucl P → NVector (Eucl P) n),
        IsRectifiableTriple U n N ϑ ζ →
        ENNReal.ofReal |rectifiableCurrentIntegral n (N ∩ {x | s ≤ φ x}) ϑ ζ ω - rectifiableCurrentIntegral n N ϑ ζ χω| ≤
          ENNReal.ofReal c * ∫⁻ x in N ∩ {x | q < φ x ∧ φ x < s}, ENNReal.ofReal (ϑ x) ∂H := by
      intro q χ hχ01 hχ1 hχ0 χω hχω N ϑ ζ hN
      obtain ⟨⟨Z, hZ⟩, hrep⟩ := aux_tau_current P n U hU N ϑ ζ hN
      have hint : ∀ η : TestFormOn U n, Integrable
          (fun x => ϑ x * ζ x ((η : EuclideanForm (Eucl P) n) x)) (H.restrict N) := fun η => by
        simpa using ((hrep Z hZ) η).1
      set S : Set (Eucl P) := {x | s ≤ φ x} with hSdef
      set B : Set (Eucl P) := {x | q < φ x ∧ φ x < s} with hBdef
      have hSm : MeasurableSet S := (isClosed_le continuous_const hφ).measurableSet
      have hBm : MeasurableSet B :=
        (measurableSet_lt measurable_const hφ.measurable).inter (measurableSet_lt hφ.measurable measurable_const)
      set g : Eucl P → ℝ := fun x => ϑ x * ζ x ((ω : EuclideanForm (Eucl P) n) x) with hgdef
      have h1 : rectifiableCurrentIntegral n (N ∩ S) ϑ ζ ω = ∫ x in N, S.indicator g x ∂H := by
        unfold rectifiableCurrentIntegral
        rw [setIntegral_indicator hSm]
      have h2 : rectifiableCurrentIntegral n N ϑ ζ χω = ∫ x in N, χ x * g x ∂H := by
        unfold rectifiableCurrentIntegral
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        simp only [hχω x, map_smul, smul_eq_mul, hgdef]
        ring
      have hint2 : Integrable (fun x => χ x * g x) (H.restrict N) := by
        refine (hint χω).congr (Eventually.of_forall fun x => ?_)
        simp only [hχω x, map_smul, smul_eq_mul, hgdef]
        ring
      have hdiff : rectifiableCurrentIntegral n (N ∩ S) ϑ ζ ω - rectifiableCurrentIntegral n N ϑ ζ χω =
          ∫ x in N, (S.indicator g x - χ x * g x) ∂H := by
        rw [h1, h2, integral_sub ((hint ω).indicator hSm) hint2]
      have hζ : ∀ᵐ x ∂(H.restrict N), ∀ α : Covector (Eucl P) n, |ζ x α| ≤ ‖α‖ := by
        filter_upwards [hN.orients] with x hx α
        obtain ⟨τ, hτ, -, hζx⟩ := hx
        have hτn : ∀ i, ‖τ i‖ = 1 := hτ.1
        have hb : |α τ| ≤ ‖α‖ := by
          have := α.le_opNorm τ
          simpa [hτn, Real.norm_eq_abs] using this
        rcases hζx with h | h
        · rw [h, simpleNVector_apply]; exact hb
        · rw [h, neg_apply, simpleNVector_apply, abs_neg]; exact hb
      have hpt : ∀ᵐ x ∂(H.restrict N), ‖S.indicator g x - χ x * g x‖ₑ ≤
          B.indicator (fun x => ENNReal.ofReal c * ENNReal.ofReal (ϑ x)) x := by
        filter_upwards [hζ, ae_restrict_mem₀ hN.nullMeasurableSet] with x hx hxN
        have hϑ : 0 < ϑ x := hN.pos x hxN
        have hg : |g x| ≤ c * ϑ x := by
          rw [hgdef]
          simp only
          rw [abs_mul, abs_of_pos hϑ, mul_comm c]
          exact mul_le_mul_of_nonneg_left ((hx _).trans (hc x)) hϑ.le
        by_cases hxS : x ∈ S
        · have hχx : χ x = 1 := hχ1 x hxS
          rw [indicator_of_mem hxS, hχx, one_mul, sub_self, enorm_zero]
          exact zero_le
        · rw [indicator_of_notMem hxS, zero_sub, enorm_neg]
          have hxs : φ x < s := not_le.1 hxS
          by_cases hxq : φ x ≤ q
          · rw [hχ0 x hxq, zero_mul, enorm_zero]
            exact zero_le
          · have hxB : x ∈ B := ⟨not_le.1 hxq, hxs⟩
            rw [indicator_of_mem hxB, Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_mul hc0]
            apply ENNReal.ofReal_le_ofReal
            rw [abs_mul, abs_of_nonneg (hχ01 x).1]
            calc χ x * |g x| ≤ 1 * |g x| := mul_le_mul_of_nonneg_right (hχ01 x).2 (abs_nonneg _)
              _ = |g x| := one_mul _
              _ ≤ c * ϑ x := hg
      rw [hdiff, ← Real.enorm_eq_ofReal_abs]
      calc ‖∫ x in N, (S.indicator g x - χ x * g x) ∂H‖ₑ
          ≤ ∫⁻ x in N, ‖S.indicator g x - χ x * g x‖ₑ ∂H := enorm_integral_le_lintegral_enorm _
        _ ≤ ∫⁻ x in N, B.indicator (fun x => ENNReal.ofReal c * ENNReal.ofReal (ϑ x)) x ∂H :=
            lintegral_mono_ae hpt
        _ = ∫⁻ x in N ∩ B, ENNReal.ofReal c * ENNReal.ofReal (ϑ x) ∂H := by
            rw [lintegral_indicator hBm, Measure.restrict_restrict hBm, inter_comm]
        _ = ENNReal.ofReal c * ∫⁻ x in N ∩ B, ENNReal.ofReal (ϑ x) ∂H :=
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    rw [Metric.tendsto_atTop]
    intro η hη
    set εr : ℝ := η / (4 * (c + 1)) with hεrdef
    have hεr : 0 < εr := div_pos hη (by positivity)
    obtain ⟨q, hqs, hevk, h₀⟩ := hconc (ENNReal.ofReal εr) (ENNReal.ofReal_pos.2 hεr)
    have hqs' : {x : Eucl P | s ≤ φ x} ⊆ {x | q < φ x} := fun x hx => lt_of_lt_of_le hqs hx
    obtain ⟨χ, hχsm, hχr, hχs, hχ1'⟩ := exists_contDiff_support_eq_eq_one_iff (n := (⊤ : ℕ∞))
      (isOpen_lt continuous_const hφ) (isClosed_le continuous_const hφ) hqs'
    have hsupp : tsupport (χ • (ω : EuclideanForm (Eucl P) n)) ⊆ U :=
      (closure_mono (Function.support_smul_subset_right χ (ω : EuclideanForm (Eucl P) n))).trans ω.2.2
    let χω : TestFormOn U n := ⟨χ • (ω : EuclideanForm (Eucl P) n),
      ⟨⟨hχsm.smul ω.2.1.1, ω.2.1.2.smul_left⟩, hsupp⟩⟩
    have hχω : ∀ x, (χω : EuclideanForm (Eucl P) n) x = χ x • (ω : EuclideanForm (Eucl P) n) x :=
      fun x => rfl
    have hχ01 : ∀ x, χ x ∈ Icc (0 : ℝ) 1 := fun x => hχr (mem_range_self x)
    have hχ1 : ∀ x, s ≤ φ x → χ x = 1 := fun x hx => (hχ1' x).1 hx
    have hχ0 : ∀ x, φ x ≤ q → χ x = 0 := by
      intro x hx
      by_contra hne
      have hmem : x ∈ Function.support χ := Function.mem_support.2 hne
      rw [hχs] at hmem
      exact (not_lt.2 hx) hmem
    have hreal : ∀ (N : Set (Eucl P)) (ϑ : Eucl P → ℝ) (ζ : Eucl P → NVector (Eucl P) n),
        IsRectifiableTriple U n N ϑ ζ →
        ∫⁻ x in N ∩ {x | q < φ x ∧ φ x < s}, ENNReal.ofReal (ϑ x) ∂H ≤ ENNReal.ofReal εr →
        |rectifiableCurrentIntegral n (N ∩ {x | s ≤ φ x}) ϑ ζ ω - rectifiableCurrentIntegral n N ϑ ζ χω| ≤ c * εr := by
      intro N ϑ ζ hN hB
      have := (key q χ hχ01 hχ1 hχ0 χω hχω N ϑ ζ hN).trans
        (mul_le_mul_right hB (ENNReal.ofReal c))
      rw [← ENNReal.ofReal_mul hc0] at this
      exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 this
    have hX₀b := hreal M₀ θ₀ ξ₀ hM₀ h₀
    have hconvχ := Metric.tendsto_atTop.1 (hconv χω) (η / 2) (half_pos hη)
    obtain ⟨N₁, hN₁⟩ := hconvχ
    obtain ⟨N₂, hN₂⟩ := eventually_atTop.1 hevk
    refine ⟨max N₁ N₂, fun k hk => ?_⟩
    have hkb := hreal (M k) (θ k) (ξ k) (hM k) (hN₂ k (le_of_max_le_right hk))
    have hk1 := hN₁ k (le_of_max_le_left hk)
    rw [Real.dist_eq] at hk1 ⊢
    rw [hY k ω, hY₀ ω]
    rw [hX k χω, hX₀ χω] at hk1
    have hcε : c * εr < η / 4 := by
      rw [hεrdef, mul_div_assoc']
      rw [div_lt_iff₀ (by positivity), show η / 4 * (4 * (c + 1)) = c * η + η by ring]
      exact lt_add_of_pos_right _ hη
    have e1 := abs_le.1 hkb
    have e2 := abs_lt.1 hk1
    have e3 := abs_le.1 hX₀b
    rw [abs_lt]
    constructor <;> linarith only [e1.1, e1.2, e2.1, e2.2, e3.1, e3.2, hcε]
  clear aux_representation_unique
  have hSlice := slicing_theorem
  have hBR := CurrentOn.IsIntegerMultiplicity.boundary
  intro P m U hU T Tj hT hTj hbound hconv W hW
  have lincomb : ∀ (k : ℕ) (X Y : CurrentOn U k) (a b : ℝ),
      ∃ Z : CurrentOn U k, ∀ ω, Z ω = a * X ω + b * Y ω := by
    intro k X Y a b
    refine ⟨⟨a • X.toAlgebraicCurrent + b • Y.toAlgebraicCurrent, fun ωs h => ?_⟩, fun ω => rfl⟩
    have h1 := X.continuous' ωs h
    have h2 := Y.continuous' ωs h
    simpa using (h1.const_mul a).add (h2.const_mul b)
  have massOn_le_of_sub : ∀ (k : ℕ) (X Y Z : CurrentOn U k) (V : Set (Eucl P)),
      (∀ ω, X ω = Y ω - Z ω) → X.massOn V ≤ Y.massOn V + Z.massOn V := by
    intro k X Y Z V h
    apply sSup_le
    rintro r ⟨ω, hω, rfl⟩
    have hneg : -ω ∈ massAdmissibleOn U k V := by
      refine ⟨?_, fun x => ?_⟩
      · simpa [tsupport_neg] using hω.1
      · simpa using hω.2 x
    have hZ : Z (-ω) = - Z ω := map_neg Z.toAlgebraicCurrent ω
    calc ENNReal.ofReal (X ω) = ENNReal.ofReal (Y ω + Z (-ω)) := by rw [h, hZ, sub_eq_add_neg]
      _ ≤ ENNReal.ofReal (Y ω) + ENNReal.ofReal (Z (-ω)) := ENNReal.ofReal_add_le
      _ ≤ Y.massOn V + Z.massOn V := add_le_add (Y.le_massOn hω) (Z.le_massOn hneg)
  have massOn_congr : ∀ (k : ℕ) (X Y : CurrentOn U k) (V : Set (Eucl P)),
      (∀ ω : TestFormOn U k, tsupport (ω : EuclideanForm (Eucl P) k) ⊆ V → X ω = Y ω) →
        X.massOn V = Y.massOn V := by
    intro k X Y V h
    unfold CurrentOn.massOn
    congr 1
    apply Set.image_congr
    intro ω hω
    rw [h ω hω.1]
  have massOn_zero : ∀ (k : ℕ) (V : Set (Eucl P)), (0 : CurrentOn U k).massOn V = 0 := by
    intro k V
    apply le_antisymm _ zero_le
    apply sSup_le
    rintro r ⟨ω, -, rfl⟩
    simp
  have massOn_empty : ∀ (k : ℕ) (X : CurrentOn U k), X.massOn ∅ = 0 := by
    intro k X
    apply le_antisymm _ zero_le
    apply sSup_le
    rintro r ⟨ω, hω, rfl⟩
    have h0 : ω = 0 := by
      apply Subtype.ext
      funext x
      exact image_eq_zero_of_notMem_tsupport (fun hx => hω.1 hx)
    simp [h0]
  have im_zero : ∀ k : ℕ, CurrentOn.IsIntegerMultiplicity (0 : CurrentOn U k) := by
    intro k
    refine ⟨∅, 0, 0, ?_, by simp, fun ω => by simp [rectifiableCurrentIntegral]⟩
    exact
      { subset := empty_subset _
        nullMeasurableSet := nullMeasurableSet_empty
        countablyRectifiable := countablyRectifiable_of_measure_zero (by simp)
        pos := by simp
        integrableOn := fun K _ _ => by simp
        aestronglyMeasurable := by simp
        orients := by simp }
  have restrict : ∀ (k : ℕ) (X : CurrentOn U k) (M : Set (Eucl P)) (θ : Eucl P → ℝ)
      (ξ : Eucl P → NVector (Eucl P) k) (A : Set (Eucl P)), IsRectifiableTriple U k M θ ξ →
      (∀ ω, X ω = rectifiableCurrentIntegral k M θ ξ ω) → MeasurableSet A →
      IsRectifiableTriple U k (M ∩ A) θ ξ ∧
        ∃ Y : CurrentOn U k, CurrentOn.IsRestriction X A Y ∧ ∀ ω, Y ω = rectifiableCurrentIntegral k (M ∩ A) θ ξ ω := by
    intro k X M θ ξ A hM hX hA
    apply aux_tau_restriction P k U hU X M θ ξ A hM hX hA
    have h := weighted_approximate_tangent_space_locality P k U hU M (M ∩ A) θ θ hM.subset
      (inter_subset_left.trans hM.subset) hM.nullMeasurableSet
      (hM.nullMeasurableSet.inter hA.nullMeasurableSet) hM.pos (fun x hx => hM.pos x hx.1)
      hM.integrableOn
      (fun K hK hKU => (hM.integrableOn K hK hKU).mono_set (fun x hx => ⟨hx.1.1, hx.2⟩))
    have heq : M ∩ (M ∩ A) = M ∩ A := by rw [← inter_assoc, inter_self]
    rwa [heq] at h
  have split : ∀ (k : ℕ) (M : Set (Eucl P)) (θ : Eucl P → ℝ) (ξ : Eucl P → NVector (Eucl P) k)
      (A : Set (Eucl P)) (ω : TestFormOn U k), IsRectifiableTriple U k M θ ξ → MeasurableSet A →
      rectifiableCurrentIntegral k M θ ξ ω = rectifiableCurrentIntegral k (M ∩ A) θ ξ ω + rectifiableCurrentIntegral k (M \ A) θ ξ ω := by
    intro k M θ ξ A ω hM hA
    obtain ⟨⟨Y, hY⟩, hrep⟩ := aux_tau_current P k U hU M θ ξ hM
    have hint := ((hrep Y hY) ω).1
    have hint' : IntegrableOn (fun x => θ x * ξ x ((ω : EuclideanForm (Eucl P) k) x)) M
        (μHE[k] : Measure (Eucl P)) := by
      simpa [IntegrableOn] using hint
    unfold rectifiableCurrentIntegral
    exact (integral_inter_add_sdiff hA hint').symm
  clear aux_tau_restriction aux_tau_current
  by_cases hWe : W = ∅
  · subst hWe
    refine ⟨id, ∅, 0, 0, fun _ => 0, strictMono_id, isCompact_empty, empty_subset _,
      ENNReal.zero_ne_top, fun _ => im_zero _, fun _ => ?_, fun _ => ?_, fun _ => ?_,
      fun ω => tendsto_const_nhds, ?_⟩
    · have h0 : (0 : CurrentOn U (m + 1)).boundary = 0 := by
        ext ω
        rfl
      rw [h0]
      exact im_zero m
    · intro x hx
      exfalso
      obtain ⟨hxU, hxZ⟩ := hx
      apply hxZ
      obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.1 hU x hxU
      refine mem_sUnion.2 ⟨ball x (r / 2), ⟨⟨isOpen_ball, ?_, ?_⟩, fun ω _ => rfl⟩,
        mem_ball_self (half_pos hr)⟩
      · exact (isCompact_closedBall x (r / 2)).of_isClosed_subset isClosed_closure
          closure_ball_subset_closedBall
      · exact closure_ball_subset_closedBall.trans
          ((closedBall_subset_ball (half_lt_self hr)).trans hrU)
    · have h0 : (0 : CurrentOn U (m + 1)).boundary = 0 := by
        ext ω
        rfl
      simp only [CurrentOn.mass, h0, massOn_zero, add_zero, le_refl]
    · intro j R S _ _ _
      obtain ⟨S₀, hS₀⟩ := lincomb (m + 1) (Tj j) T 1 (-1)
      have hS₀im : CurrentOn.IsIntegerMultiplicity S₀ :=
        Integrality.isIntegerMultiplicity_int_linear_comb P (m + 1) U hU (Tj j) T S₀ 1 (-1) (hTj j) hT
          (fun ω => by rw [hS₀ ω]; push_cast; ring)
      calc CurrentOn.flatDistance ∅ (Tj (id j)) T
          ≤ S₀.massOn ∅ + (0 : CurrentOn U (m + 1 + 1)).massOn ∅ := by
            unfold CurrentOn.flatDistance
            refine iInf_le_of_le 0 (iInf_le_of_le S₀ (iInf_le_of_le ⟨im_zero _, hS₀im, fun ω => ?_⟩ le_rfl))
            rw [hS₀ ω]
            change Tj j ω - T ω = 0 + (1 * Tj j ω + -1 * T ω)
            ring
        _ = 0 := by rw [massOn_empty, massOn_empty, add_zero]
        _ ≤ _ := zero_le
  have hWne : W.Nonempty := nonempty_iff_ne_empty.2 hWe
  have hWcl : (closure W).Nonempty := hWne.closure
  obtain ⟨-, hWc, hWU⟩ := hW
  obtain ⟨δ, hδ, hδU⟩ := hWc.exists_cthickening_subset_open hU hWU
  set! φ : Eucl P → ℝ := fun x => δ - infDist x (closure W) with hφdef
  have hφLip : LipschitzWith 1 φ := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    simp only [hφdef, dist_sub_left]
    simpa using (lipschitz_infDist_pt (closure W)).dist_le_mul x y
  have hφc : Continuous φ := hφLip.continuous
  set! W' := thickening δ (closure W) with hW'eq
  have hW'o : IsOpen W' := isOpen_thickening
  have hW'cc : IsCompactlyContainedOpen W' U :=
    ⟨isOpen_thickening, (hWc.cthickening).of_isClosed_subset isClosed_closure
      (closure_thickening_subset_cthickening δ _),
      (closure_thickening_subset_cthickening δ _).trans hδU⟩
  have hW'U : W' ⊆ U := subset_closure.trans hW'cc.2.2
  have hA_sub : ∀ t : ℝ, 0 < t → {x | t ≤ φ x} ⊆ W' := by
    intro t ht x hx
    rw [hW'eq, mem_thickening_iff_infDist_lt hWcl]
    simp only [mem_ofPred_eq, hφdef] at hx
    linarith only [hx, ht]
  have hA_cpt : ∀ t : ℝ, 0 < t → IsCompact {x | t ≤ φ x} := fun t ht =>
    hW'cc.2.1.of_isClosed_subset (isClosed_le continuous_const hφc)
      ((hA_sub t ht).trans subset_closure)
  have hφW : ∀ x ∈ W, φ x = δ := fun x hx => by
    simp [hφdef, infDist_zero_of_mem (subset_closure hx)]
  set! B' := ⨆ j, ((Tj j).massOn W' + (Tj j).boundary.massOn W') with hB'eq
  have hB'lt : B' < ∞ := hbound W' hW'cc
  have hB'ne : B' ≠ ∞ := hB'lt.ne
  have hmassW' : ∀ j, (Tj j).massOn W' ≤ B' := fun j =>
    le_iSup_of_le (f := fun j => (Tj j).massOn W' + (Tj j).boundary.massOn W') j le_self_add
  have hbmassW' : ∀ j, (Tj j).boundary.massOn W' ≤ B' := fun j =>
    le_iSup_of_le (f := fun j => (Tj j).massOn W' + (Tj j).boundary.massOn W') j le_add_self
  have hloc : ∀ j, ∀ V, IsCompactlyContainedOpen V U →
      (Tj j).massOn V < ∞ ∧ (Tj j).boundary.massOn V < ∞ := fun j V hV =>
    ⟨lt_of_le_of_lt (le_iSup_of_le (f := fun j => (Tj j).massOn V + (Tj j).boundary.massOn V) j
        le_self_add) (hbound V hV),
      lt_of_le_of_lt (le_iSup_of_le (f := fun j => (Tj j).massOn V + (Tj j).boundary.massOn V) j
        le_add_self) (hbound V hV)⟩
  choose Mj θj ξj hMj using hTj
  have hbIM : ∀ j, CurrentOn.IsIntegerMultiplicity (Tj j).boundary := fun j =>
    hBR P m U hU (Tj j) ⟨Mj j, θj j, ξj j, hMj j⟩ (fun V hV => (hloc j V hV).2)
  choose M'j θ'j ξ'j hM'j using hbIM
  obtain ⟨MT, θT, ξT, hMT⟩ := hT
  have hmf : ∀ j V, IsOpen V → (Tj j).massOn V =
      ∫⁻ x in Mj j ∩ V, ENNReal.ofReal (θj j x) ∂(μHE[m + 1] : Measure (Eucl P)) :=
    fun j V hV => mass_rectifiableCurrentIntegral P (m + 1) U hU (Tj j) (Mj j) (θj j) (ξj j)
      (hMj j).1 (hMj j).2.2 V hV
  have hmf' : ∀ j V, IsOpen V → (Tj j).boundary.massOn V =
      ∫⁻ x in M'j j ∩ V, ENNReal.ofReal (θ'j j x) ∂(μHE[m] : Measure (Eucl P)) :=
    fun j V hV => mass_rectifiableCurrentIntegral P m U hU (Tj j).boundary (M'j j) (θ'j j) (ξ'j j)
      (hM'j j).1 (hM'j j).2.2 V hV
  have hwd : ∀ (k : ℕ) (M : Set (Eucl P)) (θ : Eucl P → ℝ) (E : Set (Eucl P)), MeasurableSet E →
      ((μHE[k] : Measure (Eucl P)).restrict M).withDensity (fun x => ENNReal.ofReal (θ x)) E =
        ∫⁻ x in M ∩ E, ENNReal.ofReal (θ x) ∂(μHE[k] : Measure (Eucl P)) := by
    intro k M θ E hE
    rw [withDensity_apply _ hE, Measure.restrict_restrict hE, inter_comm]
  set! F : ℕ → ℝ → ℝ≥0∞ := fun j t =>
    ∫⁻ x in Mj j ∩ ({x | t ≤ φ x} ∩ W'), ENNReal.ofReal (θj j x) ∂(μHE[m + 1] : Measure (Eucl P))
    with hFdef
  have hFanti : ∀ j, Antitone (F j) := fun j t t' htt' =>
    lintegral_mono_set (inter_subset_inter_right _
      (inter_subset_inter_left _ (fun x hx => le_trans htt' hx)))
  have hFle : ∀ j t, F j t ≤ B' := fun j t =>
    le_trans (lintegral_mono_set (inter_subset_inter_right _ inter_subset_right))
      ((hmf j W' hW'o).symm.le.trans (hmassW' j))
  obtain ⟨ψ₁, D, hψ₁, hD, hhelly⟩ := aux_helly_selection F B' hB'ne hFanti hFle
  clear aux_helly_selection
  have hslice : ∀ j, ∃ S : ℝ → CurrentOn U m, (∀ t, CurrentOn.IsSlice (Tj (ψ₁ j)) φ t (S t)) ∧
      ∃ g : ℝ → ℝ≥0∞, Measurable g ∧ (∀ t ∈ Ioo (δ / 4) (δ / 2), (S t).massOn U ≤ g t) ∧
        ∫⁻ t in Ioo (δ / 4) (δ / 2), g t ≤ B' := by
    intro j
    obtain ⟨S, hS1, -, -, hS4⟩ :=
      hSlice P m U hU (Tj (ψ₁ j)) (hloc (ψ₁ j)) φ 1 hφLip.lipschitzOnWith
    refine ⟨S, hS1, ?_⟩
    have hAm : MeasurableSet {x | x ∈ U ∧ δ / 4 < φ x ∧ φ x < δ / 2} :=
      hU.measurableSet.inter ((measurableSet_lt measurable_const hφc.measurable).inter
        (measurableSet_lt hφc.measurable measurable_const))
    obtain ⟨htri, R, hR, hRrep⟩ := restrict (m + 1) (Tj (ψ₁ j)) (Mj (ψ₁ j)) (θj (ψ₁ j))
      (ξj (ψ₁ j)) _ (hMj _).1 (hMj _).2.2 hAm
    have hfd : ∀ᵐ x ∂(volume : Measure (Eucl P)), x ∈ U → ‖fderiv ℝ φ x‖₊ ≤ (1 : ℝ≥0) := by
      refine Eventually.of_forall fun x _ => ?_
      have := norm_fderiv_le_of_lipschitz ℝ hφLip (x₀ := x)
      exact_mod_cast this
    obtain ⟨g, hgm, hgS, hgint⟩ := hS4 U hU subset_rfl 1 hfd (δ / 4) (δ / 2) (by linarith only [hδ]) R hR
    refine ⟨g, hgm, hgS, hgint.trans ?_⟩
    rw [ENNReal.coe_one, one_mul,
      mass_rectifiableCurrentIntegral P (m + 1) U hU R _ _ _ htri hRrep U hU]
    calc _ ≤ ∫⁻ x in Mj (ψ₁ j) ∩ W', ENNReal.ofReal (θj (ψ₁ j) x)
            ∂(μHE[m + 1] : Measure (Eucl P)) := by
          refine lintegral_mono_set fun x hx => ⟨hx.1.1, hA_sub (δ / 4) (by linarith only [hδ]) ?_⟩
          exact le_of_lt hx.1.2.2.1
      _ = (Tj (ψ₁ j)).massOn W' := (hmf _ W' hW'o).symm
      _ ≤ B' := hmassW' _
  choose Sl hSl g hgm hgS hgint using hslice
  obtain ⟨s, L, ψ₂, hs, hsD, hL, hψ₂, hgL⟩ :=
    aux_fatou_level g (δ / 4) (δ / 2) B' D (by linarith only [hδ]) hB'ne hgm hgint hD
  clear aux_fatou_level
  have hs0 : 0 < s := by linarith only [hs.1, hδ]
  have hsδ : s < δ := by linarith only [hs.2, hδ]
  set! ψ : ℕ → ℕ := fun k => ψ₁ (ψ₂ k) with hψdef
  have hψ : StrictMono ψ := hψ₁.comp hψ₂
  set! K : Set (Eucl P) := {x | s ≤ φ x} with hKdef
  have hKm : MeasurableSet K := (isClosed_le continuous_const hφc).measurableSet
  have hKc : IsCompact K := hA_cpt s hs0
  have hKW' : K ⊆ W' := hA_sub s hs0
  have hKU : K ⊆ U := hKW'.trans hW'U
  have hloc_cur : ∀ k, ∃ Y : CurrentOn U (m + 1),
      IsRectifiableTriple U (m + 1) (Mj (ψ k) ∩ K) (θj (ψ k)) (ξj (ψ k)) ∧
        ∀ ω, Y ω = rectifiableCurrentIntegral (m + 1) (Mj (ψ k) ∩ K) (θj (ψ k)) (ξj (ψ k)) ω := by
    intro k
    obtain ⟨htri, Y, -, hY⟩ := restrict (m + 1) (Tj (ψ k)) _ _ _ K (hMj _).1 (hMj _).2.2 hKm
    exact ⟨Y, htri, hY⟩
  choose T'j htriK hT'j using hloc_cur
  obtain ⟨htriTK, T', -, hT'⟩ := restrict (m + 1) T MT θT ξT K hMT.1 hMT.2.2 hKm
  have hbd : ∀ k ω, (T'j k).boundary ω =
      rectifiableCurrentIntegral m (M'j (ψ k) ∩ {x | s ≤ φ x}) (θ'j (ψ k)) (ξ'j (ψ k)) ω - Sl (ψ₂ k) s ω :=
    fun k => aux_slice_boundary P m U hU (Tj (ψ k)) (Mj (ψ k)) (θj (ψ k))
      (ξj (ψ k)) (M'j (ψ k)) (θ'j (ψ k)) (ξ'j (ψ k)) φ s (Sl (ψ₂ k) s) (T'j k) (hMj _).1
      (hMj _).2.2 (hM'j _).1 (hM'j _).2.2 (hSl (ψ₂ k) s) (hT'j k)
  clear aux_slice_boundary
  have hloc_bd : ∀ k, ∃ Y : CurrentOn U m,
      IsRectifiableTriple U m (M'j (ψ k) ∩ K) (θ'j (ψ k)) (ξ'j (ψ k)) ∧
        ∀ ω, Y ω = rectifiableCurrentIntegral m (M'j (ψ k) ∩ K) (θ'j (ψ k)) (ξ'j (ψ k)) ω := by
    intro k
    obtain ⟨htri, Y, -, hY⟩ := restrict m (Tj (ψ k)).boundary _ _ _ K (hM'j _).1 (hM'j _).2.2 hKm
    exact ⟨Y, htri, hY⟩
  choose Y'j htriK' hY'j using hloc_bd
  have hmassT' : ∀ k, (T'j k).mass ≤ B' := by
    intro k
    unfold CurrentOn.mass
    rw [mass_rectifiableCurrentIntegral P (m + 1) U hU (T'j k) _ _ _ (htriK k) (hT'j k) U hU]
    calc _ ≤ ∫⁻ x in Mj (ψ k) ∩ W', ENNReal.ofReal (θj (ψ k) x)
            ∂(μHE[m + 1] : Measure (Eucl P)) :=
          lintegral_mono_set fun x hx => ⟨hx.1.1, hKW' hx.1.2⟩
      _ = (Tj (ψ k)).massOn W' := (hmf _ W' hW'o).symm
      _ ≤ B' := hmassW' _
  have hmassbT' : ∀ k, (T'j k).boundary.mass ≤ B' + L := by
    intro k
    unfold CurrentOn.mass
    calc (T'j k).boundary.massOn U ≤ (Y'j k).massOn U + (Sl (ψ₂ k) s).massOn U :=
          massOn_le_of_sub m _ _ _ U (fun ω => by rw [hbd k ω, hY'j k ω])
      _ ≤ B' + L := by
          refine add_le_add ?_ ((hgS (ψ₂ k) s hs).trans (hgL k))
          rw [mass_rectifiableCurrentIntegral P m U hU (Y'j k) _ _ _ (htriK' k) (hY'j k) U hU]
          calc _ ≤ ∫⁻ x in M'j (ψ k) ∩ W', ENNReal.ofReal (θ'j (ψ k) x)
                  ∂(μHE[m] : Measure (Eucl P)) :=
                lintegral_mono_set fun x hx => ⟨hx.1.1, hKW' hx.1.2⟩
            _ = (Tj (ψ k)).boundary.massOn W' := (hmf' _ W' hW'o).symm
            _ ≤ B' := hbmassW' _
  have hIMT' : ∀ k, CurrentOn.IsIntegerMultiplicity (T'j k) := fun k =>
    ⟨_, _, _, htriK k, fun x hx => (hMj (ψ k)).2.1 x hx.1, hT'j k⟩
  have hIMbT' : ∀ k, CurrentOn.IsIntegerMultiplicity (T'j k).boundary := fun k =>
    hBR P m U hU (T'j k) (hIMT' k) (fun V hV => lt_of_le_of_lt
      ((T'j k).boundary.massOn_mono (subset_closure.trans hV.2.2))
      (lt_of_le_of_lt (hmassbT' k) (ENNReal.add_lt_top.2 ⟨hB'lt, hL.lt_top⟩)))
  have hsupp : ∀ k, (T'j k).support ⊆ K := by
    intro k x hx
    by_contra hxK
    obtain ⟨hxU, hxZ⟩ := hx
    apply hxZ
    have hxo : x ∈ U ∩ {y | φ y < s} := ⟨hxU, show φ x < s from not_le.1 (fun h => hxK h)⟩
    obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.1 (hU.inter (isOpen_lt hφc continuous_const)) x hxo
    refine mem_sUnion.2 ⟨ball x (r / 2), ⟨⟨isOpen_ball, ?_, ?_⟩, ?_⟩, mem_ball_self (half_pos hr)⟩
    · exact (isCompact_closedBall x (r / 2)).of_isClosed_subset isClosed_closure
        closure_ball_subset_closedBall
    · exact closure_ball_subset_closedBall.trans
        ((closedBall_subset_ball (half_lt_self hr)).trans (hrU.trans inter_subset_left))
    · intro ω hω
      rw [hT'j k ω]
      unfold rectifiableCurrentIntegral
      apply setIntegral_eq_zero_of_forall_eq_zero
      intro y hy
      have hy0 : (ω : EuclideanForm (Eucl P) (m + 1)) y = 0 := by
        apply image_eq_zero_of_notMem_tsupport
        intro hyt
        have hyb := hrU (ball_subset_ball (half_le_self hr.le) (hω hyt))
        exact (not_le.2 (show φ y < s from hyb.2)) (show s ≤ φ y from hy.2)
      simp [hy0]
  have hweak : WeaklyConvergesOn T'j T' := by
    refine aux_localized_weak_convergence P (m + 1) U hU (fun k => Tj (ψ k)) T
      (fun k => Mj (ψ k)) (fun k => θj (ψ k)) (fun k => ξj (ψ k)) MT θT ξT φ s T'j T'
      (fun k => (hMj _).1) (fun k => (hMj _).2.2) hMT.1 hMT.2.2
      (fun ω => (hconv ω).comp hψ.tendsto_atTop) hφc ?_ hT'j hT'
    intro ε hε
    set! ν : Measure (Eucl P) := ((μHE[m + 1] : Measure (Eucl P)).restrict MT).withDensity
      (fun x => ENNReal.ofReal (θT x)) with hνdef
    set! E : ℕ → Set (Eucl P) := fun i => {x | s - (s - δ / 4) / ((i : ℝ) + 1) < φ x ∧ φ x < s}
      with hEdef
    have hEm : ∀ i, MeasurableSet (E i) := fun i =>
      (measurableSet_lt measurable_const hφc.measurable).inter
        (measurableSet_lt hφc.measurable measurable_const)
    have hsa : 0 < s - δ / 4 := sub_pos.2 hs.1
    have hEanti : Antitone E := by
      intro i i' hii' x hx
      refine ⟨lt_of_le_of_lt ?_ hx.1, hx.2⟩
      have hi : (0 : ℝ) < (i : ℝ) + 1 := by positivity
      have hii'' : (i : ℝ) + 1 ≤ (i' : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hii'
      have : (s - δ / 4) / ((i' : ℝ) + 1) ≤ (s - δ / 4) / ((i : ℝ) + 1) :=
        div_le_div_of_nonneg_left hsa.le hi hii''
      exact sub_le_sub_left this s
    have hEinter : ⋂ i, E i = ∅ := by
      apply eq_empty_iff_forall_notMem.2
      intro x hx
      rw [mem_iInter] at hx
      have hxs : φ x < s := (hx 0).2
      obtain ⟨i, hi⟩ := exists_nat_gt ((s - δ / 4) / (s - φ x))
      have hpos : 0 < s - φ x := sub_pos.2 hxs
      have h1 := (hx i).1
      have hi1 : (s - δ / 4) / (s - φ x) < (i : ℝ) + 1 := hi.trans (lt_add_one _)
      have : (s - δ / 4) / ((i : ℝ) + 1) < s - φ x := by
        rw [div_lt_iff₀ (by positivity)]
        rw [div_lt_iff₀ hpos] at hi1
        linarith only [hi1]
      linarith only [h1, this]
    have hTW' : T.massOn W' ≤ B' :=
      (hconv.massOn_le_liminf W').trans
        (Filter.liminf_le_of_frequently_le' (Frequently.of_forall hmassW'))
    have hE0 : ν (E 0) ≠ ∞ := by
      rw [hνdef, hwd (m + 1) MT θT (E 0) (hEm 0)]
      refine ne_top_of_le_ne_top hB'ne (le_trans (lintegral_mono_set
        (inter_subset_inter_right MT (fun x hx => hA_sub (δ / 4) (by linarith only [hδ]) ?_))) ?_)
      · have h1 := hx.1
        simp only [Nat.cast_zero, zero_add, div_one] at h1
        change δ / 4 ≤ φ x
        linarith only [h1]
      · rw [← mass_rectifiableCurrentIntegral P (m + 1) U hU T MT θT ξT hMT.1 hMT.2.2 W' hW'o]
        exact hTW'
    have htend := tendsto_measure_iInter_atTop (μ := ν) (fun i => (hEm i).nullMeasurableSet)
      hEanti ⟨0, hE0⟩
    rw [hEinter, measure_empty] at htend
    obtain ⟨i, hi⟩ := (htend.eventually (gt_mem_nhds hε)).exists
    have hi' : ν (E i) < ε := hi
    set! a' : ℝ := s - (s - δ / 4) / ((i : ℝ) + 1) with ha'eq
    have hipos : (0 : ℝ) < (i : ℝ) + 1 := by positivity
    have ha's : a' < s := by
      have : 0 < (s - δ / 4) / ((i : ℝ) + 1) := div_pos hsa hipos
      linarith only [ha'eq, this]
    have ha'pos : δ / 4 ≤ a' := by
      have : (s - δ / 4) / ((i : ℝ) + 1) ≤ s - δ / 4 :=
        div_le_self hsa.le (le_add_of_nonneg_left (Nat.cast_nonneg i))
      linarith only [ha'eq, this]
    obtain ⟨q₁, q₂, haq, hqs, hsq, hev⟩ := hhelly s hsD ε hε a' ha's
    have hq₁pos : 0 < q₁ := by linarith only [haq, ha'pos, hδ]
    refine ⟨q₁, hqs, ?_, ?_⟩
    · filter_upwards [hψ₂.tendsto_atTop.eventually hev] with k hk
      set! J := ψ₁ (ψ₂ k) with hJ
      set! νJ : Measure (Eucl P) := ((μHE[m + 1] : Measure (Eucl P)).restrict (Mj J)).withDensity
        (fun x => ENNReal.ofReal (θj J x)) with hνJdef
      have hB1m : MeasurableSet {x | q₁ < φ x ∧ φ x < s} :=
        (measurableSet_lt measurable_const hφc.measurable).inter
          (measurableSet_lt hφc.measurable measurable_const)
      have hB2m : MeasurableSet ({x | q₂ ≤ φ x} ∩ W') :=
        (measurableSet_le measurable_const hφc.measurable).inter hW'o.measurableSet
      have hB3m : MeasurableSet ({x | q₁ ≤ φ x} ∩ W') :=
        (measurableSet_le measurable_const hφc.measurable).inter hW'o.measurableSet
      have hF1 : F J q₁ = νJ ({x | q₁ ≤ φ x} ∩ W') := (hwd (m + 1) (Mj J) (θj J) _ hB3m).symm
      have hF2 : F J q₂ = νJ ({x | q₂ ≤ φ x} ∩ W') := (hwd (m + 1) (Mj J) (θj J) _ hB2m).symm
      have hdisj : Disjoint {x | q₁ < φ x ∧ φ x < s} ({x | q₂ ≤ φ x} ∩ W') := by
        rw [Set.disjoint_left]
        intro x hx1 hx2
        have h1 : φ x < s := hx1.2
        have h2 : q₂ ≤ φ x := hx2.1
        linarith only [h1, h2, hsq]
      have hsub : {x | q₁ < φ x ∧ φ x < s} ∪ ({x | q₂ ≤ φ x} ∩ W') ⊆ {x | q₁ ≤ φ x} ∩ W' := by
        intro x hx
        rcases hx with hx | hx
        · exact ⟨le_of_lt hx.1, hA_sub q₁ hq₁pos (le_of_lt hx.1)⟩
        · exact ⟨le_trans (hqs.trans hsq).le hx.1, hx.2⟩
      have hsum : νJ {x | q₁ < φ x ∧ φ x < s} + F J q₂ ≤ F J q₂ + ε := by
        rw [hF2, ← measure_union hdisj hB2m, ← hF2]
        exact (measure_mono hsub).trans (by rw [← hF1]; exact hk)
      have hF2ne : F J q₂ ≠ ∞ := ne_top_of_le_ne_top hB'ne (hFle J q₂)
      have := ENNReal.le_of_add_le_add_right hF2ne (hsum.trans_eq (add_comm _ _))
      rwa [hνJdef, hwd (m + 1) (Mj J) (θj J) _ hB1m] at this
    · calc ∫⁻ x in MT ∩ {x | q₁ < φ x ∧ φ x < s}, ENNReal.ofReal (θT x)
            ∂(μHE[m + 1] : Measure (Eucl P))
          ≤ ∫⁻ x in MT ∩ E i, ENNReal.ofReal (θT x) ∂(μHE[m + 1] : Measure (Eucl P)) :=
            lintegral_mono_set (inter_subset_inter_right MT fun x hx =>
              ⟨lt_trans haq hx.1, hx.2⟩)
        _ = ν (E i) := (hwd (m + 1) MT θT (E i) (hEm i)).symm
        _ ≤ ε := hi'.le
  clear aux_localized_weak_convergence
  have htransfer : ∀ (k : ℕ) (R : CurrentOn U (m + 1 + 1)) (S : CurrentOn U (m + 1)),
      CurrentOn.IsIntegerMultiplicity R → CurrentOn.IsIntegerMultiplicity S → (∀ ω, T'j k ω - T' ω = R.boundary ω + S ω) →
        CurrentOn.flatDistance W (Tj (ψ k)) T ≤ S.massOn W + R.massOn W := by
    intro k R S hR hS hid
    set! E : Set (Eucl P) := {x | φ x < s} with hEdef
    have hEm : MeasurableSet E := (isOpen_lt hφc continuous_const).measurableSet
    obtain ⟨htriZk, Zk, -, hZk⟩ := restrict (m + 1) (Tj (ψ k)) _ _ _ E (hMj _).1 (hMj _).2.2 hEm
    obtain ⟨htriZ, Z, -, hZ⟩ := restrict (m + 1) T MT θT ξT E hMT.1 hMT.2.2 hEm
    have hIMZk : CurrentOn.IsIntegerMultiplicity Zk :=
      ⟨_, _, _, htriZk, fun x hx => (hMj (ψ k)).2.1 x hx.1, hZk⟩
    have hIMZ : CurrentOn.IsIntegerMultiplicity Z := ⟨_, _, _, htriZ, fun x hx => hMT.2.1 x hx.1, hZ⟩
    have hKE : ∀ M : Set (Eucl P), M \ K = M ∩ E := by
      intro M
      ext x
      simp only [Set.mem_sdiff, mem_inter_iff, hKdef, hEdef, mem_ofPred_eq, not_le]
    have hsplitk : ∀ ω, Tj (ψ k) ω = T'j k ω + Zk ω := by
      intro ω
      rw [(hMj _).2.2 ω, hT'j k ω, hZk ω, split (m + 1) _ _ _ K ω (hMj _).1 hKm, hKE]
    have hsplit : ∀ ω, T ω = T' ω + Z ω := by
      intro ω
      rw [hMT.2.2 ω, hT' ω, hZ ω, split (m + 1) _ _ _ K ω hMT.1 hKm, hKE]
    obtain ⟨S₁, hS₁⟩ := lincomb (m + 1) S Zk 1 1
    obtain ⟨Ŝ, hŜ⟩ := lincomb (m + 1) S₁ Z 1 (-1)
    have hS₁im : CurrentOn.IsIntegerMultiplicity S₁ :=
      Integrality.isIntegerMultiplicity_int_linear_comb P (m + 1) U hU S Zk S₁ 1 1 hS hIMZk
        (fun ω => by rw [hS₁ ω]; push_cast; ring)
    have hŜim : CurrentOn.IsIntegerMultiplicity Ŝ :=
      Integrality.isIntegerMultiplicity_int_linear_comb P (m + 1) U hU S₁ Z Ŝ 1 (-1) hS₁im hIMZ
        (fun ω => by rw [hŜ ω]; push_cast; ring)
    have hflat : CurrentOn.flatDistance W (Tj (ψ k)) T ≤ Ŝ.massOn W + R.massOn W := by
      unfold CurrentOn.flatDistance
      refine iInf_le_of_le R (iInf_le_of_le Ŝ (iInf_le_of_le ⟨hR, hŜim, fun ω => ?_⟩ le_rfl))
      rw [hsplitk ω, hsplit ω, hŜ ω, hS₁ ω]
      have := hid ω
      linarith only [this]
    have hvan : ∀ (M : Set (Eucl P)) (θ : Eucl P → ℝ) (ξ : Eucl P → NVector (Eucl P) (m + 1))
        (ω : TestFormOn U (m + 1)), tsupport (ω : EuclideanForm (Eucl P) (m + 1)) ⊆ W →
          rectifiableCurrentIntegral (m + 1) (M ∩ E) θ ξ ω = 0 := by
      intro M θ ξ ω hω
      unfold rectifiableCurrentIntegral
      apply setIntegral_eq_zero_of_forall_eq_zero
      intro y hy
      have hy0 : (ω : EuclideanForm (Eucl P) (m + 1)) y = 0 := by
        apply image_eq_zero_of_notMem_tsupport
        intro hyt
        have h1 : φ y = δ := hφW y (hω hyt)
        have h2 : φ y < s := hy.2
        linarith only [h1, h2, hsδ]
      simp [hy0]
    have hmassW : Ŝ.massOn W = S.massOn W :=
      massOn_congr (m + 1) Ŝ S W (fun ω hω => by
        rw [hŜ ω, hS₁ ω, hZk ω, hZ ω, hvan _ _ _ ω hω, hvan _ _ _ ω hω]
        ring)
    rw [← hmassW]
    exact hflat
  exact ⟨ψ, K, B' + (B' + L), T', T'j, hψ, hKc, hKU,
    (ENNReal.add_lt_top.2 ⟨hB'lt, ENNReal.add_lt_top.2 ⟨hB'lt, hL.lt_top⟩⟩).ne, hIMT', hIMbT',
    hsupp, fun k => add_le_add (hmassT' k) (hmassbT' k), hweak, htransfer⟩

private theorem flat_cauchy_limit :
    ∀ (P n : ℕ) (U : Set (Eucl P)), IsOpen U → ∀ (Tj : ℕ → CurrentOn U n)
      (T : CurrentOn U n), (∀ ε : ℝ≥0∞, 0 < ε → ∀ J : Set ℕ, J.Infinite →
        ∃ J' ⊆ J, J'.Infinite ∧ ∀ i ∈ J', ∀ j ∈ J', ∃ (R : CurrentOn U (n + 1))
          (S : CurrentOn U n), CurrentOn.IsIntegerMultiplicity R ∧ CurrentOn.IsIntegerMultiplicity S ∧
          (∀ ω, Tj i ω - Tj j ω = R.boundary ω + S ω) ∧ R.mass + S.mass < ε) →
      WeaklyConvergesOn Tj T → ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ ℓ : ℕ,
        ∃ (R : CurrentOn U (n + 1)) (S : CurrentOn U n),
          CurrentOn.IsIntegerMultiplicity R ∧ CurrentOn.IsIntegerMultiplicity S ∧
          (∀ ω, Tj (φ ℓ) ω - T ω = R.boundary ω + S ω) ∧ R.mass + S.mass ≤ 2 * 2⁻¹ ^ ℓ := by
  intro P n U hU Tj T htb hweak
  obtain ⟨φ, hφ, hpair⟩ := nested_subseq _ fun r =>
    htb (2⁻¹ ^ r) (ENNReal.pow_pos (ENNReal.inv_pos.2 ENNReal.ofNat_ne_top) r)
  choose R S hR hS hRS hRSmass using hpair
  refine ⟨φ, hφ, fun ℓ => ?_⟩
  have htail : ∑' k, (R (ℓ + k)).mass + ∑' k, (S (ℓ + k)).mass ≤ 2 * 2⁻¹ ^ ℓ :=
    calc ∑' k, (R (ℓ + k)).mass + ∑' k, (S (ℓ + k)).mass
        = ∑' k, ((R (ℓ + k)).mass + (S (ℓ + k)).mass) := ENNReal.tsum_add.symm
      _ ≤ ∑' k, (2⁻¹ : ℝ≥0∞) ^ ℓ * 2⁻¹ ^ k :=
          ENNReal.tsum_le_tsum fun k => (hRSmass (ℓ + k)).le.trans_eq (pow_add _ _ _)
      _ = 2 * 2⁻¹ ^ ℓ := by
          rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv,
            mul_comm]
  have hfin : (2 : ℝ≥0∞) * 2⁻¹ ^ ℓ < ∞ :=
    ENNReal.mul_lt_top ENNReal.ofNat_lt_top (ENNReal.pow_lt_top (ENNReal.inv_lt_top.2 two_pos))
  obtain ⟨X, hX, hXmass, hXim⟩ := integer_multiplicity_tsum P (n + 1) U hU
    (fun k => R (ℓ + k)) (fun _ => 1) (fun k => hR (ℓ + k)) fun W hW => by
      simp only [Int.natAbs_one, Nat.cast_one, one_mul]
      exact (ENNReal.tsum_le_tsum fun k =>
        (R (ℓ + k)).massOn_mono (subset_closure.trans hW.2.2)).trans_lt
        ((le_self_add.trans htail).trans_lt hfin)
  obtain ⟨Y, hY, hYmass, hYim⟩ := integer_multiplicity_tsum P n U hU
    (fun k => S (ℓ + k)) (fun _ => 1) (fun k => hS (ℓ + k)) fun W hW => by
      simp only [Int.natAbs_one, Nat.cast_one, one_mul]
      exact (ENNReal.tsum_le_tsum fun k =>
        (S (ℓ + k)).massOn_mono (subset_closure.trans hW.2.2)).trans_lt
        ((le_add_self.trans htail).trans_lt hfin)
  refine ⟨X, Y, hXim, hYim, telescope_limit P n U (fun r => Tj (φ r)) T R S
    X Y ℓ hRS (fun ω => (hweak ω).comp hφ.tendsto_atTop)
    (fun η => by simpa only [Int.cast_one, one_mul] using hX η)
    (fun ω => by simpa only [Int.cast_one, one_mul] using hY ω), ?_⟩
  refine le_trans (add_le_add ?_ ?_) htail
  · simpa only [CurrentOn.mass, Int.natAbs_one, Nat.cast_one, one_mul] using hXmass U
  · simpa only [CurrentOn.mass, Int.natAbs_one, Nat.cast_one, one_mul] using hYmass U

private theorem finite_net :
    ∀ (P m : ℕ) (U : Set (Eucl P)), IsOpen U → ∀ (K : Set (Eucl P)), IsCompact K → K ⊆ U →
    ∃ C : ℝ≥0, ∀ (B : ℝ≥0∞), B ≠ ∞ → ∀ ρ : ℝ, 0 < ρ →
      ∃ Qs : Set (CurrentOn U (m + 1)), Qs.Finite ∧
      ∀ T : CurrentOn U (m + 1), CurrentOn.IsIntegerMultiplicity T →
        CurrentOn.IsIntegerMultiplicity T.boundary → T.support ⊆ K → T.mass + T.boundary.mass ≤ B →
        ∃ Q ∈ Qs, ∃ (R : CurrentOn U (m + 1 + 1)) (S : CurrentOn U (m + 1)),
          CurrentOn.IsIntegerMultiplicity R ∧ CurrentOn.IsIntegerMultiplicity S ∧
          (∀ ω, T ω - Q ω = R.boundary ω + S ω) ∧ R.mass + S.mass ≤ C * ENNReal.ofReal ρ * B := by
  have hDT := deformation_of_finite_mass
  intro P m U hU K hK hKU
  have hzero : ∀ (N k : ℕ) (V : Set (Eucl N)),
      CurrentOn.IsIntegerMultiplicity (0 : CurrentOn V k) := by
    intro N k V
    refine ⟨∅, fun _ => 1, fun _ => 0, ⟨empty_subset V, nullMeasurableSet_empty,
      countablyRectifiable_of_measure_zero measure_empty,
      fun x hx => absurd hx (notMem_empty x), fun _ _ _ => by simp, aestronglyMeasurable_const,
      by simp⟩, fun x hx => absurd hx (notMem_empty x), fun ω => ?_⟩
    simp [rectifiableCurrentIntegral]
  have hmass0 : ∀ (N k : ℕ) (V : Set (Eucl N)), (0 : CurrentOn V k).mass = 0 := by
    intro N k V
    refine le_antisymm (sSup_le ?_) zero_le
    rintro _ ⟨ω, -, rfl⟩
    simp
  have hchains : ∀ (n N : ℕ) (V : Set (Eucl N)) (ρ : ℝ) (Bs : Set (LatticeFaceIndex n N → ℝ)),
      Bs.Finite → {Pc : CurrentOn V n | ∃ β ∈ Bs, CurrentOn.IsLatticeChain ρ β Pc}.Finite := by
    intro n N V ρ Bs hBs
    classical
    let Φ : (LatticeFaceIndex n N → ℝ) → CurrentOn V n := fun β =>
      if h : ∃ Pc : CurrentOn V n, CurrentOn.IsLatticeChain ρ β Pc then h.choose else 0
    refine (hBs.image Φ).subset ?_
    rintro Pc ⟨β, hβ, hPc⟩
    have h : ∃ Pc : CurrentOn V n, CurrentOn.IsLatticeChain ρ β Pc := ⟨Pc, hPc⟩
    refine ⟨β, hβ, CurrentOn.ext fun ω => ?_⟩
    simp only [Φ, dite_eq_left h]
    rw [h.choose_spec ω, hPc ω]
  have htransfer : ∀ C : ℝ≥0, (∀ (B : ℝ≥0∞), B ≠ ∞ → ∀ ρ : ℝ, 0 < ρ →
      ∃ Qs : Set (CurrentOn (univ : Set (Eucl P)) (m + 1)), Qs.Finite ∧
      ∀ X : CurrentOn (univ : Set (Eucl P)) (m + 1), CurrentOn.IsIntegerMultiplicity X →
        CurrentOn.IsIntegerMultiplicity X.boundary → X.support ⊆ K → X.mass + X.boundary.mass ≤ B →
        ∃ Q ∈ Qs, ∃ (R : CurrentOn (univ : Set (Eucl P)) (m + 1 + 1))
          (S : CurrentOn (univ : Set (Eucl P)) (m + 1)),
          CurrentOn.IsIntegerMultiplicity R ∧ CurrentOn.IsIntegerMultiplicity S ∧
          (∀ ω, X ω - Q ω = R.boundary ω + S ω) ∧ R.mass + S.mass ≤ C * ENNReal.ofReal ρ * B) →
      ∀ (B : ℝ≥0∞), B ≠ ∞ → ∀ ρ : ℝ, 0 < ρ →
      ∃ Qs : Set (CurrentOn U (m + 1)), Qs.Finite ∧
      ∀ T : CurrentOn U (m + 1), CurrentOn.IsIntegerMultiplicity T →
        CurrentOn.IsIntegerMultiplicity T.boundary → T.support ⊆ K → T.mass + T.boundary.mass ≤ B →
        ∃ Q ∈ Qs, ∃ (R : CurrentOn U (m + 1 + 1)) (S : CurrentOn U (m + 1)),
          CurrentOn.IsIntegerMultiplicity R ∧ CurrentOn.IsIntegerMultiplicity S ∧
          (∀ ω, T ω - Q ω = R.boundary ω + S ω) ∧ R.mass + S.mass ≤ C * ENNReal.ofReal ρ * B := by
    intro C hnet B hB ρ hρ
    obtain ⟨Qs, hQs, hXnet⟩ := hnet B hB ρ hρ
    refine ⟨(fun Q => Q.restrictDomain (subset_univ U)) '' Qs, hQs.image _, ?_⟩
    intro T hT hdT hspt hmass
    have hTm : T.mass ≠ ∞ := ne_top_of_le_ne_top hB (le_self_add.trans hmass)
    obtain ⟨X, hXT, hXspt, hXm, hXdm, hXim, hXdim⟩ :=
      extend_to_univ P m U K hU hK hKU T hspt hTm
    obtain ⟨Q, hQ, R, S, hR, hS, hEq, hRS⟩ :=
      hXnet X (hXim hT) (hXdim hdT) hXspt ((add_le_add hXm hXdm).trans hmass)
    have hRU := restrictDomain_mass_im P (m + 1 + 1) univ U (subset_univ U) hU R
    have hSU := restrictDomain_mass_im P (m + 1) univ U (subset_univ U) hU S
    refine ⟨Q.restrictDomain (subset_univ U), ⟨Q, hQ, rfl⟩, R.restrictDomain (subset_univ U),
      S.restrictDomain (subset_univ U), hRU.2 hR, hSU.2 hS, fun ω => ?_,
      (add_le_add hRU.1 hSU.1).trans hRS⟩
    rw [← hXT]
    exact hEq (testFormInclusion (subset_univ U) (m + 1) ω)
  rcases lt_trichotomy P (m + 1) with hP | rfl | hP
  · refine ⟨0, fun B _ ρ _ => ⟨{0}, finite_singleton 0, fun T _ _ _ _ =>
      ⟨0, mem_singleton 0, 0, 0, hzero P (m + 1 + 1) U, hzero P (m + 1) U, fun ω => ?_, ?_⟩⟩⟩
    · have hω : ω = 0 := by
        apply Subtype.ext
        funext x
        ext v
        refine AlternatingMap.map_linearDependent
          ((ω : EuclideanForm (Eucl P) (m + 1)) x).toAlternatingMap v fun hv => ?_
        have hle := hv.fintype_card_le_finrank
        rw [Fintype.card_fin, finrank_euclideanSpace_fin] at hle
        exact absurd hle (Nat.not_le.2 hP)
      have hT : T ω = 0 := by
        rw [hω, map_zero]
      simp [hT]
    · simp [hmass0]
  · obtain ⟨c, hc⟩ := Deformation.top_dimensional_approximation m
    refine ⟨c, htransfer c fun B hB ρ hρ => ?_⟩
    set Y : Set (Eucl (m + 1)) := cthickening (Real.sqrt ((m + 1 : ℕ) : ℝ) * ρ) K
    set A : ℝ := 2 * B.toReal / ρ ^ (m + 1) with hA
    set Bs := {β : LatticeFaceIndex (m + 1) (m + 1) → ℝ | (∀ F, ∃ k : ℤ, β F = k) ∧
      ∀ F, β F ≠ 0 → latticeFace ρ F ⊆ Y ∧ |β F| ≤ A}
    have hBsfin : Bs.Finite := lattice_coeff_finite (m + 1) (m + 1) ρ hρ Y
      hK.isBounded.cthickening A
    refine ⟨{Pc | ∃ β ∈ Bs, CurrentOn.IsLatticeChain ρ β Pc}, hchains (m + 1) (m + 1) univ ρ Bs hBsfin, ?_⟩
    intro X hX _ hspt hmass
    have hXm : X.mass ≤ B := le_self_add.trans hmass
    have hXdm : X.boundary.mass ≤ B := le_add_self.trans hmass
    obtain ⟨β, Pc, S, hPc, hβint, hβface, hβmass, hS, hEq, hSm⟩ :=
      hc X hX (hXm.trans_lt hB.lt_top) (hXdm.trans_lt hB.lt_top) ρ hρ
    have hβ : β ∈ Bs := by
      refine ⟨hβint, fun F hF => ⟨(hβface F hF).trans (cthickening_subset_of_subset _ hspt), ?_⟩⟩
      have h := (ENNReal.ofReal_le_iff_le_toReal (ENNReal.mul_ne_top ENNReal.ofNat_ne_top hB)).1
        ((hβmass F).trans (mul_le_mul_right hXm 2))
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofNat] at h
      rw [hA, le_div_iff₀ (pow_pos hρ _)]
      exact h
    refine ⟨Pc, ⟨β, hβ, hPc⟩, 0, S, hzero (m + 1) (m + 1 + 1) univ, hS, fun ω => ?_, ?_⟩
    · simp [hEq ω]
    · rw [hmass0, zero_add]
      exact hSm.trans (mul_le_mul_right hXdm _)
  · obtain ⟨ℓ, rfl⟩ : ∃ ℓ, P = m + 1 + ℓ := ⟨P - (m + 1), by omega⟩
    obtain ⟨C, hC⟩ := hDT m ℓ (by omega)
    refine ⟨C, htransfer C fun B hB ρ hρ => ?_⟩
    set Y : Set (Eucl (m + 1 + ℓ)) :=
      cthickening (2 * Real.sqrt ((m + 1 + ℓ : ℕ) : ℝ) * ρ) K
    set A : ℝ := C * B.toReal / ρ ^ (m + 1) with hA
    set Bs := {β : LatticeFaceIndex (m + 1) (m + 1 + ℓ) → ℝ | (∀ F, ∃ k : ℤ, β F = k) ∧
      ∀ F, β F ≠ 0 → latticeFace ρ F ⊆ Y ∧ |β F| ≤ A}
    have hBsfin : Bs.Finite := lattice_coeff_finite (m + 1) (m + 1 + ℓ) ρ hρ
      Y hK.isBounded.cthickening A
    refine ⟨{Pc | ∃ β ∈ Bs, CurrentOn.IsLatticeChain ρ β Pc},
      hchains (m + 1) (m + 1 + ℓ) univ ρ Bs hBsfin, ?_⟩
    intro X hX hdX hspt hmass
    have hXm : X.mass ≤ B := le_self_add.trans hmass
    obtain ⟨Pc, β, R, S, hPc, hEq, hPcm, -, hRm, hSm, hsptPR, -, hIM, hSim⟩ :=
      hC X (hmass.trans_lt hB.lt_top) ρ hρ
    obtain ⟨hβint, -, hRim⟩ := hIM hX
    have hβ : β ∈ Bs := by
      refine ⟨hβint, fun F hF => ?_⟩
      obtain ⟨hFspt, hFmass⟩ :=
        lattice_chain_coeff m (m + 1 + ℓ) ρ β Pc hρ hPc F hF
      refine ⟨fun x hx => thickening_subset_cthickening _ _
        (thickening_subset_of_subset _ hspt (hsptPR (mem_union_left _ (hFspt hx)))), ?_⟩
      have h := (ENNReal.ofReal_le_iff_le_toReal (ENNReal.mul_ne_top ENNReal.coe_ne_top hB)).1
        (hFmass.trans (hPcm.trans (mul_le_mul_right hXm _)))
      rw [ENNReal.toReal_mul, ENNReal.coe_toReal] at h
      rw [hA, le_div_iff₀ (pow_pos hρ _)]
      exact h
    refine ⟨Pc, ⟨β, hβ, hPc⟩, R, S, hRim, hSim hX hdX, hEq, ?_⟩
    calc R.mass + S.mass
        ≤ C * ENNReal.ofReal ρ * X.mass + C * ENNReal.ofReal ρ * X.boundary.mass :=
          add_le_add hRm hSm
      _ = C * ENNReal.ofReal ρ * (X.mass + X.boundary.mass) := (mul_add _ _ _).symm
      _ ≤ C * ENNReal.ofReal ρ * B := mul_le_mul_right hmass _

private theorem total_boundedness : ∀ (P m : ℕ) (U : Set (Eucl P)), IsOpen U → ∀ (K : Set (Eucl P)), IsCompact K → K ⊆ U → ∀ (B : ℝ≥0∞), B ≠ ∞ → ∀ (Tj : ℕ → CurrentOn U (m + 1)), (∀ j, CurrentOn.IsIntegerMultiplicity (Tj j)) → (∀ j, CurrentOn.IsIntegerMultiplicity (Tj j).boundary) → (∀ j, (Tj j).support ⊆ K) → (∀ j, (Tj j).mass + (Tj j).boundary.mass ≤ B) → ∀ ε : ℝ≥0∞, 0 < ε → ∀ J : Set ℕ, J.Infinite → ∃ J' ⊆ J, J'.Infinite ∧ ∀ i ∈ J', ∀ j ∈ J', ∃ (R : CurrentOn U (m + 1 + 1)) (S : CurrentOn U (m + 1)), CurrentOn.IsIntegerMultiplicity R ∧ CurrentOn.IsIntegerMultiplicity S ∧ (∀ ω, Tj i ω - Tj j ω = R.boundary ω + S ω) ∧ R.mass + S.mass < ε := by
  have hDef := deformation_of_finite_mass
  intro P m U hU K hK hKU B hB Tj hTj hbTj hsupp hmass ε hε J hJ
  obtain ⟨C, hC⟩ := finite_net P m U hU K hK hKU
  have h2CB : 2 * (C : ℝ≥0∞) * B ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofNat_ne_top ENNReal.coe_ne_top) hB
  obtain ⟨ρ, hρ, hρε⟩ := ENNReal.exists_nnreal_pos_mul_lt h2CB hε.ne'
  obtain ⟨Qs, hQs, hnet⟩ := hC B hB ρ (NNReal.coe_pos.2 hρ)
  choose Q hQ R S hR hS hTRS hRS using
    fun j => hnet (Tj j) (hTj j) (hbTj j) (hsupp j) (hmass j)
  rw [ENNReal.ofReal_coe_nnreal] at hRS
  obtain ⟨q, -, hq⟩ : ∃ q ∈ Qs, {j | j ∈ J ∧ Q j = q}.Infinite := by
    by_contra hfin
    exact hJ ((hQs.biUnion fun q hq => Set.not_infinite.1 fun hinf => hfin ⟨q, hq, hinf⟩).subset
      fun j hj => Set.mem_biUnion (hQ j) ⟨hj, rfl⟩)
  refine ⟨{j | j ∈ J ∧ Q j = q}, fun j hj => hj.1, hq, fun i hi j hj => ?_⟩
  obtain ⟨R', S', hR', hS', hRS', hmass'⟩ := flat_sub
    P (m + 1) U hU (R i) (R j) (S i) (S j) (hR i) (hR j) (hS i) (hS j)
  refine ⟨R', S', hR', hS', fun ω => ?_, ?_⟩
  · rw [hRS' ω, ← hTRS i ω, ← hTRS j ω, hi.2, hj.2]
    ring
  · calc R'.mass + S'.mass ≤ ((R i).mass + (S i).mass) + ((R j).mass + (S j).mass) := hmass'
      _ ≤ C * ρ * B + C * ρ * B := add_le_add (hRS i) (hRS j)
      _ = ρ * (2 * C * B) := by ring
      _ < ε := hρε

theorem weaklyConvergesOn_iff_flatDistance_tendsto_zero :
  ∀ (P m : ℕ) (U : Set (Eucl P)), IsOpen U →
    ∀ (T : CurrentOn U (m + 1)) (Tj : ℕ → CurrentOn U (m + 1)),
      CurrentOn.IsIntegerMultiplicity T → (∀ j, CurrentOn.IsIntegerMultiplicity (Tj j)) →
      (∀ W, IsCompactlyContainedOpen W U →
        (⨆ j, ((Tj j).massOn W + (Tj j).boundary.massOn W)) < ∞) →
      (WeaklyConvergesOn Tj T ↔
        ∀ W, IsCompactlyContainedOpen W U →
          Tendsto (fun j => CurrentOn.flatDistance W (Tj j) T) atTop (𝓝 0)) := by
  intro P m U hU T Tj hT hTj hbound
  refine ⟨fun hweak W hW => ?_, flat_to_weak P (m + 1) U hU T Tj⟩
  refine tendsto_of_subseq_tendsto fun ns hns => ?_
  obtain ⟨ψ, K, B, T', T'j, -, hK, hKU, hB, hT'j, hT'jb, hT'js, hT'jm, hT'w, hd⟩ :=
    flat_localization
      P m U hU T (fun j => Tj (ns j)) hT (fun j => hTj (ns j))
      (fun V hV => (iSup_comp_le (fun j => (Tj j).massOn V + (Tj j).boundary.massOn V) ns).trans_lt
        (hbound V hV))
      (fun ω => (hweak ω).comp hns) W hW
  obtain ⟨φ, -, hφ⟩ := flat_cauchy_limit P (m + 1) U hU T'j T'
    (total_boundedness P m U hU K hK hKU B hB T'j
      hT'j hT'jb hT'js hT'jm) hT'w
  refine ⟨fun ℓ => ψ (φ ℓ), ?_⟩
  have hWU : W ⊆ U := subset_closure.trans hW.2.2
  have hle : ∀ ℓ, CurrentOn.flatDistance W (Tj (ns (ψ (φ ℓ)))) T ≤ 2 * 2⁻¹ ^ ℓ := fun ℓ => by
    obtain ⟨R, S, hR, hS, hRS, hRSm⟩ := hφ ℓ
    calc CurrentOn.flatDistance W (Tj (ns (ψ (φ ℓ)))) T ≤ S.massOn W + R.massOn W := hd (φ ℓ) R S hR hS hRS
      _ ≤ S.mass + R.mass := add_le_add (S.massOn_mono hWU) (R.massOn_mono hWU)
      _ = R.mass + S.mass := add_comm _ _
      _ ≤ 2 * 2⁻¹ ^ ℓ := hRSm
  have hlim : Tendsto (fun ℓ : ℕ => (2 : ℝ≥0∞) * 2⁻¹ ^ ℓ) atTop (𝓝 0) := by
    have h := ENNReal.Tendsto.const_mul (a := 2)
      (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one ENNReal.one_half_lt_one)
      (Or.inr ENNReal.ofNat_ne_top)
    rwa [mul_zero] at h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ => zero_le) hle

end DifferentialGeometry.Analysis.GeometricMeasure.FlatConvergence
