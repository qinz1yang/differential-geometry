/-
Copyright (c) 2026 Zhengyang Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhengyang Zhang
-/
module
public import DifferentialGeometry.Analysis.GeometricMeasure.Currents.Deformation
public import DifferentialGeometry.Analysis.GeometricMeasure.Currents.MassCompactness
public import DifferentialGeometry.Analysis.GeometricMeasure.Slicing.Slicing

@[expose] public section

open Filter Function MeasureTheory Metric Set
open scoped ENNReal NNReal _root_.Topology

namespace DifferentialGeometry.Analysis.GeometricMeasure.PolyhedralApproximation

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

private theorem boundary_mass_le_massOn_of_eq_on_open : ∀ (P m : ℕ) (U₁ U₂ W V : Set (Eucl P)) (X : CurrentOn U₁ (m + 1)) (A : CurrentOn U₂ (m + 1)), IsOpen W → W ⊆ U₂ → IsCompact (closure V) → closure V ⊆ W → (∀ (η : TestFormOn U₁ (m + 1)) (η' : TestFormOn U₂ (m + 1)), (∀ x ∈ V, (η : EuclideanForm (Eucl P) (m + 1)) x = (η' : EuclideanForm (Eucl P) (m + 1)) x) → X η = A η') → X.boundary.mass ≤ A.boundary.massOn W := by
  intro P m U₁ U₂ W V X A hW hWU hV hVW hXA
  obtain ⟨δ, hδ, hCW⟩ := hV.exists_cthickening_subset_open hW hVW
  have hCc : IsCompact (cthickening δ (closure V)) := hV.cthickening
  have hVC : closure V ⊆ interior (cthickening δ (closure V)) :=
    (self_subset_thickening hδ _).trans
      (interior_maximal (thickening_subset_cthickening δ _) isOpen_thickening)
  obtain ⟨χ, hχ1, hχ0, hχI⟩ := exists_contMDiffMap_one_nhds_of_subset_interior
    (modelWithCornersSelf ℝ (Eucl P)) (n := ⊤) isClosed_closure hVC
  have hχs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (χ : Eucl P → ℝ) :=
    contMDiff_iff_contDiff.mp χ.contMDiff
  have hhom : ∀ (c : ℝ) (α : Covector (Eucl P) m),
      euclideanCovectorNorm (c • α) = |c| * euclideanCovectorNorm α := by
    intro c α
    unfold euclideanCovectorNorm
    rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul (sq_nonneg c), Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun I _ => ?_
    split_ifs <;> simp [mul_pow]
  refine sSup_le ?_
  rintro _ ⟨ψ, hψ, rfl⟩
  set ψf : EuclideanForm (Eucl P) m := (ψ : EuclideanForm (Eucl P) m)
  let ψ'f : EuclideanForm (Eucl P) m := fun x => χ x • ψf x
  have hψ'0 : ∀ x ∉ cthickening δ (closure V), ψ'f x = 0 := fun x hx => by
    simp only [ψ'f, hχ0 x hx, zero_smul]
  have hψ'C : tsupport ψ'f ⊆ cthickening δ (closure V) :=
    closure_minimal (Function.support_subset_iff'.mpr hψ'0) isClosed_cthickening
  let ψ' : TestFormOn U₂ m :=
    ⟨ψ'f, ⟨⟨hχs.smul ψ.property.1.1, HasCompactSupport.intro hCc hψ'0⟩, hψ'C.trans (hCW.trans hWU)⟩⟩
  have hψ'adm : ψ' ∈ massAdmissibleOn U₂ m W := by
    refine ⟨hψ'C.trans hCW, fun x => ?_⟩
    change euclideanCovectorNorm (χ x • ψf x) ≤ 1
    rw [hhom, abs_of_nonneg (hχI x).1]
    calc χ x * euclideanCovectorNorm (ψf x) ≤ 1 * 1 :=
          mul_le_mul (hχI x).2 (hψ.2 x) (euclideanCovectorNorm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  have hloc : ∀ x ∈ V, extDeriv ψf x = extDeriv ψ'f x := by
    intro x hx
    apply Filter.EventuallyEq.extDeriv_eq
    filter_upwards [nhds_le_nhdsSet (subset_closure hx) hχ1] with y hy
    simp only [ψ'f, hy, one_smul]
  have key : X.boundary ψ = A.boundary ψ' := by
    rw [CurrentOn.boundary_apply, CurrentOn.boundary_apply]
    exact hXA _ _ hloc
  calc ENNReal.ofReal (X.boundary ψ) = ENNReal.ofReal (A.boundary ψ') := by rw [key]
    _ ≤ A.boundary.massOn W := A.boundary.le_massOn hψ'adm

private theorem exhaustion_function : ∀ (P : ℕ) (U : Set (Eucl P)), IsOpen U → ∃ φ : Eucl P → ℝ, LipschitzWith 1 φ ∧ (∀ t : ℝ, 0 < t → IsCompact {x | t ≤ φ x} ∧ {x | t ≤ φ x} ⊆ U) ∧ ∀ K : Set (Eucl P), IsCompact K → K ⊆ U → ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ K, δ ≤ φ x := by
  intro P U hU
  let g : Eucl P → ℝ := fun x => 1 / (1 + ‖x‖)
  have hg_pos : ∀ x, 0 < g x := fun x => by positivity
  have hg_lip : LipschitzWith 1 g := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    have hx : 0 < 1 + ‖x‖ := by positivity
    have hy : 0 < 1 + ‖y‖ := by positivity
    rw [Real.dist_eq, NNReal.coe_one, one_mul, dist_eq_norm,
      div_sub_div _ _ hx.ne' hy.ne', abs_div, abs_of_pos (mul_pos hx hy), div_le_iff₀ (mul_pos hx hy)]
    calc |1 * (1 + ‖y‖) - (1 + ‖x‖) * 1| = |‖y‖ - ‖x‖| := by ring_nf
      _ ≤ ‖y - x‖ := abs_norm_sub_norm_le y x
      _ = ‖x - y‖ := norm_sub_rev y x
      _ ≤ ‖x - y‖ * ((1 + ‖x‖) * (1 + ‖y‖)) :=
        le_mul_of_one_le_right (norm_nonneg _) (by nlinarith [norm_nonneg x, norm_nonneg y])
  have hg_ball : ∀ t : ℝ, 0 < t → ∀ x, t ≤ g x → x ∈ closedBall (0 : Eucl P) (1 / t) := by
    intro t ht x hx
    have h1 : 0 < 1 + ‖x‖ := by positivity
    have h2 : t * (1 + ‖x‖) ≤ 1 := (le_div_iff₀ h1).mp hx
    rw [mem_closedBall, dist_zero_right, le_div_iff₀ ht]
    nlinarith
  suffices key : ∀ φ : Eucl P → ℝ, LipschitzWith 1 φ → (∀ x, φ x ≤ g x) → (∀ x ∈ U, 0 < φ x) →
      (∀ x, x ∉ U → φ x ≤ 0) → LipschitzWith 1 φ ∧
        (∀ t : ℝ, 0 < t → IsCompact {x | t ≤ φ x} ∧ {x | t ≤ φ x} ⊆ U) ∧
        ∀ K : Set (Eucl P), IsCompact K → K ⊆ U → ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ K, δ ≤ φ x by
    by_cases hUc : U = univ
    · exact ⟨g, key g hg_lip (fun x => le_rfl) (fun x _ => hg_pos x)
        (fun x hx => absurd (hUc ▸ mem_univ x) hx)⟩
    · have hne : (Uᶜ).Nonempty := nonempty_compl.mpr hUc
      have hcl : IsClosed Uᶜ := hU.isClosed_compl
      refine ⟨fun x => min (infDist x Uᶜ) (g x), key _ ?_ (fun x => min_le_right _ _)
        (fun x hx => ?_) (fun x hx => ?_)⟩
      · have h := (lipschitz_infDist_pt Uᶜ).min hg_lip
        rwa [max_self] at h
      · exact lt_min ((hcl.notMem_iff_infDist_pos hne).mp fun h => h hx) (hg_pos x)
      · exact (min_le_left _ _).trans (infDist_zero_of_mem hx).le
  intro φ hφ hφg hφpos hφneg
  refine ⟨hφ, fun t ht => ⟨?_, fun x hx => ?_⟩, fun K hK hKU => ?_⟩
  · exact (isCompact_closedBall (0 : Eucl P) (1 / t)).of_isClosed_subset
      (isClosed_le continuous_const hφ.continuous) fun x hx => hg_ball t ht x (hx.trans (hφg x))
  · by_contra hxU
    exact absurd (ht.trans_le hx) (not_lt.mpr (hφneg x hxU))
  · rcases K.eq_empty_or_nonempty with rfl | hKne
    · exact ⟨1, one_pos, fun x hx => absurd hx (notMem_empty x)⟩
    · obtain ⟨x₀, hx₀K, hmin⟩ := hK.exists_isMinOn hKne hφ.continuous.continuousOn
      exact ⟨φ x₀, hφpos x₀ (hKU hx₀K), fun x hx => hmin hx⟩

private theorem restriction_exists : ∀ (P n : ℕ) (U : Set (Eucl P)), IsOpen U → ∀ T : CurrentOn U n, (∀ (μ : Measure (Eucl P)) (v : Eucl P → NVector (Eucl P) n), CurrentOn.IsMeasureRepresentation T μ v → ∀ A : Set (Eucl P), MeasurableSet A → ∃ S : CurrentOn U n, CurrentOn.IsRestriction T A S) ∧ ∀ (A : Set (Eucl P)) (S : CurrentOn U n), CurrentOn.IsRestriction T A S → ∀ W : Set (Eucl P), IsCompactlyContainedOpen W U → S.massOn W < ∞ := by
  intro P n U hU T
  have coord_le : ∀ (α : Covector (Eucl P) n) (I : IncreasingMultiIndex n P),
      |euclideanCovectorCoordinate α I| ≤ ‖α‖ := by
    intro α I
    calc |euclideanCovectorCoordinate α I|
        = ‖α (fun j => EuclideanSpace.single (I j) (1 : ℝ))‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖α‖ * ∏ j, ‖EuclideanSpace.single (I j) (1 : ℝ)‖ := α.le_opNorm _
      _ = ‖α‖ := by simp
  have key : ∀ (μ : Measure (Eucl P)) (v : Eucl P → NVector (Eucl P) n),
      CurrentOn.IsMeasureRepresentation T μ v → ∀ K : Set (Eucl P), IsCompact K → K ⊆ U →
      ∃ G : Eucl P → ℝ, (∀ x, 0 ≤ G x) ∧ IntegrableOn G K μ ∧
        ∀ (x : Eucl P) (α : Covector (Eucl P) n) (b : ℝ),
          (∀ I : IncreasingMultiIndex n P, |euclideanCovectorCoordinate α I| ≤ b) →
            |v x α| ≤ b * G x := by
    intro μ v hrep K hK hKU
    obtain ⟨r, hr, hrU⟩ := hK.exists_cthickening_subset_open hU hKU
    obtain ⟨χ, hχ, -, hχs, hχK⟩ := exists_contDiff_support_eq_eq_one_iff (n := ⊤)
      (isOpen_thickening (δ := r) (E := K)) hK.isClosed (self_subset_thickening hr K)
    have hχt : tsupport χ ⊆ cthickening r K := by
      rw [tsupport, hχs]
      exact closure_thickening_subset_cthickening r K
    have hcoord : ∀ I : IncreasingMultiIndex n P, IntegrableOn
        (fun x => v x (wedgeCovectors n (fun j => EuclideanSpace.proj (I j)))) K μ := by
      intro I
      have hmem : (fun x => χ x • wedgeCovectors n (fun j => EuclideanSpace.proj (I j)) :
          EuclideanForm (Eucl P) n) ∈ testFormOnSubmodule (E := Eucl P) U n :=
        ⟨⟨hχ.smul contDiff_const, hK.cthickening.of_isClosed_subset (isClosed_tsupport _)
            ((tsupport_smul_subset_left _ _).trans hχt)⟩,
          (tsupport_smul_subset_left _ _).trans (hχt.trans hrU)⟩
      refine (hrep ⟨_, hmem⟩).1.integrableOn.congr_fun (fun x hx => ?_)
        hK.isClosed.measurableSet
      change v x (χ x • _) = v x _
      rw [(hχK x).1 hx, one_smul]
    refine ⟨fun x => ∑ I : IncreasingMultiIndex n P,
        |v x (wedgeCovectors n (fun j => EuclideanSpace.proj (I j)))|,
      fun x => Finset.sum_nonneg fun I _ => abs_nonneg _,
      integrable_finsetSum _ fun I _ => (hcoord I).abs, ?_⟩
    intro x α b hb
    beta_reduce
    rw [nVector_pairing_expansion P n (v x) α, Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun I _ => ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (hb I) (abs_nonneg _)
  refine ⟨fun μ v hrep A hA => ?_, fun A S hS W hW => ?_⟩
  · let L : TestFormOn U n →ₗ[ℝ] ℝ :=
      { toFun := fun ω => ∫ x in A, v x ((ω : EuclideanForm (Eucl P) n) x) ∂μ
        map_add' := fun ω η => by
          simp only [Submodule.coe_add, Pi.add_apply, map_add]
          exact integral_add (hrep ω).1.integrableOn (hrep η).1.integrableOn
        map_smul' := fun c ω => by
          simp only [Submodule.coe_smul, Pi.smul_apply, map_smul, smul_eq_mul, RingHom.id_apply]
          exact integral_const_mul c _ }
    refine ⟨⟨L, fun ωs hconv => ?_⟩, hA, μ, v, hrep, fun ω => rfl⟩
    obtain ⟨K, hK, hKU, hsupp, -, hder⟩ := hconv
    obtain ⟨G, hG0, hGint, hGb⟩ := key μ v hrep K hK hKU
    have hKm : MeasurableSet K := hK.isClosed.measurableSet
    have hC0 : 0 ≤ ∫ x in K, G x ∂μ := setIntegral_nonneg hKm fun x _ => hG0 x
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hδ : 0 < ε / ((∫ x in K, G x ∂μ) + 1) := div_pos hε (by linarith)
    filter_upwards [Metric.tendstoUniformlyOn_iff.1 (hder 0) _ hδ] with j hj
    have hbound : ∀ x, ‖v x ((ωs j : EuclideanForm (Eucl P) n) x)‖ ≤
        ε / ((∫ x in K, G x ∂μ) + 1) * K.indicator G x := by
      intro x
      by_cases hx : x ∈ K
      · have hjx := hj x hx
        rw [Submodule.coe_zero, iteratedFDeriv_zero, Pi.zero_apply, dist_zero_left,
          norm_iteratedFDeriv_zero] at hjx
        rw [indicator_of_mem hx, Real.norm_eq_abs]
        exact (hGb x _ _ fun I => coord_le _ I).trans
          (mul_le_mul_of_nonneg_right hjx.le (hG0 x))
      · have h0 : (ωs j : EuclideanForm (Eucl P) n) x = 0 :=
          image_eq_zero_of_notMem_tsupport fun h => hx (hsupp j h)
        rw [h0, map_zero, norm_zero, indicator_of_notMem hx, mul_zero]
    have hint : Integrable (fun x => ε / ((∫ x in K, G x ∂μ) + 1) * K.indicator G x) μ :=
      (IntegrableOn.integrable_indicator hGint hKm).const_mul _
    rw [dist_zero_right]
    calc ‖∫ x in A, v x ((ωs j : EuclideanForm (Eucl P) n) x) ∂μ‖
        ≤ ∫ x in A, ε / ((∫ x in K, G x ∂μ) + 1) * K.indicator G x ∂μ :=
          norm_integral_le_of_norm_le hint.integrableOn (ae_of_all _ hbound)
      _ ≤ ∫ x, ε / ((∫ x in K, G x ∂μ) + 1) * K.indicator G x ∂μ :=
          integral_mono_measure Measure.restrict_le_self
            (ae_of_all _ fun x => mul_nonneg hδ.le (indicator_nonneg (fun y _ => hG0 y) x)) hint
      _ = ε / ((∫ x in K, G x ∂μ) + 1) * ∫ x in K, G x ∂μ := by
          rw [integral_const_mul, integral_indicator hKm]
      _ < ε := by
          rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]
          nlinarith
  · obtain ⟨-, μ, v, hrep, hSω⟩ := hS
    obtain ⟨-, hWc, hWU⟩ := hW
    obtain ⟨G, hG0, hGint, hGb⟩ := key μ v hrep (closure W) hWc hWU
    have hKm : MeasurableSet (closure W) := isClosed_closure.measurableSet
    have hint : Integrable ((closure W).indicator G) μ :=
      IntegrableOn.integrable_indicator hGint hKm
    refine lt_of_le_of_lt (sSup_le ?_) (ENNReal.ofReal_lt_top (r := ∫ x in closure W, G x ∂μ))
    rintro _ ⟨ω, ⟨hωW, hω1⟩, rfl⟩
    refine ENNReal.ofReal_le_ofReal ?_
    have hbound : ∀ x, ‖v x ((ω : EuclideanForm (Eucl P) n) x)‖ ≤
        (closure W).indicator G x := by
      intro x
      by_cases hx : x ∈ closure W
      · rw [indicator_of_mem hx, Real.norm_eq_abs]
        have h := hGb x ((ω : EuclideanForm (Eucl P) n) x) 1
          fun I => (abs_euclideanCovectorCoordinate_le_covectorEuclideanNorm P n _ I).trans (hω1 x)
        rwa [one_mul] at h
      · have h0 : (ω : EuclideanForm (Eucl P) n) x = 0 :=
          image_eq_zero_of_notMem_tsupport fun h => hx (subset_closure (hωW h))
        rw [h0, map_zero, norm_zero, indicator_of_notMem hx]
    rw [hSω ω]
    calc ∫ x in A, v x ((ω : EuclideanForm (Eucl P) n) x) ∂μ
        ≤ ‖∫ x in A, v x ((ω : EuclideanForm (Eucl P) n) x) ∂μ‖ := Real.le_norm_self _
      _ ≤ ∫ x in A, (closure W).indicator G x ∂μ :=
          norm_integral_le_of_norm_le hint.integrableOn (ae_of_all _ hbound)
      _ ≤ ∫ x, (closure W).indicator G x ∂μ :=
          integral_mono_measure Measure.restrict_le_self
            (ae_of_all _ (indicator_nonneg fun y _ => hG0 y)) hint
      _ = ∫ x in closure W, G x ∂μ := integral_indicator hKm

private theorem open_truncation : ∀ (P n : ℕ) (U V M : Set (Eucl P)) (θ : Eucl P → ℝ) (ξ : Eucl P → NVector (Eucl P) n), IsRectifiableTriple U n M θ ξ → (∀ x ∈ M, ∃ k : ℕ, θ x = k) → IsCompactlyContainedOpen V U → ∃ X : CurrentOn (univ : Set (Eucl P)) n, CurrentOn.IsIntegerMultiplicity X ∧ X.mass < ∞ ∧ ∀ ω : TestFormOn (univ : Set (Eucl P)) n, X ω = rectifiableCurrentIntegral n (M ∩ V) θ ξ ω := by
  intro P n U V M θ ξ hT hnat hV
  obtain ⟨hVo, hVc, hVU⟩ := hV
  have hθ : IntegrableOn θ (M ∩ V) (μHE[n] : Measure (Eucl P)) :=
    (hT.integrableOn (closure V) hVc hVU).mono_set (inter_subset_inter_right M subset_closure)
  have hθ' : Integrable θ ((μHE[n] : Measure (Eucl P)).restrict (M ∩ V)) := hθ
  have hnm : NullMeasurableSet (M ∩ V) (μHE[n] : Measure (Eucl P)) :=
    hT.nullMeasurableSet.inter hVo.measurableSet.nullMeasurableSet
  have hle : (μHE[n] : Measure (Eucl P)).restrict (M ∩ V) ≤
      (μHE[n] : Measure (Eucl P)).restrict M :=
    Measure.restrict_mono inter_subset_left le_rfl
  have htan : ∀ x ∈ V, ∀ Q : Submodule ℝ (Eucl P),
      HasWeightedApproximateTangentSpaceAt n M θ x Q →
        HasWeightedApproximateTangentSpaceAt n (M ∩ V) θ x Q := by
    intro x hx Q h
    refine ⟨h.1, fun f => (h.2 f).congr' ?_⟩
    obtain ⟨R, hR, hfR⟩ := f.hasCompactSupport.exists_pos_le_norm
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hVo x hx
    filter_upwards [Ioo_mem_nhdsGT (div_pos hδ hR)] with r hr
    obtain ⟨hr0, hrδ⟩ := hr
    have hcut : ∀ S : Set (Eucl P),
        ∫ y in S, f y * θ (x + r • y) ∂(μHE[n] : Measure (Eucl P)) =
          ∫ y in S ∩ closedBall (0 : Eucl P) R, f y * θ (x + r • y)
            ∂(μHE[n] : Measure (Eucl P)) := by
      intro S
      rw [← setIntegral_indicator measurableSet_closedBall]
      congr 1
      funext y
      by_cases hy : y ∈ closedBall (0 : Eucl P) R
      · rw [indicator_of_mem hy]
      · rw [indicator_of_notMem hy]
        rw [mem_closedBall, dist_zero_right, not_le] at hy
        rw [hfR y hy.le, zero_mul]
    have hset : blowUp x r '' M ∩ closedBall (0 : Eucl P) R =
        blowUp x r '' (M ∩ V) ∩ closedBall (0 : Eucl P) R := by
      ext y
      constructor
      · rintro ⟨⟨z, hzM, rfl⟩, hyB⟩
        refine ⟨⟨z, ⟨hzM, hball ?_⟩, rfl⟩, hyB⟩
        rw [mem_closedBall, dist_zero_right] at hyB
        simp only [blowUp, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hr0] at hyB
        rw [inv_mul_le_iff₀ hr0] at hyB
        rw [mem_ball, dist_eq_norm]
        calc ‖z - x‖ ≤ r * R := hyB
          _ < δ / R * R := by gcongr
          _ = δ := div_mul_cancel₀ δ hR.ne'
      · rintro ⟨⟨z, ⟨hzM, -⟩, rfl⟩, hyB⟩
        exact ⟨⟨z, hzM, rfl⟩, hyB⟩
    rw [hcut (blowUp x r '' M), hcut (blowUp x r '' (M ∩ V)), hset]
  have hT' : IsRectifiableTriple (univ : Set (Eucl P)) n (M ∩ V) θ ξ := by
    refine ⟨subset_univ _, hnm, hT.countablyRectifiable.mono inter_subset_left,
      fun x hx => hT.pos x hx.1, fun K _ _ => hθ.mono_set inter_subset_left,
      hT.aestronglyMeasurable.mono_measure hle, ?_⟩
    filter_upwards [ae_mono hle hT.orients, ae_restrict_mem₀ hnm] with x hx hxMV
    obtain ⟨τ, hτ, hQ, hξ⟩ := hx
    exact ⟨τ, hτ, htan x hxMV.2 _ hQ, hξ⟩
  have hunit : ∀ᵐ x ∂((μHE[n] : Measure (Eucl P)).restrict (M ∩ V)), ‖ξ x‖ ≤ 1 := by
    filter_upwards [hT'.orients] with x hx
    obtain ⟨τ, hτ, -, hξ⟩ := hx
    have hsimple : ‖simpleNVector τ‖ ≤ 1 := by
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun α => ?_
      rw [simpleNVector_apply, one_mul]
      simpa [hτ.norm_eq_one] using α.le_opNorm τ
    rcases hξ with hξ | hξ
    · rw [hξ]
      exact hsimple
    · rw [hξ]
      exact (norm_neg (simpleNVector τ)).trans_le hsimple
  set c : ℝ := ∑ I : IncreasingMultiIndex n P,
    ‖(wedgeCovectors n (fun j => EuclideanSpace.proj (I j)) : Covector (Eucl P) n)‖ with hc
  have hc0 : 0 ≤ c := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hbound : ∀ᵐ x ∂((μHE[n] : Measure (Eucl P)).restrict (M ∩ V)),
      ∀ α : Covector (Eucl P) n, |ξ x α| ≤ c * euclideanCovectorNorm α := by
    filter_upwards [hunit] with x hx α
    have hexp := nVector_pairing_expansion P n (ξ x) α
    have hcoord := abs_euclideanCovectorCoordinate_le_covectorEuclideanNorm P n α
    rw [hexp, hc, Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun I _ => ?_)
    rw [abs_mul, mul_comm (‖_‖)]
    refine mul_le_mul (hcoord I) ?_ (abs_nonneg _) (euclideanCovectorNorm_nonneg α)
    calc |ξ x (wedgeCovectors n (fun j => EuclideanSpace.proj (I j)))|
        ≤ ‖ξ x‖ * ‖(wedgeCovectors n (fun j => EuclideanSpace.proj (I j)) :
            Covector (Eucl P) n)‖ := (ξ x).le_opNorm _
      _ ≤ ‖(wedgeCovectors n (fun j => EuclideanSpace.proj (I j)) : Covector (Eucl P) n)‖ :=
          mul_le_of_le_one_left (norm_nonneg _) hx
  have hpt : ∀ ω : EuclideanForm (Eucl P) n,
      ∀ᵐ x ∂((μHE[n] : Measure (Eucl P)).restrict (M ∩ V)), ‖ξ x (ω x)‖ ≤ ‖ω x‖ := by
    intro ω
    filter_upwards [hunit] with x hx
    exact ((ξ x).le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) hx)
  have hint : ∀ ω : TestFormOn (univ : Set (Eucl P)) n,
      Integrable (fun x => θ x * ξ x ((ω : EuclideanForm (Eucl P) n) x))
        ((μHE[n] : Measure (Eucl P)).restrict (M ∩ V)) := by
    intro ω
    have hcont : Continuous (ω : EuclideanForm (Eucl P) n) := ω.property.1.1.continuous
    obtain ⟨B, hB⟩ := hcont.bounded_above_of_compact_support ω.property.1.2
    have hmeas : AEStronglyMeasurable (fun x => ξ x ((ω : EuclideanForm (Eucl P) n) x))
        ((μHE[n] : Measure (Eucl P)).restrict (M ∩ V)) :=
      isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable
        (hT'.aestronglyMeasurable.prodMk hcont.aestronglyMeasurable)
    refine hθ'.mul_bdd hmeas (c := B) ?_
    filter_upwards [hpt (ω : EuclideanForm (Eucl P) n)] with x hx
    exact hx.trans (hB x)
  let L : TestFormOn (univ : Set (Eucl P)) n →ₗ[ℝ] ℝ :=
    { toFun := fun ω => rectifiableCurrentIntegral n (M ∩ V) θ ξ ω
      map_add' := by
        intro ω η
        simp only [rectifiableCurrentIntegral]
        rw [← integral_add (hint ω) (hint η)]
        congr 1
        funext x
        simp only [Submodule.coe_add, Pi.add_apply, map_add, mul_add]
      map_smul' := by
        intro a ω
        simp only [rectifiableCurrentIntegral, Submodule.coe_smul, Pi.smul_apply, map_smul, smul_eq_mul,
          RingHom.id_apply]
        rw [← integral_const_mul]
        congr 1
        funext x
        ring }
  have hcontL : ∀ ωs : ℕ → TestFormOn (univ : Set (Eucl P)) n,
      TestFormOnConverges ωs 0 → Tendsto (fun j => L (ωs j)) atTop (𝓝 0) := by
    intro ωs hconv
    obtain ⟨K, -, -, hsupp, -, hunif⟩ := hconv
    set Θ : ℝ := ∫ x in M ∩ V, |θ x| ∂(μHE[n] : Measure (Eucl P)) with hΘ
    have hΘ0 : 0 ≤ Θ := integral_nonneg fun _ => abs_nonneg _
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hε' : 0 < ε / (Θ + 1) := div_pos hε (by linarith)
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp (hunif 0) _ hε'] with j hj
    have hsmall : ∀ x, ‖(ωs j : EuclideanForm (Eucl P) n) x‖ ≤ ε / (Θ + 1) := by
      intro x
      by_cases hxK : x ∈ K
      · have h := hj x hxK
        have h0 : iteratedFDeriv ℝ 0
            (((0 : TestFormOn (univ : Set (Eucl P)) n)) : EuclideanForm (Eucl P) n) x = 0 := by
          ext m
          simp
        rw [h0, dist_zero_left, norm_iteratedFDeriv_zero] at h
        exact h.le
      · rw [image_eq_zero_of_notMem_tsupport fun h' => hxK (hsupp j h'), norm_zero]
        exact hε'.le
    have hLj : ‖L (ωs j)‖ ≤ ε / (Θ + 1) * Θ := by
      change ‖∫ x in M ∩ V, θ x * ξ x ((ωs j : EuclideanForm (Eucl P) n) x)
        ∂(μHE[n] : Measure (Eucl P))‖ ≤ ε / (Θ + 1) * Θ
      rw [hΘ, ← integral_const_mul]
      refine norm_integral_le_of_norm_le (hθ'.abs.const_mul _) ?_
      filter_upwards [hpt (ωs j : EuclideanForm (Eucl P) n)] with x hx
      rw [norm_mul, Real.norm_eq_abs, mul_comm]
      exact mul_le_mul_of_nonneg_right (hx.trans (hsmall x)) (abs_nonneg _)
    rw [dist_zero_right]
    refine hLj.trans_lt ?_
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]
    nlinarith
  let X : CurrentOn (univ : Set (Eucl P)) n := ⟨L, hcontL⟩
  have hX : ∀ ω : TestFormOn (univ : Set (Eucl P)) n, X ω = rectifiableCurrentIntegral n (M ∩ V) θ ξ ω :=
    fun ω => rfl
  have hmass : X.mass ≤ ENNReal.ofReal
      (c * ∫ x in M ∩ V, |θ x| ∂(μHE[n] : Measure (Eucl P))) := by
    refine sSup_le ?_
    rintro _ ⟨ω, hω, rfl⟩
    refine ENNReal.ofReal_le_ofReal ?_
    rw [hX ω, rectifiableCurrentIntegral, ← integral_const_mul]
    refine (Real.le_norm_self _).trans (norm_integral_le_of_norm_le (hθ'.abs.const_mul c) ?_)
    filter_upwards [hbound] with x hx
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, mul_comm c]
    refine mul_le_mul_of_nonneg_left ((hx _).trans ?_) (abs_nonneg _)
    exact mul_le_of_le_one_right hc0 (hω.2 x)
  exact ⟨X, ⟨M ∩ V, θ, ξ, hT', fun x hx => hnat x hx.1, hX⟩,
    hmass.trans_lt ENNReal.ofReal_lt_top, hX⟩

private theorem truncation_seq : ∀ (P m : ℕ) (U : Set (Eucl P)), IsOpen U → ∀ T : CurrentOn U (m + 1), CurrentOn.IsIntegerMultiplicity T → (∀ W, IsCompactlyContainedOpen W U → T.massOn W < ∞ ∧ T.boundary.massOn W < ∞) → ∃ X : ℕ → CurrentOn (univ : Set (Eucl P)) (m + 1), (∀ k, CurrentOn.IsIntegerMultiplicity (X k)) ∧ (∀ k, (X k).mass + (X k).boundary.mass < ∞) ∧ ∀ ω : TestFormOn U (m + 1), ∀ᶠ k in atTop, X k (testFormInclusion (subset_univ U) (m + 1) ω) = T ω := by
  have hSlice := slicing_theorem
  intro P m U hU T hTint hTmass
  obtain ⟨M, θ, ξ, hMθξ, hθ, hT⟩ := hTint
  obtain ⟨φ, hφL, hφK, hφδ⟩ := exhaustion_function P U hU
  have hVo : ∀ t : ℝ, IsOpen {x | t < φ x} := fun t =>
    isOpen_lt continuous_const hφL.continuous
  have hVcl : ∀ t : ℝ, closure {x | t < φ x} ⊆ {x | t ≤ φ x} := fun t =>
    closure_lt_subset_le continuous_const hφL.continuous
  have hVcc : ∀ t : ℝ, 0 < t → IsCompactlyContainedOpen {x | t < φ x} U := fun t ht =>
    ⟨hVo t, (hφK t ht).1.of_isClosed_subset isClosed_closure (hVcl t),
      (hVcl t).trans (hφK t ht).2⟩
  obtain ⟨S, hSsl, -, -, hSmass⟩ := hSlice P m U hU T hTmass (-φ) 1 hφL.neg.lipschitzOnWith
  obtain ⟨_, _, ⟨_, μ, v, hμv, _⟩, _, _⟩ := hSsl 0
  have hDf : ∀ W : Set (Eucl P), ∀ᵐ x ∂(volume : Measure (Eucl P)), x ∈ W →
      ‖fderiv ℝ (-φ) x‖₊ ≤ 1 := fun W => Eventually.of_forall fun x _ => by
    rw [← NNReal.coe_le_coe, coe_nnnorm, NNReal.coe_one]
    simpa using norm_fderiv_le_of_lipschitz ℝ (x₀ := x) hφL.neg
  have hlev : ∀ k : ℕ, ∃ s ∈ Ioo (-(1 / ((k : ℝ) + 1))) (-(1 / ((k : ℝ) + 2))),
      (S s).massOn {x | 1 / (2 * ((k : ℝ) + 2)) < φ x} < ∞ := by
    intro k
    have hab : -(1 / ((k : ℝ) + 1)) < -(1 / ((k : ℝ) + 2)) :=
      neg_lt_neg (one_div_lt_one_div_of_lt (by positivity) (by linarith))
    have hWcc := hVcc (1 / (2 * ((k : ℝ) + 2))) (by positivity)
    have hE : MeasurableSet
        {x | x ∈ U ∧ -(1 / ((k : ℝ) + 1)) < (-φ) x ∧ (-φ) x < -(1 / ((k : ℝ) + 2))} :=
      (hU.inter ((isOpen_lt continuous_const hφL.continuous.neg).inter
        (isOpen_lt hφL.continuous.neg continuous_const))).measurableSet
    obtain ⟨R, hR⟩ :=
      (restriction_exists P (m + 1) U hU T).1 μ v hμv _ hE
    have hRfin := (restriction_exists P (m + 1) U hU T).2 _ R hR _ hWcc
    obtain ⟨g, hgm, hgS, hgint⟩ :=
      hSmass _ hWcc.1 (subset_closure.trans hWcc.2.2) 1 (hDf _) _ _ hab R hR
    rw [ENNReal.coe_one, one_mul] at hgint
    have hne : (volume : Measure ℝ).restrict
        (Ioo (-(1 / ((k : ℝ) + 1))) (-(1 / ((k : ℝ) + 2)))) ≠ 0 := by
      rw [Ne, Measure.restrict_eq_zero, Real.volume_Ioo, ENNReal.ofReal_eq_zero, not_le, sub_pos]
      exact hab
    have := ae_neBot.2 hne
    obtain ⟨s, hs, hgs⟩ := ((ae_restrict_mem measurableSet_Ioo).and
      (ae_lt_top hgm (hgint.trans_lt hRfin).ne)).exists
    exact ⟨s, hs, (hgS s hs).trans_lt hgs⟩
  choose s hs hSs using hlev
  have hsb : ∀ k : ℕ, 1 / ((k : ℝ) + 2) < -s k ∧ -s k < 1 / ((k : ℝ) + 1) := fun k =>
    ⟨by linarith [(hs k).2], by linarith [(hs k).1]⟩
  have hpos : ∀ k : ℕ, 0 < -s k := fun k => lt_trans (by positivity) (hsb k).1
  choose X hXint hXmass hXact using fun k => open_truncation P (m + 1)
    U {x | -s k < φ x} M θ ξ hMθξ hθ (hVcc _ (hpos k))
  refine ⟨X, hXint, fun k => ?_, fun ω => ?_⟩
  · obtain ⟨A, B, hA, hB, hSAB⟩ := hSsl (s k)
    have hWcc := hVcc (1 / (2 * ((k : ℝ) + 2))) (by positivity)
    have hMV : M ∩ {x | x ∈ U ∧ (-φ) x < s k} = M ∩ {x | -s k < φ x} := by
      ext x
      simp only [mem_inter_iff, mem_ofPred_eq, Pi.neg_apply]
      constructor
      · rintro ⟨hxM, -, hx⟩
        exact ⟨hxM, by linarith⟩
      · rintro ⟨hxM, hx⟩
        exact ⟨hxM, hMθξ.subset hxM, by linarith⟩
    have hAτ : ∀ η : TestFormOn U (m + 1),
        A η = rectifiableCurrentIntegral (m + 1) (M ∩ {x | -s k < φ x}) θ ξ η := fun η => by
      rw [Deformation.restriction_tauAction P (m + 1) U hU T M θ ξ hMθξ hT _ A hA η,
        hMV]
    have hBfin :=
      (restriction_exists P m U hU T.boundary).2 _ B hB _ hWcc
    have hMVm : NullMeasurableSet (M ∩ {x | -s k < φ x}) (μHE[m + 1] : Measure (Eucl P)) :=
      hMθξ.nullMeasurableSet.inter (hVo _).measurableSet.nullMeasurableSet
    have hVW : closure {x | -s k < φ x} ⊆ {x | 1 / (2 * ((k : ℝ) + 2)) < φ x} := by
      refine (hVcl _).trans fun x (hx : -s k ≤ φ x) => ?_
      have h2 : 1 / (2 * ((k : ℝ) + 2)) < 1 / ((k : ℝ) + 2) :=
        one_div_lt_one_div_of_lt (by positivity) (by linarith)
      exact h2.trans ((hsb k).1.trans_le hx)
    have hbd := boundary_mass_le_massOn_of_eq_on_open P m univ U _ _ (X k) A hWcc.1
      (subset_closure.trans hWcc.2.2) (hVcc _ (hpos k)).2.1 hVW fun η η' hηη' => by
        rw [hXact, hAτ]
        exact setIntegral_congr_fun₀ hMVm fun x hx => by rw [hηη' x hx.2]
    have hAB : A.boundary.massOn {x | 1 / (2 * ((k : ℝ) + 2)) < φ x} ≤
        (S (s k)).massOn {x | 1 / (2 * ((k : ℝ) + 2)) < φ x} +
          B.massOn {x | 1 / (2 * ((k : ℝ) + 2)) < φ x} := by
      refine sSup_le ?_
      rintro _ ⟨ψ, hψ, rfl⟩
      calc ENNReal.ofReal (A.boundary ψ) = ENNReal.ofReal (S (s k) ψ + B ψ) := by
            rw [hSAB ψ, sub_add_cancel]
        _ ≤ ENNReal.ofReal (S (s k) ψ) + ENNReal.ofReal (B ψ) := ENNReal.ofReal_add_le
        _ ≤ _ := add_le_add ((S (s k)).le_massOn hψ) (B.le_massOn hψ)
    exact ENNReal.add_lt_top.2 ⟨hXmass k,
      hbd.trans_lt (hAB.trans_lt (ENNReal.add_lt_top.2 ⟨hSs k, hBfin⟩))⟩
  · obtain ⟨δ, hδ, hδK⟩ :=
      hφδ (tsupport (ω : EuclideanForm (Eucl P) (m + 1))) ω.property.1.2 ω.property.2
    obtain ⟨k₀, hk₀⟩ := exists_nat_one_div_lt hδ
    filter_upwards [eventually_ge_atTop k₀] with k hk
    have hKV : tsupport (ω : EuclideanForm (Eucl P) (m + 1)) ⊆ {x | -s k < φ x} :=
      fun x hx => calc
        -s k < 1 / ((k : ℝ) + 1) := (hsb k).2
        _ ≤ 1 / ((k₀ : ℝ) + 1) :=
          one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hk 1)
        _ < δ := hk₀
        _ ≤ φ x := hδK x hx
    rw [hXact, hT]
    simp only [rectifiableCurrentIntegral, testFormInclusion_coe]
    rw [← setIntegral_indicator (hVo (-s k)).measurableSet, indicator_eq_self.2]
    intro x hx
    refine hKV (subset_tsupport _ fun h0 => hx ?_)
    simp [h0]

private theorem scale_seq :
    ∀ a : ℕ → ℝ, ∃ ρ : ℕ → ℝ, (∀ k, 0 < ρ k) ∧ Antitone ρ ∧ Tendsto ρ atTop (𝓝 0) ∧
      ∀ k, ρ k * a k ≤ 1 / ((k : ℝ) + 1) := by
  intro a
  obtain ⟨b, hb⟩ : ∃ b : ℕ → ℝ, ∀ k, b k = 1 + |a k| := ⟨fun k => 1 + |a k|, fun _ => rfl⟩
  have hb1 : ∀ k, 1 ≤ b k := fun k => by rw [hb]; exact le_add_of_nonneg_right (abs_nonneg _)
  have hab : ∀ k, |a k| ≤ b k := fun k => by rw [hb]; exact le_add_of_nonneg_left zero_le_one
  have hbpos : ∀ k, 0 < b k := fun k => one_pos.trans_le (hb1 k)
  obtain ⟨ρ, hρ0, hρs⟩ : ∃ ρ : ℕ → ℝ, ρ 0 = 1 / b 0 ∧
      ∀ j : ℕ, ρ (j + 1) = min (ρ j) (1 / (((j : ℝ) + 2) * b (j + 1))) :=
    ⟨fun k => Nat.rec (motive := fun _ => ℝ) (1 / b 0)
      (fun j r => min r (1 / (((j : ℝ) + 2) * b (j + 1)))) k, rfl, fun _ => rfl⟩
  have hpos : ∀ k, 0 < ρ k := by
    intro k
    induction k with
    | zero => rw [hρ0]; exact one_div_pos.mpr (hbpos 0)
    | succ j ih =>
      rw [hρs]
      exact lt_min ih (one_div_pos.mpr (mul_pos (by positivity) (hbpos _)))
  have hup : ∀ k, ρ k ≤ 1 / (((k : ℝ) + 1) * b k) := by
    intro k
    cases k with
    | zero => rw [hρ0]; simp
    | succ j =>
      have hcast : ((j + 1 : ℕ) : ℝ) + 1 = (j : ℝ) + 2 := by push_cast; ring
      rw [hρs, hcast]
      exact min_le_right _ _
  have hle : ∀ k, ρ k ≤ 1 / ((k : ℝ) + 1) := fun k =>
    (hup k).trans (one_div_le_one_div_of_le (by positivity)
      (le_mul_of_one_le_right (by positivity) (hb1 k)))
  refine ⟨ρ, hpos, antitone_nat_of_succ_le fun j => ?_, ?_, fun k => ?_⟩
  · rw [hρs]
    exact min_le_left _ _
  · exact squeeze_zero (fun k => (hpos k).le) hle tendsto_one_div_add_atTop_nhds_zero_nat
  · have hk : (k : ℝ) + 1 ≠ 0 := by positivity
    have hkb : 0 < ((k : ℝ) + 1) * b k := mul_pos (by positivity) (hbpos k)
    calc ρ k * a k ≤ ρ k * |a k| := mul_le_mul_of_nonneg_left (le_abs_self _) (hpos k).le
      _ ≤ 1 / (((k : ℝ) + 1) * b k) * |a k| :=
        mul_le_mul_of_nonneg_right (hup k) (abs_nonneg _)
      _ ≤ 1 / (((k : ℝ) + 1) * b k) * b k :=
        mul_le_mul_of_nonneg_left (hab k) (one_div_pos.mpr hkb).le
      _ = 1 / ((k : ℝ) + 1) := by field_simp [hk, (hbpos k).ne']

private theorem flat_seq_tendsto :
    ∀ (P n : ℕ) (U : Set (Eucl P)) (X Pc S : ℕ → CurrentOn U n)
      (R : ℕ → CurrentOn U (n + 1)),
      (∀ (k : ℕ) (ω : TestFormOn U n), X k ω - Pc k ω = (R k).boundary ω + S k ω) →
      Tendsto (fun k => (R k).mass) atTop (𝓝 0) → Tendsto (fun k => (S k).mass) atTop (𝓝 0) →
      ∀ ω : TestFormOn U n, Tendsto (fun k => Pc k ω - X k ω) atTop (𝓝 0) := by
  intro P n U X Pc S R hXPc hR hS ω
  obtain ⟨C₀, hC₀, hω⟩ := TestFormOn.exists_covectorEuclideanNorm_le P n U ω
  obtain ⟨C₁, hC₁, hdω⟩ := TestFormOn.exists_covectorEuclideanNorm_le P (n + 1) U
    (extDerivTestOn U n ω)
  have hRfin : ∀ᶠ k in atTop, (R k).mass ≠ ∞ :=
    hR.eventually (eventually_ne_nhds ENNReal.zero_ne_top)
  have hSfin : ∀ᶠ k in atTop, (S k).mass ≠ ∞ :=
    hS.eventually (eventually_ne_nhds ENNReal.zero_ne_top)
  have hRreal : Tendsto (fun k => (R k).mass.toReal) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hR
  have hSreal : Tendsto (fun k => (S k).mass.toReal) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hS
  have hbound :
      Tendsto (fun k => C₁ * (R k).mass.toReal + C₀ * (S k).mass.toReal) atTop (𝓝 0) := by
    simpa using (hRreal.const_mul C₁).add (hSreal.const_mul C₀)
  refine squeeze_zero_norm' ?_ hbound
  filter_upwards [hRfin, hSfin] with k hRk hSk
  rw [Real.norm_eq_abs, abs_sub_comm, hXPc k ω, CurrentOn.boundary_apply]
  have hRmb : (R k).massOn U ≤ ENNReal.ofReal (R k).mass.toReal := by
    rw [ENNReal.ofReal_toReal hRk]
    exact le_rfl
  have hSmb : (S k).massOn U ≤ ENNReal.ofReal (S k).mass.toReal := by
    rw [ENNReal.ofReal_toReal hSk]
    exact le_rfl
  exact (abs_add_le _ _).trans (add_le_add
    (by
      simpa [mul_comm] using
        abs_apply_le_of_massOn_le P (n + 1) U U (R k) (extDerivTestOn U n ω)
          (R k).mass.toReal C₁ ENNReal.toReal_nonneg hRmb
          (by simpa using (extDerivTestOn U n ω).property.2) hdω)
    (by
      simpa [mul_comm] using
        abs_apply_le_of_massOn_le P n U U (S k) ω (S k).mass.toReal C₀
          ENNReal.toReal_nonneg hSmb (by simpa using ω.property.2) hω))

private theorem finite_mass_seq : ∀ m ℓ : ℕ, 1 ≤ ℓ → ∀ X : ℕ → CurrentOn (univ : Set (Eucl (m + 1 + ℓ))) (m + 1), (∀ k, CurrentOn.IsIntegerMultiplicity (X k)) → (∀ k, (X k).mass + (X k).boundary.mass < ∞) → ∃ (ρ : ℕ → ℝ) (β : ℕ → LatticeFaceIndex (m + 1) (m + 1 + ℓ) → ℤ) (Pc : ℕ → CurrentOn (univ : Set (Eucl (m + 1 + ℓ))) (m + 1)), (∀ k, 0 < ρ k) ∧ Antitone ρ ∧ Tendsto ρ atTop (𝓝 0) ∧ (∀ k, CurrentOn.IsLatticeChain (ρ k) (fun F => (β k F : ℝ)) (Pc k)) ∧ ∀ ω : TestFormOn (univ : Set (Eucl (m + 1 + ℓ))) (m + 1), Tendsto (fun k => Pc k ω - X k ω) atTop (𝓝 0) := by
  have hDT := deformation_of_finite_mass
  intro m ℓ hℓ X hXint hXfin
  obtain ⟨C, hC⟩ := hDT m ℓ hℓ
  obtain ⟨a, ha⟩ : ∃ a : ℕ → ℝ, ∀ k, a k = ((X k).mass + (X k).boundary.mass).toReal :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨ρ, hρpos, hρanti, hρlim, hρa⟩ := scale_seq a
  choose Pc β' R S hlat hXPc _ _ hR hS _ _ hint _ using
    fun k => hC (X k) (hXfin k) (ρ k) (hρpos k)
  choose β hβ using fun k => (hint k (hXint k)).1
  refine ⟨ρ, β, Pc, hρpos, hρanti, hρlim, fun k => ?_, ?_⟩
  · have hβk : β' k = fun F => (β k F : ℝ) := funext (hβ k)
    simpa only [hβk] using hlat k
  have hmass : ∀ k (x : ℝ≥0∞), x ≤ (X k).mass + (X k).boundary.mass →
      (C : ℝ≥0∞) * ENNReal.ofReal (ρ k) * x ≤ C * ENNReal.ofReal (1 / ((k : ℝ) + 1)) := by
    intro k x hx
    have hsum : (X k).mass + (X k).boundary.mass = ENNReal.ofReal (a k) := by
      rw [ha, ENNReal.ofReal_toReal (hXfin k).ne]
    calc (C : ℝ≥0∞) * ENNReal.ofReal (ρ k) * x
        ≤ C * ENNReal.ofReal (ρ k) * ENNReal.ofReal (a k) :=
          mul_le_mul_right (hsum ▸ hx) _
      _ = C * ENNReal.ofReal (ρ k * a k) := by
          rw [mul_assoc, ENNReal.ofReal_mul (hρpos k).le]
      _ ≤ C * ENNReal.ofReal (1 / ((k : ℝ) + 1)) :=
          mul_le_mul_right (ENNReal.ofReal_le_ofReal (hρa k)) _
  have hlim : Tendsto (fun k : ℕ => (C : ℝ≥0∞) * ENNReal.ofReal (1 / ((k : ℝ) + 1))) atTop
      (𝓝 0) := by
    have h := ENNReal.Tendsto.const_mul
      (ENNReal.tendsto_ofReal tendsto_one_div_add_atTop_nhds_zero_nat)
      (Or.inr (ENNReal.coe_ne_top (r := C)))
    rwa [ENNReal.ofReal_zero, mul_zero] at h
  exact flat_seq_tendsto _ _ _ X Pc S R hXPc
    (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ => zero_le)
      fun k => (hR k).trans (hmass k _ le_self_add))
    (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ => zero_le)
      fun k => (hS k).trans (hmass k _ le_add_self))

theorem exists_latticeChain_weaklyConvergesOn :
  ∀ m ℓ : ℕ, 1 ≤ ℓ → ∀ U : Set (Eucl (m + 1 + ℓ)), IsOpen U →
    ∀ T : CurrentOn U (m + 1), CurrentOn.IsIntegerMultiplicity T →
      (∀ W, IsCompactlyContainedOpen W U → T.massOn W < ∞ ∧ T.boundary.massOn W < ∞) →
      ∃ (ρ : ℕ → ℝ) (β : ℕ → LatticeFaceIndex (m + 1) (m + 1 + ℓ) → ℤ)
        (Pk : ℕ → CurrentOn U (m + 1)),
        (∀ k, 0 < ρ k) ∧ Antitone ρ ∧ Tendsto ρ atTop (𝓝 0) ∧
        (∀ k, CurrentOn.IsLatticeChain (ρ k) (fun F => (β k F : ℝ)) (Pk k)) ∧
        WeaklyConvergesOn Pk T := by
  intro m ℓ hℓ U hU T hT hmass
  obtain ⟨X, hXim, hXmass, hXT⟩ := truncation_seq (m + 1 + ℓ) m U hU T hT hmass
  obtain ⟨ρ, β, Pc, hρ, hρa, hρ0, hPc, hconv⟩ := finite_mass_seq m ℓ hℓ X hXim hXmass
  refine ⟨ρ, β, fun k => (Pc k).restrictDomain (subset_univ U), hρ, hρa, hρ0,
    fun k ω => hPc k (testFormInclusion (subset_univ U) (m + 1) ω), fun ω => ?_⟩
  have h := (hconv (testFormInclusion (subset_univ U) (m + 1) ω)).add_const (T ω)
  rw [zero_add] at h
  refine h.congr' ?_
  filter_upwards [hXT ω] with k hk
  rw [hk, sub_add_cancel]
  rfl

end DifferentialGeometry.Analysis.GeometricMeasure.PolyhedralApproximation
