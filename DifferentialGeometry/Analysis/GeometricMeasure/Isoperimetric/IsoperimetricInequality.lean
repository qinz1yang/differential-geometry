/-
Copyright (c) 2026 Zhengyang Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhengyang Zhang
-/
module
public import DifferentialGeometry.Analysis.GeometricMeasure.Currents.Deformation
public import DifferentialGeometry.Analysis.GeometricMeasure.Currents.FiniteMassBoundary
public import DifferentialGeometry.Analysis.GeometricMeasure.Currents.MassCompactness
public import DifferentialGeometry.Analysis.GeometricMeasure.Deformation.PolyhedralSkeleton
public import DifferentialGeometry.Analysis.GeometricMeasure.Integrality.CycleReduction

@[expose] public section

open Filter Function MeasureTheory Metric Set
open scoped ENNReal NNReal _root_.Topology

local notation "Eucl " n:max => EuclideanSpace ℝ (Fin n)

namespace DifferentialGeometry.Analysis.GeometricMeasure.Isoperimetric

open DifferentialGeometry.Analysis.GeometricMeasure.Currents
open CurrentOn
open DifferentialGeometry.Analysis.GeometricMeasure.Rectifiable

private theorem mass_lt_top :
    ∀ (P n : ℕ) (T : CurrentOn (univ : Set (Eucl P)) n),
      IsIntegerMultiplicity T → IsCompact T.support → T.mass < ∞ := by
  intro P n T hT hK
  obtain ⟨M, θ, ξ, htri, -, hrep⟩ := hT
  obtain ⟨R, hR0, hR⟩ := hK.isBounded.subset_closedBall_lt 0 (0 : Eucl P)
  obtain ⟨χ, hχin, hχout⟩ : ∃ χ : ContDiffBump (0 : Eucl P), χ.rIn = R + 1 ∧ χ.rOut = R + 2 :=
    ⟨⟨R + 1, R + 2, by linarith, by linarith⟩, rfl, rfl⟩
  have hg : Integrable (fun x => (P : ℝ) ^ n * (closedBall (0 : Eucl P) (R + 2)).indicator θ x)
      ((μHE[n] : Measure (Eucl P)).restrict M) := by
    refine Integrable.const_mul ?_ _
    rw [integrable_indicator_iff measurableSet_closedBall, IntegrableOn,
      Measure.restrict_restrict measurableSet_closedBall, inter_comm]
    exact htri.integrableOn _ (isCompact_closedBall 0 _) (subset_univ _)
  suffices h : ∃ B : ℝ, ∀ ω ∈ massAdmissibleOn (univ : Set (Eucl P)) n univ, T ω ≤ B by
    obtain ⟨B, hB⟩ := h
    refine lt_of_le_of_lt (sSup_le ?_) (ENNReal.ofReal_lt_top (r := B))
    rintro _ ⟨ω, hω, rfl⟩
    exact ENNReal.ofReal_le_ofReal (hB ω hω)
  refine ⟨∫ x in M, (P : ℝ) ^ n * (closedBall (0 : Eucl P) (R + 2)).indicator θ x
    ∂(μHE[n] : Measure (Eucl P)), fun ω hω => ?_⟩
  obtain ⟨ω₁, hω₁⟩ : ∃ ω₁ : TestFormOn (univ : Set (Eucl P)) n,
      ∀ x, (ω₁ : EuclideanForm (Eucl P) n) x = χ x • (ω : EuclideanForm (Eucl P) n) x :=
    ⟨⟨fun x => χ x • (ω : EuclideanForm (Eucl P) n) x,
      ⟨χ.contDiff.smul ω.property.1.1, ω.property.1.2.smul_left (f := (χ : Eucl P → ℝ))⟩,
      subset_univ _⟩, fun _ => rfl⟩
  have h₂ : T (ω - ω₁) = 0 := by
    refine apply_eq_zero_of_disjoint_support P n univ T (ω - ω₁) ?_
    have hsupp : Function.support ((ω - ω₁ : TestFormOn (univ : Set (Eucl P)) n) :
        EuclideanForm (Eucl P) n) ⊆ (ball (0 : Eucl P) (R + 1))ᶜ := by
      intro x hx hxb
      rw [Function.mem_support] at hx
      apply hx
      have hχ1 : χ x = 1 :=
        χ.one_of_mem_closedBall (by rw [hχin]; exact ball_subset_closedBall hxb)
      rw [Submodule.coe_sub, Pi.sub_apply, hω₁ x, hχ1, one_smul, sub_self]
    refine Disjoint.mono_left (closure_minimal hsupp isOpen_ball.isClosed_compl) ?_
    rw [disjoint_compl_left_iff_subset]
    exact hR.trans (closedBall_subset_ball (by linarith))
  have h₁ : T ω = T ω₁ := sub_eq_zero.1 ((map_sub T.toAlgebraicCurrent ω ω₁).symm.trans h₂)
  rw [h₁]
  refine (le_abs_self _).trans ?_
  rw [hrep ω₁, rectifiableCurrentIntegral, ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le hg ?_
  filter_upwards [ae_restrict_mem₀ htri.nullMeasurableSet, htri.orients] with x hxM hx
  obtain ⟨τ, hτ, -, hξ⟩ := hx
  have hθ : 0 < θ x := htri.pos x hxM
  have hξω : |ξ x ((ω : EuclideanForm (Eucl P) n) x)| ≤ (P : ℝ) ^ n := by
    have h : |ξ x ((ω : EuclideanForm (Eucl P) n) x)| =
        |(ω : EuclideanForm (Eucl P) n) x τ| := by
      rcases hξ with h | h <;> simp [h]
    rw [h]
    calc |(ω : EuclideanForm (Eucl P) n) x τ|
        ≤ (P : ℝ) ^ n * euclideanCovectorNorm ((ω : EuclideanForm (Eucl P) n) x) :=
          Integrality.abs_covector_apply_le P n _ τ fun j => (hτ.1 j).le
      _ ≤ (P : ℝ) ^ n * 1 := mul_le_mul_of_nonneg_left (hω.2 x) (by positivity)
      _ = (P : ℝ) ^ n := mul_one _
  rw [hω₁ x, map_smul, smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos hθ]
  by_cases hxK : x ∈ closedBall (0 : Eucl P) (R + 2)
  · have hχ : |χ x| ≤ 1 := by
      rw [abs_of_nonneg χ.nonneg]
      exact χ.le_one
    rw [indicator_of_mem hxK]
    calc _ ≤ θ x * (1 * (P : ℝ) ^ n) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hχ hξω (abs_nonneg _) zero_le_one) hθ.le
      _ = (P : ℝ) ^ n * θ x := by ring
  · have hχ0 : χ x = 0 := by
      refine χ.zero_of_le_dist ?_
      rw [mem_closedBall, not_le] at hxK
      rw [hχout]
      exact hxK.le
    rw [indicator_of_notMem hxK, hχ0]
    simp

private theorem mass_eq_zero_iff : ∀ (P n : ℕ) (U : Set (Eucl P)) (T : CurrentOn U n), T.mass = 0 ↔ T = 0 := by
  intro P n U T
  constructor
  · intro hT
    ext ω
    obtain ⟨C, -, hC⟩ := Currents.TestFormOn.exists_covectorEuclideanNorm_le P n U ω
    have h := Currents.abs_apply_le_of_massOn_le P n U U T ω 0 C le_rfl
      (by rw [ENNReal.ofReal_zero]; exact hT.le) ω.property.2 hC
    rw [zero_mul, abs_nonpos_iff] at h
    simpa using h
  · rintro rfl
    refine le_antisymm (sSup_le ?_) zero_le
    rintro r ⟨ω, -, rfl⟩
    simp

theorem coord_covector_eval : ∀ (n N : ℕ) (α : IncreasingMultiIndex n N), (wedgeCovectors n (fun i => EuclideanSpace.proj (α i)) : Covector (Eucl N) n) (fun j => EuclideanSpace.single (α j) (1 : ℝ)) = 1 ∧ (∀ α' : IncreasingMultiIndex n N, α' ≠ α → (wedgeCovectors n (fun i => EuclideanSpace.proj (α i)) : Covector (Eucl N) n) (fun j => EuclideanSpace.single (α' j) (1 : ℝ)) = 0) ∧ ∀ c : ℝ, euclideanCovectorNorm (c • (wedgeCovectors n (fun i => EuclideanSpace.proj (α i)) : Covector (Eucl N) n)) = |c| := by
  intro n N α
  classical
  set η : Covector (Eucl N) n := wedgeCovectors n (fun i => EuclideanSpace.proj (α i)) with hη
  have hK : ∀ I : Fin n → Fin N, StrictMono I →
      η (fun j => EuclideanSpace.single (I j) (1 : ℝ)) = if I = ⇑α then 1 else 0 := by
    intro I hI
    rw [hη, wedgeCovectors_apply_det]
    split_ifs with hIα
    · subst hIα
      convert Matrix.det_one (n := Fin n) (R := ℝ)
      ext i j
      simp [Matrix.one_apply, PiLp.single_apply, α.injective.eq_iff]
    · obtain ⟨i, hi⟩ : ∃ i, ∀ j, α i ≠ I j := by
        by_contra! h
        apply hIα
        rw [← StrictMono.range_inj_of_wellFoundedLT hI α.strictMono]
        have hsub : Set.range α ⊆ Set.range I := by
          rintro _ ⟨i, rfl⟩
          obtain ⟨j, hj⟩ := h i
          exact ⟨j, hj.symm⟩
        refine (Set.eq_of_subset_of_ncard_le hsub ?_ (Set.finite_range I)).symm
        rw [Set.ncard_range_of_injective hI.injective, Set.ncard_range_of_injective α.injective]
      exact Matrix.det_eq_zero_of_row_eq_zero i fun j => by simp [PiLp.single_apply, hi j]
  refine ⟨?_, ?_, ?_⟩
  · simpa using hK α α.strictMono
  · intro α' hα'
    rw [hK α' α'.strictMono, ite_eq_right fun h => hα' (DFunLike.coe_injective h)]
  · intro c
    have hs : ∀ I : Fin n → Fin N, (if StrictMono I then
        ((c • η) (fun i => EuclideanSpace.basisFun (Fin N) ℝ (I i))) ^ 2 else 0) =
        if I = ⇑α then c ^ 2 else 0 := by
      intro I
      by_cases hI : StrictMono I
      · rw [ite_eq_left hI]
        simp only [EuclideanSpace.basisFun_apply, ContinuousAlternatingMap.smul_apply,
          smul_eq_mul]
        rw [hK I hI]
        split_ifs <;> ring
      · have hIα : I ≠ ⇑α := fun h => hI (h ▸ α.strictMono)
        rw [ite_eq_right hI, ite_eq_right hIα]
    rw [euclideanCovectorNorm, Finset.sum_congr rfl fun I _ => hs I, Finset.sum_ite_eq',
      ite_eq_left (Finset.mem_univ _), Real.sqrt_sq_eq_abs]

theorem lattice_face_cutoff :
    ∀ (n N : ℕ) (ρ δ : ℝ) (z : Fin N → ℤ) (α : IncreasingMultiIndex n N), 0 < ρ → 0 < δ →
      ∃ φ : Eucl N → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ ∧ HasCompactSupport φ ∧
        (∀ x, 0 ≤ φ x ∧ φ x ≤ 1) ∧
        (∀ x : Eucl N, (∀ i : Fin N,
          (i ∈ range α → ρ * ((z i : ℝ) + δ) ≤ x i ∧ x i ≤ ρ * ((z i : ℝ) + 1 - δ)) ∧
          (i ∉ range α → x i = ρ * (z i : ℝ))) → φ x = 1) ∧
        ∀ z' : Fin N → ℤ, z' ≠ z → ∀ x ∈ latticeFace ρ ((z', α) : LatticeFaceIndex n N),
          φ x = 0 := by
  intro n N ρ δ z α hρ hδ
  set K : Set (Eucl N) := {x | ∀ i : Fin N,
    (i ∈ range α → ρ * ((z i : ℝ) + δ) ≤ x i ∧ x i ≤ ρ * ((z i : ℝ) + 1 - δ)) ∧
    (i ∉ range α → x i = ρ * (z i : ℝ))} with hK
  set L : Set (Eucl N) := {x | ∀ i : Fin N,
    (i ∈ range α → ρ * ((z i : ℝ) + δ / 2) ≤ x i ∧ x i ≤ ρ * ((z i : ℝ) + 1 - δ / 2)) ∧
    (i ∉ range α → |x i - ρ * (z i : ℝ)| ≤ ρ / 2)} with hL
  set O : Set (Eucl N) := {x | ∀ i : Fin N,
    (i ∈ range α → ρ * ((z i : ℝ) + δ / 2) < x i ∧ x i < ρ * ((z i : ℝ) + 1 - δ / 2)) ∧
    (i ∉ range α → |x i - ρ * (z i : ℝ)| < ρ / 2)} with hO
  have hc : ∀ i : Fin N, Continuous fun x : Eucl N => x i := fun i => PiLp.continuous_apply 2 _ i
  have hKc : IsClosed K := by
    rw [hK, ofPred_forall]
    refine isClosed_iInter fun i => ?_
    by_cases hi : i ∈ range α
    · simp only [hi, not_true_eq_false, IsEmpty.forall_iff, and_true, forall_const]
      exact (isClosed_le continuous_const (hc i)).inter (isClosed_le (hc i) continuous_const)
    · simp only [hi, IsEmpty.forall_iff, not_false_eq_true, forall_const, true_and]
      exact isClosed_eq (hc i) continuous_const
  have hLc : IsClosed L := by
    rw [hL, ofPred_forall]
    refine isClosed_iInter fun i => ?_
    by_cases hi : i ∈ range α
    · simp only [hi, not_true_eq_false, IsEmpty.forall_iff, and_true, forall_const]
      exact (isClosed_le continuous_const (hc i)).inter (isClosed_le (hc i) continuous_const)
    · simp only [hi, IsEmpty.forall_iff, not_false_eq_true, forall_const, true_and]
      exact isClosed_le (((hc i).sub continuous_const).abs) continuous_const
  have hOo : IsOpen O := by
    rw [hO, ofPred_forall]
    refine isOpen_iInter_of_finite fun i => ?_
    by_cases hi : i ∈ range α
    · simp only [hi, not_true_eq_false, IsEmpty.forall_iff, and_true, forall_const]
      exact (isOpen_lt continuous_const (hc i)).inter (isOpen_lt (hc i) continuous_const)
    · simp only [hi, IsEmpty.forall_iff, not_false_eq_true, forall_const, true_and]
      exact isOpen_lt (((hc i).sub continuous_const).abs) continuous_const
  have hKO : K ⊆ O := by
    intro x hx i
    refine ⟨fun hi => ?_, fun hi => ?_⟩
    · obtain ⟨h1, h2⟩ := (hx i).1 hi
      constructor <;> nlinarith
    · rw [(hx i).2 hi, sub_self, abs_zero]
      positivity
  have hOL : O ⊆ L := by
    intro x hx i
    exact ⟨fun hi => ⟨((hx i).1 hi).1.le, ((hx i).1 hi).2.le⟩, fun hi => ((hx i).2 hi).le⟩
  have hKL : K ⊆ interior L := hKO.trans (interior_maximal hOL hOo)
  have hLk : IsCompact L := by
    have hB : IsCompact (WithLp.toLp 2 '' (univ.pi fun i : Fin N =>
        Icc (ρ * (z i : ℝ) - ρ) (ρ * (z i : ℝ) + ρ)) : Set (Eucl N)) :=
      (isCompact_univ_pi fun i => isCompact_Icc).image (PiLp.continuous_toLp 2 _)
    refine hB.of_isClosed_subset hLc fun x hx =>
      ⟨WithLp.ofLp x, fun i _ => ?_, WithLp.toLp_ofLp 2 x⟩
    by_cases hi : i ∈ range α
    · obtain ⟨h1, h2⟩ := (hx i).1 hi
      constructor <;> nlinarith
    · have h := abs_le.1 ((hx i).2 hi)
      constructor <;> nlinarith
  obtain ⟨f, hf1, hf0, hf01⟩ := exists_contMDiffMap_one_nhds_of_subset_interior
    (modelWithCornersSelf ℝ (Eucl N)) (n := (⊤ : ℕ∞)) hKc hKL
  refine ⟨f, contMDiff_iff_contDiff.1 f.contMDiff, HasCompactSupport.intro hLk hf0,
    fun x => hf01 x, fun x hx => hf1.self_of_nhdsSet x hx, ?_⟩
  intro z' hz' x hx
  apply hf0
  intro hxL
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hz'
  have hzi : (z' i : ℝ) + 1 ≤ z i ∨ (z i : ℝ) + 1 ≤ z' i := by
    rcases lt_or_gt_of_ne hi with h | h
    · exact Or.inl (by exact_mod_cast h)
    · exact Or.inr (by exact_mod_cast h)
  simp only [latticeFace, mem_ofPred_eq] at hx
  by_cases hA : i ∈ range α
  · obtain ⟨h1, h2⟩ := (hx i).1 hA
    obtain ⟨h3, h4⟩ := (hxL i).1 hA
    rcases hzi with h | h <;> nlinarith
  · have h1 := (hx i).2 hA
    have h3 := abs_le.1 ((hxL i).2 hA)
    rw [h1] at h3
    rcases hzi with h | h <;> nlinarith

private theorem lattice_face_isolating_form :
    ∀ (n N : ℕ) (ρ δ : ℝ) (F₀ : LatticeFaceIndex n N), 0 < ρ → 0 < δ → δ < 1 / 4 →
      ∃ ω : TestFormOn (univ : Set (Eucl N)) n, ω ∈ massAdmissibleOn (univ : Set (Eucl N)) n univ ∧
        (∀ F : LatticeFaceIndex n N, F ≠ F₀ →
          latticeFaceIntegral ρ F (ω : EuclideanForm (Eucl N) n) = 0) ∧
        (ρ * (1 - 2 * δ)) ^ n ≤ latticeFaceIntegral ρ F₀ (ω : EuclideanForm (Eucl N) n) := by
  intro n N ρ δ F₀ hρ hδ hδ'
  obtain ⟨z, α⟩ := F₀
  obtain ⟨hηα, hηne, hηnorm⟩ := coord_covector_eval n N α
  set η : Covector (Eucl N) n := wedgeCovectors n (fun i => EuclideanSpace.proj (α i))
  obtain ⟨φ, hφs, hφc, hφ01, hφ1, hφ0⟩ :=
    lattice_face_cutoff n N ρ δ z α hρ hδ
  obtain ⟨ω, hωx⟩ : ∃ ω : TestFormOn (univ : Set (Eucl N)) n,
      ∀ x, (ω : EuclideanForm (Eucl N) n) x = φ x • η :=
    ⟨⟨fun x => φ x • η, ⟨hφs.smul contDiff_const, hφc.smul_right (f' := fun _ => η)⟩,
      subset_univ _⟩, fun _ => rfl⟩
  have hωv : ∀ x (v : Fin n → Eucl N), (ω : EuclideanForm (Eucl N) n) x v = φ x * η v :=
    fun x v => by rw [hωx, ContinuousAlternatingMap.smul_apply, smul_eq_mul]
  refine ⟨ω, ⟨subset_univ _, fun x => ?_⟩, ?_, ?_⟩
  · rw [hωx, hηnorm, abs_of_nonneg (hφ01 x).1]
    exact (hφ01 x).2
  · rintro ⟨z', α'⟩ hF
    rw [latticeFaceIntegral]
    by_cases hα : α' = α
    · have hz : z' ≠ z := fun h => hF (by rw [h, hα])
      refine setIntegral_eq_zero_of_forall_eq_zero fun x hx => ?_
      rw [hωv, hφ0 z' hz x (by rwa [hα] at hx), zero_mul]
    · simp only [hωv, hηne α' hα, mul_zero, integral_zero]
  · set K : Set (Eucl N) := {x | ∀ i : Fin N,
      (i ∈ range α → ρ * ((z i : ℝ) + δ) ≤ x i ∧ x i ≤ ρ * ((z i : ℝ) + 1 - δ)) ∧
      (i ∉ range α → x i = ρ * (z i : ℝ))} with hK
    have hFmeas : (μHE[n] : Measure (Eucl N)) (latticeFace ρ ((z, α) : LatticeFaceIndex n N)) =
        ENNReal.ofReal (ρ ^ n) := by
      convert Deformation.hausdorffMeasure_coord_box n N α (fun i => ρ * (z i : ℝ)) 0 ρ
        hρ.le using 2
      · ext x
        simp only [latticeFace, mem_ofPred_eq, add_zero, mul_add, mul_one]
      · rw [sub_zero]
    have hKmeas : (μHE[n] : Measure (Eucl N)) K = ENNReal.ofReal ((ρ * (1 - 2 * δ)) ^ n) := by
      convert Deformation.hausdorffMeasure_coord_box n N α (fun i => ρ * (z i : ℝ)) (ρ * δ)
        (ρ * (1 - δ)) (by nlinarith) using 2
      · ext x
        simp only [hK, mem_ofPred_eq, mul_add, mul_sub, mul_one, add_sub_assoc]
      · ring
    have hKsub : K ⊆ latticeFace ρ ((z, α) : LatticeFaceIndex n N) := by
      intro x hx i
      refine ⟨fun hi => ?_, (hx i).2⟩
      obtain ⟨h1, h2⟩ := (hx i).1 hi
      constructor <;> nlinarith
    have hc : ∀ i : Fin N, Continuous fun x : Eucl N => x i := fun i => PiLp.continuous_apply 2 _ i
    have hKc : IsClosed K := by
      rw [hK, ofPred_forall]
      refine isClosed_iInter fun i => ?_
      by_cases hi : i ∈ range α
      · simp only [hi, not_true_eq_false, IsEmpty.forall_iff, and_true, forall_const]
        exact (isClosed_le continuous_const (hc i)).inter (isClosed_le (hc i) continuous_const)
      · simp only [hi, IsEmpty.forall_iff, not_false_eq_true, forall_const, true_and]
        exact isClosed_eq (hc i) continuous_const
    have hint : IntegrableOn φ (latticeFace ρ ((z, α) : LatticeFaceIndex n N))
        (μHE[n] : Measure (Eucl N)) :=
      Measure.integrableOn_of_bounded (M := 1) (by rw [hFmeas]; exact ENNReal.ofReal_ne_top)
        hφs.continuous.aestronglyMeasurable
        (ae_of_all _ fun x => by rw [Real.norm_eq_abs, abs_of_nonneg (hφ01 x).1]; exact (hφ01 x).2)
    calc (ρ * (1 - 2 * δ)) ^ n
        = ((μHE[n] : Measure (Eucl N)) K).toReal := by
          rw [hKmeas, ENNReal.toReal_ofReal (pow_nonneg (mul_nonneg hρ.le (by linarith)) n)]
      _ = ∫ _ in K, (1 : ℝ) ∂(μHE[n] : Measure (Eucl N)) := by
          rw [setIntegral_const, smul_eq_mul, mul_one, measureReal_def]
      _ = ∫ x in K, φ x ∂(μHE[n] : Measure (Eucl N)) :=
          setIntegral_congr_fun hKc.measurableSet fun x hx => (hφ1 x hx).symm
      _ ≤ ∫ x in latticeFace ρ ((z, α) : LatticeFaceIndex n N), φ x ∂(μHE[n] : Measure (Eucl N)) :=
          setIntegral_mono_set hint (ae_of_all _ fun x => (hφ01 x).1)
            (Filter.EventuallySubset.of_subset hKsub)
      _ = latticeFaceIntegral ρ ((z, α) : LatticeFaceIndex n N)
            (ω : EuclideanForm (Eucl N) n) := by
          simp only [latticeFaceIntegral, hωv, hηα, mul_one]

theorem lattice_chain_mass_ge :
    ∀ (m N : ℕ) (ρ : ℝ) (β : LatticeFaceIndex (m + 1) N → ℝ)
      (Pc : CurrentOn (univ : Set (Eucl N)) (m + 1)), 0 < ρ → IsLatticeChain ρ β Pc →
      ∀ F : LatticeFaceIndex (m + 1) N, ENNReal.ofReal (|β F| * ρ ^ (m + 1)) ≤ Pc.mass := by
  intro m N ρ β Pc hρ hPc F₀
  have hδ_bound : ∀ δ : ℝ, 0 < δ → δ < 1 / 4 →
      ENNReal.ofReal (|β F₀| * (ρ * (1 - 2 * δ)) ^ (m + 1)) ≤ Pc.mass := by
    intro δ hδ hδ'
    obtain ⟨ω, hadm, hoff, hlb⟩ :=
      lattice_face_isolating_form (m + 1) N ρ δ F₀ hρ hδ hδ'
    have hPcω :
        Pc ω = β F₀ * latticeFaceIntegral ρ F₀ (ω : EuclideanForm (Eucl N) (m + 1)) := by
      rw [hPc ω, tsum_eq_single F₀ fun F hF => by rw [hoff F hF, mul_zero]]
    have hadm' : -ω ∈ massAdmissibleOn (univ : Set (Eucl N)) (m + 1) univ := by
      refine ⟨subset_univ _, fun x => ?_⟩
      rw [Submodule.coe_neg, Pi.neg_apply, euclideanCovectorNorm_neg]
      exact hadm.2 x
    have hPcneg : Pc (-ω) = -Pc ω := map_neg Pc.toAlgebraicCurrent ω
    rcases le_or_gt 0 (β F₀) with hβ | hβ
    · calc ENNReal.ofReal (|β F₀| * (ρ * (1 - 2 * δ)) ^ (m + 1))
          ≤ ENNReal.ofReal (Pc ω) := by
            apply ENNReal.ofReal_le_ofReal
            rw [hPcω, abs_of_nonneg hβ]
            exact mul_le_mul_of_nonneg_left hlb hβ
        _ ≤ Pc.mass := Pc.le_massOn hadm
    · calc ENNReal.ofReal (|β F₀| * (ρ * (1 - 2 * δ)) ^ (m + 1))
          ≤ ENNReal.ofReal (Pc (-ω)) := by
            apply ENNReal.ofReal_le_ofReal
            rw [hPcneg, hPcω, abs_of_neg hβ, ← neg_mul]
            exact mul_le_mul_of_nonneg_left hlb (neg_nonneg.2 hβ.le)
        _ ≤ Pc.mass := Pc.le_massOn hadm'
  have hc : Continuous fun δ : ℝ => ENNReal.ofReal (|β F₀| * (ρ * (1 - 2 * δ)) ^ (m + 1)) :=
    ENNReal.continuous_ofReal.comp (by fun_prop)
  have hlim : Tendsto (fun δ : ℝ => ENNReal.ofReal (|β F₀| * (ρ * (1 - 2 * δ)) ^ (m + 1)))
      (𝓝[>] 0) (𝓝 (ENNReal.ofReal (|β F₀| * ρ ^ (m + 1)))) := by
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  exact le_of_tendsto hlim (eventually_of_mem (Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 4))
    fun δ hδ => hδ_bound δ hδ.1 hδ.2)

theorem isoperimetric_inequality :
  ∀ m ℓ : ℕ, 1 ≤ ℓ → ∃ c : ℝ≥0, ∀ T : CurrentOn (univ : Set (Eucl (m + 2 + ℓ))) (m + 1),
    IsIntegerMultiplicity T → IsCompact T.support → T.boundary = 0 →
    ∃ R : CurrentOn (univ : Set (Eucl (m + 2 + ℓ))) (m + 2),
      IsIntegerMultiplicity R ∧ IsCompact R.support ∧ R.boundary = T ∧
      R.mass ^ (((m + 1 : ℕ) : ℝ) / ((m + 2 : ℕ) : ℝ)) ≤ c * T.mass := by
  intro m ℓ hℓ
  obtain ⟨C, hC⟩ := Currents.deformation_of_finite_mass m (ℓ + 1) (by omega)
  rw [show m + 1 + (ℓ + 1) = m + 2 + ℓ by omega] at hC
  refine ⟨2 * (C + 1), fun T hT hTc hTb => ?_⟩
  have hTM : T.mass < ∞ := mass_lt_top _ _ T hT hTc
  have hTbM : T.boundary.mass = 0 := (mass_eq_zero_iff _ _ _ _).2 hTb
  have key : ∀ ρ : ℝ, 0 < ρ → (C : ℝ≥0∞) * T.mass < ENNReal.ofReal (ρ ^ (m + 1)) →
      ∃ R : CurrentOn (univ : Set (Eucl (m + 2 + ℓ))) (m + 2),
        IsIntegerMultiplicity R ∧ IsCompact R.support ∧ R.boundary = T ∧
        R.mass ≤ (C : ℝ≥0∞) * ENNReal.ofReal ρ * T.mass := by
    intro ρ hρ hρC
    obtain ⟨Pc, β, R, S, hPc, hTPc, hPcM, -, hRM, hSM, hspt, -, hIM, -⟩ :=
      hC T (by rw [hTbM, add_zero]; exact hTM) ρ hρ
    obtain ⟨hβ, -, hR⟩ := hIM hT
    have hβ0 : ∀ F, β F = 0 := by
      intro F
      obtain ⟨k, hk⟩ := hβ F
      have hlt := ((lattice_chain_mass_ge m _ ρ β Pc hρ hPc F).trans
        hPcM).trans_lt hρC
      rw [ENNReal.ofReal_lt_ofReal_iff (pow_pos hρ _)] at hlt
      have hk1 : |(k : ℝ)| < 1 := by
        rw [← hk]
        nlinarith [pow_pos hρ (m + 1), abs_nonneg (β F)]
      have hk0 : k = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast hk1)
      rw [hk, hk0, Int.cast_zero]
    have hS : S = 0 := (mass_eq_zero_iff _ _ _ _).1 <| by
      simpa [hTbM] using hSM
    refine ⟨R, hR, ?_, ?_, hRM⟩
    · exact Metric.isCompact_of_isClosed_isBounded (isClosed_univ.sdiff R.isOpen_zeroRegion)
        (hTc.isBounded.thickening.subset (subset_union_right.trans hspt))
    · ext ω
      have h := hTPc ω
      rw [hPc ω, hS] at h
      simpa [hβ0] using h.symm
  by_cases hT0 : T.mass = 0
  · obtain ⟨R, hR, hRc, hRT, hRM⟩ := key 1 one_pos (by simp [hT0])
    refine ⟨R, hR, hRc, hRT, ?_⟩
    rw [show R.mass = 0 by simpa [hT0] using hRM, hT0, mul_zero,
      ENNReal.zero_rpow_of_pos (by positivity)]
  · obtain ⟨t, ht0, hTt⟩ : ∃ t : ℝ, 0 < t ∧ T.mass = ENNReal.ofReal t :=
      ⟨T.mass.toReal, ENNReal.toReal_pos hT0 hTM.ne, (ENNReal.ofReal_toReal hTM.ne).symm⟩
    have hC1 : (0 : ℝ) < C + 1 := by positivity
    obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ρ = (2 * (C + 1) * t) ^ ((m + 1 : ℕ) : ℝ)⁻¹ := ⟨_, rfl⟩
    have hρ0 : 0 < ρ := by
      rw [hρ]
      exact Real.rpow_pos_of_pos (by positivity) _
    have hρk : ρ ^ (m + 1) = 2 * (C + 1) * t := by
      rw [hρ]
      exact Real.rpow_inv_natCast_pow (by positivity) (by omega)
    have hCT : (C : ℝ≥0∞) * T.mass ≤ ENNReal.ofReal ((C + 1) * t) := by
      rw [hTt, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul C.coe_nonneg]
      exact ENNReal.ofReal_le_ofReal (by nlinarith)
    obtain ⟨R, hR, hRc, hRT, hRM⟩ := key ρ hρ0 <| hCT.trans_lt <| by
      rw [ENNReal.ofReal_lt_ofReal_iff (pow_pos hρ0 _), hρk]
      nlinarith [mul_pos hC1 ht0]
    refine ⟨R, hR, hRc, hRT, ?_⟩
    have hRρ : R.mass ≤ ENNReal.ofReal (ρ ^ (m + 2)) := by
      calc R.mass ≤ (C : ℝ≥0∞) * ENNReal.ofReal ρ * T.mass := hRM
        _ = ENNReal.ofReal ρ * ((C : ℝ≥0∞) * T.mass) := by ring
        _ ≤ ENNReal.ofReal ρ * ENNReal.ofReal ((C + 1) * t) := by gcongr
        _ = ENNReal.ofReal (ρ * ((C + 1) * t)) := (ENNReal.ofReal_mul hρ0.le).symm
        _ ≤ ENNReal.ofReal (ρ ^ (m + 2)) := by
          refine ENNReal.ofReal_le_ofReal ?_
          rw [show ρ ^ (m + 2) = ρ ^ (m + 1) * ρ from pow_succ ρ (m + 1), hρk]
          nlinarith [mul_pos (mul_pos hρ0 hC1) ht0]
    calc R.mass ^ (((m + 1 : ℕ) : ℝ) / ((m + 2 : ℕ) : ℝ))
        ≤ ENNReal.ofReal (ρ ^ (m + 2)) ^ (((m + 1 : ℕ) : ℝ) / ((m + 2 : ℕ) : ℝ)) :=
          ENNReal.rpow_le_rpow hRρ (by positivity)
      _ = ENNReal.ofReal (ρ ^ (m + 1)) := by
          rw [ENNReal.ofReal_rpow_of_nonneg (pow_pos hρ0 _).le (by positivity),
            ← Real.rpow_natCast ρ (m + 2), ← Real.rpow_mul hρ0.le, ← Real.rpow_natCast ρ (m + 1),
            ← mul_div_assoc, mul_div_cancel_left₀ _ (by positivity)]
      _ = ((2 * (C + 1) : ℝ≥0) : ℝ≥0∞) * T.mass := by
          rw [hρk, hTt, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (by positivity)]
          push_cast
          ring_nf

end DifferentialGeometry.Analysis.GeometricMeasure.Isoperimetric
