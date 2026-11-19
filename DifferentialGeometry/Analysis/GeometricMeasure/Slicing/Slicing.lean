/-
Copyright (c) 2026 Zhengyang Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhengyang Zhang
-/
module
public import DifferentialGeometry.Analysis.GeometricMeasure.Slicing.IntegerMultiplicity
public import DifferentialGeometry.Analysis.GeometricMeasure.Slicing.MassBound
public import DifferentialGeometry.Analysis.GeometricMeasure.Deformation.PolyhedralSkeleton

@[expose] public section

open Filter Function MeasureTheory Metric Set
open scoped ENNReal NNReal Topology

open DifferentialGeometry.Analysis.GeometricMeasure.Rectifiable

local notation "Eucl " n:max => EuclideanSpace ℝ (Fin n)

namespace DifferentialGeometry.Analysis.GeometricMeasure.Slicing

open Currents
open CurrentOn
open DifferentialGeometry.Analysis.GeometricMeasure.AreaFormula

private theorem covector_expansion : ∀ (P k : ℕ) (α : Covector (EuclideanSpace ℝ (Fin P)) k), α = ∑ β : IncreasingMultiIndex k P, euclideanCovectorCoordinate α β • wedgeCovectors k (fun j => EuclideanSpace.proj (β j)) := by
  intro P k α
  classical
  set e : (Fin k → Fin P) → Fin k → EuclideanSpace ℝ (Fin P) := fun v j => EuclideanSpace.single (v j) 1
  set R : Covector (EuclideanSpace ℝ (Fin P)) k := ∑ β : IncreasingMultiIndex k P,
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


private theorem representation_unique :
    ∀ (P k : ℕ) (U : Set (EuclideanSpace ℝ (Fin P))), IsOpen U → ∀ (μ₁ μ₂ : Measure (EuclideanSpace ℝ (Fin P)))
      (v₁ v₂ : EuclideanSpace ℝ (Fin P) → NVector (EuclideanSpace ℝ (Fin P)) k),
      (∀ ω : TestFormOn U k,
        Integrable (fun x => v₁ x ((ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) x)) μ₁) →
      (∀ ω : TestFormOn U k,
        Integrable (fun x => v₂ x ((ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) x)) μ₂) →
      ∀ W : Set (EuclideanSpace ℝ (Fin P)), IsOpen W →
      (∀ ω : TestFormOn U k, tsupport (ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) ⊆ W →
        ∫ x, v₁ x ((ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) x) ∂μ₁ =
          ∫ x, v₂ x ((ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) x) ∂μ₂) →
      ∀ A : Set (EuclideanSpace ℝ (Fin P)), MeasurableSet A → ∀ ω : TestFormOn U k,
        tsupport (ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) ⊆ W →
        ∫ x in A, v₁ x ((ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) x) ∂μ₁ =
          ∫ x in A, v₂ x ((ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) x) ∂μ₂ := by
  intro P k U hU μ₁ μ₂ v₁ v₂ hint₁ hint₂ W hW heq A hA ω hωW
  have hωs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) :=
    ω.property.1.1
  have hωc : HasCompactSupport (ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) := ω.property.1.2
  obtain ⟨O, hO, hωO, hOUW, hOc⟩ := exists_open_between_and_isCompact_closure hωc.isCompact
    (hU.inter hW) (subset_inter ω.property.2 hωW)
  have hOU : closure O ⊆ U := hOUW.trans inter_subset_left
  have hOW : closure O ⊆ W := hOUW.trans inter_subset_right
  have hOm : MeasurableSet (closure O) := isClosed_closure.measurableSet
  have hωz : ∀ x, x ∉ O → (ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) x = 0 :=
    fun x hx => image_eq_zero_of_notMem_tsupport fun h => hx (hωO h)
  let dx : IncreasingMultiIndex k P → Covector (EuclideanSpace ℝ (Fin P)) k :=
    fun β => wedgeCovectors k fun j => EuclideanSpace.proj (β j)
  let g : (EuclideanSpace ℝ (Fin P) → NVector (EuclideanSpace ℝ (Fin P)) k) → IncreasingMultiIndex k P → EuclideanSpace ℝ (Fin P) → ℝ :=
    fun v β => (closure O).indicator fun x => v x (dx β)
  have hg : ∀ (μ : Measure (EuclideanSpace ℝ (Fin P))) (v : EuclideanSpace ℝ (Fin P) → NVector (EuclideanSpace ℝ (Fin P)) k),
      (∀ ω : TestFormOn U k,
        Integrable (fun x => v x ((ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) x)) μ) →
      ∀ β, Integrable (g v β) μ := fun μ v hv β =>
    (DifferentialGeometry.Analysis.GeometricMeasure.Deformation.integrableOn_apply_of_integrable_testForm P k U hU μ v hv (closure O) hOc hOU
      (dx β)).integrable_indicator hOm
  have hsmooth : ∀ β, ∀ φ : EuclideanSpace ℝ (Fin P) → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ →
      HasCompactSupport φ → tsupport φ ⊆ O →
      ∫ x, φ x * g v₁ β x ∂μ₁ = ∫ x, φ x * g v₂ β x ∂μ₂ := by
    intro β φ hφ hφc hφO
    have hφs : tsupport (fun x => φ x • dx β) ⊆ closure O :=
      (tsupport_smul_subset_left φ fun _ => dx β).trans (hφO.trans subset_closure)
    let η : TestFormOn U k := ⟨fun x => φ x • dx β,
      ⟨⟨hφ.smul contDiff_const, hφc.smul_right⟩, hφs.trans hOU⟩⟩
    have hη : ∀ (v : EuclideanSpace ℝ (Fin P) → NVector (EuclideanSpace ℝ (Fin P)) k) (x : EuclideanSpace ℝ (Fin P)),
        v x ((η : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) x) = φ x * g v β x := by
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
  have hbdd : ∀ β, ∀ h : EuclideanSpace ℝ (Fin P) → ℝ, Measurable h → (∃ C : ℝ, ∀ x, |h x| ≤ C) →
      (∀ x, x ∉ O → h x = 0) → ∫ x, h x * g v₁ β x ∂μ₁ = ∫ x, h x * g v₂ β x ∂μ₂ :=
    fun β => integral_mul_eq_of_continuous_compactSupport_eq P μ₁ μ₂ _ _ (hg μ₁ v₁ hint₁ β)
      (hg μ₂ v₂ hint₂ β) O hO
      (integral_mul_eq_of_smooth_compactSupport_eq P μ₁ μ₂ _ _ (hg μ₁ v₁ hint₁ β)
        (hg μ₂ v₂ hint₂ β) O hO (hsmooth β))
  let a : IncreasingMultiIndex k P → EuclideanSpace ℝ (Fin P) → ℝ := fun β =>
    A.indicator fun x => euclideanCovectorCoordinate ((ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) x) β
  have hac : ∀ β, Continuous fun x =>
      euclideanCovectorCoordinate ((ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) x) β := fun β =>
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
  have hpt : ∀ (v : EuclideanSpace ℝ (Fin P) → NVector (EuclideanSpace ℝ (Fin P)) k) (x : EuclideanSpace ℝ (Fin P)),
      A.indicator (fun x => v x ((ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) x)) x =
        ∑ β, a β x * g v β x := by
    intro v x
    by_cases hxO : x ∈ closure O
    · by_cases hxA : x ∈ A
      · simp only [a, g, indicator_of_mem hxA, indicator_of_mem hxO]
        conv_lhs => rw [covector_expansion P k
          ((ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) x)]
        simp only [map_sum, map_smul, smul_eq_mul, dx]
      · simp [a, indicator_of_notMem hxA]
    · simp [g, hxO, hωz x fun h => hxO (subset_closure h)]
  have hsum : ∀ (μ : Measure (EuclideanSpace ℝ (Fin P))) (v : EuclideanSpace ℝ (Fin P) → NVector (EuclideanSpace ℝ (Fin P)) k),
      (∀ ω : TestFormOn U k,
        Integrable (fun x => v x ((ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) x)) μ) →
      ∫ x in A, v x ((ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) x) ∂μ =
        ∑ β, ∫ x, a β x * g v β x ∂μ := by
    intro μ v hv
    rw [← integral_indicator hA]
    calc ∫ x, A.indicator (fun x => v x ((ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) x)) x ∂μ
        = ∫ x, ∑ β, a β x * g v β x ∂μ := integral_congr_ae (Eventually.of_forall (hpt v))
      _ = ∑ β, ∫ x, a β x * g v β x ∂μ := integral_finsetSum _ fun β _ => by
          obtain ⟨C, hC⟩ := hab β
          exact (hg μ v hv β).bdd_mul (ham β).aestronglyMeasurable (Eventually.of_forall hC)
  rw [hsum μ₁ v₁ hint₁, hsum μ₂ v₂ hint₂]
  refine Finset.sum_congr rfl fun β _ => hbdd β (a β) (ham β) ?_ (ha0 β)
  obtain ⟨C, hC⟩ := hab β
  exact ⟨C, fun x => (Real.norm_eq_abs (a β x)).symm.le.trans (hC x)⟩


 
theorem exists_slice :
    ∀ (P m : ℕ) (U : Set (Eucl P)), IsOpen U → ∀ T : CurrentOn U (m + 1),
      (∀ W, IsCompactlyContainedOpen W U → T.massOn W < ∞ ∧ T.boundary.massOn W < ∞) →
      ∀ (f : Eucl P → ℝ) (L : ℝ≥0), LipschitzOnWith L f U → ∀ t : ℝ,
        ∃ S : CurrentOn U m, IsSlice T f t S := by
  intro P m U hU T hT f L hf t
  
  have hAt : MeasurableSet {x | x ∈ U ∧ f x < t} :=
    (hf.continuousOn.isOpen_inter_preimage hU isOpen_Iio).measurableSet
  
  obtain ⟨μ, v, hrep, -, -, -, hres, -⟩ :=
    DifferentialGeometry.Analysis.GeometricMeasure.Currents.mass_representation P (m + 1) U hU T fun W hW => (hT W hW).1
  obtain ⟨A, hA⟩ := hres _ hAt
  
  obtain ⟨μ', v', hrep', -, -, -, hres', -⟩ :=
    DifferentialGeometry.Analysis.GeometricMeasure.Currents.mass_representation P m U hU T.boundary fun W hW => (hT W hW).2
  obtain ⟨B, hB⟩ := hres' _ hAt
  
  refine ⟨⟨A.boundary.toAlgebraicCurrent - B.toAlgebraicCurrent, fun ωs hωs => ?_⟩,
    A, B, ⟨hAt, μ, v, hrep, hA⟩, ⟨hAt, μ', v', hrep', hB⟩, fun ω => rfl⟩
  simpa using (A.boundary.continuous' ωs hωs).sub (B.continuous' ωs hωs)

 
theorem support_slice_subset :
    ∀ (P m : ℕ) (U : Set (Eucl P)), IsOpen U → ∀ T : CurrentOn U (m + 1),
      ∀ (f : Eucl P → ℝ) (L : ℝ≥0), LipschitzOnWith L f U →
      ∀ (t : ℝ) (S : CurrentOn U m), IsSlice T f t S →
        S.support ⊆ T.support ∩ {x | f x = t} := by
  intro P m U hU T f L hf t S hS
  
  obtain ⟨A, B, ⟨hAt, μ, v, hrep, hA⟩, ⟨-, μ', v', hrep', hB⟩, hSAB⟩ := hS
  set At : Set (Eucl P) := {x | x ∈ U ∧ f x < t}
  have hS_eq : ∀ ω : TestFormOn U m, S ω =
      (∫ x in At, v x (((extDerivTestOn U m ω : TestFormOn U (m + 1)) :
        EuclideanForm (Eucl P) (m + 1)) x) ∂μ) -
      ∫ x in At, v' x ((ω : EuclideanForm (Eucl P) m) x) ∂μ' := fun ω => by
    rw [hSAB ω, CurrentOn.boundary_apply, hA, hB]
  
  
  have hloc : ∀ {k : ℕ} (X : CurrentOn U k) (ν : Measure (Eucl P))
      (w : Eucl P → NVector (Eucl P) k), IsMeasureRepresentation X ν w →
      ∀ W : Set (Eucl P), IsOpen W → X.VanishesOn W →
      ∀ ω : TestFormOn U k, tsupport (ω : EuclideanForm (Eucl P) k) ⊆ W →
        ∫ x in At, w x ((ω : EuclideanForm (Eucl P) k) x) ∂ν = 0 := by
    intro k X ν w hX W hW hvan ω hω
    simpa using representation_unique P k U hU ν 0 w 0 (fun η => (hX η).1)
      (fun _ => integrable_zero_measure) W hW
      (fun η hη => by rw [← (hX η).2, hvan η hη]; simp) At hAt ω hω
  
  have hzero : ∀ {k : ℕ} (w : Eucl P → NVector (Eucl P) k) (η : EuclideanForm (Eucl P) k)
      (y : Eucl P), y ∉ tsupport η → w y (η y) = 0 := fun w η y hy => by
    rw [image_eq_zero_of_notMem_tsupport hy, map_zero]
  have hd : ∀ (ω : TestFormOn U m) (W' : Set (Eucl P)),
      tsupport (ω : EuclideanForm (Eucl P) m) ⊆ W' →
      tsupport (((extDerivTestOn U m ω : TestFormOn U (m + 1)) :
        EuclideanForm (Eucl P) (m + 1))) ⊆ W' := fun _ _ hω =>
    (tsupport_extDeriv_subset _).trans hω
  
  rintro x ⟨hxU, hxS⟩
  have hS_ne : ∀ W' : Set (Eucl P), IsOpen W' → IsCompact (closure W') → closure W' ⊆ U →
      x ∈ W' → S.VanishesOn W' → False := fun W' h1 h2 h3 hxW hvan => by
    have hWA : IsCompactlyContainedOpen W' U ∧ S.VanishesOn W' := ⟨⟨h1, h2, h3⟩, hvan⟩
    exact hxS ⟨W', hWA, hxW⟩
  refine ⟨⟨hxU, ?_⟩, ?_⟩
  · rintro ⟨W', hW', hxW⟩
    obtain ⟨⟨h1, h2, h3⟩, hTvan⟩ := hW'
    apply hS_ne W' h1 h2 h3 hxW
    intro ω hω
    have hbvan : T.boundary.VanishesOn W' := fun η hη => by
      rw [CurrentOn.boundary_apply]
      exact hTvan _ (hd η W' hη)
    rw [hS_eq ω, hloc T μ v hrep W' h1 hTvan _ (hd ω W' hω),
      hloc T.boundary μ' v' hrep' W' h1 hbvan ω hω, sub_self]
  · have hcont : ContinuousAt f x := hf.continuousOn.continuousAt (hU.mem_nhds hxU)
    have hball : ∀ p : Eucl P → Prop, (∀ᶠ y in 𝓝 x, p y) → ∃ W' : Set (Eucl P), IsOpen W' ∧
        IsCompact (closure W') ∧ closure W' ⊆ U ∧ x ∈ W' ∧ ∀ y ∈ W', p y := by
      intro p hp
      obtain ⟨r, hr, hr'⟩ := Metric.eventually_nhds_iff_ball.1
        ((show ∀ᶠ y in 𝓝 x, y ∈ U from hU.mem_nhds hxU).and hp)
      refine ⟨ball x (r / 2), isOpen_ball, ?_, ?_, mem_ball_self (by linarith), ?_⟩
      · rw [closure_ball x (by positivity)]
        exact isCompact_closedBall x _
      · rw [closure_ball x (by positivity)]
        exact fun y hy => (hr' y (closedBall_subset_ball (by linarith) hy)).1
      · exact fun y hy => (hr' y (ball_subset_ball (by linarith) hy)).2
    rcases lt_trichotomy (f x) t with hlt | heq | hgt
    · exfalso
      obtain ⟨W', h1, h2, h3, hxW, hW'⟩ :=
        hball (fun y => f y < t) (hcont.eventually (eventually_lt_nhds hlt))
      apply hS_ne W' h1 h2 h3 hxW
      intro ω hω
      have hWA : W' ⊆ At := fun y hy => ⟨h3 (subset_closure hy), hW' y hy⟩
      rw [hS_eq ω, setIntegral_eq_integral_of_forall_compl_eq_zero
          (fun y hy => hzero v _ y fun h => hy (hWA (hd ω W' hω h))),
        setIntegral_eq_integral_of_forall_compl_eq_zero
          (fun y hy => hzero v' _ y fun h => hy (hWA (hω h))),
        ← (hrep _).2, ← (hrep' ω).2, CurrentOn.boundary_apply, sub_self]
    · exact heq
    · exfalso
      obtain ⟨W', h1, h2, h3, hxW, hW'⟩ :=
        hball (fun y => t < f y) (hcont.eventually (eventually_gt_nhds hgt))
      apply hS_ne W' h1 h2 h3 hxW
      intro ω hω
      have hWA : ∀ y ∈ At, y ∉ W' := fun y hy hyW => lt_asymm hy.2 (hW' y hyW)
      rw [hS_eq ω, setIntegral_eq_zero_of_forall_eq_zero
          (fun y hy => hzero v _ y fun h => hWA y hy (hd ω W' hω h)),
        setIntegral_eq_zero_of_forall_eq_zero
          (fun y hy => hzero v' _ y fun h => hWA y hy (hω h)), sub_self]

end DifferentialGeometry.Analysis.GeometricMeasure.Slicing
