/-
Copyright (c) 2026 Zhengyang Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhengyang Zhang
-/
module

public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.ContDiff.Convolution
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Calculus.UniformLimitsDeriv
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.Geometry.Euclidean.Volume.Measure
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import DifferentialGeometry.Analysis.Schauder.Elliptic.LegendreSystemUnitBall

@[expose] public section

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal Topology

namespace DifferentialGeometry.Analysis.Schauder

private theorem isLocallyHolderCk_succ_iff_curry : ∀ (n : ℕ) (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (m : ℕ) (α : ℝ) (f : EuclideanSpace ℝ (Fin n) → E) (U : Set (EuclideanSpace ℝ (Fin n))), IsOpen U → ((ContDiffOn ℝ (m + 1 : ℕ) f U ∧ ∀ K : Set (EuclideanSpace ℝ (Fin n)), IsCompact K → K ⊆ U → ∃ C : ℝ, ∀ x ∈ K, ∀ y ∈ K, ‖iteratedFDeriv ℝ (m + 1) f x - iteratedFDeriv ℝ (m + 1) f y‖ ≤ C * ‖x - y‖ ^ α) ↔ (ContDiffOn ℝ 1 f U ∧ ContDiffOn ℝ m (fderiv ℝ f) U ∧ ∀ K : Set (EuclideanSpace ℝ (Fin n)), IsCompact K → K ⊆ U → ∃ C : ℝ, ∀ x ∈ K, ∀ y ∈ K, ‖iteratedFDeriv ℝ m (fderiv ℝ f) x - iteratedFDeriv ℝ m (fderiv ℝ f) y‖ ≤ C * ‖x - y‖ ^ α)) := by
  intro n E _ _ m α f U hU


  have hnorm : ∀ x y : EuclideanSpace ℝ (Fin n),
      ‖iteratedFDeriv ℝ (m + 1) f x - iteratedFDeriv ℝ (m + 1) f y‖ =
        ‖iteratedFDeriv ℝ m (fderiv ℝ f) x - iteratedFDeriv ℝ m (fderiv ℝ f) y‖ := by
    intro x y
    rw [iteratedFDeriv_succ_eq_comp_right, iteratedFDeriv_succ_eq_comp_right]
    simp only [Function.comp_apply]
    rw [← LinearIsometryEquiv.map_sub, LinearIsometryEquiv.norm_map]

  have hhol : (∀ K : Set (EuclideanSpace ℝ (Fin n)), IsCompact K → K ⊆ U → ∃ C : ℝ, ∀ x ∈ K, ∀ y ∈ K,
      ‖iteratedFDeriv ℝ (m + 1) f x - iteratedFDeriv ℝ (m + 1) f y‖ ≤ C * ‖x - y‖ ^ α) ↔
      (∀ K : Set (EuclideanSpace ℝ (Fin n)), IsCompact K → K ⊆ U → ∃ C : ℝ, ∀ x ∈ K, ∀ y ∈ K,
      ‖iteratedFDeriv ℝ m (fderiv ℝ f) x - iteratedFDeriv ℝ m (fderiv ℝ f) y‖ ≤
        C * ‖x - y‖ ^ α) := by
    simp only [hnorm]


  have hsucc := contDiffOn_succ_iff_fderiv_of_isOpen (𝕜 := ℝ) (f := f) (n := (m : WithTop ℕ∞)) hU

  have hreg : ContDiffOn ℝ (m + 1 : ℕ) f U ↔
      ContDiffOn ℝ 1 f U ∧ ContDiffOn ℝ m (fderiv ℝ f) U := by
    push_cast
    refine ⟨fun h => ⟨h.of_le le_add_self, (hsucc.1 h).2.2⟩, fun h => ?_⟩
    exact hsucc.2 ⟨h.1.differentiableOn one_ne_zero, by simp, h.2⟩

  rw [hreg, hhol, and_assoc]

private theorem contDiffOn_clm_iff_columns : ∀ (n : ℕ) (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (m : ℕ) (g : EuclideanSpace ℝ (Fin n) → (EuclideanSpace ℝ (Fin n) →L[ℝ] E)) (U : Set (EuclideanSpace ℝ (Fin n))), ContDiffOn ℝ m g U ↔ ∀ k : Fin n, ContDiffOn ℝ m (fun x => g x (EuclideanSpace.single k (1 : ℝ))) U := by
  intro n E _ _ m g U

  let ι : Fin n → E →L[ℝ] (EuclideanSpace ℝ (Fin n) →L[ℝ] E) := fun k =>
    ContinuousLinearMap.smulRightL ℝ (EuclideanSpace ℝ (Fin n)) E (EuclideanSpace.proj k)

  have hrec : g = fun x => ∑ k, ι k (g x (EuclideanSpace.single k (1 : ℝ))) := by
    funext x
    ext h
    have hh : ∑ k, h k • EuclideanSpace.single k (1 : ℝ) = h := by
      simpa [EuclideanSpace.basisFun_apply] using (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr h
    conv_lhs => rw [← hh]
    simp [ι, map_sum, map_smul]
  refine ⟨fun hg k => ?_, fun hk => ?_⟩

  · exact hg.clm_apply contDiffOn_const

  · rw [hrec]
    exact ContDiffOn.sum fun k _ => (ι k).contDiff.comp_contDiffOn (hk k)

private theorem hessian_bounded_and_lipschitzOn_ball : ∀ (n ℓ : ℕ) (Ψ : (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin ℓ)) → ℝ), ContDiff ℝ 3 Ψ → ∀ ε : ℝ, ∃ MB LB : ℝ, 0 ≤ MB ∧ 0 ≤ LB ∧ (∀ P : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin ℓ), ‖P‖ ≤ ε → ∀ Q Q' : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin ℓ), |fderiv ℝ (fderiv ℝ Ψ) P Q Q'| ≤ MB * ‖Q‖ * ‖Q'‖) ∧ ∀ P P' : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin ℓ), ‖P‖ ≤ ε → ‖P'‖ ≤ ε → ∀ Q Q' : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin ℓ), |fderiv ℝ (fderiv ℝ Ψ) P Q Q' - fderiv ℝ (fderiv ℝ Ψ) P' Q Q'| ≤ LB * ‖P - P'‖ * ‖Q‖ * ‖Q'‖ := by


  suffices H : ∀ (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
      (Ψ : X → ℝ), ContDiff ℝ 3 Ψ → ∀ ε : ℝ, ∃ MB LB : ℝ, 0 ≤ MB ∧ 0 ≤ LB ∧
        (∀ P : X, ‖P‖ ≤ ε → ∀ Q Q' : X, |fderiv ℝ (fderiv ℝ Ψ) P Q Q'| ≤ MB * ‖Q‖ * ‖Q'‖) ∧
        ∀ P P' : X, ‖P‖ ≤ ε → ‖P'‖ ≤ ε → ∀ Q Q' : X,
          |fderiv ℝ (fderiv ℝ Ψ) P Q Q' - fderiv ℝ (fderiv ℝ Ψ) P' Q Q'| ≤
            LB * ‖P - P'‖ * ‖Q‖ * ‖Q'‖ from
    fun n ℓ => H (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin ℓ))
  intro X _ _ _ Ψ hΨ ε

  have hB : ContDiff ℝ 1 (fderiv ℝ (fderiv ℝ Ψ)) :=
    (hΨ.fderiv_right (m := 2) (by norm_num)).fderiv_right (by norm_num)

  have hK : IsCompact (closedBall (0 : X) ε) := isCompact_closedBall _ _

  obtain ⟨M, hM⟩ :=
    hK.exists_bound_of_continuousOn (E := X →L[ℝ] X →L[ℝ] ℝ) hB.continuous.continuousOn

  obtain ⟨L, hL⟩ := hB.contDiffOn.exists_lipschitzOnWith one_ne_zero (convex_closedBall _ _) hK
  refine ⟨max M 0, L, le_max_right _ _, L.coe_nonneg, ?_, ?_⟩

  · intro P hP Q Q'
    have h := (fderiv ℝ (fderiv ℝ Ψ) P).le_opNorm₂ Q Q'
    rw [Real.norm_eq_abs] at h
    refine h.trans ?_
    gcongr
    exact (hM P (mem_closedBall_zero_iff.2 hP)).trans (le_max_left _ _)

  · intro P P' hP hP' Q Q'
    have h := (fderiv ℝ (fderiv ℝ Ψ) P - fderiv ℝ (fderiv ℝ Ψ) P').le_opNorm₂ Q Q'
    rw [Real.norm_eq_abs] at h
    simp only [sub_apply] at h
    refine h.trans ?_
    gcongr
    exact hL.norm_sub_le (mem_closedBall_zero_iff.2 hP) (mem_closedBall_zero_iff.2 hP')

private theorem averaged_hessian_legendre_and_holder : ∀ (n ℓ : ℕ) (Ψ : (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin ℓ)) → ℝ) (lam ε MB LB H α : ℝ) (S : Set (EuclideanSpace ℝ (Fin n))) (P₀ P₁ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin ℓ)), ContDiff ℝ 2 Ψ → 0 ≤ LB → (∀ P : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin ℓ), ‖P‖ ≤ ε → ∀ Q : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin ℓ), lam * ‖Q‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ Ψ) P Q Q) → (∀ P : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin ℓ), ‖P‖ ≤ ε → ∀ Q Q' : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin ℓ), |fderiv ℝ (fderiv ℝ Ψ) P Q Q'| ≤ MB * ‖Q‖ * ‖Q'‖) → (∀ P P' : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin ℓ), ‖P‖ ≤ ε → ‖P'‖ ≤ ε → ∀ Q Q' : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin ℓ), |fderiv ℝ (fderiv ℝ Ψ) P Q Q' - fderiv ℝ (fderiv ℝ Ψ) P' Q Q'| ≤ LB * ‖P - P'‖ * ‖Q‖ * ‖Q'‖) → (∀ x ∈ S, ‖P₀ x‖ ≤ ε) → (∀ x ∈ S, ‖P₁ x‖ ≤ ε) → (∀ x ∈ S, ∀ y ∈ S, ‖P₀ x - P₀ y‖ ≤ H * ‖x - y‖ ^ α) → (∀ x ∈ S, ∀ y ∈ S, ‖P₁ x - P₁ y‖ ≤ H * ‖x - y‖ ^ α) → ∃ a : EuclideanSpace ℝ (Fin n) → (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin ℓ)) →L[ℝ] (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin ℓ)) →L[ℝ] ℝ, (∀ (x : EuclideanSpace ℝ (Fin n)) (P Q : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin ℓ)), a x P Q = ∫ t in (0 : ℝ)..1, fderiv ℝ (fderiv ℝ Ψ) (P₀ x + t • (P₁ x - P₀ x)) P Q) ∧ (∀ x ∈ S, ∀ P : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin ℓ), lam * ‖P‖ ^ 2 ≤ a x P P) ∧ (∀ x ∈ S, ∀ P Q : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin ℓ), |a x P Q| ≤ MB * ‖P‖ * ‖Q‖) ∧ ∀ x ∈ S, ∀ y ∈ S, ∀ P Q : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin ℓ), |a x P Q - a y P Q| ≤ LB * H * ‖x - y‖ ^ α * ‖P‖ * ‖Q‖ := by
  intro n ℓ Ψ lam ε MB LB H α S P₀ P₁ hΨ hLB hLeg hMB hLip hP₀ hP₁ hH₀ hH₁


  have hB := (hΨ.fderiv_right (m := 1) (by norm_num)).continuous_fderiv (by norm_num)
  set B := fderiv ℝ (fderiv ℝ Ψ)
  set Pt : EuclideanSpace ℝ (Fin n) → ℝ → (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin ℓ)) := fun x t => P₀ x + t • (P₁ x - P₀ x) with hPt
  have hint : ∀ (x : EuclideanSpace ℝ (Fin n)) (P Q : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin ℓ)),
      IntervalIntegrable (fun t : ℝ => B (Pt x t) P Q) volume 0 1 := fun x P Q =>
    Continuous.intervalIntegrable (by simp only [hPt]; fun_prop) 0 1


  let φ : EuclideanSpace ℝ (Fin n) → (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin ℓ)) → (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin ℓ)) →ₗ[ℝ] ℝ := fun x P =>
    { toFun := fun Q => ∫ t in (0 : ℝ)..1, B (Pt x t) P Q
      map_add' := fun Q Q' => by
        simp only [map_add]
        exact intervalIntegral.integral_add (hint x P Q) (hint x P Q')
      map_smul' := fun c Q => by
        simp only [map_smul, smul_eq_mul, RingHom.id_apply]
        exact intervalIntegral.integral_const_mul c _ }
  let ψ : EuclideanSpace ℝ (Fin n) → (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin ℓ)) →ₗ[ℝ] ((EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin ℓ)) →L[ℝ] ℝ) := fun x =>
    { toFun := fun P => LinearMap.toContinuousLinearMap (φ x P)
      map_add' := fun P P' => by
        ext Q
        change (∫ t in (0 : ℝ)..1, B (Pt x t) (P + P') Q)
          = (∫ t in (0 : ℝ)..1, B (Pt x t) P Q) + ∫ t in (0 : ℝ)..1, B (Pt x t) P' Q
        simp only [map_add, add_apply]
        exact intervalIntegral.integral_add (hint x P Q) (hint x P' Q)
      map_smul' := fun c P => by
        ext Q
        change (∫ t in (0 : ℝ)..1, B (Pt x t) (c • P) Q) = c * ∫ t in (0 : ℝ)..1, B (Pt x t) P Q
        simp only [map_smul, smul_apply, smul_eq_mul]
        exact intervalIntegral.integral_const_mul c _ }


  have hball : ∀ x ∈ S, ∀ t ∈ Icc (0 : ℝ) 1, ‖Pt x t‖ ≤ ε := by
    intro x hx t ht
    have : Pt x t = (1 - t) • P₀ x + t • P₁ x := by simp only [hPt]; module
    rw [this]
    calc ‖(1 - t) • P₀ x + t • P₁ x‖ ≤ ‖(1 - t) • P₀ x‖ + ‖t • P₁ x‖ := norm_add_le _ _
      _ = (1 - t) * ‖P₀ x‖ + t * ‖P₁ x‖ := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
            abs_of_nonneg (by linarith [ht.2]), abs_of_nonneg ht.1]
      _ ≤ (1 - t) * ε + t * ε := by
          gcongr
          · linarith [ht.2]
          · exact hP₀ x hx
          · exact ht.1
          · exact hP₁ x hx
      _ = ε := by ring


  refine ⟨fun x => LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin ℓ))
    (F' := (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin ℓ)) →L[ℝ] ℝ) (ψ x), ?_, ?_, ?_, ?_⟩

  · intro x P Q
    rfl

  · intro x hx P
    change lam * ‖P‖ ^ 2 ≤ ∫ t in (0 : ℝ)..1, B (Pt x t) P P
    have := intervalIntegral.integral_mono_on (a := 0) (b := 1) zero_le_one
      intervalIntegrable_const (hint x P P) (fun t ht => hLeg _ (hball x hx t ht) P)
    simpa using this

  · intro x hx P Q
    change |∫ t in (0 : ℝ)..1, B (Pt x t) P Q| ≤ MB * ‖P‖ * ‖Q‖
    rw [← Real.norm_eq_abs]
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 1)
      (C := MB * ‖P‖ * ‖Q‖) (f := fun t => B (Pt x t) P Q) (by
        intro t ht
        rw [uIoc_of_le zero_le_one] at ht
        rw [Real.norm_eq_abs]
        exact hMB _ (hball x hx t ⟨ht.1.le, ht.2⟩) P Q)
    simpa using this

  · intro x hx y hy P Q
    change |(∫ t in (0 : ℝ)..1, B (Pt x t) P Q) - ∫ t in (0 : ℝ)..1, B (Pt y t) P Q| ≤ _
    rw [← intervalIntegral.integral_sub (hint x P Q) (hint y P Q), ← Real.norm_eq_abs]
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 1)
      (C := LB * H * ‖x - y‖ ^ α * ‖P‖ * ‖Q‖) (f := fun t => B (Pt x t) P Q - B (Pt y t) P Q) (by
        intro t ht
        rw [uIoc_of_le zero_le_one] at ht
        have ht' : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2⟩
        rw [Real.norm_eq_abs]
        have hdiff : ‖Pt x t - Pt y t‖ ≤ H * ‖x - y‖ ^ α := by
          have : Pt x t - Pt y t = (1 - t) • (P₀ x - P₀ y) + t • (P₁ x - P₁ y) := by
            simp only [hPt]; module
          rw [this]
          calc ‖(1 - t) • (P₀ x - P₀ y) + t • (P₁ x - P₁ y)‖
              ≤ ‖(1 - t) • (P₀ x - P₀ y)‖ + ‖t • (P₁ x - P₁ y)‖ := norm_add_le _ _
            _ = (1 - t) * ‖P₀ x - P₀ y‖ + t * ‖P₁ x - P₁ y‖ := by
                rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
                  abs_of_nonneg (by linarith [ht'.2]), abs_of_nonneg ht'.1]
            _ ≤ (1 - t) * (H * ‖x - y‖ ^ α) + t * (H * ‖x - y‖ ^ α) := by
                gcongr
                · linarith [ht'.2]
                · exact hH₀ x hx y hy
                · exact ht'.1
                · exact hH₁ x hx y hy
            _ = H * ‖x - y‖ ^ α := by ring
        calc |B (Pt x t) P Q - B (Pt y t) P Q| ≤ LB * ‖Pt x t - Pt y t‖ * ‖P‖ * ‖Q‖ :=
              hLip _ _ (hball x hx t ht') (hball y hy t ht') P Q
          _ ≤ LB * (H * ‖x - y‖ ^ α) * ‖P‖ * ‖Q‖ := by gcongr
          _ = LB * H * ‖x - y‖ ^ α * ‖P‖ * ‖Q‖ := by ring)
    simpa using this

private theorem shifted_weak_eulerLagrange_ibp : ∀ (n ℓ : ℕ) (U : Set (EuclideanSpace ℝ (Fin n))) (g ζ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin ℓ)) (e : EuclideanSpace ℝ (Fin n)) (d : ℝ), IsOpen U → ContinuousOn g U → ContDiff ℝ 1 ζ → HasCompactSupport ζ → (∀ x ∈ tsupport ζ, ∀ t ∈ Icc (0 : ℝ) 1, x + (t * d) • e ∈ U) → ∫ x, inner ℝ (ζ x - ζ (x - d • e)) (g x) = d * ∫ x, inner ℝ (∫ t in (0 : ℝ)..1, g (x + (t * d) • e)) (fderiv ℝ ζ x e) := by
  intro n ℓ U g ζ e d hU hg hζ hζc hseg
  set K := tsupport ζ with hK_def
  have hKc : IsCompact K := hζc
  have hKcl : IsClosed K := isClosed_tsupport ζ
  have hDζ : Continuous (fderiv ℝ ζ) := hζ.continuous_fderiv one_ne_zero
  have hDζ0 : ∀ y ∉ K, fderiv ℝ ζ y = 0 := fun y hy => fderiv_of_notMem_tsupport ℝ hy
  have hζdiff : Differentiable ℝ ζ := hζ.differentiable one_ne_zero

  set c : ℝ → ℝ := fun s => max 0 (min s 1) with hc_def
  have hc_cont : Continuous c := by simp only [hc_def]; fun_prop
  have hc_mem : ∀ s, c s ∈ Icc (0:ℝ) 1 := fun s =>
    ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩
  have hc_eq : ∀ s ∈ Icc (0:ℝ) 1, c s = s := fun s hs => by
    simp only [hc_def, min_eq_left hs.2, max_eq_right hs.1]
  have hc_eq' : ∀ s ∈ uIcc (0:ℝ) 1, c s = s := fun s hs => hc_eq s (by rwa [uIcc_of_le zero_le_one] at hs)

  set K' : Set (EuclideanSpace ℝ (Fin n)) := (fun p : ℝ × EuclideanSpace ℝ (Fin n) => p.2 + (p.1 * d) • e) '' (Icc (0:ℝ) 1 ×ˢ K) with hK'_def
  have hK'c : IsCompact K' := (isCompact_Icc.prod hKc).image (by fun_prop)
  have hK'U : K' ⊆ U := by
    rintro _ ⟨⟨t, y⟩, ⟨ht, hy⟩, rfl⟩
    exact hseg y hy t ht

  set F : ℝ → EuclideanSpace ℝ (Fin n) → ℝ := fun s x => inner ℝ (fderiv ℝ ζ (x - (c s * d) • e) e) (g x) with hF_def
  set Ft : ℝ → EuclideanSpace ℝ (Fin n) → ℝ := fun s y => inner ℝ (fderiv ℝ ζ y e) (g (y + (c s * d) • e)) with hFt_def
  have hFcont : Continuous (Function.uncurry F) := by
    rw [continuous_iff_continuousAt]
    rintro ⟨s, x⟩
    by_cases hx : x - (c s * d) • e ∈ K
    · have hxU : x ∈ U := by
        have := hseg _ hx (c s) (hc_mem s)
        simpa using this
      have hgx : ContinuousAt g x := hg.continuousAt (hU.mem_nhds hxU)
      have h1 : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin n) => fderiv ℝ ζ (p.2 - (c p.1 * d) • e) e) := by
        have hm : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin n) => p.2 - (c p.1 * d) • e) := by fun_prop
        exact (hDζ.comp hm).clm_apply continuous_const
      have h2 : ContinuousAt (fun p : ℝ × EuclideanSpace ℝ (Fin n) => g p.2) (s, x) := hgx.comp continuousAt_snd
      exact h1.continuousAt.inner h2
    · have hopen : IsOpen {p : ℝ × EuclideanSpace ℝ (Fin n) | p.2 - (c p.1 * d) • e ∉ K} :=
        hKcl.isOpen_compl.preimage (by fun_prop)
      have hev : Function.uncurry F =ᶠ[𝓝 (s, x)] fun _ => (0:ℝ) := by
        filter_upwards [hopen.mem_nhds hx] with p hp
        simp [hF_def, Function.uncurry, hDζ0 _ hp]
      exact continuousAt_const.congr hev.symm
  have hFtcont : Continuous (Function.uncurry Ft) := by
    rw [continuous_iff_continuousAt]
    rintro ⟨s, y⟩
    by_cases hy : y ∈ K
    · have hyU : y + (c s * d) • e ∈ U := hseg y hy (c s) (hc_mem s)
      have hgy : ContinuousAt g (y + (c s * d) • e) := hg.continuousAt (hU.mem_nhds hyU)
      have h1 : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin n) => fderiv ℝ ζ p.2 e) :=
        (hDζ.comp continuous_snd).clm_apply continuous_const
      have hm : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin n) => p.2 + (c p.1 * d) • e) := by fun_prop
      have h2 : ContinuousAt (fun p : ℝ × EuclideanSpace ℝ (Fin n) => g (p.2 + (c p.1 * d) • e)) (s, y) :=
        hgy.comp_of_eq hm.continuousAt rfl
      exact h1.continuousAt.inner h2
    · have hopen : IsOpen {p : ℝ × EuclideanSpace ℝ (Fin n) | p.2 ∉ K} := hKcl.isOpen_compl.preimage continuous_snd
      have hev : Function.uncurry Ft =ᶠ[𝓝 (s, y)] fun _ => (0:ℝ) := by
        filter_upwards [hopen.mem_nhds hy] with p hp
        simp [hFt_def, Function.uncurry, hDζ0 _ hp]
      exact continuousAt_const.congr hev.symm

  have hprod : (volume.restrict (uIoc (0:ℝ) 1)).prod (volume : Measure (EuclideanSpace ℝ (Fin n))) =
      ((volume : Measure ℝ).prod (volume : Measure (EuclideanSpace ℝ (Fin n)))).restrict (uIoc (0:ℝ) 1 ×ˢ univ) := by
    rw [← Measure.prod_restrict, Measure.restrict_univ]
  have hsub : uIoc (0:ℝ) 1 ×ˢ (univ : Set (EuclideanSpace ℝ (Fin n))) ⊆ Icc (0:ℝ) 1 ×ˢ univ := by
    rw [uIoc_of_le zero_le_one]
    exact prod_mono Ioc_subset_Icc_self le_rfl
  have hFint : Integrable (Function.uncurry F)
      ((volume.restrict (uIoc (0:ℝ) 1)).prod (volume : Measure (EuclideanSpace ℝ (Fin n)))) := by
    rw [hprod]
    have h1 : IntegrableOn (Function.uncurry F) (Icc (0:ℝ) 1 ×ˢ K')
        ((volume : Measure ℝ).prod (volume : Measure (EuclideanSpace ℝ (Fin n)))) :=
      hFcont.continuousOn.integrableOn_compact (isCompact_Icc.prod hK'c)
    have h2 : IntegrableOn (Function.uncurry F) (Icc (0:ℝ) 1 ×ˢ univ)
        ((volume : Measure ℝ).prod (volume : Measure (EuclideanSpace ℝ (Fin n)))) := by
      refine h1.of_forall_sdiff_eq_zero (measurableSet_Icc.prod MeasurableSet.univ) ?_
      rintro ⟨s, x⟩ ⟨⟨hs, -⟩, hnot⟩
      have hx : x ∉ K' := fun hx => hnot ⟨hs, hx⟩
      have hnk : x - (c s * d) • e ∉ K := by
        intro hk
        apply hx
        refine ⟨(c s, x - (c s * d) • e), ⟨hc_mem s, hk⟩, ?_⟩
        simp
      simp [hF_def, Function.uncurry, hDζ0 _ hnk]
    exact h2.mono_set hsub
  have hFtint : Integrable (Function.uncurry Ft)
      ((volume.restrict (uIoc (0:ℝ) 1)).prod (volume : Measure (EuclideanSpace ℝ (Fin n)))) := by
    rw [hprod]
    have h1 : IntegrableOn (Function.uncurry Ft) (Icc (0:ℝ) 1 ×ˢ K)
        ((volume : Measure ℝ).prod (volume : Measure (EuclideanSpace ℝ (Fin n)))) :=
      hFtcont.continuousOn.integrableOn_compact (isCompact_Icc.prod hKc)
    have h2 : IntegrableOn (Function.uncurry Ft) (Icc (0:ℝ) 1 ×ˢ univ)
        ((volume : Measure ℝ).prod (volume : Measure (EuclideanSpace ℝ (Fin n)))) := by
      refine h1.of_forall_sdiff_eq_zero (measurableSet_Icc.prod MeasurableSet.univ) ?_
      rintro ⟨s, y⟩ ⟨⟨hs, -⟩, hnot⟩
      have hy : y ∉ K := fun hy => hnot ⟨hs, hy⟩
      simp [hFt_def, Function.uncurry, hDζ0 _ hy]
    exact h2.mono_set hsub

  have hI : ∀ x, inner ℝ (ζ x - ζ (x - d • e)) (g x) = d * ∫ s in (0:ℝ)..1, F s x := by
    intro x
    have hderiv : ∀ s ∈ uIcc (0:ℝ) 1, HasDerivAt (fun s : ℝ => ζ (x - (s * d) • e))
        (fderiv ℝ ζ (x - (s * d) • e) (-(d • e))) s := by
      intro s _
      have hl : HasDerivAt (fun s : ℝ => x - (s * d) • e) (-(d • e)) s := by
        have := (((hasDerivAt_id s).mul_const d).smul_const e).const_sub x
        simpa using this
      exact (hζdiff _).hasFDerivAt.comp_hasDerivAt s hl
    have hcontd : Continuous (fun s : ℝ => fderiv ℝ ζ (x - (s * d) • e) e) := by
      have hm : Continuous (fun s : ℝ => x - (s * d) • e) := by fun_prop
      exact (hDζ.comp hm).clm_apply continuous_const
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (by
      have hm : Continuous (fun s : ℝ => x - (s * d) • e) := by fun_prop
      exact ((hDζ.comp hm).clm_apply continuous_const).intervalIntegrable 0 1)
    have hrw : (fun s : ℝ => fderiv ℝ ζ (x - (s * d) • e) (-(d • e))) =
        fun s => -(d • fderiv ℝ ζ (x - (s * d) • e) e) := by
      funext s; rw [map_neg, map_smul]
    rw [hrw, intervalIntegral.integral_neg, intervalIntegral.integral_smul] at hftc
    simp only [one_mul, zero_mul, zero_smul, sub_zero] at hftc
    have hdiff : ζ x - ζ (x - d • e) = d • ∫ s in (0:ℝ)..1, fderiv ℝ ζ (x - (s * d) • e) e := by
      rw [← neg_neg (d • ∫ s in (0:ℝ)..1, fderiv ℝ ζ (x - (s * d) • e) e), hftc]; abel
    rw [hdiff, real_inner_smul_left]
    congr 1
    have hcongr : ∫ s in (0:ℝ)..1, F s x =
        ∫ s in (0:ℝ)..1, inner ℝ (fderiv ℝ ζ (x - (s * d) • e) e) (g x) := by
      apply intervalIntegral.integral_congr
      intro s hs
      simp only [hF_def, hc_eq' s hs]
    rw [hcongr, real_inner_comm]
    have := ContinuousLinearMap.intervalIntegral_comp_comm (innerSL ℝ (g x))
      (hcontd.intervalIntegrable (μ := volume) 0 1)
    simp only [innerSL_apply_apply] at this
    rw [← this]
    apply intervalIntegral.integral_congr
    intro s _
    simp only [real_inner_comm]

  have hII : ∀ y, ∫ s in (0:ℝ)..1, Ft s y =
      inner ℝ (∫ t in (0 : ℝ)..1, g (y + (t * d) • e)) (fderiv ℝ ζ y e) := by
    intro y
    by_cases hy : y ∈ K
    · have hgc : ContinuousOn (fun t : ℝ => g (y + (t * d) • e)) (uIcc 0 1) := by
        rw [uIcc_of_le zero_le_one]
        exact hg.comp (by fun_prop) (fun t ht => hseg y hy t ht)
      have hcongr : ∫ s in (0:ℝ)..1, Ft s y =
          ∫ s in (0:ℝ)..1, inner ℝ (fderiv ℝ ζ y e) (g (y + (s * d) • e)) := by
        apply intervalIntegral.integral_congr
        intro s hs
        simp only [hFt_def, hc_eq' s hs]
      rw [hcongr, real_inner_comm]
      have := ContinuousLinearMap.intervalIntegral_comp_comm (innerSL ℝ (fderiv ℝ ζ y e))
        (hgc.intervalIntegrable (μ := volume))
      simp only [innerSL_apply_apply] at this
      exact this
    · simp [hFt_def, hDζ0 _ hy]

  have hT : ∀ s, ∫ x, F s x = ∫ y, Ft s y := by
    intro s
    rw [← integral_add_right_eq_self (fun x => F s x) ((c s * d) • e)]
    congr 1
    funext y
    simp [hF_def, hFt_def]

  calc ∫ x, inner ℝ (ζ x - ζ (x - d • e)) (g x)
      = ∫ x, d * ∫ s in (0:ℝ)..1, F s x := by
        congr 1; funext x; exact hI x
    _ = d * ∫ x, ∫ s in (0:ℝ)..1, F s x := integral_const_mul d _
    _ = d * ∫ s in (0:ℝ)..1, ∫ x, F s x := by
        rw [intervalIntegral_integral_swap hFint]
    _ = d * ∫ s in (0:ℝ)..1, ∫ y, Ft s y := by
        congr 1
        apply intervalIntegral.integral_congr
        intro s _
        exact hT s
    _ = d * ∫ y, ∫ s in (0:ℝ)..1, Ft s y := by
        rw [intervalIntegral_integral_swap hFtint]
    _ = d * ∫ x, inner ℝ (∫ t in (0 : ℝ)..1, g (x + (t * d) • e)) (fderiv ℝ ζ x e) := by
        congr 1
        congr 1
        funext y
        exact hII y

private theorem diff_quot_eulerLagrange_weak_eq : ∀ (n ℓ : ℕ) (Ψ : (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin ℓ)) → ℝ) (U V : Set (EuclideanSpace ℝ (Fin n))) (u g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin ℓ)) (e : EuclideanSpace ℝ (Fin n)) (d : ℝ), ContDiff ℝ 2 Ψ → IsOpen U → IsOpen V → ContDiffOn ℝ 1 u U → ContinuousOn g U → d ≠ 0 → (∀ x ∈ V, ∀ t ∈ Icc (0 : ℝ) 1, x + (t * d) • e ∈ U) → (∀ φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin ℓ), ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ U → ∫ x in U, fderiv ℝ Ψ (fderiv ℝ u x) (fderiv ℝ φ x) = -∫ x in U, inner ℝ (φ x) (g x)) → ∀ ζ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin ℓ), ContDiff ℝ 1 ζ → HasCompactSupport ζ → tsupport ζ ⊆ V → ∫ x in V, (∫ t in (0 : ℝ)..1, fderiv ℝ (fderiv ℝ Ψ) (fderiv ℝ u x + t • (fderiv ℝ u (x + d • e) - fderiv ℝ u x)) (d⁻¹ • (fderiv ℝ u (x + d • e) - fderiv ℝ u x)) (fderiv ℝ ζ x)) = ∫ x in V, inner ℝ (∫ t in (0 : ℝ)..1, g (x + (t * d) • e)) (fderiv ℝ ζ x e) := by
  intro n ℓ Ψ U V u g e d hΨ hU hV hu hg hd hseg hweak ζ hζ hζc hζV
  set K := tsupport ζ
  have hKc : IsCompact K := hζc
  have hKV : K ⊆ V := hζV

  have hsegK : ∀ y ∈ K, ∀ t ∈ Icc (0 : ℝ) 1, y + (t * d) • e ∈ U := fun y hy => hseg y (hKV hy)
  have hKU : K ⊆ U := fun y hy => by simpa using hsegK y hy 0 (by simp)
  have hKdU : ∀ y ∈ K, y + d • e ∈ U := fun y hy => by simpa using hsegK y hy 1 (by simp)
  have hDuAt : ∀ y ∈ U, ContinuousAt (fderiv ℝ u) y := fun y hy =>
    (hu.continuousOn_fderiv_of_isOpen hU le_rfl).continuousAt (hU.mem_nhds hy)
  have hgAt : ∀ y ∈ U, ContinuousAt g y := fun y hy => hg.continuousAt (hU.mem_nhds hy)
  have hDζ : Continuous (fderiv ℝ ζ) := hζ.continuous_fderiv one_ne_zero
  have hζcont : Continuous ζ := hζ.continuous
  have hDζ0 : ∀ y ∉ K, fderiv ℝ ζ y = 0 := fun y hy => fderiv_of_notMem_tsupport ℝ hy
  have hζ0 : ∀ y ∉ K, ζ y = 0 := fun y hy => image_eq_zero_of_notMem_tsupport hy

  have hA1 : ContDiff ℝ 1 (fderiv ℝ Ψ) := hΨ.fderiv_right (by norm_num)
  have hAc : Continuous (fderiv ℝ Ψ) := hA1.continuous
  have hAd : Differentiable ℝ (fderiv ℝ Ψ) := hA1.differentiable one_ne_zero

  have integ_of : ∀ (F : EuclideanSpace ℝ (Fin n) → ℝ) (C : Set (EuclideanSpace ℝ (Fin n))), IsCompact C → (∀ y ∉ C, F y = 0) →
      (∀ y ∈ C, ContinuousAt F y) → Integrable F := by
    intro F C hC h0 hcont
    have hFc : Continuous F := by
      rw [continuous_iff_continuousAt]
      intro y
      by_cases hy : y ∈ C
      · exact hcont y hy
      · have hev : F =ᶠ[𝓝 y] fun _ => (0 : ℝ) := by
          filter_upwards [hC.isClosed.isOpen_compl.mem_nhds hy] with z hz using h0 z hz
        exact continuousAt_const.congr hev.symm
    exact hFc.integrable_of_hasCompactSupport (HasCompactSupport.intro hC h0)

  set F1 : EuclideanSpace ℝ (Fin n) → ℝ := fun y => fderiv ℝ Ψ (fderiv ℝ u (y + d • e)) (fderiv ℝ ζ y) with hF1
  set F2 : EuclideanSpace ℝ (Fin n) → ℝ := fun y => fderiv ℝ Ψ (fderiv ℝ u y) (fderiv ℝ ζ y) with hF2
  set R2 : EuclideanSpace ℝ (Fin n) → ℝ := fun y => inner ℝ (ζ y) (g y) with hR2
  set R3 : EuclideanSpace ℝ (Fin n) → ℝ := fun x => inner ℝ (ζ (x - d • e)) (g x) with hR3
  set Kd : Set (EuclideanSpace ℝ (Fin n)) := (fun y => y + d • e) '' K
  have hKdc : IsCompact Kd := hKc.image (continuous_id.add continuous_const)
  have hmemKd : ∀ x, x - d • e ∈ K → x ∈ Kd := fun x hx => ⟨x - d • e, hx, by simp⟩
  have hKdU' : Kd ⊆ U := by rintro _ ⟨y, hy, rfl⟩; exact hKdU y hy
  have hF1i : Integrable F1 := by
    refine integ_of F1 K hKc (fun y hy => by simp [hF1, hDζ0 y hy]) (fun y hy => ?_)
    have h1 : ContinuousAt (fun y => fderiv ℝ u (y + d • e)) y :=
      (hDuAt _ (hKdU y hy)).comp_of_eq (continuous_id.add continuous_const).continuousAt rfl
    exact (hAc.continuousAt.comp h1).clm_apply hDζ.continuousAt
  have hF2i : Integrable F2 := by
    refine integ_of F2 K hKc (fun y hy => by simp [hF2, hDζ0 y hy]) (fun y hy => ?_)
    exact (hAc.continuousAt.comp (hDuAt y (hKU hy))).clm_apply hDζ.continuousAt
  have hR2i : Integrable R2 := by
    refine integ_of R2 K hKc (fun y hy => by simp [hR2, hζ0 y hy]) (fun y hy => ?_)
    exact hζcont.continuousAt.inner (hgAt y (hKU hy))
  have hR3i : Integrable R3 := by
    refine integ_of R3 Kd hKdc (fun x hx => ?_) (fun x hx => ?_)
    · have : x - d • e ∉ K := fun h => hx (hmemKd x h)
      simp [hR3, hζ0 _ this]
    · have h1 : ContinuousAt (fun x => ζ (x - d • e)) x :=
        (hζcont.comp (continuous_sub_right _)).continuousAt
      exact h1.inner (hgAt x (hKdU' hx))

  have hE2 : ∫ y, F2 y = -∫ y, R2 y := by
    have h := hweak ζ hζ hζc hKU
    have hl : ∫ x in U, fderiv ℝ Ψ (fderiv ℝ u x) (fderiv ℝ ζ x) = ∫ y, F2 y := by
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro x hx
      have : x ∉ K := fun h' => hx (hKU h')
      simp [hDζ0 x this]
    have hr : ∫ x in U, inner ℝ (ζ x) (g x) = ∫ y, R2 y := by
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro x hx
      have : x ∉ K := fun h' => hx (hKU h')
      simp [hζ0 x this]
    rw [hl, hr] at h
    exact h

  set φ1 : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin ℓ) := fun x => ζ (x - d • e) with hφ1
  have hφ1C : ContDiff ℝ 1 φ1 := hζ.comp (contDiff_id.sub contDiff_const)
  have hφ1c : HasCompactSupport φ1 :=
    hζc.comp_isClosedEmbedding (Homeomorph.subRight (d • e)).isClosedEmbedding
  have hφ1ts : tsupport φ1 ⊆ U := by
    intro x hx
    have h := (tsupport_comp_eq_preimage ζ (Homeomorph.subRight (d • e))).subset hx
    have hxK : x - d • e ∈ K := h
    simpa using hKdU _ hxK
  have hφ1D : ∀ x, fderiv ℝ φ1 x = fderiv ℝ ζ (x - d • e) := fun x => fderiv_comp_sub (d • e)
  have hE1 : ∫ y, F1 y = -∫ y, inner ℝ (ζ y) (g (y + d • e)) := by
    have h := hweak φ1 hφ1C hφ1c hφ1ts
    have hl : ∫ x in U, fderiv ℝ Ψ (fderiv ℝ u x) (fderiv ℝ φ1 x) =
        ∫ x, fderiv ℝ Ψ (fderiv ℝ u x) (fderiv ℝ ζ (x - d • e)) := by
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
      · simp only [hφ1D]
      · intro x hx
        have : x - d • e ∉ K := fun h' => hx (hKdU' (hmemKd x h'))
        simp [hφ1D, hDζ0 _ this]
    have hr : ∫ x in U, inner ℝ (φ1 x) (g x) = ∫ x, R3 x := by
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro x hx
      have : x - d • e ∉ K := fun h' => hx (hKdU' (hmemKd x h'))
      simp [hφ1, hζ0 _ this]
    have hl' : ∫ x, fderiv ℝ Ψ (fderiv ℝ u x) (fderiv ℝ ζ (x - d • e)) = ∫ y, F1 y := by
      rw [← integral_add_right_eq_self _ (d • e)]
      simp [hF1]
    have hr' : ∫ x, R3 x = ∫ y, inner ℝ (ζ y) (g (y + d • e)) := by
      rw [← integral_add_right_eq_self _ (d • e)]
      simp [hR3]
    rw [hl, hr, hl', hr'] at h
    exact h
  have hR1R3 : ∫ y, inner ℝ (ζ y) (g (y + d • e)) = ∫ x, R3 x := by
    rw [← integral_add_right_eq_self R3 (d • e)]
    simp [hR3]

  have hE3 : ∫ y, (F1 y - F2 y) = ∫ x, inner ℝ (ζ x - ζ (x - d • e)) (g x) := by
    rw [integral_sub hF1i hF2i, hE1, hE2, hR1R3]
    have : ∫ x, inner ℝ (ζ x - ζ (x - d • e)) (g x) = ∫ x, (R2 x - R3 x) := by
      congr 1; funext x; simp [hR2, hR3, inner_sub_left]
    rw [this, integral_sub hR2i hR3i]
    ring


  set I : EuclideanSpace ℝ (Fin n) → ℝ := fun x => ∫ t in (0 : ℝ)..1, fderiv ℝ (fderiv ℝ Ψ)
    (fderiv ℝ u x + t • (fderiv ℝ u (x + d • e) - fderiv ℝ u x))
    (d⁻¹ • (fderiv ℝ u (x + d • e) - fderiv ℝ u x)) (fderiv ℝ ζ x) with hI
  set J : EuclideanSpace ℝ (Fin n) → ℝ := fun x => inner ℝ (∫ t in (0 : ℝ)..1, g (x + (t * d) • e)) (fderiv ℝ ζ x e)
    with hJ
  have hFTC : ∀ y, F1 y - F2 y = d * I y := by
    intro y
    simp only [hF1, hF2, hI]
    generalize fderiv ℝ u (y + d • e) = Q
    generalize fderiv ℝ u y = P
    generalize fderiv ℝ ζ y = w
    have hderiv : ∀ t ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun t : ℝ => fderiv ℝ Ψ (P + t • (Q - P)) w)
          (fderiv ℝ (fderiv ℝ Ψ) (P + t • (Q - P)) (Q - P) w) t := by
      intro t _
      have h1 := (hAd (P + t • (Q - P))).hasFDerivAt.clm_apply
        (hasFDerivAt_const w (P + t • (Q - P)))
      have hl : HasDerivAt (fun t : ℝ => P + t • (Q - P)) (Q - P) t := by
        simpa using ((hasDerivAt_id t).smul_const (Q - P)).const_add P
      have h2 := h1.comp_hasDerivAt t hl
      simp only [add_apply, ContinuousLinearMap.comp_apply, zero_apply, map_zero, zero_add,
        ContinuousLinearMap.flip_apply] at h2
      exact h2
    have hcont : Continuous fun t : ℝ => fderiv ℝ (fderiv ℝ Ψ) (P + t • (Q - P)) (Q - P) w := by
      have hB := hA1.continuous_fderiv one_ne_zero
      fun_prop
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 1)
    rw [one_smul ℝ (Q - P), add_sub_cancel P Q, zero_smul ℝ (Q - P), add_zero P] at hftc
    rw [← hftc, ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro t _
    simp only [map_smul, smul_apply, smul_eq_mul]
    rw [← mul_assoc, mul_inv_cancel₀ hd, one_mul]

  have hIBP := shifted_weak_eulerLagrange_ibp n ℓ U g ζ e d hU hg hζ hζc hsegK
  have hmain : ∫ x, I x = ∫ x, J x := by
    have h1 : ∫ y, (F1 y - F2 y) = d * ∫ x, I x := by
      rw [← integral_const_mul]; congr 1; funext y; exact hFTC y
    have h2 : d * ∫ x, I x = d * ∫ x, J x := by rw [← h1, hE3, hIBP]
    exact mul_left_cancel₀ hd h2

  have hIV : ∫ x in V, I x = ∫ x, I x := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    have : x ∉ K := fun h' => hx (hKV h')
    simp [hI, hDζ0 x this]
  have hJV : ∫ x in V, J x = ∫ x, J x := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    have : x ∉ K := fun h' => hx (hKV h')
    simp [hJ, hDζ0 x this]
  calc _ = ∫ x in V, I x := rfl
    _ = ∫ x in V, J x := by rw [hIV, hJV, hmain]
    _ = _ := rfl

private theorem diff_quot_c1_holder_bounds : ∀ (n ℓ : ℕ) (u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin ℓ)) (U V K : Set (EuclideanSpace ℝ (Fin n))) (e : EuclideanSpace ℝ (Fin n)) (d ε H α : ℝ), IsOpen U → ContDiffOn ℝ 1 u U → K ⊆ U → d ≠ 0 → (∀ x ∈ V, ∀ t ∈ Icc (0 : ℝ) 1, x + (t * d) • e ∈ K) → (∀ x ∈ K, ‖fderiv ℝ u x‖ ≤ ε) → (∀ x ∈ K, ∀ y ∈ K, ‖fderiv ℝ u x - fderiv ℝ u y‖ ≤ H * ‖x - y‖ ^ α) → ContDiffOn ℝ 1 (fun z => d⁻¹ • (u (z + d • e) - u z)) V ∧ (∀ x ∈ V, fderiv ℝ (fun z => d⁻¹ • (u (z + d • e) - u z)) x = d⁻¹ • (fderiv ℝ u (x + d • e) - fderiv ℝ u x)) ∧ (∀ x ∈ V, ‖d⁻¹ • (u (x + d • e) - u x)‖ ≤ ε * ‖e‖) ∧ ∀ x ∈ V, ∀ y ∈ V, ‖fderiv ℝ (fun z => d⁻¹ • (u (z + d • e) - u z)) x - fderiv ℝ (fun z => d⁻¹ • (u (z + d • e) - u z)) y‖ ≤ 2 * |d|⁻¹ * H * ‖x - y‖ ^ α := by
  intro n ℓ u U V K e d ε H α hU hu hKU hd hseg hε hH
  have hx0 : ∀ x ∈ V, x ∈ K := fun x hx => by simpa using hseg x hx 0 (by simp)
  have hx1 : ∀ x ∈ V, x + d • e ∈ K := fun x hx => by simpa using hseg x hx 1 (by simp)
  have hdiff : ∀ y ∈ U, DifferentiableAt ℝ u y := fun y hy =>
    (hu.differentiableOn one_ne_zero y hy).differentiableAt (hU.mem_nhds hy)
  have hD : ∀ x ∈ V, fderiv ℝ (fun z => d⁻¹ • (u (z + d • e) - u z)) x =
      d⁻¹ • (fderiv ℝ u (x + d • e) - fderiv ℝ u x) := by
    intro x hx
    have h1 : DifferentiableAt ℝ (fun z => u (z + d • e)) x := by
      have := hdiff _ (hKU (hx1 x hx))
      exact this.comp x (differentiableAt_id.add_const _)
    have h2 := hdiff x (hKU (hx0 x hx))
    have ha : HasFDerivAt (fun z => u (z + d • e)) (fderiv ℝ u (x + d • e)) x := by
      have := (hdiff _ (hKU (hx1 x hx))).hasFDerivAt.comp x ((hasFDerivAt_id x).add_const (d • e))
      simp only [ContinuousLinearMap.comp_id] at this
      exact this
    exact ((ha.sub h2.hasFDerivAt).const_smul d⁻¹).fderiv
  refine ⟨?_, hD, ?_, ?_⟩
  · have h1 : ContDiffOn ℝ 1 (fun z => u (z + d • e)) V :=
      hu.comp (by fun_prop) (fun x hx => hKU (hx1 x hx))
    have h2 : ContDiffOn ℝ 1 u V := hu.mono (fun x hx => hKU (hx0 x hx))
    exact (h1.sub h2).const_smul d⁻¹
  · intro x hx
    have hmv : ‖u (x + d • e) - u x‖ ≤ ε * (|d| * ‖e‖) := by
      have := norm_image_sub_le_of_norm_deriv_le_segment_01' (f := fun t : ℝ => u (x + (t * d) • e))
        (f' := fun t => fderiv ℝ u (x + (t * d) • e) (d • e)) (C := ε * (|d| * ‖e‖))
        (fun t ht => by
          have hp : x + (t * d) • e ∈ U := hKU (hseg x hx t ⟨ht.1, ht.2⟩)
          have hda := (hdiff _ hp).hasFDerivAt
          have hl : HasDerivAt (fun t : ℝ => x + (t * d) • e) (d • e) t := by
            have := ((hasDerivAt_id t).mul_const d).smul_const e
            simpa using this.const_add x
          exact (hda.comp_hasDerivAt t hl).hasDerivWithinAt)
        (fun t ht => by
          have hp : x + (t * d) • e ∈ K := hseg x hx t ⟨ht.1, ht.2.le⟩
          calc ‖fderiv ℝ u (x + (t * d) • e) (d • e)‖ ≤ ‖fderiv ℝ u (x + (t * d) • e)‖ * ‖d • e‖ :=
                (fderiv ℝ u _).le_opNorm _
            _ ≤ ε * ‖d • e‖ := by gcongr; exact hε _ hp
            _ = ε * (|d| * ‖e‖) := by rw [norm_smul, Real.norm_eq_abs])
      simpa using this
    rw [norm_smul, norm_inv, Real.norm_eq_abs]
    have hd' : 0 < |d| := abs_pos.mpr hd
    calc |d|⁻¹ * ‖u (x + d • e) - u x‖ ≤ |d|⁻¹ * (ε * (|d| * ‖e‖)) := by gcongr
      _ = ε * ‖e‖ := by field_simp
  · intro x hx y hy
    rw [hD x hx, hD y hy]
    have hsm : d⁻¹ • (fderiv ℝ u (x + d • e) - fderiv ℝ u x) - d⁻¹ • (fderiv ℝ u (y + d • e) - fderiv ℝ u y)
        = d⁻¹ • ((fderiv ℝ u (x + d • e) - fderiv ℝ u x) - (fderiv ℝ u (y + d • e) - fderiv ℝ u y)) :=
      (smul_sub _ _ _).symm
    rw [hsm, norm_smul, norm_inv, Real.norm_eq_abs]
    have h1 := hH _ (hx1 x hx) _ (hx1 y hy)
    have h2 := hH _ (hx0 x hx) _ (hx0 y hy)
    have h3 : x + d • e - (y + d • e) = x - y := by abel
    rw [h3] at h1
    have : ‖fderiv ℝ u (x + d • e) - fderiv ℝ u x - (fderiv ℝ u (y + d • e) - fderiv ℝ u y)‖ ≤
        2 * H * ‖x - y‖ ^ α := by
      calc _ = ‖(fderiv ℝ u (x + d • e) - fderiv ℝ u (y + d • e)) - (fderiv ℝ u x - fderiv ℝ u y)‖ := by
            congr 1; abel
        _ ≤ ‖fderiv ℝ u (x + d • e) - fderiv ℝ u (y + d • e)‖ + ‖fderiv ℝ u x - fderiv ℝ u y‖ :=
            norm_sub_le _ _
        _ ≤ H * ‖x - y‖ ^ α + H * ‖x - y‖ ^ α := add_le_add h1 h2
        _ = 2 * H * ‖x - y‖ ^ α := by ring
    calc |d|⁻¹ * _ ≤ |d|⁻¹ * (2 * H * ‖x - y‖ ^ α) := by gcongr
      _ = 2 * |d|⁻¹ * H * ‖x - y‖ ^ α := by ring

private theorem averaged_forcing_holder_bound : ∀ (n ℓ : ℕ) (α H d : ℝ) (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin ℓ)) (S K : Set (EuclideanSpace ℝ (Fin n))) (e : EuclideanSpace ℝ (Fin n)), 0 < α → (∀ x ∈ S, ∀ t ∈ Icc (0 : ℝ) 1, x + (t * d) • e ∈ K) → (∀ x ∈ K, ∀ y ∈ K, ‖g x - g y‖ ≤ H * ‖x - y‖ ^ α) → ∃ Φ : EuclideanSpace ℝ (Fin n) → (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin ℓ)) →L[ℝ] ℝ, (∀ (x : EuclideanSpace ℝ (Fin n)) (P : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin ℓ)), Φ x P = inner ℝ (∫ t in (0 : ℝ)..1, g (x + (t * d) • e)) (P e)) ∧ ∀ x ∈ S, ∀ y ∈ S, ∀ P : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin ℓ), |Φ x P - Φ y P| ≤ H * ‖e‖ * ‖x - y‖ ^ α * ‖P‖ := by
  intro n ℓ α H d g S K e hα hseg hH

  set G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin ℓ) := fun x => ∫ t in (0 : ℝ)..1, g (x + (t * d) • e) with hG
  refine ⟨fun x => (innerSL ℝ (G x)).comp (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin ℓ)) e), ?_, ?_⟩
  · intro x P
    simp [G, innerSL_apply_apply]
  · have hgc : ContinuousOn g K := by
      intro p hp
      rw [Metric.continuousWithinAt_iff]
      intro η hη
      have hcont : Tendsto (fun r : ℝ => max H 0 * r ^ α) (𝓝[≥] 0) (𝓝 (max H 0 * 0 ^ α)) := by
        apply Tendsto.const_mul
        exact ((Real.continuousAt_rpow_const 0 α (Or.inr hα.le)).tendsto).mono_left
          nhdsWithin_le_nhds
      rw [Real.zero_rpow hα.ne', mul_zero] at hcont
      obtain ⟨δ, hδ, hδη⟩ := (Metric.tendsto_nhdsWithin_nhds.mp hcont) η hη
      refine ⟨δ, hδ, fun q hq hqp => ?_⟩
      rw [dist_eq_norm] at hqp ⊢
      have h2 : max H 0 * ‖q - p‖ ^ α < η := by
        have := hδη (x := ‖q - p‖) (by simp)
          (by simpa [Real.dist_eq, abs_of_nonneg (norm_nonneg _)] using hqp)
        rw [Real.dist_eq, sub_zero] at this
        exact lt_of_le_of_lt (le_abs_self _) this
      calc ‖g q - g p‖ ≤ H * ‖q - p‖ ^ α := hH q hq p hp
        _ ≤ max H 0 * ‖q - p‖ ^ α := by gcongr; exact le_max_left _ _
        _ < η := h2

    have hint : ∀ x ∈ S, IntervalIntegrable (fun t : ℝ => g (x + (t * d) • e)) volume 0 1 := by
      intro x hx
      apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le zero_le_one]
      exact hgc.comp (by fun_prop) (fun t ht => hseg x hx t ht)
    intro x hx y hy P

    have hGd : ‖G x - G y‖ ≤ H * ‖x - y‖ ^ α := by
      simp only [G]
      rw [← intervalIntegral.integral_sub (hint x hx) (hint y hy)]
      have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 1)
        (C := H * ‖x - y‖ ^ α) (f := fun t => g (x + (t * d) • e) - g (y + (t * d) • e)) (by
          intro t ht
          rw [uIoc_of_le zero_le_one] at ht
          have h := hH _ (hseg x hx t ⟨ht.1.le, ht.2⟩) _ (hseg y hy t ⟨ht.1.le, ht.2⟩)
          simpa using h)
      simpa using this

    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
      innerSL_apply_apply]
    rw [← inner_sub_left]
    calc |inner ℝ (G x - G y) (P e)| ≤ ‖G x - G y‖ * ‖P e‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖G x - G y‖ * (‖P‖ * ‖e‖) := by gcongr; exact P.le_opNorm e
      _ ≤ (H * ‖x - y‖ ^ α) * (‖P‖ * ‖e‖) := by gcongr
      _ = H * ‖e‖ * ‖x - y‖ ^ α * ‖P‖ := by ring

private theorem isLocallyHolderC1_of_ball_holder : ∀ (n ℓ : ℕ) (α : ℝ) (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin ℓ)) (U : Set (EuclideanSpace ℝ (Fin n))), 0 < α → IsOpen U → (∀ x ∈ U, ∃ r : ℝ, 0 < r ∧ ContDiffOn ℝ 1 f (ball x r) ∧ ∃ C : ℝ, ∀ y ∈ ball x r, ∀ z ∈ ball x r, ‖fderiv ℝ f y - fderiv ℝ f z‖ ≤ C * ‖y - z‖ ^ α) → isLocallyHolderCkAlpha 1 α f U := by
  intro n ℓ α f U hα hU hloc

  have hC1 : ContDiffOn ℝ 1 f U := by
    refine contDiffOn_of_locally_contDiffOn fun x hx => ?_
    obtain ⟨r, hr, hf, -⟩ := hloc x hx
    exact ⟨ball x r, isOpen_ball, mem_ball_self hr, hf.mono inter_subset_right⟩
  refine ⟨by simpa using hC1, fun K hK hKU => ?_⟩

  have hconv : ∀ x y : EuclideanSpace ℝ (Fin n),
      ‖iteratedFDeriv ℝ 1 f x - iteratedFDeriv ℝ 1 f y‖ = ‖fderiv ℝ f x - fderiv ℝ f y‖ := by
    intro x y
    have hc : ∀ z, iteratedFDeriv ℝ 1 f z =
        (continuousMultilinearCurryFin1 ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin ℓ))).symm (fderiv ℝ f z) := by
      intro z
      ext m
      simp
    rw [hc, hc, ← LinearIsometryEquiv.map_sub, LinearIsometryEquiv.norm_map]
  simp_rw [hconv]

  obtain ⟨B, hB⟩ :=
    hK.exists_bound_of_continuousOn ((hC1.continuousOn_fderiv_of_isOpen hU le_rfl).mono hKU)
  have hB0 : 0 ≤ max B 0 := le_max_right _ _

  choose! r hr _hfr C hC using hloc
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover (fun i : K => ball (i : EuclideanSpace ℝ (Fin n)) (r i))
    (fun _ => isOpen_ball) fun x hx => mem_iUnion.mpr ⟨⟨x, hx⟩, mem_ball_self (hr x (hKU hx))⟩
  obtain ⟨δ, hδ, hleb⟩ := lebesgue_number_lemma_of_metric hK
    (c := fun i : t => ball ((i : K) : EuclideanSpace ℝ (Fin n)) (r (i : K))) (fun _ => isOpen_ball) fun x hx => by
      obtain ⟨i, hi, hx'⟩ := mem_iUnion₂.mp (ht hx)
      exact mem_iUnion.mpr ⟨⟨i, hi⟩, hx'⟩

  have hCs : ∀ i ∈ t, C i ≤ ∑ j ∈ t, |C j| := fun i hi =>
    (le_abs_self _).trans (Finset.single_le_sum (f := fun j : K => |C j|) (fun j _ => abs_nonneg _) hi)
  have hδα : 0 < δ ^ α := Real.rpow_pos_of_pos hδ α
  have hD0 : 0 ≤ 2 * max B 0 / δ ^ α := div_nonneg (mul_nonneg zero_le_two hB0) hδα.le
  refine ⟨∑ j ∈ t, |C j| + 2 * max B 0 / δ ^ α, fun y hy z hz => ?_⟩
  have hpow : 0 ≤ ‖y - z‖ ^ α := Real.rpow_nonneg (norm_nonneg _) α
  by_cases hyz : ‖y - z‖ < δ
  · obtain ⟨⟨i, hi⟩, hsub⟩ := hleb y hy
    have hyb : y ∈ ball (i : EuclideanSpace ℝ (Fin n)) (r i) := hsub (mem_ball_self hδ)
    have hzb : z ∈ ball (i : EuclideanSpace ℝ (Fin n)) (r i) :=
      hsub (by rwa [mem_ball, dist_eq_norm, norm_sub_rev])
    calc ‖fderiv ℝ f y - fderiv ℝ f z‖ ≤ C i * ‖y - z‖ ^ α := hC i (hKU i.2) y hyb z hzb
      _ ≤ (∑ j ∈ t, |C j| + 2 * max B 0 / δ ^ α) * ‖y - z‖ ^ α :=
        mul_le_mul_of_nonneg_right (by linarith [hCs i hi]) hpow
  · have hδyz : δ ^ α ≤ ‖y - z‖ ^ α := Real.rpow_le_rpow hδ.le (not_lt.mp hyz) hα.le
    calc ‖fderiv ℝ f y - fderiv ℝ f z‖ ≤ ‖fderiv ℝ f y‖ + ‖fderiv ℝ f z‖ := norm_sub_le _ _
      _ ≤ max B 0 + max B 0 :=
        add_le_add ((hB y hy).trans (le_max_left _ _)) ((hB z hz).trans (le_max_left _ _))
      _ = 2 * max B 0 / δ ^ α * δ ^ α := by rw [div_mul_cancel₀ _ hδα.ne']; ring
      _ ≤ 2 * max B 0 / δ ^ α * ‖y - z‖ ^ α := mul_le_mul_of_nonneg_left hδyz hD0
      _ ≤ (∑ j ∈ t, |C j| + 2 * max B 0 / δ ^ α) * ‖y - z‖ ^ α :=
        mul_le_mul_of_nonneg_right
          (le_add_of_nonneg_left (Finset.sum_nonneg fun j _ => abs_nonneg (C j))) hpow

private theorem diff_quot_tendstoUniformlyOn_dirDeriv : ∀ (n ℓ : ℕ) (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin ℓ)) (U K : Set (EuclideanSpace ℝ (Fin n))) (e : EuclideanSpace ℝ (Fin n)), IsOpen U → ContDiffOn ℝ 1 f U → IsCompact K → K ⊆ U → TendstoUniformlyOn (fun (d : ℝ) (x : EuclideanSpace ℝ (Fin n)) => d⁻¹ • (f (x + d • e) - f x)) (fun x => fderiv ℝ f x e) (𝓝[≠] 0) K := by
  intro n ℓ f U K e hU hf hK hKU

  obtain ⟨ε, hε, hεU⟩ := hK.exists_cthickening_subset_open hU hKU
  have hK' : IsCompact (cthickening ε K) := hK.cthickening

  have hcont : ContinuousOn (fderiv ℝ f) U := hf.continuousOn_fderiv_of_isOpen hU le_rfl
  have huc : UniformContinuousOn (fderiv ℝ f) (cthickening ε K) :=
    hK'.uniformContinuousOn_of_continuous (hcont.mono hεU)
  have hdiff : ∀ z ∈ U, DifferentiableAt ℝ f z := fun z hz =>
    (hf.differentiableOn one_ne_zero z hz).differentiableAt (hU.mem_nhds hz)

  rw [Metric.tendstoUniformlyOn_iff]
  intro η hη
  rw [Metric.uniformContinuousOn_iff] at huc
  have he1 : 0 < ‖e‖ + 1 := by positivity
  obtain ⟨θ, hθ, hθK⟩ := huc (η / (‖e‖ + 1)) (div_pos hη he1)
  have hpos : 0 < min ε θ / (‖e‖ + 1) := div_pos (lt_min hε hθ) he1
  have hev : ∀ᶠ d in 𝓝[≠] (0 : ℝ), |d| < min ε θ / (‖e‖ + 1) := by
    apply nhdsWithin_le_nhds
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hpos] with d hd
    simpa [Real.dist_eq] using hd
  filter_upwards [hev, self_mem_nhdsWithin] with d hd hd0
  have hd0' : d ≠ 0 := hd0
  intro x hx

  have hde : ‖d • e‖ < min ε θ := by
    rw [norm_smul, Real.norm_eq_abs]
    calc |d| * ‖e‖ ≤ |d| * (‖e‖ + 1) := by gcongr; linarith
      _ < min ε θ / (‖e‖ + 1) * (‖e‖ + 1) := by gcongr
      _ = min ε θ := div_mul_cancel₀ _ he1.ne'
  have hball : closedBall x ‖d • e‖ ⊆ cthickening ε K :=
    (closedBall_subset_closedBall (hde.le.trans (min_le_left _ _))).trans
      (closedBall_subset_cthickening hx ε)
  have hxde : x + d • e ∈ closedBall x ‖d • e‖ := by
    rw [mem_closedBall, dist_eq_norm]; simp
  have hseg : segment ℝ x (x + d • e) ⊆ closedBall x ‖d • e‖ :=
    (convex_closedBall x _).segment_subset (mem_closedBall_self (norm_nonneg _)) hxde
  have hxK' : x ∈ cthickening ε K := self_subset_cthickening K hx

  have hmvt : ‖f (x + d • e) - f x - fderiv ℝ f x ((x + d • e) - x)‖ ≤
      η / (‖e‖ + 1) * ‖(x + d • e) - x‖ := by
    refine (convex_segment x (x + d • e)).norm_image_sub_le_of_norm_fderiv_le'
      (fun w hw => hdiff w (hεU (hball (hseg hw)))) (fun w hw => ?_) (left_mem_segment ℝ _ _)
      (right_mem_segment ℝ _ _)
    have hw := hseg hw
    have hwx : dist w x < θ := by
      rw [mem_closedBall] at hw
      exact hw.trans_lt (hde.trans_le (min_le_right _ _))
    have := hθK w (hball hw) x hxK' hwx
    rw [dist_eq_norm] at this
    exact this.le
  have hsub : (x + d • e) - x = d • e := by abel
  rw [hsub] at hmvt

  rw [dist_eq_norm]
  have hrw : fderiv ℝ f x e - d⁻¹ • (f (x + d • e) - f x) =
      -(d⁻¹ • (f (x + d • e) - f x - fderiv ℝ f x (d • e))) := by
    rw [map_smul, smul_sub d⁻¹ (f (x + d • e) - f x) (d • fderiv ℝ f x e), smul_smul,
      inv_mul_cancel₀ hd0', one_smul]; abel
  rw [hrw, norm_neg, norm_smul, norm_inv, Real.norm_eq_abs]
  calc |d|⁻¹ * ‖f (x + d • e) - f x - fderiv ℝ f x (d • e)‖
      ≤ |d|⁻¹ * (η / (‖e‖ + 1) * ‖d • e‖) := by gcongr
    _ = η * (‖e‖ / (‖e‖ + 1)) := by
      rw [norm_smul, Real.norm_eq_abs]; field_simp
    _ < η * 1 := by
      gcongr
      rw [div_lt_one he1]; linarith
    _ = η := mul_one η

private theorem fderiv_sub_dirDeriv_le_of_diff_quot_holder : ∀ (n ℓ : ℕ) (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin ℓ)) (x : EuclideanSpace ℝ (Fin n)) (r t α L S : ℝ), 0 < t → t ≤ r → 0 < α → 0 ≤ L → (∀ y ∈ closedBall x (2 * r), DifferentiableAt ℝ h y) → (∀ y ∈ closedBall x (2 * r), ∀ y' ∈ closedBall x (2 * r), ‖fderiv ℝ h y - fderiv ℝ h y'‖ ≤ L * ‖y - y'‖ ^ α) → (∀ y ∈ closedBall x (2 * r), ‖h y‖ ≤ S) → ∀ y ∈ closedBall x r, ‖fderiv ℝ h y‖ ≤ 2 * S / t + L * t ^ α := by
  intro n ℓ h x r t α L S ht htr hα hL hdiff hhol hS y hy

  have hr : 0 < r := ht.trans_le htr
  have hxB : x ∈ closedBall x (2 * r) := mem_closedBall_self (by linarith)
  have hS0 : 0 ≤ S := (norm_nonneg _).trans (hS x hxB)
  have hyB : y ∈ closedBall x (2 * r) := closedBall_subset_closedBall (by linarith) hy
  have hbound0 : 0 ≤ 2 * S / t + L * t ^ α := by positivity
  refine ContinuousLinearMap.opNorm_le_bound _ hbound0 (fun v => ?_)
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  have hvpos : 0 < ‖v‖ := norm_pos_iff.2 hv

  set c : ℝ := t / ‖v‖ with hc
  have hcpos : 0 < c := div_pos ht hvpos
  set u : EuclideanSpace ℝ (Fin n) := c • v with hu
  have hunorm : ‖u‖ = t := by
    rw [hu, norm_smul, Real.norm_eq_abs, abs_of_pos hcpos, hc, div_mul_cancel₀ _ hvpos.ne']
  set z := y + u with hz
  have hzy : z - y = u := by rw [hz]; abel
  have hzB : z ∈ closedBall x (2 * r) := by
    rw [mem_closedBall] at hy ⊢
    calc dist z x = ‖(y - x) + u‖ := by rw [dist_eq_norm]; congr 1; rw [hz]; abel
      _ ≤ ‖y - x‖ + ‖u‖ := norm_add_le _ _
      _ ≤ r + t := by rw [← dist_eq_norm, hunorm]; linarith
      _ ≤ 2 * r := by linarith
  have hseg : segment ℝ y z ⊆ closedBall x (2 * r) :=
    (convex_closedBall x (2 * r)).segment_subset hyB hzB
  have hseg' : segment ℝ y z ⊆ closedBall y t := by
    refine (convex_closedBall y t).segment_subset (mem_closedBall_self ht.le) ?_
    rw [mem_closedBall, dist_eq_norm, hzy, hunorm]

  have hmvt : ‖h z - h y - fderiv ℝ h y (z - y)‖ ≤ (L * t ^ α) * ‖z - y‖ := by
    refine (convex_segment y z).norm_image_sub_le_of_norm_fderiv_le'
      (fun w hw => hdiff w (hseg hw)) (fun w hw => ?_) (left_mem_segment ℝ y z)
      (right_mem_segment ℝ y z)
    have hwy : ‖w - y‖ ≤ t := by
      have := hseg' hw
      rwa [mem_closedBall, dist_eq_norm] at this
    calc ‖fderiv ℝ h w - fderiv ℝ h y‖ ≤ L * ‖w - y‖ ^ α := hhol w (hseg hw) y hyB
      _ ≤ L * t ^ α := by
        gcongr
  rw [hzy, hunorm] at hmvt

  have hhzy : ‖h z - h y‖ ≤ 2 * S := by
    calc ‖h z - h y‖ ≤ ‖h z‖ + ‖h y‖ := norm_sub_le _ _
      _ ≤ S + S := add_le_add (hS z hzB) (hS y hyB)
      _ = 2 * S := by ring
  have hfu : ‖fderiv ℝ h y u‖ ≤ L * t ^ α * t + 2 * S := by
    have : fderiv ℝ h y u = (h z - h y) - (h z - h y - fderiv ℝ h y u) := by abel
    rw [this]
    calc ‖(h z - h y) - (h z - h y - fderiv ℝ h y u)‖
        ≤ ‖h z - h y‖ + ‖h z - h y - fderiv ℝ h y u‖ := norm_sub_le _ _
      _ ≤ 2 * S + L * t ^ α * t := add_le_add hhzy hmvt
      _ = L * t ^ α * t + 2 * S := by ring

  have hfu' : ‖fderiv ℝ h y u‖ = c * ‖fderiv ℝ h y v‖ := by
    rw [hu, map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos hcpos]
  rw [hfu'] at hfu
  have key : ‖fderiv ℝ h y v‖ ≤ (L * t ^ α * t + 2 * S) / c := by
    rw [le_div_iff₀ hcpos]; linarith
  calc ‖fderiv ℝ h y v‖ ≤ (L * t ^ α * t + 2 * S) / c := key
    _ = (2 * S / t + L * t ^ α) * ‖v‖ := by
      rw [hc]; field_simp; ring

private theorem contDiffOn_one_holder_of_tendstoUniformlyOn : ∀ (n ℓ : ℕ) (ι : Type) (l : Filter ι), l.NeBot → ∀ (F : ι → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin ℓ)) (G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin ℓ)) (x₀ : EuclideanSpace ℝ (Fin n)) (ρ α M : ℝ), 0 < α → (∀ᶠ i in l, ∀ x ∈ ball x₀ ρ, DifferentiableAt ℝ (F i) x) → (∀ᶠ i in l, ∀ x ∈ ball x₀ ρ, ‖fderiv ℝ (F i) x‖ ≤ M) → (∀ᶠ i in l, ∀ x ∈ ball x₀ ρ, ∀ y ∈ ball x₀ ρ, ‖fderiv ℝ (F i) x - fderiv ℝ (F i) y‖ ≤ M * ‖x - y‖ ^ α) → (∀ K : Set (EuclideanSpace ℝ (Fin n)), IsCompact K → K ⊆ ball x₀ ρ → TendstoUniformlyOn F G l K) → ContDiffOn ℝ 1 G (ball x₀ ρ) ∧ (∀ x ∈ ball x₀ ρ, ‖fderiv ℝ G x‖ ≤ M) ∧ ∀ x ∈ ball x₀ ρ, ∀ y ∈ ball x₀ ρ, ‖fderiv ℝ G x - fderiv ℝ G y‖ ≤ M * ‖x - y‖ ^ α := by
  intro n ℓ ι l hl F G x₀ ρ α M hα hD hB hH hU
  have := hl

  have hE := hD.and (hB.and hH)

  set V : EuclideanSpace ℝ (Fin n) → (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin ℓ)) := fun y => limUnder l (fun i => fderiv ℝ (F i) y)

  have hrad : ∀ x ∈ ball x₀ ρ, ∃ r > 0, closedBall x (2 * r) ⊆ ball x₀ ρ := by
    intro x hx
    rw [mem_ball] at hx
    refine ⟨(ρ - dist x x₀) / 4, by linarith, fun z hz => ?_⟩
    rw [mem_closedBall] at hz
    rw [mem_ball]
    calc dist z x₀ ≤ dist z x + dist x x₀ := dist_triangle _ _ _
      _ < ρ := by linarith
  have hM : ∀ x ∈ ball x₀ ρ, 0 ≤ M := by
    intro x hx
    obtain ⟨i, hi⟩ := hB.exists
    exact (norm_nonneg _).trans (hi x hx)

  have hconv : ∀ x ∈ ball x₀ ρ, ∀ r > 0, closedBall x (2 * r) ⊆ ball x₀ ρ →
      TendstoUniformlyOn (fun i => fderiv ℝ (F i)) V l (closedBall x r) := by
    intro x hx r hr hsub
    have hM0 := hM x hx
    have hUC : UniformCauchySeqOn (fun i => fderiv ℝ (F i)) l (closedBall x r) := by
      intro u hu
      obtain ⟨η, hη, hηu⟩ := Metric.mem_uniformity_dist.1 hu

      have ht_ev : ∀ᶠ t in 𝓝[>] (0 : ℝ), 2 * M * t ^ α < η / 2 := by
        have hc : Tendsto (fun t : ℝ => 2 * M * t ^ α) (𝓝 0) (𝓝 (2 * M * (0 : ℝ) ^ α)) :=
          ((continuousAt_id.rpow_const (Or.inr hα.le)).tendsto).const_mul _
        rw [Real.zero_rpow hα.ne', mul_zero] at hc
        exact nhdsWithin_le_nhds (hc.eventually (gt_mem_nhds (by linarith)))
      have hIoc : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Ioc 0 r := Ioc_mem_nhdsGT hr
      obtain ⟨t, ht1, ht2⟩ := (ht_ev.and hIoc).exists
      have htpos : 0 < t := ht2.1
      have htr : t ≤ r := ht2.2

      have hTU := hU (closedBall x (2 * r)) (isCompact_closedBall x _) hsub
      rw [Metric.tendstoUniformlyOn_iff] at hTU
      have hP := hE.and (hTU (η * t / 8) (by positivity))
      filter_upwards [hP.prod_mk hP] with ij hij y hy
      obtain ⟨⟨hDi, hBi, hHi⟩, hGi⟩ := hij.1
      obtain ⟨⟨hDj, hBj, hHj⟩, hGj⟩ := hij.2
      apply hηu
      rw [dist_eq_norm]
      have hyB : y ∈ closedBall x (2 * r) := closedBall_subset_closedBall (by linarith) hy

      set h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin ℓ) := fun z => F ij.1 z - F ij.2 z
      have hdh : ∀ z ∈ closedBall x (2 * r), DifferentiableAt ℝ h z := fun z hz =>
        (hDi z (hsub hz)).sub (hDj z (hsub hz))
      have hfd : ∀ z ∈ closedBall x (2 * r),
          fderiv ℝ h z = fderiv ℝ (F ij.1) z - fderiv ℝ (F ij.2) z := fun z hz =>
        fderiv_sub (hDi z (hsub hz)) (hDj z (hsub hz))

      have hbd := fderiv_sub_dirDeriv_le_of_diff_quot_holder n ℓ h x r t α (2 * M)
        (η * t / 4) htpos htr hα (by linarith) hdh
        (fun z hz z' hz' => by
          rw [hfd z hz, hfd z' hz']
          calc ‖fderiv ℝ (F ij.1) z - fderiv ℝ (F ij.2) z -
                (fderiv ℝ (F ij.1) z' - fderiv ℝ (F ij.2) z')‖
              = ‖(fderiv ℝ (F ij.1) z - fderiv ℝ (F ij.1) z') -
                  (fderiv ℝ (F ij.2) z - fderiv ℝ (F ij.2) z')‖ := by congr 1; abel
            _ ≤ ‖fderiv ℝ (F ij.1) z - fderiv ℝ (F ij.1) z'‖ +
                  ‖fderiv ℝ (F ij.2) z - fderiv ℝ (F ij.2) z'‖ := norm_sub_le _ _
            _ ≤ M * ‖z - z'‖ ^ α + M * ‖z - z'‖ ^ α :=
                add_le_add (hHi z (hsub hz) z' (hsub hz')) (hHj z (hsub hz) z' (hsub hz'))
            _ = 2 * M * ‖z - z'‖ ^ α := by ring)
        (fun z hz => by
          have h1 := hGi z hz
          have h2 := hGj z hz
          rw [dist_eq_norm] at h1 h2
          calc ‖h z‖ = ‖(G z - F ij.2 z) - (G z - F ij.1 z)‖ := by
                change ‖F ij.1 z - F ij.2 z‖ = _; congr 1; abel
            _ ≤ ‖G z - F ij.2 z‖ + ‖G z - F ij.1 z‖ := norm_sub_le _ _
            _ ≤ η * t / 4 := by linarith)
        y hy
      rw [hfd y hyB] at hbd
      calc ‖fderiv ℝ (F ij.1) y - fderiv ℝ (F ij.2) y‖
          ≤ 2 * (η * t / 4) / t + 2 * M * t ^ α := hbd
        _ = η / 2 + 2 * M * t ^ α := by field_simp; ring
        _ < η := by linarith

    refine hUC.tendstoUniformlyOn_of_tendsto (fun y hy => ?_)
    obtain ⟨L, hL⟩ := cauchy_map_iff_exists_tendsto.1 (hUC.cauchy_map hy)
    exact tendsto_nhds_limUnder ⟨L, hL⟩
  have hpt : ∀ y ∈ ball x₀ ρ, Tendsto (fun i => fderiv ℝ (F i) y) l (𝓝 (V y)) := by
    intro y hy
    obtain ⟨r, hr, hsub⟩ := hrad y hy
    exact (hconv y hy r hr hsub).tendsto_at (mem_closedBall_self hr.le)

  have hG : ∀ x ∈ ball x₀ ρ, HasFDerivAt G (V x) x := by
    intro x hx
    obtain ⟨r, hr, hsub⟩ := hrad x hx
    refine hasFDerivAt_of_tendstoUniformlyOnFilter (l := l) (f := F)
      (f' := fun i => fderiv ℝ (F i)) ?_ ?_ ?_
    · exact (tendstoUniformlyOn_iff_tendstoUniformlyOnFilter.1 (hconv x hx r hr hsub)).mono_right
        (le_principal_iff.2 (closedBall_mem_nhds x hr))
    · filter_upwards [hD.prod_mk (isOpen_ball.mem_nhds hx)] with p hp
      exact (hp.1 p.2 hp.2).hasFDerivAt
    · filter_upwards [isOpen_ball.mem_nhds hx] with y hy
      exact (hU {y} isCompact_singleton (singleton_subset_iff.2 hy)).tendsto_at rfl
  have hfG : ∀ x ∈ ball x₀ ρ, fderiv ℝ G x = V x := fun x hx => (hG x hx).fderiv

  have hVb : ∀ x ∈ ball x₀ ρ, ‖V x‖ ≤ M := fun x hx =>
    le_of_tendsto (hpt x hx).norm (hB.mono fun i hi => hi x hx)
  have hVh : ∀ x ∈ ball x₀ ρ, ∀ y ∈ ball x₀ ρ, ‖V x - V y‖ ≤ M * ‖x - y‖ ^ α := fun x hx y hy =>
    le_of_tendsto ((hpt x hx).sub (hpt y hy)).norm (hH.mono fun i hi => hi x hx y hy)
  have hVc : ContinuousOn V (ball x₀ ρ) := by
    intro y hy
    rw [ContinuousWithinAt, tendsto_iff_norm_sub_tendsto_zero]
    have hlim : Tendsto (fun z => M * ‖z - y‖ ^ α) (𝓝 y) (𝓝 (M * ‖y - y‖ ^ α)) :=
      (((continuous_id.sub continuous_const).norm.continuousAt).rpow_const
        (Or.inr hα.le)).tendsto.const_mul M
    rw [sub_self, norm_zero, Real.zero_rpow hα.ne', mul_zero] at hlim
    refine squeeze_zero' (Eventually.of_forall fun z => norm_nonneg _) ?_
      (hlim.mono_left nhdsWithin_le_nhds)
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact hVh z hz y hy

  refine ⟨?_, fun x hx => by rw [hfG x hx]; exact hVb x hx, fun x hx y hy => by
    rw [hfG x hx, hfG y hy]; exact hVh x hx y hy⟩
  rw [show (1 : WithTop ℕ∞) = 0 + 1 by simp, contDiffOn_succ_iff_fderiv_of_isOpen isOpen_ball]
  refine ⟨fun x hx => (hG x hx).differentiableAt.differentiableWithinAt, by simp, ?_⟩
  rw [contDiffOn_zero]
  exact hVc.congr hfG

theorem contDiff_one_holder_fderiv_of_diff_quot_bound : ∀ (n ℓ : ℕ) (α : ℝ) (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin ℓ)) (x₀ e : EuclideanSpace ℝ (Fin n)) (ρ δ M : ℝ), 0 < α → α ≤ 1 → 0 < δ → ContDiffOn ℝ 1 f (ball x₀ (ρ + δ * ‖e‖)) → (∀ d : ℝ, d ≠ 0 → |d| < δ → ∀ x ∈ ball x₀ ρ, ‖d⁻¹ • (fderiv ℝ f (x + d • e) - fderiv ℝ f x)‖ ≤ M) → (∀ d : ℝ, d ≠ 0 → |d| < δ → ∀ x ∈ ball x₀ ρ, ∀ y ∈ ball x₀ ρ, ‖d⁻¹ • (fderiv ℝ f (x + d • e) - fderiv ℝ f x) - d⁻¹ • (fderiv ℝ f (y + d • e) - fderiv ℝ f y)‖ ≤ M * ‖x - y‖ ^ α) → ContDiffOn ℝ 1 (fun x => fderiv ℝ f x e) (ball x₀ ρ) ∧ (∀ x ∈ ball x₀ ρ, ‖fderiv ℝ (fun z => fderiv ℝ f z e) x‖ ≤ M) ∧ ∀ x ∈ ball x₀ ρ, ∀ y ∈ ball x₀ ρ, ‖fderiv ℝ (fun z => fderiv ℝ f z e) x - fderiv ℝ (fun z => fderiv ℝ f z e) y‖ ≤ M * ‖x - y‖ ^ α := by
  intro n ℓ α f x₀ e ρ δ M hα _hα1 hδ hf hbd hhol

  have hB'open : IsOpen (ball x₀ (ρ + δ * ‖e‖)) := isOpen_ball
  have hBB' : ball x₀ ρ ⊆ ball x₀ (ρ + δ * ‖e‖) :=
    ball_subset_ball (le_add_of_nonneg_right (mul_nonneg hδ.le (norm_nonneg e)))
  have hdiff : ∀ z ∈ ball x₀ (ρ + δ * ‖e‖), DifferentiableAt ℝ f z := fun z hz =>
    (hf.differentiableOn one_ne_zero z hz).differentiableAt (hB'open.mem_nhds hz)

  have hshift : ∀ d : ℝ, |d| < δ → ∀ x ∈ ball x₀ ρ, x + d • e ∈ ball x₀ (ρ + δ * ‖e‖) := by
    intro d hd x hx
    rw [mem_ball] at hx ⊢
    have h1 : dist (x + d • e) x₀ ≤ dist x x₀ + ‖d • e‖ := by
      rw [dist_eq_norm, dist_eq_norm]
      calc ‖x + d • e - x₀‖ = ‖(x - x₀) + d • e‖ := by congr 1; abel
        _ ≤ ‖x - x₀‖ + ‖d • e‖ := norm_add_le _ _
    have h2 : ‖d • e‖ ≤ δ * ‖e‖ := by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right hd.le (norm_nonneg e)
    linarith

  have hFderiv : ∀ d : ℝ, |d| < δ → ∀ x ∈ ball x₀ ρ,
      HasFDerivAt (fun y => d⁻¹ • (f (y + d • e) - f y))
        (d⁻¹ • (fderiv ℝ f (x + d • e) - fderiv ℝ f x)) x := by
    intro d hd x hx
    have h1 : HasFDerivAt (fun y => f (y + d • e)) (fderiv ℝ f (x + d • e)) x :=
      (hasFDerivAt_comp_add_right (d • e)).2 (hdiff _ (hshift d hd x hx)).hasFDerivAt
    have h2 : HasFDerivAt f (fderiv ℝ f x) x := (hdiff x (hBB' hx)).hasFDerivAt
    exact (h1.sub h2).const_smul d⁻¹

  have hev : ∀ᶠ d in 𝓝[≠] (0 : ℝ), d ≠ 0 ∧ |d| < δ := by
    have h1 : ∀ᶠ d in 𝓝[≠] (0 : ℝ), d ≠ 0 := self_mem_nhdsWithin
    have h2 : ∀ᶠ d in 𝓝[≠] (0 : ℝ), |d| < δ := by
      have : ∀ᶠ d in 𝓝 (0 : ℝ), |d| < δ := by
        filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ] with d hd
        simpa [Real.dist_eq] using hd
      exact nhdsWithin_le_nhds this
    exact h1.and h2


  exact contDiffOn_one_holder_of_tendstoUniformlyOn n ℓ ℝ (𝓝[≠] (0 : ℝ)) inferInstance
    (fun d y => d⁻¹ • (f (y + d • e) - f y)) (fun x => fderiv ℝ f x e) x₀ ρ α M hα
    (hev.mono fun d hd x hx => (hFderiv d hd.2 x hx).differentiableAt)
    (hev.mono fun d hd x hx => by
      rw [(hFderiv d hd.2 x hx).fderiv]; exact hbd d hd.1 hd.2 x hx)
    (hev.mono fun d hd x hx y hy => by
      rw [(hFderiv d hd.2 x hx).fderiv, (hFderiv d hd.2 y hy).fderiv]
      exact hhol d hd.1 hd.2 x hx y hy)
    (fun K hK hKB => diff_quot_tendstoUniformlyOn_dirDeriv n ℓ f _ K e hB'open hf
      hK (hKB.trans hBB'))

private theorem norm_iteratedFDeriv_clm_sub_column_bounds : ∀ (n : ℕ) (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (m : ℕ) (g : EuclideanSpace ℝ (Fin n) → (EuclideanSpace ℝ (Fin n) →L[ℝ] E)) (U : Set (EuclideanSpace ℝ (Fin n))), IsOpen U → ContDiffOn ℝ m g U → ∀ x ∈ U, ∀ y ∈ U, (∀ k : Fin n, ‖iteratedFDeriv ℝ m (fun z => g z (EuclideanSpace.single k (1 : ℝ))) x - iteratedFDeriv ℝ m (fun z => g z (EuclideanSpace.single k (1 : ℝ))) y‖ ≤ ‖iteratedFDeriv ℝ m g x - iteratedFDeriv ℝ m g y‖) ∧ ‖iteratedFDeriv ℝ m g x - iteratedFDeriv ℝ m g y‖ ≤ ∑ k : Fin n, ‖iteratedFDeriv ℝ m (fun z => g z (EuclideanSpace.single k (1 : ℝ))) x - iteratedFDeriv ℝ m (fun z => g z (EuclideanSpace.single k (1 : ℝ))) y‖ := by
  intro n E _ _ m g U hU hg x hx y hy

  let ev : Fin n → (EuclideanSpace ℝ (Fin n) →L[ℝ] E) →L[ℝ] E := fun k =>
    ContinuousLinearMap.apply ℝ E (EuclideanSpace.single k (1 : ℝ))
  have hev : ∀ k, ‖ev k‖ ≤ 1 := fun k =>
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun T => by
      simpa [ev] using T.le_opNorm (EuclideanSpace.single k (1 : ℝ))

  let ι : Fin n → E →L[ℝ] (EuclideanSpace ℝ (Fin n) →L[ℝ] E) := fun k =>
    ContinuousLinearMap.smulRightL ℝ (EuclideanSpace ℝ (Fin n)) E (EuclideanSpace.proj k)
  have hι : ∀ k, ‖ι k‖ ≤ 1 := fun k =>
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w => by
      have hproj : ‖(EuclideanSpace.proj k : StrongDual ℝ (EuclideanSpace ℝ (Fin n)))‖ ≤ 1 :=
        ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun h => by
          simpa using PiLp.norm_apply_le h k
      change ‖(EuclideanSpace.proj k : StrongDual ℝ (EuclideanSpace ℝ (Fin n))).smulRight w‖ ≤ 1 * ‖w‖
      rw [ContinuousLinearMap.norm_smulRight_apply]
      exact mul_le_mul_of_nonneg_right hproj (norm_nonneg w)

  have hcomp : ∀ {F G : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G]
      [NormedSpace ℝ G] (L : F →L[ℝ] G), ‖L‖ ≤ 1 →
      ∀ A B : ContinuousMultilinearMap ℝ (fun _ : Fin m => EuclideanSpace ℝ (Fin n)) F,
        ‖L.compContinuousMultilinearMap A - L.compContinuousMultilinearMap B‖ ≤ ‖A - B‖ := by
    intro F G _ _ _ _ L hL A B
    have : L.compContinuousMultilinearMap A - L.compContinuousMultilinearMap B =
        L.compContinuousMultilinearMap (A - B) := by
      ext v
      simp
    rw [this]
    exact (L.norm_compContinuousMultilinearMap_le _).trans
      (mul_le_of_le_one_left (norm_nonneg _) hL)

  have hgat : ∀ z ∈ U, ContDiffAt ℝ m g z := fun z hz => hg.contDiffAt (hU.mem_nhds hz)
  have hcolat : ∀ k, ∀ z ∈ U,
      ContDiffAt ℝ m (fun z => g z (EuclideanSpace.single k (1 : ℝ))) z := fun k z hz =>
    (hgat z hz).continuousLinearMap_comp (ev k)

  have hcol : ∀ k, ∀ z ∈ U,
      iteratedFDeriv ℝ m (fun z => g z (EuclideanSpace.single k (1 : ℝ))) z =
        (ev k).compContinuousMultilinearMap (iteratedFDeriv ℝ m g z) := fun k z hz =>
    (ev k).iteratedFDeriv_comp_left (hgat z hz) le_rfl

  have hrec : g = fun z => ∑ k, ι k (g z (EuclideanSpace.single k (1 : ℝ))) := by
    funext z
    ext h
    have hh : ∑ k, h k • EuclideanSpace.single k (1 : ℝ) = h := by
      simpa [EuclideanSpace.basisFun_apply] using (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr h
    conv_lhs => rw [← hh]
    simp [ι, map_sum, map_smul]

  have hsum : ∀ z ∈ U, iteratedFDeriv ℝ m g z = ∑ k, (ι k).compContinuousMultilinearMap
      (iteratedFDeriv ℝ m (fun z => g z (EuclideanSpace.single k (1 : ℝ))) z) := by
    intro z hz
    calc iteratedFDeriv ℝ m g z
        = iteratedFDeriv ℝ m (fun z => ∑ k, ι k (g z (EuclideanSpace.single k (1 : ℝ)))) z :=
          congrArg (iteratedFDeriv ℝ m · z) hrec
      _ = ∑ k, iteratedFDeriv ℝ m (fun z => ι k (g z (EuclideanSpace.single k (1 : ℝ)))) z :=
          iteratedFDeriv_fun_sum_apply fun k _ => (hcolat k z hz).continuousLinearMap_comp (ι k)
      _ = ∑ k, (ι k).compContinuousMultilinearMap
            (iteratedFDeriv ℝ m (fun z => g z (EuclideanSpace.single k (1 : ℝ))) z) :=
          Finset.sum_congr rfl fun k _ => (ι k).iteratedFDeriv_comp_left (hcolat k z hz) le_rfl
  refine ⟨fun k => ?_, ?_⟩

  · rw [hcol k x hx, hcol k y hy]
    exact hcomp (ev k) (hev k) _ _

  · rw [hsum x hx, hsum y hy, ← Finset.sum_sub_distrib]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => hcomp (ι k) (hι k) _ _)

theorem isLocallyHolderCk_succ_iff_fderiv : ∀ (n : ℕ) (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (m : ℕ) (α : ℝ) (f : EuclideanSpace ℝ (Fin n) → E) (U : Set (EuclideanSpace ℝ (Fin n))), IsOpen U → (((ContDiffOn ℝ (m + 1 : ℕ) f U ∧ ∀ K : Set (EuclideanSpace ℝ (Fin n)), IsCompact K → K ⊆ U → ∃ C : ℝ, ∀ x ∈ K, ∀ y ∈ K, ‖iteratedFDeriv ℝ (m + 1) f x - iteratedFDeriv ℝ (m + 1) f y‖ ≤ C * ‖x - y‖ ^ α) ↔ (ContDiffOn ℝ 1 f U ∧ ContDiffOn ℝ m (fderiv ℝ f) U ∧ ∀ K : Set (EuclideanSpace ℝ (Fin n)), IsCompact K → K ⊆ U → ∃ C : ℝ, ∀ x ∈ K, ∀ y ∈ K, ‖iteratedFDeriv ℝ m (fderiv ℝ f) x - iteratedFDeriv ℝ m (fderiv ℝ f) y‖ ≤ C * ‖x - y‖ ^ α)) ∧ ((ContDiffOn ℝ (m + 1 : ℕ) f U ∧ ∀ K : Set (EuclideanSpace ℝ (Fin n)), IsCompact K → K ⊆ U → ∃ C : ℝ, ∀ x ∈ K, ∀ y ∈ K, ‖iteratedFDeriv ℝ (m + 1) f x - iteratedFDeriv ℝ (m + 1) f y‖ ≤ C * ‖x - y‖ ^ α) ↔ (ContDiffOn ℝ 1 f U ∧ ∀ k : Fin n, ContDiffOn ℝ m (fun x => fderiv ℝ f x (EuclideanSpace.single k (1 : ℝ))) U ∧ ∀ K : Set (EuclideanSpace ℝ (Fin n)), IsCompact K → K ⊆ U → ∃ C : ℝ, ∀ x ∈ K, ∀ y ∈ K, ‖iteratedFDeriv ℝ m (fun z => fderiv ℝ f z (EuclideanSpace.single k (1 : ℝ))) x - iteratedFDeriv ℝ m (fun z => fderiv ℝ f z (EuclideanSpace.single k (1 : ℝ))) y‖ ≤ C * ‖x - y‖ ^ α))) := by
  intro n E _ _ m α f U hU


  have hAB := isLocallyHolderCk_succ_iff_curry n E m α f U hU
  refine ⟨hAB, hAB.trans (and_congr_right fun _ => ?_)⟩



  have hcols := contDiffOn_clm_iff_columns n E m (fderiv ℝ f) U
  have hbds := norm_iteratedFDeriv_clm_sub_column_bounds n E m (fderiv ℝ f) U hU
  constructor
  · rintro ⟨hm, hH⟩ k
    refine ⟨hcols.1 hm k, fun K hK hKU => ?_⟩
    obtain ⟨C, hC⟩ := hH K hK hKU
    exact ⟨C, fun x hx y hy => ((hbds hm x (hKU hx) y (hKU hy)).1 k).trans (hC x hx y hy)⟩
  · intro hk
    have hm : ContDiffOn ℝ m (fderiv ℝ f) U := hcols.2 fun k => (hk k).1
    refine ⟨hm, fun K hK hKU => ?_⟩
    choose C hC using fun k => (hk k).2 K hK hKU
    refine ⟨∑ k, C k, fun x hx y hy => ?_⟩
    calc _ ≤ ∑ k : Fin n,
          ‖iteratedFDeriv ℝ m (fun z => fderiv ℝ f z (EuclideanSpace.single k (1 : ℝ))) x -
            iteratedFDeriv ℝ m (fun z => fderiv ℝ f z (EuclideanSpace.single k (1 : ℝ))) y‖ :=
          (hbds hm x (hKU hx) y (hKU hy)).2
      _ ≤ ∑ k : Fin n, C k * ‖x - y‖ ^ α := Finset.sum_le_sum fun k _ => hC k x hx y hy
      _ = (∑ k : Fin n, C k) * ‖x - y‖ ^ α := (Finset.sum_mul _ _ _).symm

theorem legendre_system_interior_c1alpha_estimate : ∀ n ℓ : ℕ, 1 ≤ n → ∀ α : ℝ, 0 < α → α < 1 → ∀ lam M R : ℝ, 0 < lam → 0 < R → ∃ C : ℝ, ∀ (x₀ : EuclideanSpace ℝ (Fin n)) (a : EuclideanSpace ℝ (Fin n) → (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin ℓ)) →L[ℝ] (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin ℓ)) →L[ℝ] ℝ) (Φ : EuclideanSpace ℝ (Fin n) → (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin ℓ)) →L[ℝ] ℝ) (w : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin ℓ)), (∀ x ∈ ball x₀ R, ∀ P : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin ℓ), lam * ‖P‖ ^ 2 ≤ a x P P) → (∀ x ∈ ball x₀ R, ∀ P Q : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin ℓ), |a x P Q| ≤ M * ‖P‖ * ‖Q‖) → (∀ x ∈ ball x₀ R, ∀ y ∈ ball x₀ R, ∀ P Q : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin ℓ), |a x P Q - a y P Q| ≤ M * ‖x - y‖ ^ α * ‖P‖ * ‖Q‖) → (∀ x ∈ ball x₀ R, ∀ y ∈ ball x₀ R, ∀ P : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin ℓ), |Φ x P - Φ y P| ≤ M * ‖x - y‖ ^ α * ‖P‖) → (∀ x ∈ ball x₀ R, ‖w x‖ ≤ M) → ContDiffOn ℝ 1 w (ball x₀ R) → (∃ K : ℝ, ∀ x ∈ ball x₀ R, ∀ y ∈ ball x₀ R, ‖fderiv ℝ w x - fderiv ℝ w y‖ ≤ K * ‖x - y‖ ^ α) → (∀ ζ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin ℓ), ContDiff ℝ 1 ζ → HasCompactSupport ζ → tsupport ζ ⊆ ball x₀ R → ∫ x in ball x₀ R, a x (fderiv ℝ w x) (fderiv ℝ ζ x) = ∫ x in ball x₀ R, Φ x (fderiv ℝ ζ x)) → (∀ x ∈ ball x₀ (R / 2), ‖fderiv ℝ w x‖ ≤ C) ∧ ∀ x ∈ ball x₀ (R / 2), ∀ y ∈ ball x₀ (R / 2), ‖fderiv ℝ w x - fderiv ℝ w y‖ ≤ C * ‖x - y‖ ^ α := by
  intro n ℓ hn α hα0 hα1 lam M R hlam hR

  rcases lt_or_ge M 0 with hM | hM
  · refine ⟨0, fun x₀ a Φ w _ _ _ _ hw _ _ _ => ?_⟩
    exact absurd ((norm_nonneg _).trans (hw x₀ (mem_ball_self hR))) (not_le.2 hM)

  have hRα : 0 < R ^ α := Real.rpow_pos_of_pos hR α
  have hR1α : R ^ (1 + α) = R * R ^ α := by rw [Real.rpow_add hR, Real.rpow_one]
  have hR1α0 : 0 < R ^ (1 + α) := Real.rpow_pos_of_pos hR _
  have hMM : M ≤ M * (1 + R ^ α + R ^ (1 + α)) := le_mul_of_one_le_right hM (by linarith)
  have hMα : M * R ^ α ≤ M * (1 + R ^ α + R ^ (1 + α)) :=
    mul_le_mul_of_nonneg_left (by linarith) hM
  have hM1α : R * (M * R ^ α) ≤ M * (1 + R ^ α + R ^ (1 + α)) := by
    rw [mul_left_comm, ← hR1α]
    exact mul_le_mul_of_nonneg_left (by linarith) hM
  obtain ⟨C₁, hC₁, hunit⟩ := legendre_system_unitBall_c1alpha_estimate n ℓ hn α hα0 hα1 lam
    (M * (1 + R ^ α + R ^ (1 + α))) hlam
  refine ⟨C₁ * (R⁻¹ + (R ^ (1 + α))⁻¹), ?_⟩
  intro x₀ a Φ w h1 h2 h3 h4 h5 h6 h7 h8
  obtain ⟨K, hK⟩ := h7

  have hmem : ∀ z ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1, x₀ + R • z ∈ ball x₀ R := by
    intro z hz
    rw [mem_ball_zero_iff] at hz
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hR.le]
    calc R * ‖z‖ < R * 1 := mul_lt_mul_of_pos_left hz hR
      _ = R := mul_one R
  have hdist : ∀ z z' : EuclideanSpace ℝ (Fin n), ‖x₀ + R • z - (x₀ + R • z')‖ ^ α = R ^ α * ‖z - z'‖ ^ α := by
    intro z z'
    rw [add_sub_add_left_eq_sub, ← smul_sub, norm_smul, Real.norm_of_nonneg hR.le,
      Real.mul_rpow hR.le (norm_nonneg _)]

  obtain ⟨hw1, hDw, hweak⟩ := weakDivSystem_affine_rescale n ℓ a Φ w
    (ball x₀ R) x₀ 0 R 1 hR isOpen_ball (by simp) h6 h8

  obtain ⟨hsup, hhol⟩ := hunit (fun z => a (x₀ + R • z)) (fun z => R • Φ (x₀ + R • z))
    (fun z => w (x₀ + R • z))
    (fun z hz P => h1 _ (hmem z hz) P)
    (fun z hz P Q => (h2 _ (hmem z hz) P Q).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hMM (norm_nonneg P))
        (norm_nonneg Q)))
    (fun z hz z' hz' P Q => by
      have h := h3 _ (hmem z hz) _ (hmem z' hz') P Q
      rw [hdist] at h
      calc _ ≤ M * (R ^ α * ‖z - z'‖ ^ α) * ‖P‖ * ‖Q‖ := h
        _ = M * R ^ α * ‖z - z'‖ ^ α * ‖P‖ * ‖Q‖ := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hMα (Real.rpow_nonneg (norm_nonneg _) _))
            (norm_nonneg P)) (norm_nonneg Q))
    (fun z hz z' hz' P => by
      have h := h4 _ (hmem z hz) _ (hmem z' hz') P
      rw [hdist] at h
      simp only [smul_apply, smul_eq_mul]
      rw [← mul_sub, abs_mul, abs_of_pos hR]
      calc _ ≤ R * (M * (R ^ α * ‖z - z'‖ ^ α) * ‖P‖) := mul_le_mul_of_nonneg_left h hR.le
        _ = R * (M * R ^ α) * ‖z - z'‖ ^ α * ‖P‖ := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hM1α (Real.rpow_nonneg (norm_nonneg _) _))
            (norm_nonneg P))
    (fun z hz => (h5 _ (hmem z hz)).trans hMM)
    hw1
    ⟨R * K * R ^ α, fun z hz z' hz' => by
      rw [hDw z hz, hDw z' hz', ← smul_sub R (fderiv ℝ w (x₀ + R • z)) (fderiv ℝ w (x₀ + R • z')),
        norm_smul, Real.norm_of_nonneg hR.le]
      have h := hK _ (hmem z hz) _ (hmem z' hz')
      rw [hdist] at h
      calc _ ≤ R * (K * (R ^ α * ‖z - z'‖ ^ α)) := mul_le_mul_of_nonneg_left h hR.le
        _ = R * K * R ^ α * ‖z - z'‖ ^ α := by ring⟩
    hweak

  have hback : ∀ x ∈ ball x₀ (R / 2), R⁻¹ • (x - x₀) ∈ ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 2) ∧
      fderiv ℝ (fun z => w (x₀ + R • z)) (R⁻¹ • (x - x₀)) = R • fderiv ℝ w x := by
    intro x hx
    have hz : R⁻¹ • (x - x₀) ∈ ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 2) := by
      rw [mem_ball, dist_eq_norm] at hx
      rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hR.le),
        inv_mul_lt_iff₀ hR]
      linarith
    refine ⟨hz, ?_⟩
    rw [hDw _ (ball_subset_ball (by norm_num) hz), smul_smul, mul_inv_cancel₀ hR.ne', one_smul,
      add_sub_cancel]
  refine ⟨fun x hx => ?_, fun x hx y hy => ?_⟩
  · obtain ⟨hz, hD⟩ := hback x hx
    have h := hsup _ hz
    rw [hD, norm_smul, Real.norm_of_nonneg hR.le] at h
    calc ‖fderiv ℝ w x‖ = R⁻¹ * (R * ‖fderiv ℝ w x‖) := by
          rw [← mul_assoc, inv_mul_cancel₀ hR.ne', one_mul]
      _ ≤ R⁻¹ * C₁ := mul_le_mul_of_nonneg_left h (inv_nonneg.2 hR.le)
      _ ≤ C₁ * (R⁻¹ + (R ^ (1 + α))⁻¹) := by
          rw [mul_add, mul_comm]
          exact le_add_of_nonneg_right (mul_nonneg hC₁ (inv_nonneg.2 hR1α0.le))
  · obtain ⟨hz, hDx⟩ := hback x hx
    obtain ⟨hz', hDy⟩ := hback y hy
    have h := hhol _ hz _ hz'
    rw [hDx, hDy, ← smul_sub R (fderiv ℝ w x) (fderiv ℝ w y), norm_smul,
      Real.norm_of_nonneg hR.le, ← smul_sub R⁻¹ (x - x₀) (y - x₀), sub_sub_sub_cancel_right,
      norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hR.le),
      Real.mul_rpow (inv_nonneg.2 hR.le) (norm_nonneg _), Real.inv_rpow hR.le] at h
    calc ‖fderiv ℝ w x - fderiv ℝ w y‖ = R⁻¹ * (R * ‖fderiv ℝ w x - fderiv ℝ w y‖) := by
          rw [← mul_assoc, inv_mul_cancel₀ hR.ne', one_mul]
      _ ≤ R⁻¹ * (C₁ * ((R ^ α)⁻¹ * ‖x - y‖ ^ α)) :=
          mul_le_mul_of_nonneg_left h (inv_nonneg.2 hR.le)
      _ = C₁ * (R ^ (1 + α))⁻¹ * ‖x - y‖ ^ α := by rw [hR1α, mul_inv]; ring
      _ ≤ C₁ * (R⁻¹ + (R ^ (1 + α))⁻¹) * ‖x - y‖ ^ α := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hC₁)
            (Real.rpow_nonneg (norm_nonneg _) _)
          exact le_add_of_nonneg_left (inv_nonneg.2 hR.le)

theorem eulerLagrange_isLocallyHolderC2_of_isLocallyHolderC1 : ∀ n ℓ : ℕ, 1 ≤ n → ∀ α : ℝ, 0 < α → α < 1 → ∀ (Ψ : (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin ℓ)) → ℝ) (lam ε : ℝ) (U : Set (EuclideanSpace ℝ (Fin n))) (u g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin ℓ)), 0 < lam → IsOpen U → ContDiff ℝ (⊤ : ℕ∞) Ψ → (∀ P : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin ℓ), ‖P‖ ≤ ε → ∀ Q : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin ℓ), lam * ‖Q‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ Ψ) P Q Q) → isLocallyHolderCkAlpha 1 α u U → (∀ x ∈ U, ‖fderiv ℝ u x‖ ≤ ε) → isLocallyHolderCkAlpha 0 α g U → (∀ φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin ℓ), ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ U → ∫ x in U, fderiv ℝ Ψ (fderiv ℝ u x) (fderiv ℝ φ x) = -∫ x in U, inner ℝ (φ x) (g x)) → isLocallyHolderCkAlpha 2 α u U := by
  intro n ℓ hn α hα0 hα1 Ψ lam ε U u g hlam hU hΨ hLeg hu hDu hg hweak

  have hΨ3 : ContDiff ℝ 3 Ψ := hΨ.of_le (WithTop.coe_le_coe.mpr le_top)
  have hΨ2 : ContDiff ℝ 2 Ψ := hΨ.of_le (WithTop.coe_le_coe.mpr le_top)
  have hu1 : ContDiffOn ℝ 1 u U := by simpa using hu.1
  have hg0 : ContinuousOn g U := by
    have h0 : ContDiffOn ℝ 0 g U := by simpa using hg.1
    exact contDiffOn_zero.mp h0


  have hconv1 : ∀ x y : EuclideanSpace ℝ (Fin n),
      ‖iteratedFDeriv ℝ 1 u x - iteratedFDeriv ℝ 1 u y‖ = ‖fderiv ℝ u x - fderiv ℝ u y‖ := by
    intro x y
    set c := continuousMultilinearCurryFin1 ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin ℓ))
    have hc : ∀ z, c (iteratedFDeriv ℝ 1 u z) = fderiv ℝ u z := by
      intro z; ext v; simp [c, iteratedFDeriv_one_apply]
    rw [← c.norm_map, c.map_sub, hc, hc]
  have hconv0 : ∀ x y : EuclideanSpace ℝ (Fin n),
      ‖iteratedFDeriv ℝ 0 g x - iteratedFDeriv ℝ 0 g y‖ = ‖g x - g y‖ := by
    intro x y
    set c := continuousMultilinearCurryFin0 ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin ℓ))
    have hc : ∀ z, c (iteratedFDeriv ℝ 0 g z) = g z := by
      intro z; simp [c]
    rw [← c.norm_map, c.map_sub, hc, hc]

  obtain ⟨MB, LB, hMB0, hLB0, hMB, hLB⟩ := hessian_bounded_and_lipschitzOn_ball n ℓ Ψ hΨ3 ε

  have hcol : ∀ k : Fin n,
      isLocallyHolderCkAlpha 1 α (fun x => fderiv ℝ u x (EuclideanSpace.single k (1 : ℝ))) U := by
    intro k
    set e : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single k (1 : ℝ)
    have he : ‖e‖ = 1 := by simp [e]


    apply isLocallyHolderC1_of_ball_holder n ℓ α _ U hα0 hU
    intro xb hxb


    obtain ⟨r0, hr0, hr0U⟩ := Metric.isOpen_iff.mp hU xb hxb
    set R := r0 / 5 with hR_def
    have hR : 0 < R := by positivity
    have hK0U : closedBall xb (4 * R) ⊆ U :=
      (closedBall_subset_ball (by rw [hR_def]; linarith)).trans hr0U
    obtain ⟨C1, hC1⟩ := hu.2 _ (isCompact_closedBall xb (4 * R)) hK0U
    obtain ⟨C2, hC2⟩ := hg.2 _ (isCompact_closedBall xb (4 * R)) hK0U
    set H1 := max C1 0
    set H2 := max C2 0
    have hH1 : ∀ x ∈ closedBall xb (4 * R), ∀ y ∈ closedBall xb (4 * R),
        ‖fderiv ℝ u x - fderiv ℝ u y‖ ≤ H1 * ‖x - y‖ ^ α := by
      intro x hx y hy
      rw [← hconv1]
      exact (hC1 x hx y hy).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
    have hH2 : ∀ x ∈ closedBall xb (4 * R), ∀ y ∈ closedBall xb (4 * R),
        ‖g x - g y‖ ≤ H2 * ‖x - y‖ ^ α := by
      intro x hx y hy
      rw [← hconv0]
      exact (hC2 x hx y hy).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))


    set M := max (max MB (LB * H1)) (max H2 (max ε 0))
    have hMB_M : MB ≤ M := le_max_of_le_left (le_max_left _ _)
    have hLB_M : LB * H1 ≤ M := le_max_of_le_left (le_max_right _ _)
    have hH2_M : H2 ≤ M := le_max_of_le_right (le_max_left _ _)
    have hε_M : ε ≤ M := le_max_of_le_right (le_max_of_le_right (le_max_left _ _))
    obtain ⟨C, hC⟩ := legendre_system_interior_c1alpha_estimate n ℓ hn α hα0 hα1 lam M
      (2 * R) hlam (by positivity)

    have hseg : ∀ d : ℝ, |d| < R → ∀ x ∈ ball xb (2 * R), ∀ t ∈ Icc (0 : ℝ) 1,
        x + (t * d) • e ∈ closedBall xb (4 * R) := by
      intro d hd x hx t ht
      rw [mem_closedBall, dist_eq_norm]
      rw [mem_ball, dist_eq_norm] at hx
      have h1 : ‖(t * d) • e‖ ≤ R := by
        rw [norm_smul, he, mul_one, Real.norm_eq_abs, abs_mul, abs_of_nonneg ht.1]
        calc t * |d| ≤ 1 * |d| := by gcongr; exact ht.2
          _ ≤ R := by linarith
      calc ‖x + (t * d) • e - xb‖ = ‖(x - xb) + (t * d) • e‖ := by congr 1; abel
        _ ≤ ‖x - xb‖ + ‖(t * d) • e‖ := norm_add_le _ _
        _ ≤ 4 * R := by linarith


    have hd_est : ∀ d : ℝ, d ≠ 0 → |d| < R →
        (∀ x ∈ ball xb R, ‖d⁻¹ • (fderiv ℝ u (x + d • e) - fderiv ℝ u x)‖ ≤ C) ∧
        (∀ x ∈ ball xb R, ∀ y ∈ ball xb R,
          ‖d⁻¹ • (fderiv ℝ u (x + d • e) - fderiv ℝ u x) -
            d⁻¹ • (fderiv ℝ u (y + d • e) - fderiv ℝ u y)‖ ≤ C * ‖x - y‖ ^ α) := by
      intro d hd0 hdR
      have hsegK := hseg d hdR
      have hsegU : ∀ x ∈ ball xb (2 * R), ∀ t ∈ Icc (0 : ℝ) 1, x + (t * d) • e ∈ U :=
        fun x hx t ht => hK0U (hsegK x hx t ht)
      have hxK : ∀ x ∈ ball xb (2 * R), x ∈ closedBall xb (4 * R) := by
        intro x hx
        simpa using hsegK x hx 0 (by simp)
      have hxdK : ∀ x ∈ ball xb (2 * R), x + d • e ∈ closedBall xb (4 * R) := by
        intro x hx
        simpa using hsegK x hx 1 (by simp)


      obtain ⟨hw1, hwD, hwB, hwH⟩ := diff_quot_c1_holder_bounds n ℓ u U (ball xb (2 * R))
        (closedBall xb (4 * R)) e d ε H1 α hU hu1 hK0U hd0 hsegK (fun x hx => hDu x (hK0U hx))
        hH1

      obtain ⟨a, ha_eq, ha1, ha2, ha3⟩ := averaged_hessian_legendre_and_holder n ℓ Ψ lam ε
        MB LB H1 α (ball xb (2 * R)) (fderiv ℝ u) (fun x => fderiv ℝ u (x + d • e)) hΨ2 hLB0
        hLeg hMB hLB (fun x hx => hDu x (hK0U (hxK x hx)))
        (fun x hx => hDu _ (hK0U (hxdK x hx))) (fun x hx y hy => hH1 x (hxK x hx) y (hxK y hy))
        (fun x hx y hy => by simpa using hH1 _ (hxdK x hx) _ (hxdK y hy))

      obtain ⟨Φ, hΦ_eq, hΦH⟩ := averaged_forcing_holder_bound n ℓ α H2 d g
        (ball xb (2 * R)) (closedBall xb (4 * R)) e hα0 hsegK hH2

      have hweq := diff_quot_eulerLagrange_weak_eq n ℓ Ψ U (ball xb (2 * R)) u g e d
        hΨ2 hU isOpen_ball hu1 hg0 hd0 hsegU hweak

      have hS := hC xb a Φ (fun z => d⁻¹ • (u (z + d • e) - u z)) ha1
        (fun x hx P Q => (ha2 x hx P Q).trans (by gcongr))
        (fun x hx y hy P Q => (ha3 x hx y hy P Q).trans (by
          rw [show LB * H1 * ‖x - y‖ ^ α * ‖P‖ * ‖Q‖ =
              (LB * H1) * (‖x - y‖ ^ α * ‖P‖ * ‖Q‖) by ring,
            show M * ‖x - y‖ ^ α * ‖P‖ * ‖Q‖ = M * (‖x - y‖ ^ α * ‖P‖ * ‖Q‖) by ring]
          gcongr))
        (fun x hx y hy P => (hΦH x hx y hy P).trans (by rw [he, mul_one]; gcongr))
        (fun x hx => (hwB x hx).trans (by rw [he, mul_one]; exact hε_M))
        hw1 ⟨2 * |d|⁻¹ * H1, hwH⟩
        (by
          intro ζ hζ1 hζc hζs
          have e1 : ∫ x in ball xb (2 * R),
                a x (fderiv ℝ (fun z => d⁻¹ • (u (z + d • e) - u z)) x) (fderiv ℝ ζ x) =
              ∫ x in ball xb (2 * R), (∫ t in (0 : ℝ)..1, fderiv ℝ (fderiv ℝ Ψ)
                (fderiv ℝ u x + t • (fderiv ℝ u (x + d • e) - fderiv ℝ u x))
                (d⁻¹ • (fderiv ℝ u (x + d • e) - fderiv ℝ u x)) (fderiv ℝ ζ x)) := by
            apply setIntegral_congr_fun measurableSet_ball
            intro x hx
            simp only [hwD x hx, ha_eq]
          have e2 : ∫ x in ball xb (2 * R), Φ x (fderiv ℝ ζ x) =
              ∫ x in ball xb (2 * R), inner ℝ (∫ t in (0 : ℝ)..1, g (x + (t * d) • e))
                (fderiv ℝ ζ x e) := by
            simp only [hΦ_eq]
          rw [e1, e2]
          exact hweq ζ hζ1 hζc hζs)
      rw [show 2 * R / 2 = R by ring] at hS
      refine ⟨fun x hx => ?_, fun x hx y hy => ?_⟩
      · rw [← hwD x (ball_subset_ball (by linarith) hx)]
        exact hS.1 x hx
      · rw [← hwD x (ball_subset_ball (by linarith) hx),
          ← hwD y (ball_subset_ball (by linarith) hy)]
        exact hS.2 x hx y hy

    have hu2R : ContDiffOn ℝ 1 u (ball xb (R + R * ‖e‖)) := by
      rw [he, mul_one]
      exact hu1.mono ((ball_subset_ball (by linarith)).trans (ball_subset_closedBall.trans hK0U))
    obtain ⟨hv1, -, hvH⟩ := contDiff_one_holder_fderiv_of_diff_quot_bound n ℓ α u xb e R R C hα0
      hα1.le hR hu2R (fun d hd0 hdR => (hd_est d hd0 hdR).1)
      (fun d hd0 hdR => (hd_est d hd0 hdR).2)
    exact ⟨R, hR, hv1, C, hvH⟩

  exact (isLocallyHolderCk_succ_iff_fderiv n (EuclideanSpace ℝ (Fin ℓ)) 1 α u U hU).2.2
    ⟨hu1, fun k => ⟨(hcol k).1, (hcol k).2⟩⟩

end DifferentialGeometry.Analysis.Schauder
