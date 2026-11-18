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
public import DifferentialGeometry.Analysis.Schauder.Elliptic.EulerLagrangeC2Alpha

@[expose] public section

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal Topology

namespace DifferentialGeometry.Analysis.Schauder

theorem isLocallyHolderCk_of_contDiffOn_succ : ∀ (E₁ E₂ : Type) [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] (m : ℕ) (α : ℝ) (h : E₁ → E₂) (V : Set E₁), 0 < α → α ≤ 1 → IsOpen V → ContDiffOn ℝ (m + 1 : ℕ) h V → ∀ K : Set E₁, IsCompact K → K ⊆ V → ∃ C : ℝ, ∀ x ∈ K, ∀ y ∈ K, ‖iteratedFDeriv ℝ m h x - iteratedFDeriv ℝ m h y‖ ≤ C * ‖x - y‖ ^ α := by
  intro E₁ E₂ _ _ _ _ m α h V hα hα1 hV hh K hK hKV

  have hloc : LocallyLipschitzOn K (iteratedFDeriv ℝ m h) := by
    intro x hx
    have hx' : ContDiffAt ℝ 1 (iteratedFDeriv ℝ m h) x :=
      (hh.contDiffAt (hV.mem_nhds (hKV hx))).iteratedFDeriv_right (by norm_cast; omega)
    obtain ⟨L, t, ht, hL⟩ := hx'.exists_lipschitzOnWith
    exact ⟨L, t, mem_nhdsWithin_of_mem_nhds ht, hL⟩

  obtain ⟨L, hL⟩ := hloc.exists_lipschitzOnWith_of_compact hK

  obtain ⟨D, hD⟩ := Metric.isBounded_iff.1 hK.isBounded
  refine ⟨L * D ^ (1 - α), fun x hx y hy => ?_⟩
  have h0 : 0 ≤ ‖x - y‖ := norm_nonneg _
  have h1 : 1 - α + α ≠ 0 := by rw [sub_add_cancel]; exact one_ne_zero
  have hxy : ‖x - y‖ ≤ D := by rw [← dist_eq_norm]; exact hD hx hy
  have hd : ‖x - y‖ ≤ D ^ (1 - α) * ‖x - y‖ ^ α :=
    calc ‖x - y‖ = ‖x - y‖ ^ (1 - α) * ‖x - y‖ ^ α := by
          rw [← Real.rpow_add' h0 h1, sub_add_cancel, Real.rpow_one]
      _ ≤ D ^ (1 - α) * ‖x - y‖ ^ α :=
          mul_le_mul_of_nonneg_right (Real.rpow_le_rpow h0 hxy (sub_nonneg.2 hα1))
            (Real.rpow_nonneg h0 α)
  rw [mul_assoc]
  exact hL.norm_sub_le_of_le hx hy hd

theorem isLocallyHolderCk_comp : ∀ (E₁ E₂ E₃ : Type) [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [NormedAddCommGroup E₃] [NormedSpace ℝ E₃] (m : ℕ) (α : ℝ) (f : E₁ → E₂) (h : E₂ → E₃) (U : Set E₁) (V : Set E₂), 0 < α → α ≤ 1 → IsOpen U → IsOpen V → MapsTo f U V → (1 ≤ m ∨ ContDiffOn ℝ 1 f U ∨ ContDiffOn ℝ 1 h V) → ContDiffOn ℝ m f U → (∀ K : Set E₁, IsCompact K → K ⊆ U → ∃ C : ℝ, ∀ x ∈ K, ∀ y ∈ K, ‖iteratedFDeriv ℝ m f x - iteratedFDeriv ℝ m f y‖ ≤ C * ‖x - y‖ ^ α) → ContDiffOn ℝ m h V → (∀ K : Set E₂, IsCompact K → K ⊆ V → ∃ C : ℝ, ∀ x ∈ K, ∀ y ∈ K, ‖iteratedFDeriv ℝ m h x - iteratedFDeriv ℝ m h y‖ ≤ C * ‖x - y‖ ^ α) → ContDiffOn ℝ m (h ∘ f) U ∧ ∀ K : Set E₁, IsCompact K → K ⊆ U → ∃ C : ℝ, ∀ x ∈ K, ∀ y ∈ K, ‖iteratedFDeriv ℝ m (h ∘ f) x - iteratedFDeriv ℝ m (h ∘ f) y‖ ≤ C * ‖x - y‖ ^ α := by
  intro E₁ E₂ E₃ _ _ _ _ _ _ m α f h U V hα hα1 hU hV hfUV hdisj hf hfH hh hhH

  refine ⟨hh.comp hf hfUV, fun K hK hKU => ?_⟩
  have hfK : IsCompact (f '' K) := hK.image_of_continuousOn (hf.continuousOn.mono hKU)
  have hfKV : f '' K ⊆ V := (hfUV.mono_left hKU).image_subset

  have hconv : ∀ {F : Type} [NormedAddCommGroup F] (A : E₁ → F) (C : ℝ),
      (∀ x ∈ K, ∀ y ∈ K, ‖A x - A y‖ ≤ C * ‖x - y‖ ^ α) →
      (fun p : E₁ × E₁ => A p.1 - A p.2) =O[𝓟 (K ×ˢ K)] (fun p => ‖p.1 - p.2‖ ^ α) := by
    intro F _ A C hA
    refine Asymptotics.isBigO_principal.2 ⟨C, fun p hp => ?_⟩
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    exact hA _ hp.1 _ hp.2

  have hbdd : ∀ {F : Type} [NormedAddCommGroup F] (A : E₁ → F), ContinuousOn A K →
      IsBoundedUnder (· ≤ ·) (𝓟 (K ×ˢ K)) (fun p : E₁ × E₁ => ‖A p.1‖) ∧
      IsBoundedUnder (· ≤ ·) (𝓟 (K ×ˢ K)) (fun p : E₁ × E₁ => ‖A p.2‖) := by
    intro F _ A hA
    obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hA
    exact ⟨isBoundedUnder_of_eventually_le (eventually_principal.2 fun p hp => hB _ hp.1),
      isBoundedUnder_of_eventually_le (eventually_principal.2 fun p hp => hB _ hp.2)⟩
  have h0 : ∀ x y, ‖iteratedFDeriv ℝ 0 f x - iteratedFDeriv ℝ 0 f y‖ = ‖f x - f y‖ := by
    intro x y
    simp only [iteratedFDeriv_zero_eq_comp, Function.comp_apply, ← map_sub,
      LinearIsometryEquiv.norm_map]

  obtain ⟨Cf, hCf⟩ : ∃ C : ℝ, ∀ x ∈ K, ∀ y ∈ K, ‖f x - f y‖ ≤ C * ‖x - y‖ ^ α := by
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · obtain ⟨C, hC⟩ := hfH K hK hKU
      exact ⟨C, fun x hx y hy => (h0 x y).symm.trans_le (hC x hx y hy)⟩
    · obtain ⟨C, hC⟩ := isLocallyHolderCk_of_contDiffOn_succ E₁ E₂ 0 α f U hα hα1 hU
        (hf.of_le (by exact_mod_cast hm)) K hK hKU
      exact ⟨C, fun x hx y hy => (h0 x y).symm.trans_le (hC x hx y hy)⟩

  have hFdB : ∀ z ∈ U, iteratedFDeriv ℝ m (h ∘ f) z =
      (ftaylorSeries ℝ h (f z)).taylorComp (ftaylorSeries ℝ f z) m := fun z hz =>
    iteratedFDeriv_comp (hh.contDiffAt (hV.mem_nhds (hfUV hz))) (hf.contDiffAt (hU.mem_nhds hz))
      le_rfl
  have hcf : ∀ k ≤ m, ContinuousOn (iteratedFDeriv ℝ k f) K := fun k hk x hx =>
    ((hf.contDiffAt (hU.mem_nhds (hKU hx))).continuousAt_iteratedFDeriv
      (by exact_mod_cast hk)).continuousWithinAt

  have H : (fun p : E₁ × E₁ => (ftaylorSeries ℝ h (f p.1)).taylorComp (ftaylorSeries ℝ f p.1) m -
      (ftaylorSeries ℝ h (f p.2)).taylorComp (ftaylorSeries ℝ f p.2) m) =O[𝓟 (K ×ˢ K)]
      (fun p => ‖p.1 - p.2‖ ^ α) := by
    apply FormalMultilinearSeries.taylorComp_sub_taylorComp_isBigO <;> intro k hk
    · refine (hbdd (fun x => iteratedFDeriv ℝ k h (f x)) fun x hx => ?_).1
      exact ((hh.contDiffAt (hV.mem_nhds (hfUV (hKU hx)))).continuousAt_iteratedFDeriv
        (by exact_mod_cast hk)).comp_continuousWithinAt (hf.continuousOn.mono hKU x hx)
    · have hcase : ContDiffOn ℝ (k + 1 : ℕ) h V ∨ (k = m ∧ ContDiffOn ℝ 1 f U) := by
        rcases hk.lt_or_eq with hlt | hkm
        · exact Or.inl (hh.of_le (by exact_mod_cast hlt))
        · rcases hdisj with h1 | h1 | h1
          · exact Or.inr ⟨hkm, hf.of_le (by exact_mod_cast h1)⟩
          · exact Or.inr ⟨hkm, h1⟩
          · rcases Nat.eq_zero_or_pos k with hk0 | hk0
            · left
              rw [hk0]
              simpa using h1
            · exact Or.inr ⟨hkm, hf.of_le (by rw [← hkm]; exact_mod_cast hk0)⟩
      rcases hcase with hk1 | ⟨hkm, hf1⟩
      · obtain ⟨L, hL⟩ := isLocallyHolderCk_of_contDiffOn_succ E₂ E₃ k 1 h V one_pos le_rfl hV hk1
          (f '' K) hfK hfKV
        refine hconv (fun x => iteratedFDeriv ℝ k h (f x)) (|L| * Cf) fun x hx y hy => ?_
        calc ‖iteratedFDeriv ℝ k h (f x) - iteratedFDeriv ℝ k h (f y)‖
            ≤ L * ‖f x - f y‖ ^ (1 : ℝ) := hL _ (mem_image_of_mem f hx) _ (mem_image_of_mem f hy)
          _ ≤ |L| * ‖f x - f y‖ := by
              rw [Real.rpow_one]
              exact mul_le_mul_of_nonneg_right (le_abs_self L) (norm_nonneg _)
          _ ≤ |L| * (Cf * ‖x - y‖ ^ α) := mul_le_mul_of_nonneg_left (hCf x hx y hy) (abs_nonneg L)
          _ = |L| * Cf * ‖x - y‖ ^ α := (mul_assoc _ _ _).symm
      · subst hkm
        obtain ⟨Ch, hCh⟩ := hhH (f '' K) hfK hfKV
        obtain ⟨Lf, hLf⟩ := isLocallyHolderCk_of_contDiffOn_succ E₁ E₂ 0 1 f U one_pos le_rfl hU
          (by simpa using hf1) K hK hKU
        refine hconv (fun x => iteratedFDeriv ℝ k h (f x)) (|Ch| * |Lf| ^ α) fun x hx y hy => ?_
        have hfxy : ‖f x - f y‖ ≤ |Lf| * ‖x - y‖ := by
          have := hLf x hx y hy
          rw [h0, Real.rpow_one] at this
          exact this.trans (mul_le_mul_of_nonneg_right (le_abs_self Lf) (norm_nonneg _))
        calc ‖iteratedFDeriv ℝ k h (f x) - iteratedFDeriv ℝ k h (f y)‖
            ≤ Ch * ‖f x - f y‖ ^ α := hCh _ (mem_image_of_mem f hx) _ (mem_image_of_mem f hy)
          _ ≤ |Ch| * ‖f x - f y‖ ^ α :=
              mul_le_mul_of_nonneg_right (le_abs_self Ch) (Real.rpow_nonneg (norm_nonneg _) _)
          _ ≤ |Ch| * (|Lf| * ‖x - y‖) ^ α :=
              mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) hfxy hα.le)
                (abs_nonneg Ch)
          _ = |Ch| * |Lf| ^ α * ‖x - y‖ ^ α := by
              rw [Real.mul_rpow (abs_nonneg Lf) (norm_nonneg _), mul_assoc]
    · exact (hbdd _ (hcf k hk)).1
    · exact (hbdd _ (hcf k hk)).2
    · rcases hk.lt_or_eq with hlt | hkm
      · obtain ⟨C, hC⟩ := isLocallyHolderCk_of_contDiffOn_succ E₁ E₂ k α f U hα hα1 hU
          (hf.of_le (by exact_mod_cast hlt)) K hK hKU
        exact hconv (iteratedFDeriv ℝ k f) C hC
      · subst hkm
        obtain ⟨C, hC⟩ := hfH K hK hKU
        exact hconv (iteratedFDeriv ℝ k f) C hC

  obtain ⟨c, hc⟩ := Asymptotics.isBigO_principal.1 H
  refine ⟨c, fun x hx y hy => ?_⟩
  rw [hFdB x (hKU hx), hFdB y (hKU hy)]
  refine (hc (x, y) ⟨hx, hy⟩).trans_eq ?_
  congr 1
  exact Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)

private theorem isLocallyHolderC1_of_ball_cover : ∀ (n : ℕ) (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (α : ℝ) (U : Set (EuclideanSpace ℝ (Fin n))) (F : EuclideanSpace ℝ (Fin n) → E), 0 < α → IsOpen U → (∀ x ∈ U, ∃ R : ℝ, 0 < R ∧ ball x R ⊆ U ∧ ContDiffOn ℝ 1 F (ball x R) ∧ ∃ C : ℝ, ∀ y ∈ ball x R, ∀ z ∈ ball x R, ‖fderiv ℝ F y - fderiv ℝ F z‖ ≤ C * ‖y - z‖ ^ α) → ContDiffOn ℝ 1 F U ∧ ∀ K : Set (EuclideanSpace ℝ (Fin n)), IsCompact K → K ⊆ U → ∃ C : ℝ, ∀ x ∈ K, ∀ y ∈ K, ‖iteratedFDeriv ℝ 1 F x - iteratedFDeriv ℝ 1 F y‖ ≤ C * ‖x - y‖ ^ α := by
  intro n E _ _ α U F hα hU hloc
  choose! R hR hRU hRF C hC using hloc

  have hF : ContDiffOn ℝ 1 F U := by
    refine contDiffOn_of_locally_contDiffOn fun x hx =>
      ⟨ball x (R x), isOpen_ball, mem_ball_self (hR x hx), ?_⟩
    rw [inter_eq_right.2 (hRU x hx)]
    exact hRF x hx
  refine ⟨hF, fun K hK hKU => ?_⟩

  obtain ⟨S, hS⟩ := hK.exists_bound_of_continuousOn
    ((hF.continuousOn_fderiv_of_isOpen hU le_rfl).mono hKU)

  obtain ⟨t, htK, hKt⟩ := hK.elim_nhds_subcover (fun x => ball x (R x))
    fun x hx => ball_mem_nhds x (hR x (hKU hx))
  obtain ⟨Cs, hCs⟩ : ∃ Cs : ℝ, ∀ i ∈ t, C i ≤ Cs :=
    ⟨∑ i ∈ t, |C i|, fun i hi => (le_abs_self _).trans
      (Finset.single_le_sum (f := fun j => |C j|) (fun j _ => abs_nonneg _) hi)⟩

  obtain ⟨δ, hδ, hδK⟩ := lebesgue_number_lemma_of_metric hK
    (c := fun i : t => ball (i : EuclideanSpace ℝ (Fin n)) (R i)) (fun _ => isOpen_ball) fun x hx => by
      obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.1 (hKt hx)
      exact mem_iUnion.2 ⟨⟨i, hi⟩, hxi⟩

  have hD : ∀ x ∈ K, ∀ y ∈ K, ‖fderiv ℝ F x - fderiv ℝ F y‖ ≤
      max Cs (2 * S * (δ ^ α)⁻¹) * ‖x - y‖ ^ α := by
    intro x hx y hy
    have hxy : 0 ≤ ‖x - y‖ ^ α := Real.rpow_nonneg (norm_nonneg _) α
    rcases lt_or_ge ‖x - y‖ δ with hlt | hge
    · obtain ⟨⟨i, hi⟩, hiδ⟩ := hδK x hx
      have hxB : x ∈ ball i (R i) := hiδ (mem_ball_self hδ)
      have hyB : y ∈ ball i (R i) := hiδ (mem_ball'.2 (by rwa [dist_eq_norm]))
      calc ‖fderiv ℝ F x - fderiv ℝ F y‖ ≤ C i * ‖x - y‖ ^ α :=
            hC i (hKU (htK i hi)) x hxB y hyB
        _ ≤ max Cs (2 * S * (δ ^ α)⁻¹) * ‖x - y‖ ^ α :=
            mul_le_mul_of_nonneg_right ((hCs i hi).trans (le_max_left _ _)) hxy
    · have hS0 : 0 ≤ S := (norm_nonneg _).trans (hS x hx)
      have hδα : 0 < δ ^ α := Real.rpow_pos_of_pos hδ α
      calc ‖fderiv ℝ F x - fderiv ℝ F y‖ ≤ ‖fderiv ℝ F x‖ + ‖fderiv ℝ F y‖ := norm_sub_le _ _
        _ ≤ S + S := add_le_add (hS x hx) (hS y hy)
        _ = 2 * S * (δ ^ α)⁻¹ * δ ^ α := by rw [inv_mul_cancel_right₀ hδα.ne', two_mul]
        _ ≤ 2 * S * (δ ^ α)⁻¹ * ‖x - y‖ ^ α :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hδ.le hge hα.le) (by positivity)
        _ ≤ max Cs (2 * S * (δ ^ α)⁻¹) * ‖x - y‖ ^ α :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) hxy

  have hiso : ∀ z, iteratedFDeriv ℝ 1 F z =
      (continuousMultilinearCurryFin1 ℝ (EuclideanSpace ℝ (Fin n)) E).symm (fderiv ℝ F z) := by
    intro z
    ext m
    rw [iteratedFDeriv_one_apply, continuousMultilinearCurryFin1_symm_apply]
  refine ⟨max Cs (2 * S * (δ ^ α)⁻¹), fun x hx y hy => ?_⟩
  rw [hiso x, hiso y, ← map_sub, LinearIsometryEquiv.norm_map]
  exact hD x hx y hy

private theorem scalar_c1_bounded_and_holder_on_compact : ∀ (n : ℕ) (α : ℝ) (U K : Set (EuclideanSpace ℝ (Fin n))) (f : EuclideanSpace ℝ (Fin n) → ℝ), 0 < α → α ≤ 1 → IsOpen U → IsCompact K → Convex ℝ K → K ⊆ U → ContDiffOn ℝ 1 f U → ∃ S : ℝ, 0 ≤ S ∧ ∀ x ∈ K, ∀ y ∈ K, |f x| ≤ S ∧ |f x - f y| ≤ S * ‖x - y‖ ^ α := by
  intro n α U K f hα0 hα1 hU hK hKc hKU hf

  have hfc : ContinuousOn f K := hf.continuousOn.mono hKU
  have hdfc : ContinuousOn (fderiv ℝ f) K := (hf.continuousOn_fderiv_of_isOpen hU le_rfl).mono hKU
  have hfd : ∀ x ∈ K, DifferentiableAt ℝ f x := fun x hx =>
    (hf.differentiableOn one_ne_zero x (hKU hx)).differentiableAt (hU.mem_nhds (hKU hx))

  obtain ⟨S0, hS0⟩ := hK.exists_bound_of_continuousOn hfc
  obtain ⟨S1, hS1⟩ := hK.exists_bound_of_continuousOn hdfc

  have hlip : ∀ x ∈ K, ∀ y ∈ K, |f x - f y| ≤ max S1 0 * ‖x - y‖ := by
    intro x hx y hy
    have h := hKc.norm_image_sub_le_of_norm_fderiv_le (C := max S1 0) hfd
      (fun z hz => (hS1 z hz).trans (le_max_left _ _)) hy hx
    rwa [Real.norm_eq_abs] at h

  have hdist : ∀ x ∈ K, ∀ y ∈ K, ‖x - y‖ ≤ Metric.diam K := fun x hx y hy => by
    rw [← dist_eq_norm]
    exact Metric.dist_le_diam_of_mem hK.isBounded hx hy

  have helem : ∀ t : ℝ, 0 ≤ t → t ≤ Metric.diam K →
      t ≤ Metric.diam K ^ (1 - α) * t ^ α := by
    intro t ht0 htD
    rcases ht0.eq_or_lt with rfl | htpos
    · rw [Real.zero_rpow hα0.ne', mul_zero]
    · have h1 : t ^ α * t ^ (1 - α) = t := by
        rw [← Real.rpow_add htpos, show α + (1 - α) = 1 by ring, Real.rpow_one]
      have h2 : t ^ (1 - α) ≤ Metric.diam K ^ (1 - α) :=
        Real.rpow_le_rpow ht0 htD (by linarith)
      calc t = t ^ α * t ^ (1 - α) := h1.symm
        _ ≤ t ^ α * Metric.diam K ^ (1 - α) :=
          mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg ht0 _)
        _ = Metric.diam K ^ (1 - α) * t ^ α := mul_comm _ _

  refine ⟨max (max S0 0) (max S1 0 * Metric.diam K ^ (1 - α)),
    (le_max_right _ _).trans (le_max_left _ _), ?_⟩
  intro x hx y hy
  constructor
  · calc |f x| = ‖f x‖ := (Real.norm_eq_abs _).symm
      _ ≤ S0 := hS0 x hx
      _ ≤ max S0 0 := le_max_left _ _
      _ ≤ _ := le_max_left _ _
  · calc |f x - f y| ≤ max S1 0 * ‖x - y‖ := hlip x hx y hy
      _ ≤ max S1 0 * (Metric.diam K ^ (1 - α) * ‖x - y‖ ^ α) :=
        mul_le_mul_of_nonneg_left (helem _ (norm_nonneg _) (hdist x hx y hy)) (le_max_right _ _)
      _ = (max S1 0 * Metric.diam K ^ (1 - α)) * ‖x - y‖ ^ α := (mul_assoc _ _ _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg (norm_nonneg _) _)

private theorem bilinearForm_bound_from_basis : ∀ (L : Type) [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L], ∃ (N : ℕ) (E : Fin N → L) (c : ℝ), 0 ≤ c ∧ (∀ (B : L →L[ℝ] L →L[ℝ] ℝ) (P Q : L), |B P Q| ≤ c * (∑ r, ∑ t, |B (E r) (E t)|) * ‖P‖ * ‖Q‖) ∧ ∀ (B B' : L →L[ℝ] L →L[ℝ] ℝ) (P Q : L), |B P Q - B' P Q| ≤ c * (∑ r, ∑ t, |B (E r) (E t) - B' (E r) (E t)|) * ‖P‖ * ‖Q‖ := by
  intro L _ _ _

  let b := Module.finBasis ℝ L
  let π : Fin (Module.finrank ℝ L) → L →L[ℝ] ℝ := fun r =>
    LinearMap.toContinuousLinearMap (b.coord r)
  have hπ : ∀ r P, π r P = b.repr P r := fun r P => by simp [π]

  let c₀ : ℝ := ∑ r, ‖π r‖
  have hc₀ : 0 ≤ c₀ := Finset.sum_nonneg fun r _ => norm_nonneg (π r)
  have hcoord : ∀ r P, |b.repr P r| ≤ c₀ * ‖P‖ := by
    intro r P
    rw [← hπ, ← Real.norm_eq_abs]
    calc ‖π r P‖ ≤ ‖π r‖ * ‖P‖ := (π r).le_opNorm P
      _ ≤ c₀ * ‖P‖ := mul_le_mul_of_nonneg_right
          (Finset.single_le_sum (fun s _ => norm_nonneg (π s)) (Finset.mem_univ r)) (norm_nonneg P)

  have hexp : ∀ (B : L →L[ℝ] L →L[ℝ] ℝ) (P Q : L),
      B P Q = ∑ r, ∑ t, b.repr P r * b.repr Q t * B (b r) (b t) := by
    intro B P Q
    conv_lhs => rw [← b.sum_repr P, ← b.sum_repr Q]
    simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun t _ => by ring

  have harr : ∀ (β : Fin (Module.finrank ℝ L) → Fin (Module.finrank ℝ L) → ℝ) (P Q : L),
      |∑ r, ∑ t, b.repr P r * b.repr Q t * β r t| ≤
        c₀ ^ 2 * (∑ r, ∑ t, |β r t|) * ‖P‖ * ‖Q‖ := by
    intro β P Q
    calc |∑ r, ∑ t, b.repr P r * b.repr Q t * β r t|
        ≤ ∑ r, |∑ t, b.repr P r * b.repr Q t * β r t| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ r, ∑ t, |b.repr P r * b.repr Q t * β r t| :=
          Finset.sum_le_sum fun r _ => Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ r, ∑ t, c₀ * ‖P‖ * (c₀ * ‖Q‖) * |β r t| := by
          refine Finset.sum_le_sum fun r _ => Finset.sum_le_sum fun t _ => ?_
          rw [abs_mul, abs_mul]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul (hcoord r P) (hcoord t Q) (abs_nonneg _) (by positivity)) (abs_nonneg _)
      _ = c₀ ^ 2 * (∑ r, ∑ t, |β r t|) * ‖P‖ * ‖Q‖ := by
          simp only [← Finset.mul_sum]
          ring

  refine ⟨Module.finrank ℝ L, b, c₀ ^ 2, by positivity, fun B P Q => ?_, fun B B' P Q => ?_⟩
  · rw [hexp B P Q]
    exact harr _ P Q
  · rw [hexp B P Q, hexp B' P Q]
    simp only [← Finset.sum_sub_distrib, ← mul_sub]
    exact harr _ P Q

private theorem bilinearCoeff_uniform_bounds_on_compact : ∀ (n ℓ : ℕ) (α : ℝ) (U K : Set (EuclideanSpace ℝ (Fin n))) (a : EuclideanSpace ℝ (Fin n) → (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin ℓ)) →L[ℝ] (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin ℓ)) →L[ℝ] ℝ), 0 < α → α ≤ 1 → IsOpen U → IsCompact K → Convex ℝ K → K ⊆ U → (∀ P Q : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin ℓ), ContDiffOn ℝ 1 (fun x => a x P Q) U) → ∃ M : ℝ, ∀ x ∈ K, ∀ y ∈ K, ∀ P Q : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin ℓ), |a x P Q| ≤ M * ‖P‖ * ‖Q‖ ∧ |a x P Q - a y P Q| ≤ M * ‖x - y‖ ^ α * ‖P‖ * ‖Q‖ := by
  intro n ℓ α U K a hα hα1 hU hK hKc hKU ha

  obtain ⟨N, E, c, hc, hB, hBB'⟩ :=
    bilinearForm_bound_from_basis (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin ℓ))

  choose S hS0 hS using fun r t : Fin N =>
    scalar_c1_bounded_and_holder_on_compact n α U K (fun x => a x (E r) (E t)) hα hα1 hU hK
      hKc hKU (ha (E r) (E t))

  refine ⟨c * ∑ r, ∑ t, S r t, fun x hx y hy P Q => ⟨?_, ?_⟩⟩
  · calc |a x P Q| ≤ c * (∑ r, ∑ t, |a x (E r) (E t)|) * ‖P‖ * ‖Q‖ := hB (a x) P Q
      _ ≤ c * (∑ r, ∑ t, S r t) * ‖P‖ * ‖Q‖ := by
        gcongr with r _ t _
        exact (hS r t x hx y hy).1
  · calc |a x P Q - a y P Q|
        ≤ c * (∑ r, ∑ t, |a x (E r) (E t) - a y (E r) (E t)|) * ‖P‖ * ‖Q‖ :=
          hBB' (a x) (a y) P Q
      _ ≤ c * (∑ r, ∑ t, S r t * ‖x - y‖ ^ α) * ‖P‖ * ‖Q‖ := by
        gcongr with r _ t _
        exact (hS r t x hx y hy).2
      _ = c * (∑ r, ∑ t, S r t) * ‖x - y‖ ^ α * ‖P‖ * ‖Q‖ := by
        simp only [← Finset.sum_mul]
        ring

private theorem linearFormFamily_continuousAt : ∀ (n ℓ : ℕ) (U : Set (EuclideanSpace ℝ (Fin n))) (Φ : EuclideanSpace ℝ (Fin n) → (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin ℓ)) →L[ℝ] ℝ) (s : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (B : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin ℓ)) (x₀ : EuclideanSpace ℝ (Fin n)), IsOpen U → (∀ P : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin ℓ), ContinuousOn (fun x => Φ x P) U) → s x₀ ∈ U → ContinuousAt s x₀ → ContinuousAt B x₀ → ContinuousAt (fun x => Φ (s x) (B x)) x₀ := by
  intro n ℓ U Φ s B x₀ hU hΦ hs₀ hs hB

  let b := Module.finBasis ℝ (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin ℓ))

  have hexp : (fun x => Φ (s x) (B x)) = fun x => ∑ r, b.repr (B x) r * Φ (s x) (b r) := by
    funext x
    conv_lhs => rw [← b.sum_repr (B x)]
    simp only [map_sum, map_smul, smul_eq_mul]

  have hc : ∀ r, ContinuousAt (fun x => b.repr (B x) r) x₀ := fun r =>
    (b.coord r).continuous_of_finiteDimensional.continuousAt.comp hB

  have hΦr : ∀ r, ContinuousAt (fun x => Φ (s x) (b r)) x₀ := fun r =>
    ((hΦ (b r)).continuousAt (hU.mem_nhds hs₀)).comp hs

  rw [hexp]
  exact tendsto_finsetSum _ fun r _ => (hc r).mul (hΦr r)

private theorem bilinearFormFamily_continuousAt : ∀ (n ℓ : ℕ) (U : Set (EuclideanSpace ℝ (Fin n))) (a : EuclideanSpace ℝ (Fin n) → (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin ℓ)) →L[ℝ] (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin ℓ)) →L[ℝ] ℝ) (s : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (A B : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin ℓ)) (x₀ : EuclideanSpace ℝ (Fin n)), IsOpen U → (∀ P Q : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin ℓ), ContinuousOn (fun x => a x P Q) U) → s x₀ ∈ U → ContinuousAt s x₀ → ContinuousAt A x₀ → ContinuousAt B x₀ → ContinuousAt (fun x => a (s x) (A x) (B x)) x₀ := by
  intro n ℓ U a s A B x₀ hU ha hsU hs hA hB


  let b := Module.finBasis ℝ (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin ℓ))
  have hc : ∀ r, Continuous fun P : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin ℓ) => b.repr P r := fun r =>
    (b.coord r).continuous_of_finiteDimensional

  have hexp : ∀ x, a (s x) (A x) (B x) = ∑ r, b.repr (A x) r * a (s x) (b r) (B x) := by
    intro x
    conv_lhs => rw [← b.sum_repr (A x)]
    simp only [map_sum, map_smul, _root_.sum_apply, _root_.smul_apply, smul_eq_mul]
  simp only [hexp]


  refine tendsto_finsetSum _ fun r _ => ((hc r).continuousAt.comp hA).mul ?_
  exact linearFormFamily_continuousAt n ℓ U (fun y => a y (b r)) s B x₀
    hU (fun P => ha (b r) P) hsU hs hB

private theorem shifted_linear_weak_identity : ∀ (n ℓ : ℕ) (U : Set (EuclideanSpace ℝ (Fin n))) (a : EuclideanSpace ℝ (Fin n) → (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin ℓ)) →L[ℝ] (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin ℓ)) →L[ℝ] ℝ) (Φ : EuclideanSpace ℝ (Fin n) → (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin ℓ)) →L[ℝ] ℝ) (v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin ℓ)) (h : EuclideanSpace ℝ (Fin n)) (η : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin ℓ)), (∀ ζ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin ℓ), ContDiff ℝ 1 ζ → HasCompactSupport ζ → tsupport ζ ⊆ U → ∫ x in U, a x (fderiv ℝ v x) (fderiv ℝ ζ x) = ∫ x in U, Φ x (fderiv ℝ ζ x)) → ContDiff ℝ 1 η → HasCompactSupport η → (∀ x ∈ tsupport η, x + h ∈ U) → ∫ x, a (x + h) (fderiv ℝ v (x + h)) (fderiv ℝ η x) = ∫ x, Φ (x + h) (fderiv ℝ η x) := by
  intro n ℓ U a Φ v h η hweak hη hηc hηU

  have hζC : ContDiff ℝ 1 (fun y => η (y - h)) := hη.comp (contDiff_id.sub contDiff_const)
  have hζc : HasCompactSupport (fun y => η (y - h)) := hηc.comp_homeomorph (Homeomorph.subRight h)

  have hζU : tsupport (fun y => η (y - h)) ⊆ U := fun y hy => by
    simpa only [sub_add_cancel] using
      hηU (y - h) (tsupport_comp_subset_preimage η (continuous_id.sub continuous_const) hy)

  have h3 := hweak (fun y => η (y - h)) hζC hζc hζU
  simp only [fderiv_comp_sub] at h3

  have hvan : ∀ y, y ∉ U → fderiv ℝ η (y - h) = 0 := fun y hy =>
    image_eq_zero_of_notMem_tsupport fun hmem => hy (by
      simpa only [sub_add_cancel] using hηU (y - h) (tsupport_fderiv_subset ℝ hmem))
  have hL : ∫ y in U, a y (fderiv ℝ v y) (fderiv ℝ η (y - h)) =
      ∫ y, a y (fderiv ℝ v y) (fderiv ℝ η (y - h)) :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => by rw [hvan y hy, map_zero]
  have hR : ∫ y in U, Φ y (fderiv ℝ η (y - h)) = ∫ y, Φ y (fderiv ℝ η (y - h)) :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => by rw [hvan y hy, map_zero]

  have e1 := integral_add_right_eq_self (μ := volume)
    (fun y => a y (fderiv ℝ v y) (fderiv ℝ η (y - h))) h
  have e2 := integral_add_right_eq_self (μ := volume) (fun y => Φ y (fderiv ℝ η (y - h))) h
  simp only [add_sub_cancel_right] at e1 e2
  rw [e1, e2, ← hL, ← hR]
  exact h3

private theorem integrable_of_continuousAt_compact_support : ∀ (n : ℕ) (F : EuclideanSpace ℝ (Fin n) → ℝ) (K : Set (EuclideanSpace ℝ (Fin n))), IsCompact K → (∀ x ∈ K, ContinuousAt F x) → (∀ x, x ∉ K → F x = 0) → Integrable F := by
  intro n F K hK hcont hzero


  have hF : Continuous F := by
    refine continuous_iff_continuousAt.2 fun x => ?_
    by_cases hx : x ∈ K
    · exact hcont x hx
    · have hev : (fun _ => (0 : ℝ)) =ᶠ[𝓝 x] F := by
        filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hx] with y hy
        exact (hzero y hy).symm
      exact continuousAt_const.congr hev

  exact hF.integrable_of_hasCompactSupport (HasCompactSupport.intro hK hzero)

private theorem fderiv_diff_quot_eq : ∀ (n ℓ : ℕ) (v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin ℓ)) (e x : EuclideanSpace ℝ (Fin n)) (d : ℝ), DifferentiableAt ℝ v x → DifferentiableAt ℝ v (x + d • e) → fderiv ℝ (fun z => d⁻¹ • (v (z + d • e) - v z)) x = d⁻¹ • (fderiv ℝ v (x + d • e) - fderiv ℝ v x) := by
  intro n ℓ v e x d hx hxd
  have hg : DifferentiableAt ℝ (fun z => v (z + d • e)) x :=
    hxd.comp x (differentiableAt_id.add_const (d • e))
  rw [fderiv_fun_const_smul (hg.fun_sub hx) d⁻¹, fderiv_fun_sub hg hx,
    fderiv_comp_add_right (d • e)]

private theorem linearSystem_diff_quot_weak_eq : ∀ (n ℓ : ℕ) (U : Set (EuclideanSpace ℝ (Fin n))) (a : EuclideanSpace ℝ (Fin n) → (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin ℓ)) →L[ℝ] (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin ℓ)) →L[ℝ] ℝ) (Φ : EuclideanSpace ℝ (Fin n) → (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin ℓ)) →L[ℝ] ℝ) (v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin ℓ)) (xb e : EuclideanSpace ℝ (Fin n)) (R d : ℝ), IsOpen U → 0 < R → closedBall xb (4 * R) ⊆ U → ‖e‖ ≤ 1 → d ≠ 0 → |d| < R → (∀ P Q : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin ℓ), ContinuousOn (fun x => a x P Q) U) → (∀ P : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin ℓ), ContinuousOn (fun x => Φ x P) U) → ContDiffOn ℝ 1 v U → (∀ ζ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin ℓ), ContDiff ℝ 1 ζ → HasCompactSupport ζ → tsupport ζ ⊆ U → ∫ x in U, a x (fderiv ℝ v x) (fderiv ℝ ζ x) = ∫ x in U, Φ x (fderiv ℝ ζ x)) → ∃ Ψ : EuclideanSpace ℝ (Fin n) → (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin ℓ)) →L[ℝ] ℝ, (∀ (x : EuclideanSpace ℝ (Fin n)) (P : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin ℓ)), Ψ x P = d⁻¹ * (Φ (x + d • e) P - Φ x P) - d⁻¹ * (a (x + d • e) (fderiv ℝ v (x + d • e)) P - a x (fderiv ℝ v (x + d • e)) P)) ∧ ∀ ζ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin ℓ), ContDiff ℝ 1 ζ → HasCompactSupport ζ → tsupport ζ ⊆ ball xb (2 * R) → ∫ x in ball xb (2 * R), a x (fderiv ℝ (fun z => d⁻¹ • (v (z + d • e) - v z)) x) (fderiv ℝ ζ x) = ∫ x in ball xb (2 * R), Ψ x (fderiv ℝ ζ x) := by
  intro n ℓ U a Φ v xb e R d hU hR hball he hd hdR ha hΦ hv hweak


  obtain ⟨Ψ, hΨ⟩ : ∃ Ψ : EuclideanSpace ℝ (Fin n) → (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin ℓ)) →L[ℝ] ℝ, ∀ (x : EuclideanSpace ℝ (Fin n)) (P : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin ℓ)),
      Ψ x P = d⁻¹ * (Φ (x + d • e) P - Φ x P) -
        d⁻¹ * (a (x + d • e) (fderiv ℝ v (x + d • e)) P - a x (fderiv ℝ v (x + d • e)) P) :=
    ⟨fun x => d⁻¹ • (Φ (x + d • e) - Φ x) -
        d⁻¹ • (a (x + d • e) (fderiv ℝ v (x + d • e)) - a x (fderiv ℝ v (x + d • e))),
      fun x P => by simp only [sub_apply, smul_apply, smul_eq_mul]⟩
  refine ⟨Ψ, hΨ, fun ζ hζ hζc hζB => ?_⟩

  have hde : ‖d • e‖ < R := by
    rw [norm_smul, Real.norm_eq_abs]
    calc |d| * ‖e‖ ≤ |d| * 1 := mul_le_mul_of_nonneg_left he (abs_nonneg d)
      _ < R := by rwa [mul_one]
  have hBU : ∀ x ∈ ball xb (2 * R), x ∈ U := fun x hx =>
    hball (mem_closedBall.2 (by linarith [mem_ball.1 hx]))
  have hBU' : ∀ x ∈ ball xb (2 * R), x + d • e ∈ U := by
    intro x hx
    refine hball (mem_closedBall.2 ?_)
    have h1 : dist (x + d • e) x = ‖d • e‖ := by rw [dist_eq_norm, add_sub_cancel_left]
    linarith [dist_triangle (x + d • e) x xb, mem_ball.1 hx]

  have hvd : ∀ y ∈ U, DifferentiableAt ℝ v y := fun y hy =>
    (hv.differentiableOn one_ne_zero y hy).differentiableAt (hU.mem_nhds hy)
  have hDv : ∀ y ∈ U, ContinuousAt (fderiv ℝ v) y := fun y hy =>
    (hv.continuousOn_fderiv_of_isOpen hU le_rfl).continuousAt (hU.mem_nhds hy)
  have hsh : ∀ x : EuclideanSpace ℝ (Fin n), ContinuousAt (fun y : EuclideanSpace ℝ (Fin n) => y + d • e) x := fun x =>
    (continuous_id.add continuous_const).continuousAt

  have hK : IsCompact (tsupport ζ) := hζc
  have hDζ : Continuous (fderiv ℝ ζ) := hζ.continuous_fderiv one_ne_zero
  have hDζ0 : ∀ x, x ∉ tsupport ζ → fderiv ℝ ζ x = 0 := fun x hx =>
    fderiv_of_notMem_tsupport ℝ hx
  have hKU : ∀ x ∈ tsupport ζ, x ∈ U := fun x hx => hBU x (hζB hx)
  have hKU' : ∀ x ∈ tsupport ζ, x + d • e ∈ U := fun x hx => hBU' x (hζB hx)


  have hf1 : Integrable (fun x => a x (fderiv ℝ v x) (fderiv ℝ ζ x)) :=
    integrable_of_continuousAt_compact_support n _ _ hK
      (fun x hx => bilinearFormFamily_continuousAt n ℓ U a (fun y => y)
        (fderiv ℝ v) (fderiv ℝ ζ) x hU ha (hKU x hx) (continuousAt_id' x) (hDv x (hKU x hx))
        hDζ.continuousAt)
      (fun x hx => by rw [hDζ0 x hx, map_zero])
  have hg1 : Integrable (fun x => Φ x (fderiv ℝ ζ x)) :=
    integrable_of_continuousAt_compact_support n _ _ hK
      (fun x hx => linearFormFamily_continuousAt n ℓ U Φ (fun y => y)
        (fderiv ℝ ζ) x hU hΦ (hKU x hx) (continuousAt_id' x) hDζ.continuousAt)
      (fun x hx => by rw [hDζ0 x hx, map_zero])
  have hf2 : Integrable (fun x => a x (fderiv ℝ v (x + d • e)) (fderiv ℝ ζ x)) :=
    integrable_of_continuousAt_compact_support n _ _ hK
      (fun x hx => bilinearFormFamily_continuousAt n ℓ U a (fun y => y)
        (fun y => fderiv ℝ v (y + d • e)) (fderiv ℝ ζ) x hU ha (hKU x hx) (continuousAt_id' x)
        ((hDv _ (hKU' x hx)).comp_of_eq (hsh x) rfl) hDζ.continuousAt)
      (fun x hx => by rw [hDζ0 x hx, map_zero])
  have hf3 : Integrable (fun x => a (x + d • e) (fderiv ℝ v (x + d • e)) (fderiv ℝ ζ x)) :=
    integrable_of_continuousAt_compact_support n _ _ hK
      (fun x hx => bilinearFormFamily_continuousAt n ℓ U a
        (fun y => y + d • e) (fun y => fderiv ℝ v (y + d • e)) (fderiv ℝ ζ) x hU ha (hKU' x hx)
        (hsh x) ((hDv _ (hKU' x hx)).comp_of_eq (hsh x) rfl) hDζ.continuousAt)
      (fun x hx => by rw [hDζ0 x hx, map_zero])
  have hg3 : Integrable (fun x => Φ (x + d • e) (fderiv ℝ ζ x)) :=
    integrable_of_continuousAt_compact_support n _ _ hK
      (fun x hx => linearFormFamily_continuousAt n ℓ U Φ
        (fun y => y + d • e) (fderiv ℝ ζ) x hU hΦ (hKU' x hx) (hsh x) hDζ.continuousAt)
      (fun x hx => by rw [hDζ0 x hx, map_zero])

  have h7 : ∫ x, a x (fderiv ℝ v x) (fderiv ℝ ζ x) = ∫ x, Φ x (fderiv ℝ ζ x) := by
    have h := shifted_linear_weak_identity n ℓ U a Φ v 0 ζ hweak hζ hζc
      (fun x hx => by rw [add_zero]; exact hKU x hx)
    simpa only [add_zero] using h
  have h8 : ∫ x, a (x + d • e) (fderiv ℝ v (x + d • e)) (fderiv ℝ ζ x) =
      ∫ x, Φ (x + d • e) (fderiv ℝ ζ x) :=
    shifted_linear_weak_identity n ℓ U a Φ v (d • e) ζ hweak hζ hζc hKU'



  have hlhs : ∫ x in ball xb (2 * R), a x (fderiv ℝ (fun z => d⁻¹ • (v (z + d • e) - v z)) x)
      (fderiv ℝ ζ x) = d⁻¹ * ((∫ x, a x (fderiv ℝ v (x + d • e)) (fderiv ℝ ζ x)) -
        ∫ x, a x (fderiv ℝ v x) (fderiv ℝ ζ x)) := by
    have hEq : EqOn
        (fun x => a x (fderiv ℝ (fun z => d⁻¹ • (v (z + d • e) - v z)) x) (fderiv ℝ ζ x))
        (fun x => d⁻¹ * (a x (fderiv ℝ v (x + d • e)) (fderiv ℝ ζ x) -
          a x (fderiv ℝ v x) (fderiv ℝ ζ x))) (ball xb (2 * R)) := by
      intro x hx
      simp only
      rw [fderiv_diff_quot_eq n ℓ v e x d (hvd x (hBU x hx))
        (hvd _ (hBU' x hx)), map_smul, map_sub, smul_apply, sub_apply, smul_eq_mul]
    have hzero : ∀ x, x ∉ ball xb (2 * R) → d⁻¹ * (a x (fderiv ℝ v (x + d • e)) (fderiv ℝ ζ x) -
        a x (fderiv ℝ v x) (fderiv ℝ ζ x)) = 0 := by
      intro x hx
      rw [hDζ0 x fun h => hx (hζB h), map_zero, map_zero, sub_zero, mul_zero]
    rw [setIntegral_congr_fun measurableSet_ball hEq,
      setIntegral_eq_integral_of_forall_compl_eq_zero hzero, integral_const_mul,
      integral_sub hf2 hf1]
  have hrhs : ∫ x in ball xb (2 * R), Ψ x (fderiv ℝ ζ x) =
      d⁻¹ * ((∫ x, Φ (x + d • e) (fderiv ℝ ζ x)) - ∫ x, Φ x (fderiv ℝ ζ x)) -
        d⁻¹ * ((∫ x, a (x + d • e) (fderiv ℝ v (x + d • e)) (fderiv ℝ ζ x)) -
          ∫ x, a x (fderiv ℝ v (x + d • e)) (fderiv ℝ ζ x)) := by
    have hzero : ∀ x, x ∉ ball xb (2 * R) → Ψ x (fderiv ℝ ζ x) = 0 := by
      intro x hx
      rw [hDζ0 x fun h => hx (hζB h), map_zero]
    have hI1 : Integrable fun x => d⁻¹ * (Φ (x + d • e) (fderiv ℝ ζ x) - Φ x (fderiv ℝ ζ x)) :=
      (hg3.sub hg1).const_mul _
    have hI2 : Integrable fun x => d⁻¹ * (a (x + d • e) (fderiv ℝ v (x + d • e)) (fderiv ℝ ζ x) -
        a x (fderiv ℝ v (x + d • e)) (fderiv ℝ ζ x)) :=
      (hf3.sub hf2).const_mul _
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero hzero]
    simp only [hΨ]
    rw [integral_sub hI1 hI2, integral_const_mul, integral_const_mul, integral_sub hg3 hg1,
      integral_sub hf3 hf2]

  rw [hlhs, hrhs, h7, ← h8]
  ring

private theorem fderiv_compact_ball_bounds : ∀ (E F : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] (α : ℝ) (U K : Set E) (g : E → F), IsOpen U → IsCompact K → K ⊆ U → ContDiffOn ℝ 1 g U → (∃ C : ℝ, ∀ x ∈ K, ∀ y ∈ K, ‖iteratedFDeriv ℝ 1 g x - iteratedFDeriv ℝ 1 g y‖ ≤ C * ‖x - y‖ ^ α) → ∃ S H : ℝ, 0 ≤ S ∧ 0 ≤ H ∧ (∀ x ∈ K, ‖fderiv ℝ g x‖ ≤ S) ∧ ∀ x ∈ K, ∀ y ∈ K, ‖fderiv ℝ g x - fderiv ℝ g y‖ ≤ H * ‖x - y‖ ^ α := by
  intro E F _ _ _ _ α U K g hU hK hKU hg hC
  obtain ⟨C, hC⟩ := hC

  have h1 : ∀ z, iteratedFDeriv ℝ 1 g z = (continuousMultilinearCurryFin1 ℝ E F).symm (fderiv ℝ g z) := by
    intro z
    ext m
    simp [iteratedFDeriv_one_apply]

  have h2 : ∀ x y, ‖fderiv ℝ g x - fderiv ℝ g y‖ = ‖iteratedFDeriv ℝ 1 g x - iteratedFDeriv ℝ 1 g y‖ := by
    intro x y
    rw [h1 x, h1 y, ← map_sub, LinearIsometryEquiv.norm_map]

  obtain ⟨S₀, hS₀⟩ := hK.exists_bound_of_continuousOn
    ((hg.continuousOn_fderiv_of_isOpen hU le_rfl).mono hKU)

  refine ⟨max S₀ 0, max C 0, le_max_right _ _, le_max_right _ _,
    fun x hx => (hS₀ x hx).trans (le_max_left _ _), fun x hx y hy => ?_⟩
  rw [h2 x y]
  exact (hC x hx y hy).trans
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (norm_nonneg _) _))

private theorem diff_quot_mean_value_holder_bound : ∀ (E F : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] (α : ℝ) (U : Set E) (g : E → F) (xb e : E) (R S H d : ℝ), IsOpen U → closedBall xb (4 * R) ⊆ U → ‖e‖ ≤ 1 → DifferentiableOn ℝ g U → (∀ z ∈ closedBall xb (4 * R), ‖fderiv ℝ g z‖ ≤ S) → (∀ z ∈ closedBall xb (4 * R), ∀ w ∈ closedBall xb (4 * R), ‖fderiv ℝ g z - fderiv ℝ g w‖ ≤ H * ‖z - w‖ ^ α) → d ≠ 0 → |d| < R → ∀ x ∈ ball xb (2 * R), ∀ y ∈ ball xb (2 * R), ‖d⁻¹ • (g (x + d • e) - g x)‖ ≤ S ∧ ‖d⁻¹ • (g (x + d • e) - g x) - d⁻¹ • (g (y + d • e) - g y)‖ ≤ H * ‖x - y‖ ^ α := by
  intro E F _ _ _ _ α U g xb e R S H d hU hKU he hg hS hH hd hdR x hx y hy
  have hdpos : 0 < |d| := abs_pos.mpr hd

  have hgeo : ∀ z ∈ ball xb (2 * R), ∀ s : ℝ, |s| ≤ |d| → z + s • e ∈ closedBall xb (4 * R) := by
    intro z hz s hs
    rw [mem_ball, dist_eq_norm] at hz
    rw [mem_closedBall, dist_eq_norm]
    have hse : ‖s • e‖ ≤ |d| := by
      rw [norm_smul, Real.norm_eq_abs]
      calc |s| * ‖e‖ ≤ |d| * 1 := mul_le_mul hs he (norm_nonneg e) (abs_nonneg d)
        _ = |d| := mul_one _
    calc ‖z + s • e - xb‖ = ‖(z - xb) + s • e‖ := by congr 1; abel
      _ ≤ ‖z - xb‖ + ‖s • e‖ := norm_add_le _ _
      _ ≤ 4 * R := by linarith [abs_nonneg d]

  have hdiff : ∀ z ∈ closedBall xb (4 * R), DifferentiableAt ℝ g z := fun z hz =>
    (hg z (hKU hz)).differentiableAt (hU.mem_nhds (hKU hz))
  have hx0 : x ∈ closedBall xb (4 * R) := by
    have h := hgeo x hx 0 (by simp)
    rwa [zero_smul, add_zero] at h
  constructor
  · have hmv : ‖g (x + d • e) - g x‖ ≤ S * ‖x + d • e - x‖ :=
      (convex_closedBall xb (4 * R)).norm_image_sub_le_of_norm_fderiv_le hdiff hS hx0
        (hgeo x hx d le_rfl)
    have hS0 : 0 ≤ S := (norm_nonneg _).trans (hS x hx0)
    have hde : ‖d • e‖ ≤ |d| := by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_of_le_one_right (abs_nonneg d) he
    rw [add_sub_cancel_left] at hmv
    rw [norm_smul, norm_inv, Real.norm_eq_abs, inv_mul_le_iff₀ hdpos]
    calc ‖g (x + d • e) - g x‖ ≤ S * ‖d • e‖ := hmv
      _ ≤ S * |d| := mul_le_mul_of_nonneg_left hde hS0
      _ = |d| * S := mul_comm _ _
  · have hI : ∀ s ∈ uIcc (0 : ℝ) d, |s| ≤ |d| := by
      intro s hs
      simpa using Set.abs_sub_left_of_mem_uIcc hs
    have hlin : ∀ (z : E) (s : ℝ), HasDerivAt (fun σ : ℝ => z + σ • e) e s := by
      intro z s
      simpa using ((hasDerivAt_id s).smul_const e).const_add z
    have hderiv : ∀ s ∈ uIcc (0 : ℝ) d, HasDerivWithinAt
        (fun σ : ℝ => g (x + σ • e) - g (y + σ • e))
        (fderiv ℝ g (x + s • e) e - fderiv ℝ g (y + s • e) e) (uIcc (0 : ℝ) d) s := by
      intro s hs
      have hxs := hdiff _ (hgeo x hx s (hI s hs))
      have hys := hdiff _ (hgeo y hy s (hI s hs))
      exact ((hxs.hasFDerivAt.comp_hasDerivAt s (hlin x s)).sub
        (hys.hasFDerivAt.comp_hasDerivAt s (hlin y s))).hasDerivWithinAt
    have hbound : ∀ s ∈ uIcc (0 : ℝ) d,
        ‖fderiv ℝ g (x + s • e) e - fderiv ℝ g (y + s • e) e‖ ≤ H * ‖x - y‖ ^ α := by
      intro s hs
      have hxy : x + s • e - (y + s • e) = x - y := add_sub_add_right_eq_sub x y (s • e)
      calc ‖fderiv ℝ g (x + s • e) e - fderiv ℝ g (y + s • e) e‖
          = ‖(fderiv ℝ g (x + s • e) - fderiv ℝ g (y + s • e)) e‖ := by rw [sub_apply]
        _ ≤ ‖fderiv ℝ g (x + s • e) - fderiv ℝ g (y + s • e)‖ * ‖e‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ ‖fderiv ℝ g (x + s • e) - fderiv ℝ g (y + s • e)‖ :=
            mul_le_of_le_one_right (norm_nonneg _) he
        _ ≤ H * ‖x + s • e - (y + s • e)‖ ^ α :=
            hH _ (hgeo x hx s (hI s hs)) _ (hgeo y hy s (hI s hs))
        _ = H * ‖x - y‖ ^ α := by rw [hxy]
    have hmv := (convex_uIcc (0 : ℝ) d).norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hbound
      Set.left_mem_uIcc Set.right_mem_uIcc
    simp only [zero_smul, add_zero, sub_zero, Real.norm_eq_abs] at hmv
    have hrw : d⁻¹ • (g (x + d • e) - g x) - d⁻¹ • (g (y + d • e) - g y) =
        d⁻¹ • ((g (x + d • e) - g (y + d • e)) - (g x - g y)) := by
      rw [← smul_sub]; congr 1; abel
    rw [hrw, norm_smul, norm_inv, Real.norm_eq_abs, inv_mul_le_iff₀ hdpos]
    calc ‖(g (x + d • e) - g (y + d • e)) - (g x - g y)‖ ≤ H * ‖x - y‖ ^ α * |d| := hmv
      _ = |d| * (H * ‖x - y‖ ^ α) := mul_comm _ _

private theorem linearForm_basis_coord_bound : ∀ (L : Type) [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L], ∃ (N : ℕ) (b : Fin N → L) (C : ℝ), 0 ≤ C ∧ (∀ (f : L → ℝ) (m : ℝ), IsLinearMap ℝ f → 0 ≤ m → (∀ r, |f (b r)| ≤ m) → ∀ P, |f P| ≤ C * m * ‖P‖) ∧ ∀ (β : L → L → ℝ) (m : ℝ), (∀ P, IsLinearMap ℝ (fun Q => β Q P)) → (∀ Q, IsLinearMap ℝ (β Q)) → 0 ≤ m → (∀ r t, |β (b r) (b t)| ≤ m) → ∀ Q P, |β Q P| ≤ C * m * ‖Q‖ * ‖P‖ := by
  intro L _ _ _

  obtain ⟨N, ⟨b⟩⟩ : ∃ N : ℕ, Nonempty (Module.Basis (Fin N) ℝ L) :=
    ⟨_, ⟨Module.finBasis ℝ L⟩⟩


  obtain ⟨c, hc0, hcoord⟩ : ∃ c : ℝ, 0 ≤ c ∧ ∀ r P, |b.repr P r| ≤ c * ‖P‖ := by
    let π : Fin N → L →L[ℝ] ℝ := fun r => LinearMap.toContinuousLinearMap (b.coord r)
    refine ⟨∑ r, ‖π r‖, Finset.sum_nonneg fun r _ => norm_nonneg _, fun r P => ?_⟩
    have hπ : π r P = b.repr P r := by simp [π]
    calc |b.repr P r| = ‖π r P‖ := by rw [hπ, Real.norm_eq_abs]
      _ ≤ ‖π r‖ * ‖P‖ := (π r).le_opNorm P
      _ ≤ (∑ t, ‖π t‖) * ‖P‖ := mul_le_mul_of_nonneg_right
          (Finset.single_le_sum (fun t _ => norm_nonneg (π t)) (Finset.mem_univ r)) (norm_nonneg P)

  have hexp : ∀ f : L → ℝ, IsLinearMap ℝ f → ∀ P, f P = ∑ r, b.repr P r * f (b r) := by
    intro f hf P
    calc f P = IsLinearMap.mk' f hf (∑ r, b.repr P r • b r) := by
          rw [b.sum_repr, IsLinearMap.mk'_apply]
      _ = ∑ r, b.repr P r * f (b r) := by
          simp only [map_sum, map_smul, IsLinearMap.mk'_apply, smul_eq_mul]

  have hlin : ∀ (f : L → ℝ) (m : ℝ), IsLinearMap ℝ f → 0 ≤ m → (∀ r, |f (b r)| ≤ m) →
      ∀ P, |f P| ≤ N * c * m * ‖P‖ := by
    intro f m hf hm hb P
    rw [hexp f hf P]
    calc |∑ r, b.repr P r * f (b r)| ≤ ∑ r, |b.repr P r * f (b r)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _r : Fin N, c * ‖P‖ * m := by
          gcongr with r
          rw [abs_mul]
          exact mul_le_mul (hcoord r P) (hb r) (abs_nonneg _) (by positivity)
      _ = N * c * m * ‖P‖ := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring


  have hbil : ∀ (β : L → L → ℝ) (m : ℝ), (∀ P, IsLinearMap ℝ (fun Q => β Q P)) →
      (∀ Q, IsLinearMap ℝ (β Q)) → 0 ≤ m → (∀ r t, |β (b r) (b t)| ≤ m) →
      ∀ Q P, |β Q P| ≤ N * c * (N * c) * m * ‖Q‖ * ‖P‖ := by
    intro β m hβ₁ hβ₂ hm hb Q P
    have hr : ∀ r, |β (b r) P| ≤ N * c * m * ‖P‖ := fun r =>
      hlin (β (b r)) m (hβ₂ (b r)) hm (hb r) P
    calc |β Q P| ≤ N * c * (N * c * m * ‖P‖) * ‖Q‖ :=
          hlin (fun Q => β Q P) (N * c * m * ‖P‖) (hβ₁ P) (by positivity) hr Q
      _ = N * c * (N * c) * m * ‖Q‖ * ‖P‖ := by ring

  refine ⟨N, b, N * c + N * c * (N * c), by positivity, fun f m hf hm hb P => ?_,
    fun β m hβ₁ hβ₂ hm hb Q P => ?_⟩
  · calc |f P| ≤ N * c * m * ‖P‖ := hlin f m hf hm hb P
      _ ≤ (N * c + N * c * (N * c)) * m * ‖P‖ := by
          rw [add_mul, add_mul]
          exact le_add_of_nonneg_right (by positivity)
  · calc |β Q P| ≤ N * c * (N * c) * m * ‖Q‖ * ‖P‖ := hbil β m hβ₁ hβ₂ hm hb Q P
      _ ≤ (N * c + N * c * (N * c)) * m * ‖Q‖ * ‖P‖ := by
          rw [add_mul, add_mul, add_mul]
          exact le_add_of_nonneg_left (by positivity)

private theorem linearSystem_diff_quot_c1_holder_bounds : ∀ (n ℓ : ℕ) (α : ℝ) (U : Set (EuclideanSpace ℝ (Fin n))) (v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin ℓ)) (xb e : EuclideanSpace ℝ (Fin n)) (R : ℝ), IsOpen U → 0 < R → closedBall xb (4 * R) ⊆ U → ‖e‖ ≤ 1 → isLocallyHolderCkAlpha 1 α v U → ∃ S : ℝ, ∀ d : ℝ, d ≠ 0 → |d| < R → (∀ x ∈ ball xb (2 * R), ‖d⁻¹ • (v (x + d • e) - v x)‖ ≤ S) ∧ ContDiffOn ℝ 1 (fun z => d⁻¹ • (v (z + d • e) - v z)) (ball xb (2 * R)) ∧ (∀ x ∈ ball xb (2 * R), fderiv ℝ (fun z => d⁻¹ • (v (z + d • e) - v z)) x = d⁻¹ • (fderiv ℝ v (x + d • e) - fderiv ℝ v x)) ∧ ∃ K : ℝ, ∀ x ∈ ball xb (2 * R), ∀ y ∈ ball xb (2 * R), ‖fderiv ℝ (fun z => d⁻¹ • (v (z + d • e) - v z)) x - fderiv ℝ (fun z => d⁻¹ • (v (z + d • e) - v z)) y‖ ≤ K * ‖x - y‖ ^ α := by
  intro n ℓ α U v xb e R hU hR hsub he hv

  have hC1 : ContDiffOn ℝ 1 v U := by simpa using hv.1
  have hK0 : IsCompact (closedBall xb (4 * R)) := isCompact_closedBall xb (4 * R)


  obtain ⟨Sv, Hv, -, -, hSv, hHv⟩ :=
    fderiv_compact_ball_bounds (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin ℓ)) α U (closedBall xb (4 * R)) v hU hK0
      hsub hC1 (hv.2 _ hK0 hsub)
  refine ⟨Sv, fun d hd hdR => ?_⟩

  have hgeom : ∀ z ∈ ball xb (2 * R), ∀ s : ℝ, |s| ≤ |d| → z + s • e ∈ closedBall xb (4 * R) := by
    intro z hz s hs
    rw [mem_ball, dist_eq_norm] at hz
    rw [mem_closedBall, dist_eq_norm]
    have hse : ‖s • e‖ ≤ |d| := by
      rw [norm_smul, Real.norm_eq_abs]
      exact (mul_le_of_le_one_right (abs_nonneg s) he).trans hs
    calc ‖z + s • e - xb‖ = ‖(z - xb) + s • e‖ := by rw [sub_add_eq_add_sub]
      _ ≤ ‖z - xb‖ + ‖s • e‖ := norm_add_le _ _
      _ ≤ 4 * R := by linarith
  have hz0 : ∀ z ∈ ball xb (2 * R), z ∈ closedBall xb (4 * R) := fun z hz => by
    simpa using hgeom z hz 0 (by simp)
  have hzd : ∀ z ∈ ball xb (2 * R), z + d • e ∈ closedBall xb (4 * R) := fun z hz =>
    hgeom z hz d le_rfl

  have hdiff : DifferentiableOn ℝ v U := hC1.differentiableOn one_ne_zero
  have hmv := diff_quot_mean_value_holder_bound (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin ℓ)) α U v xb e R Sv Hv d hU hsub
    he hdiff hSv hHv hd hdR

  have hderiv : ∀ x ∈ ball xb (2 * R), HasFDerivAt (fun z => d⁻¹ • (v (z + d • e) - v z))
      (d⁻¹ • (fderiv ℝ v (x + d • e) - fderiv ℝ v x)) x := by
    intro x hx
    have hxU : x ∈ U := hsub (hz0 x hx)
    have hxdU : x + d • e ∈ U := hsub (hzd x hx)
    have hv0 : DifferentiableAt ℝ v x := (hdiff x hxU).differentiableAt (hU.mem_nhds hxU)
    have hv1 : DifferentiableAt ℝ v (x + d • e) :=
      (hdiff _ hxdU).differentiableAt (hU.mem_nhds hxdU)
    have hcomp : HasFDerivAt (fun z => v (z + d • e)) (fderiv ℝ v (x + d • e)) x := by
      simpa [Function.comp_def] using
        hv1.hasFDerivAt.comp x ((hasFDerivAt_id x).add_const (d • e))
    exact (hcomp.sub hv0.hasFDerivAt).const_smul d⁻¹
  refine ⟨fun x hx => (hmv x hx x hx).1, ?_, fun x hx => (hderiv x hx).fderiv, ?_⟩
  · have hτ : ContDiffOn ℝ 1 (fun z : EuclideanSpace ℝ (Fin n) => z + d • e) (ball xb (2 * R)) :=
      (contDiff_id.add contDiff_const).contDiffOn
    have hτU : MapsTo (fun z : EuclideanSpace ℝ (Fin n) => z + d • e) (ball xb (2 * R)) U := fun z hz =>
      hsub (hzd z hz)
    have h1 : ContDiffOn ℝ 1 (fun z => v (z + d • e)) (ball xb (2 * R)) := hC1.comp hτ hτU
    have h2 : ContDiffOn ℝ 1 v (ball xb (2 * R)) := hC1.mono fun z hz => hsub (hz0 z hz)
    exact (h1.sub h2).const_smul d⁻¹
  · refine ⟨2 * Hv * |d|⁻¹, fun x hx y hy => ?_⟩
    rw [(hderiv x hx).fderiv, (hderiv y hy).fderiv]
    have heq : d⁻¹ • (fderiv ℝ v (x + d • e) - fderiv ℝ v x) -
        d⁻¹ • (fderiv ℝ v (y + d • e) - fderiv ℝ v y) =
        d⁻¹ • ((fderiv ℝ v (x + d • e) - fderiv ℝ v (y + d • e)) -
          (fderiv ℝ v x - fderiv ℝ v y)) :=
      (smul_sub _ _ _).symm.trans (by rw [sub_sub_sub_comm])
    have h1 := hHv _ (hzd x hx) _ (hzd y hy)
    rw [add_sub_add_right_eq_sub] at h1
    have h2 := hHv _ (hz0 x hx) _ (hz0 y hy)
    rw [heq, norm_smul, norm_inv, Real.norm_eq_abs]
    calc |d|⁻¹ * ‖(fderiv ℝ v (x + d • e) - fderiv ℝ v (y + d • e)) -
          (fderiv ℝ v x - fderiv ℝ v y)‖
        ≤ |d|⁻¹ * (Hv * ‖x - y‖ ^ α + Hv * ‖x - y‖ ^ α) :=
          mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add h1 h2))
            (inv_nonneg.2 (abs_nonneg d))
      _ = 2 * Hv * |d|⁻¹ * ‖x - y‖ ^ α := by ring

private theorem linearSystem_diff_quot_forcing_holder_bound : ∀ (n ℓ : ℕ) (α : ℝ) (U : Set (EuclideanSpace ℝ (Fin n))) (a : EuclideanSpace ℝ (Fin n) → (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin ℓ)) →L[ℝ] (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin ℓ)) →L[ℝ] ℝ) (Φ : EuclideanSpace ℝ (Fin n) → (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin ℓ)) →L[ℝ] ℝ) (v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin ℓ)) (xb e : EuclideanSpace ℝ (Fin n)) (R : ℝ), IsOpen U → 0 < R → closedBall xb (4 * R) ⊆ U → ‖e‖ ≤ 1 → (∀ P Q : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin ℓ), ContDiffOn ℝ 1 (fun x => a x P Q) U ∧ ∀ K : Set (EuclideanSpace ℝ (Fin n)), IsCompact K → K ⊆ U → ∃ C : ℝ, ∀ x ∈ K, ∀ y ∈ K, ‖iteratedFDeriv ℝ 1 (fun z => a z P Q) x - iteratedFDeriv ℝ 1 (fun z => a z P Q) y‖ ≤ C * ‖x - y‖ ^ α) → (∀ P : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin ℓ), ContDiffOn ℝ 1 (fun x => Φ x P) U ∧ ∀ K : Set (EuclideanSpace ℝ (Fin n)), IsCompact K → K ⊆ U → ∃ C : ℝ, ∀ x ∈ K, ∀ y ∈ K, ‖iteratedFDeriv ℝ 1 (fun z => Φ z P) x - iteratedFDeriv ℝ 1 (fun z => Φ z P) y‖ ≤ C * ‖x - y‖ ^ α) → isLocallyHolderCkAlpha 1 α v U → ∃ M : ℝ, ∀ d : ℝ, d ≠ 0 → |d| < R → ∀ x ∈ ball xb (2 * R), ∀ y ∈ ball xb (2 * R), ∀ P : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin ℓ), |(d⁻¹ * (Φ (x + d • e) P - Φ x P) - d⁻¹ * (a (x + d • e) (fderiv ℝ v (x + d • e)) P - a x (fderiv ℝ v (x + d • e)) P)) - (d⁻¹ * (Φ (y + d • e) P - Φ y P) - d⁻¹ * (a (y + d • e) (fderiv ℝ v (y + d • e)) P - a y (fderiv ℝ v (y + d • e)) P))| ≤ M * ‖x - y‖ ^ α * ‖P‖ := by
  intro n ℓ α U a Φ v xb e R hU hR hK0U he ha hΦ hv

  obtain ⟨N, b, C, hC, hD1, hD2⟩ :=
    linearForm_basis_coord_bound (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin ℓ))

  have hK0c : IsCompact (closedBall xb (4 * R)) := isCompact_closedBall xb (4 * R)
  have hAa : ∀ r t : Fin N, ∃ S H : ℝ, 0 ≤ S ∧ 0 ≤ H ∧
      (∀ z ∈ closedBall xb (4 * R), ‖fderiv ℝ (fun z => a z (b r) (b t)) z‖ ≤ S) ∧
      ∀ z ∈ closedBall xb (4 * R), ∀ w ∈ closedBall xb (4 * R),
        ‖fderiv ℝ (fun z => a z (b r) (b t)) z - fderiv ℝ (fun z => a z (b r) (b t)) w‖ ≤
          H * ‖z - w‖ ^ α := fun r t =>
    fderiv_compact_ball_bounds (EuclideanSpace ℝ (Fin n)) ℝ α U _ (fun z => a z (b r) (b t)) hU hK0c
      hK0U (ha (b r) (b t)).1 ((ha (b r) (b t)).2 _ hK0c hK0U)
  have hAΦ : ∀ r : Fin N, ∃ S H : ℝ, 0 ≤ S ∧ 0 ≤ H ∧
      (∀ z ∈ closedBall xb (4 * R), ‖fderiv ℝ (fun z => Φ z (b r)) z‖ ≤ S) ∧
      ∀ z ∈ closedBall xb (4 * R), ∀ w ∈ closedBall xb (4 * R),
        ‖fderiv ℝ (fun z => Φ z (b r)) z - fderiv ℝ (fun z => Φ z (b r)) w‖ ≤
          H * ‖z - w‖ ^ α := fun r =>
    fderiv_compact_ball_bounds (EuclideanSpace ℝ (Fin n)) ℝ α U _ (fun z => Φ z (b r)) hU hK0c
      hK0U (hΦ (b r)).1 ((hΦ (b r)).2 _ hK0c hK0U)
  obtain ⟨Sv, Hv, hSv0, hHv0, hSv, hHv⟩ :=
    fderiv_compact_ball_bounds (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin ℓ)) α U _ v hU hK0c hK0U
      (by simpa using hv.1) (hv.2 _ hK0c hK0U)
  choose Sa Ha hSa0 hHa0 hSa hHa using hAa
  choose SΦ HΦ hSΦ0 hHΦ0 hSΦ hHΦ using hAΦ

  set S' : ℝ := ∑ r, ∑ t, Sa r t + ∑ r, SΦ r
  set H : ℝ := ∑ r, ∑ t, Ha r t + ∑ r, HΦ r
  have hSa_sum0 : 0 ≤ ∑ r, ∑ t, Sa r t :=
    Finset.sum_nonneg fun r _ => Finset.sum_nonneg fun t _ => hSa0 r t
  have hHa_sum0 : 0 ≤ ∑ r, ∑ t, Ha r t :=
    Finset.sum_nonneg fun r _ => Finset.sum_nonneg fun t _ => hHa0 r t
  have hSΦ_sum0 : 0 ≤ ∑ r, SΦ r := Finset.sum_nonneg fun r _ => hSΦ0 r
  have hHΦ_sum0 : 0 ≤ ∑ r, HΦ r := Finset.sum_nonneg fun r _ => hHΦ0 r
  have hS'0 : 0 ≤ S' := add_nonneg hSa_sum0 hSΦ_sum0
  have hH0 : 0 ≤ H := add_nonneg hHa_sum0 hHΦ_sum0
  have hSa_le : ∀ r t, Sa r t ≤ S' := fun r t =>
    le_trans (Finset.single_le_sum (fun t _ => hSa0 r t) (Finset.mem_univ t))
      (le_trans (Finset.single_le_sum (f := fun r => ∑ t, Sa r t)
        (fun r _ => Finset.sum_nonneg fun t _ => hSa0 r t) (Finset.mem_univ r))
        (le_add_of_nonneg_right hSΦ_sum0))
  have hHa_le : ∀ r t, Ha r t ≤ H := fun r t =>
    le_trans (Finset.single_le_sum (fun t _ => hHa0 r t) (Finset.mem_univ t))
      (le_trans (Finset.single_le_sum (f := fun r => ∑ t, Ha r t)
        (fun r _ => Finset.sum_nonneg fun t _ => hHa0 r t) (Finset.mem_univ r))
        (le_add_of_nonneg_right hHΦ_sum0))
  have hSΦ_le : ∀ r, SΦ r ≤ S' := fun r =>
    le_trans (Finset.single_le_sum (fun r _ => hSΦ0 r) (Finset.mem_univ r))
      (le_add_of_nonneg_left hSa_sum0)
  have hHΦ_le : ∀ r, HΦ r ≤ H := fun r =>
    le_trans (Finset.single_le_sum (fun r _ => hHΦ0 r) (Finset.mem_univ r))
      (le_add_of_nonneg_left hHa_sum0)
  refine ⟨C * (H + H * Sv + S' * Hv), ?_⟩
  intro d hd hdR x hx y hy P

  have hshift : ∀ z ∈ ball xb (2 * R), z + d • e ∈ closedBall xb (4 * R) := by
    intro z hz
    rw [mem_closedBall]
    rw [mem_ball] at hz
    have h1 : dist (z + d • e) xb ≤ dist z xb + ‖d • e‖ := by
      rw [dist_eq_norm, dist_eq_norm]
      calc ‖z + d • e - xb‖ = ‖(z - xb) + d • e‖ := by congr 1; abel
        _ ≤ ‖z - xb‖ + ‖d • e‖ := norm_add_le _ _
    have h2 : ‖d • e‖ ≤ R := by
      rw [norm_smul, Real.norm_eq_abs]
      calc |d| * ‖e‖ ≤ |d| * 1 := mul_le_mul_of_nonneg_left he (abs_nonneg d)
        _ ≤ R := by linarith
    linarith
  have hxK := hshift x hx
  have hyK := hshift y hy
  set t : ℝ := ‖x - y‖ ^ α
  have ht0 : 0 ≤ t := Real.rpow_nonneg (norm_nonneg _) α
  set Qx := fderiv ℝ v (x + d • e)
  set Qy := fderiv ℝ v (y + d • e)
  have hQxb : ‖Qx‖ ≤ Sv := hSv _ hxK
  have hQxy : ‖Qx - Qy‖ ≤ Hv * t := by
    have := hHv _ hxK _ hyK
    rwa [add_sub_add_right_eq_sub] at this


  have hBa : ∀ r t', |d⁻¹ * (a (y + d • e) (b r) (b t') - a y (b r) (b t'))| ≤ S' ∧
      |d⁻¹ * (a (x + d • e) (b r) (b t') - a x (b r) (b t')) -
        d⁻¹ * (a (y + d • e) (b r) (b t') - a y (b r) (b t'))| ≤ H * t := by
    intro r t'
    have hB := diff_quot_mean_value_holder_bound (EuclideanSpace ℝ (Fin n)) ℝ α U
      (fun z => a z (b r) (b t')) xb e R S' H d hU hK0U he
      ((ha (b r) (b t')).1.differentiableOn one_ne_zero)
      (fun z hz => (hSa r t' z hz).trans (hSa_le r t'))
      (fun z hz w hw => (hHa r t' z hz w hw).trans
        (mul_le_mul_of_nonneg_right (hHa_le r t') (Real.rpow_nonneg (norm_nonneg _) α)))
      hd hdR
    refine ⟨?_, ?_⟩
    · simpa [smul_eq_mul, Real.norm_eq_abs] using (hB y hy y hy).1
    · simpa [smul_eq_mul, Real.norm_eq_abs] using (hB x hx y hy).2
  have hBΦ : ∀ r, |d⁻¹ * (Φ (x + d • e) (b r) - Φ x (b r)) -
      d⁻¹ * (Φ (y + d • e) (b r) - Φ y (b r))| ≤ H * t := by
    intro r
    have hB := diff_quot_mean_value_holder_bound (EuclideanSpace ℝ (Fin n)) ℝ α U
      (fun z => Φ z (b r)) xb e R S' H d hU hK0U he
      ((hΦ (b r)).1.differentiableOn one_ne_zero)
      (fun z hz => (hSΦ r z hz).trans (hSΦ_le r))
      (fun z hz w hw => (hHΦ r z hz w hw).trans
        (mul_le_mul_of_nonneg_right (hHΦ_le r) (Real.rpow_nonneg (norm_nonneg _) α)))
      hd hdR
    simpa [smul_eq_mul, Real.norm_eq_abs] using (hB x hx y hy).2

  let T : (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin ℓ)) → ℝ := fun P' =>
    d⁻¹ * (Φ (x + d • e) P' - Φ x P') - d⁻¹ * (Φ (y + d • e) P' - Φ y P')
  let β1 : (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin ℓ)) → (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin ℓ)) → ℝ := fun Q P' =>
    d⁻¹ * (a (x + d • e) Q P' - a x Q P') - d⁻¹ * (a (y + d • e) Q P' - a y Q P')
  let β2 : (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin ℓ)) → (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin ℓ)) → ℝ := fun Q P' =>
    d⁻¹ * (a (y + d • e) Q P' - a y Q P')
  have hTlin : IsLinearMap ℝ T := by
    constructor
    · intro P1 P2; simp only [T, map_add]; ring
    · intro c P1; simp only [T, map_smul, smul_eq_mul]; ring
  have hβ1l : ∀ P', IsLinearMap ℝ (fun Q => β1 Q P') := by
    intro P'; constructor
    · intro Q1 Q2; simp only [β1, map_add, add_apply]; ring
    · intro c Q1; simp only [β1, map_smul, smul_apply, smul_eq_mul]; ring
  have hβ1r : ∀ Q, IsLinearMap ℝ (β1 Q) := by
    intro Q; constructor
    · intro P1 P2; simp only [β1, map_add]; ring
    · intro c P1; simp only [β1, map_smul, smul_eq_mul]; ring
  have hβ2l : ∀ P', IsLinearMap ℝ (fun Q => β2 Q P') := by
    intro P'; constructor
    · intro Q1 Q2; simp only [β2, map_add, add_apply]; ring
    · intro c Q1; simp only [β2, map_smul, smul_apply, smul_eq_mul]; ring
  have hβ2r : ∀ Q, IsLinearMap ℝ (β2 Q) := by
    intro Q; constructor
    · intro P1 P2; simp only [β2, map_add]; ring
    · intro c P1; simp only [β2, map_smul, smul_eq_mul]; ring

  have hT : |T P| ≤ C * (H * t) * ‖P‖ :=
    hD1 T (H * t) hTlin (mul_nonneg hH0 ht0) (fun r => hBΦ r) P
  have hβ1 : |β1 Qx P| ≤ C * (H * t) * ‖Qx‖ * ‖P‖ :=
    hD2 β1 (H * t) hβ1l hβ1r (mul_nonneg hH0 ht0) (fun r t' => (hBa r t').2) Qx P
  have hβ2 : |β2 (Qx - Qy) P| ≤ C * S' * ‖Qx - Qy‖ * ‖P‖ :=
    hD2 β2 S' hβ2l hβ2r hS'0 (fun r t' => (hBa r t').1) (Qx - Qy) P

  have hid : (d⁻¹ * (Φ (x + d • e) P - Φ x P) - d⁻¹ * (a (x + d • e) Qx P - a x Qx P)) -
      (d⁻¹ * (Φ (y + d • e) P - Φ y P) - d⁻¹ * (a (y + d • e) Qy P - a y Qy P)) =
      T P - β1 Qx P - β2 (Qx - Qy) P := by
    simp only [T, β1, β2, map_sub, sub_apply]; ring

  rw [hid]
  have hP0 : 0 ≤ ‖P‖ := norm_nonneg P
  have hCH : 0 ≤ C * (H * t) := mul_nonneg hC (mul_nonneg hH0 ht0)
  have hCS : 0 ≤ C * S' := mul_nonneg hC hS'0
  have e1 : |β1 Qx P| ≤ C * (H * t) * Sv * ‖P‖ :=
    hβ1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hQxb hCH) hP0)
  have e2 : |β2 (Qx - Qy) P| ≤ C * S' * (Hv * t) * ‖P‖ :=
    hβ2.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hQxy hCS) hP0)
  calc |T P - β1 Qx P - β2 (Qx - Qy) P|
      ≤ |T P - β1 Qx P| + |β2 (Qx - Qy) P| := abs_sub _ _
    _ ≤ |T P| + |β1 Qx P| + |β2 (Qx - Qy) P| := by
        gcongr; exact abs_sub _ _
    _ ≤ C * (H * t) * ‖P‖ + C * (H * t) * Sv * ‖P‖ + C * S' * (Hv * t) * ‖P‖ := by
        gcongr
    _ = C * (H + H * Sv + S' * Hv) * t * ‖P‖ := by ring

private theorem linearSystem_diff_quot_uniform_bounds : ∀ (n ℓ : ℕ) (α : ℝ) (U : Set (EuclideanSpace ℝ (Fin n))) (a : EuclideanSpace ℝ (Fin n) → (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin ℓ)) →L[ℝ] (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin ℓ)) →L[ℝ] ℝ) (Φ : EuclideanSpace ℝ (Fin n) → (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin ℓ)) →L[ℝ] ℝ) (v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin ℓ)) (xb e : EuclideanSpace ℝ (Fin n)) (R : ℝ), 0 < α → α ≤ 1 → IsOpen U → 0 < R → closedBall xb (4 * R) ⊆ U → ‖e‖ ≤ 1 → (∀ P Q : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin ℓ), ContDiffOn ℝ 1 (fun x => a x P Q) U ∧ ∀ K : Set (EuclideanSpace ℝ (Fin n)), IsCompact K → K ⊆ U → ∃ C : ℝ, ∀ x ∈ K, ∀ y ∈ K, ‖iteratedFDeriv ℝ 1 (fun z => a z P Q) x - iteratedFDeriv ℝ 1 (fun z => a z P Q) y‖ ≤ C * ‖x - y‖ ^ α) → (∀ P : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin ℓ), ContDiffOn ℝ 1 (fun x => Φ x P) U ∧ ∀ K : Set (EuclideanSpace ℝ (Fin n)), IsCompact K → K ⊆ U → ∃ C : ℝ, ∀ x ∈ K, ∀ y ∈ K, ‖iteratedFDeriv ℝ 1 (fun z => Φ z P) x - iteratedFDeriv ℝ 1 (fun z => Φ z P) y‖ ≤ C * ‖x - y‖ ^ α) → isLocallyHolderCkAlpha 1 α v U → ∃ M : ℝ, ∀ d : ℝ, d ≠ 0 → |d| < R → (∀ x ∈ ball xb (2 * R), ‖d⁻¹ • (v (x + d • e) - v x)‖ ≤ M) ∧ ContDiffOn ℝ 1 (fun z => d⁻¹ • (v (z + d • e) - v z)) (ball xb (2 * R)) ∧ (∀ x ∈ ball xb (2 * R), fderiv ℝ (fun z => d⁻¹ • (v (z + d • e) - v z)) x = d⁻¹ • (fderiv ℝ v (x + d • e) - fderiv ℝ v x)) ∧ (∃ K : ℝ, ∀ x ∈ ball xb (2 * R), ∀ y ∈ ball xb (2 * R), ‖fderiv ℝ (fun z => d⁻¹ • (v (z + d • e) - v z)) x - fderiv ℝ (fun z => d⁻¹ • (v (z + d • e) - v z)) y‖ ≤ K * ‖x - y‖ ^ α) ∧ ∀ x ∈ ball xb (2 * R), ∀ y ∈ ball xb (2 * R), ∀ P : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin ℓ), |(d⁻¹ * (Φ (x + d • e) P - Φ x P) - d⁻¹ * (a (x + d • e) (fderiv ℝ v (x + d • e)) P - a x (fderiv ℝ v (x + d • e)) P)) - (d⁻¹ * (Φ (y + d • e) P - Φ y P) - d⁻¹ * (a (y + d • e) (fderiv ℝ v (y + d • e)) P - a y (fderiv ℝ v (y + d • e)) P))| ≤ M * ‖x - y‖ ^ α * ‖P‖ := by
  intro n ℓ α U a Φ v xb e R _ _ hU hR hBU he ha hΦ hv

  obtain ⟨S, hS⟩ := linearSystem_diff_quot_c1_holder_bounds n ℓ α U v xb e R hU hR hBU he hv

  obtain ⟨M', hM'⟩ :=
    linearSystem_diff_quot_forcing_holder_bound n ℓ α U a Φ v xb e R hU hR hBU he ha hΦ hv

  refine ⟨max S M', fun d hd hdR => ?_⟩
  obtain ⟨hw, hC1, hDw, hHol⟩ := hS d hd hdR
  refine ⟨fun x hx => (hw x hx).trans (le_max_left S M'), hC1, hDw, hHol,
    fun x hx y hy P => (hM' d hd hdR x hx y hy P).trans ?_⟩
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right S M')
    (Real.rpow_nonneg (norm_nonneg (x - y)) α)) (norm_nonneg P)

private theorem diff_quot_tendstoUniformlyOn_dirDeriv_general : ∀ (n : ℕ) (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (g : EuclideanSpace ℝ (Fin n) → E) (U K : Set (EuclideanSpace ℝ (Fin n))) (e : EuclideanSpace ℝ (Fin n)), IsOpen U → ContDiffOn ℝ 1 g U → IsCompact K → K ⊆ U → TendstoUniformlyOn (fun (d : ℝ) (x : EuclideanSpace ℝ (Fin n)) => d⁻¹ • (g (x + d • e) - g x)) (fun x => fderiv ℝ g x e) (𝓝[≠] 0) K := by
  intro n E _ _ g U K e hU hg hK hKU

  obtain ⟨ε, hε, hεU⟩ := hK.exists_cthickening_subset_open hU hKU
  have hK' : IsCompact (cthickening ε K) := hK.cthickening

  have hcont : ContinuousOn (fderiv ℝ g) U := hg.continuousOn_fderiv_of_isOpen hU le_rfl
  have huc : UniformContinuousOn (fderiv ℝ g) (cthickening ε K) :=
    hK'.uniformContinuousOn_of_continuous (hcont.mono hεU)
  have hdiff : ∀ z ∈ U, DifferentiableAt ℝ g z := fun z hz =>
    (hg.differentiableOn one_ne_zero z hz).differentiableAt (hU.mem_nhds hz)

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

  have hmvt : ‖g (x + d • e) - g x - fderiv ℝ g x ((x + d • e) - x)‖ ≤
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
  have hrw : fderiv ℝ g x e - d⁻¹ • (g (x + d • e) - g x) =
      -(d⁻¹ • (g (x + d • e) - g x - fderiv ℝ g x (d • e))) := by
    rw [map_smul, smul_sub d⁻¹ (g (x + d • e) - g x) (d • fderiv ℝ g x e), smul_smul,
      inv_mul_cancel₀ hd0', one_smul]; abel
  rw [hrw, norm_neg, norm_smul, norm_inv, Real.norm_eq_abs]
  calc |d|⁻¹ * ‖g (x + d • e) - g x - fderiv ℝ g x (d • e)‖
      ≤ |d|⁻¹ * (η / (‖e‖ + 1) * ‖d • e‖) := by gcongr
    _ = η * (‖e‖ / (‖e‖ + 1)) := by
      rw [norm_smul, Real.norm_eq_abs]; field_simp
    _ < η * 1 := by
      gcongr
      rw [div_lt_one he1]; linarith
    _ = η := mul_one η

private theorem fderiv_dirDeriv_eq_dirDeriv_fderiv : ∀ (n ℓ : ℕ) (U : Set (EuclideanSpace ℝ (Fin n))) (v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin ℓ)) (e : EuclideanSpace ℝ (Fin n)), IsOpen U → ContDiffOn ℝ 2 v U → ∀ x ∈ U, fderiv ℝ (fun z => fderiv ℝ v z e) x = fderiv ℝ (fderiv ℝ v) x e := by
  intro n ℓ U v e hU hv x hx

  obtain ⟨r, hr, hrU⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hU.mem_nhds hx)
  have hdiff : ∀ z ∈ U, DifferentiableAt ℝ v z := fun z hz =>
    (hv.differentiableOn two_ne_zero z hz).differentiableAt (hU.mem_nhds hz)
  have hDv : ContDiffOn ℝ 1 (fderiv ℝ v) U := hv.fderiv_of_isOpen hU (by norm_num)

  have hunif : TendstoUniformlyOn
      (fun (d : ℝ) (z : EuclideanSpace ℝ (Fin n)) => d⁻¹ • (fderiv ℝ v (z + d • e) - fderiv ℝ v z))
      (fun z => fderiv ℝ (fderiv ℝ v) z e) (𝓝[≠] 0) (closedBall x r) :=
    diff_quot_tendstoUniformlyOn_dirDeriv_general n (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin ℓ)) (fderiv ℝ v) U
      (closedBall x r) e hU hDv (isCompact_closedBall x r) hrU
  have hunif' : TendstoUniformlyOnFilter
      (fun (d : ℝ) (z : EuclideanSpace ℝ (Fin n)) => d⁻¹ • (fderiv ℝ v (z + d • e) - fderiv ℝ v z))
      (fun z => fderiv ℝ (fderiv ℝ v) z e) (𝓝[≠] 0) (𝓝 x) :=
    hunif.tendstoUniformlyOnFilter.mono_right (le_principal_iff.mpr (closedBall_mem_nhds x hr))

  have he1 : 0 < ‖e‖ + 1 := by positivity
  have hρ : 0 < r / 2 / (‖e‖ + 1) := by positivity
  have hdev : ∀ᶠ d in 𝓝[≠] (0 : ℝ), |d| < r / 2 / (‖e‖ + 1) := by
    apply nhdsWithin_le_nhds
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hρ] with d hd
    simpa [Real.dist_eq] using hd
  have hzev : ∀ᶠ z in 𝓝 x, z ∈ ball x (r / 2) := Metric.ball_mem_nhds x (half_pos hr)
  have hderiv : ∀ᶠ p : ℝ × EuclideanSpace ℝ (Fin n) in 𝓝[≠] 0 ×ˢ 𝓝 x,
      HasFDerivAt (fun z => p.1⁻¹ • (v (z + p.1 • e) - v z))
        (p.1⁻¹ • (fderiv ℝ v (p.2 + p.1 • e) - fderiv ℝ v p.2)) p.2 := by
    filter_upwards [hdev.prod_mk hzev] with p hp
    obtain ⟨d, z⟩ := p
    obtain ⟨hd, hz⟩ := hp
    have hzr : dist z x < r / 2 := hz
    have hzU : z ∈ U := hrU (mem_closedBall.mpr (hzr.le.trans (half_le_self hr.le)))
    have hde : ‖d • e‖ < r / 2 := by
      rw [norm_smul, Real.norm_eq_abs]
      calc |d| * ‖e‖ ≤ |d| * (‖e‖ + 1) := by gcongr; linarith
        _ < r / 2 / (‖e‖ + 1) * (‖e‖ + 1) := by gcongr
        _ = r / 2 := div_mul_cancel₀ _ he1.ne'
    have hzdU : z + d • e ∈ U := by
      refine hrU (mem_closedBall.mpr ?_)
      calc dist (z + d • e) x = ‖(z - x) + d • e‖ := by rw [dist_eq_norm, add_sub_right_comm]
        _ ≤ ‖z - x‖ + ‖d • e‖ := norm_add_le _ _
        _ ≤ r := by rw [← dist_eq_norm]; linarith

    have htr : HasFDerivAt (fun z => v (z + d • e)) (fderiv ℝ v (z + d • e)) z :=
      (hasFDerivAt_comp_add_right (d • e)).mpr (hdiff _ hzdU).hasFDerivAt
    exact (htr.sub (hdiff z hzU).hasFDerivAt).const_smul d⁻¹

  have hpt : ∀ᶠ y in 𝓝 x,
      Tendsto (fun d : ℝ => d⁻¹ • (v (y + d • e) - v y)) (𝓝[≠] 0) (𝓝 (fderiv ℝ v y e)) := by
    filter_upwards [hU.mem_nhds hx] with y hy
    have hline : HasDerivAt (fun t : ℝ => y + t • e) e 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add y
    have hvy : HasFDerivAt v (fderiv ℝ v y) (y + (0 : ℝ) • e) := by
      rw [zero_smul, add_zero]
      exact (hdiff y hy).hasFDerivAt
    have hcomp : HasDerivAt (fun t : ℝ => v (y + t • e)) (fderiv ℝ v y e) 0 :=
      hvy.comp_hasDerivAt (0 : ℝ) hline
    simpa using hcomp.tendsto_slope_zero

  exact (hasFDerivAt_of_tendstoUniformlyOnFilter
    (f := fun (d : ℝ) (z : EuclideanSpace ℝ (Fin n)) => d⁻¹ • (v (z + d • e) - v z))
    (f' := fun (d : ℝ) (z : EuclideanSpace ℝ (Fin n)) => d⁻¹ • (fderiv ℝ v (z + d • e) - fderiv ℝ v z))
    (g := fun z => fderiv ℝ v z e) (g' := fun z => fderiv ℝ (fderiv ℝ v) z e)
    hunif' hderiv hpt).fderiv

private theorem linearFormFamily_dirDeriv_continuousOn : ∀ (n ℓ : ℕ) (U : Set (EuclideanSpace ℝ (Fin n))) (Φ : EuclideanSpace ℝ (Fin n) → (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin ℓ)) →L[ℝ] ℝ), IsOpen U → (∀ P : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin ℓ), ContDiffOn ℝ 1 (fun x => Φ x P) U) → ContDiffOn ℝ 1 Φ U ∧ ∀ x ∈ U, ∀ (e : EuclideanSpace ℝ (Fin n)) (P : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin ℓ)), fderiv ℝ Φ x e P = fderiv ℝ (fun z => Φ z P) x e := by
  intro n ℓ U Φ hU hΦ

  let b := Module.finBasis ℝ (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin ℓ))
  let π : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin ℓ))) → (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin ℓ)) →L[ℝ] ℝ :=
    fun r => LinearMap.toContinuousLinearMap (b.coord r)


  have hexp : ∀ x, Φ x = ∑ r, (π r).smulRight (Φ x (b r)) := by
    intro x
    ext P
    have hP : Φ x P = Φ x (∑ r, b.repr P r • b r) := by rw [b.sum_repr]
    rw [hP, map_sum]
    simp [map_smul, π]

  have hC1 : ContDiffOn ℝ 1 Φ U := by
    have h : ContDiffOn ℝ 1 (fun x => ∑ r, (π r).smulRight (Φ x (b r))) U :=
      ContDiffOn.sum fun r _ => contDiffOn_const.smulRight (hΦ (b r))
    exact h.congr fun x _ => hexp x
  refine ⟨hC1, fun x hx e P => ?_⟩

  have hd : DifferentiableAt ℝ Φ x :=
    (hC1.differentiableOn one_ne_zero x hx).differentiableAt (hU.mem_nhds hx)
  rw [fderiv_clm_apply hd (differentiableAt_const P)]
  simp

private theorem bilinearFormFamily_dirDeriv_leibniz : ∀ (n ℓ : ℕ) (U : Set (EuclideanSpace ℝ (Fin n))) (a : EuclideanSpace ℝ (Fin n) → (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin ℓ)) →L[ℝ] (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin ℓ)) →L[ℝ] ℝ) (w : EuclideanSpace ℝ (Fin n) → (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin ℓ))) (e : EuclideanSpace ℝ (Fin n)), IsOpen U → (∀ P Q : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin ℓ), ContDiffOn ℝ 1 (fun x => a x P Q) U) → ContDiffOn ℝ 1 w U → ContDiffOn ℝ 1 (fun x => a x (w x)) U ∧ ∀ x ∈ U, ∀ P : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin ℓ), fderiv ℝ (fun z => a z (w z)) x e P = a x (fderiv ℝ w x e) P + fderiv ℝ (fun z => a z (w x) P) x e := by
  intro n ℓ U a w e hU ha hw


  let b := Module.finBasis ℝ (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin ℓ))
  let π : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin ℓ))) → (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin ℓ)) →L[ℝ] ℝ :=
    fun r => LinearMap.toContinuousLinearMap (b.coord r)
  have hexp : ∀ z Q P, a z Q P = ∑ r, π r Q * a z (b r) P := by
    intro z Q P
    have hQ : a z Q = a z (∑ r, b.repr Q r • b r) := by rw [b.sum_repr]
    rw [hQ, map_sum, sum_apply]
    simp only [map_smul, smul_apply, smul_eq_mul]
    rfl



  have hπw : ∀ r, ContDiffOn ℝ 1 (fun z => π r (w z)) U := fun r =>
    (π r).contDiff.comp_contDiffOn hw
  have hC1P : ∀ P, ContDiffOn ℝ 1 (fun z => a z (w z) P) U := fun P =>
    (ContDiffOn.sum fun r _ => (hπw r).mul (ha (b r) P)).congr fun z _ => hexp z (w z) P
  obtain ⟨hC1, hcf⟩ := linearFormFamily_dirDeriv_continuousOn n ℓ U (fun z => a z (w z)) hU hC1P
  refine ⟨hC1, fun x hx P => ?_⟩
  rw [hcf x hx e P]

  have hxU : U ∈ 𝓝 x := hU.mem_nhds hx
  have hdw : HasFDerivAt w (fderiv ℝ w x) x :=
    ((hw.differentiableOn one_ne_zero x hx).differentiableAt hxU).hasFDerivAt
  have hdA : ∀ r, HasFDerivAt (fun z => a z (b r) P) (fderiv ℝ (fun z => a z (b r) P) x) x :=
    fun r => (((ha (b r) P).differentiableOn one_ne_zero x hx).differentiableAt hxU).hasFDerivAt
  have hD : HasFDerivAt (fun z => a z (w z) P)
      (∑ r, (π r (w x) • fderiv ℝ (fun z => a z (b r) P) x
        + a x (b r) P • (π r).comp (fderiv ℝ w x))) x := by
    rw [show (fun z => a z (w z) P) = fun z => ∑ r, π r (w z) * a z (b r) P from
      funext fun z => hexp z (w z) P]
    exact HasFDerivAt.fun_sum fun r _ => ((π r).hasFDerivAt.comp x hdw).mul (hdA r)

  have hF : HasFDerivAt (fun z => a z (w x) P)
      (∑ r, π r (w x) • fderiv ℝ (fun z => a z (b r) P) x) x := by
    rw [show (fun z => a z (w x) P) = fun z => ∑ r, π r (w x) * a z (b r) P from
      funext fun z => hexp z (w x) P]
    exact HasFDerivAt.fun_sum fun r _ => (hdA r).const_mul (π r (w x))

  rw [hD.fderiv, hF.fderiv, hexp x (fderiv ℝ w x e) P]
  simp only [sum_apply, add_apply, smul_apply, smul_eq_mul, ContinuousLinearMap.comp_apply,
    Finset.sum_add_distrib, mul_comm (a x (b _) P)]
  ring

private theorem translated_linear_weak_eq : ∀ (n ℓ : ℕ) (U : Set (EuclideanSpace ℝ (Fin n))) (ω₁ ω₂ : EuclideanSpace ℝ (Fin n) → (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin ℓ)) →L[ℝ] ℝ) (e : EuclideanSpace ℝ (Fin n)) (s : ℝ) (ζ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin ℓ)), (∀ φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin ℓ), ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ U → ∫ x in U, ω₁ x (fderiv ℝ φ x) = ∫ x in U, ω₂ x (fderiv ℝ φ x)) → ContDiff ℝ 1 ζ → HasCompactSupport ζ → (∀ y ∈ tsupport ζ, y + s • e ∈ U) → ∫ y, ω₁ (y + s • e) (fderiv ℝ ζ y) = ∫ y, ω₂ (y + s • e) (fderiv ℝ ζ y) := by
  intro n ℓ U ω₁ ω₂ e s ζ hweak hζ hζc hζU


  let φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin ℓ) := ζ ∘ Homeomorph.subRight (s • e)
  have hφC : ContDiff ℝ 1 φ := hζ.comp (contDiff_id.sub contDiff_const)
  have hφc : HasCompactSupport φ := hζc.comp_homeomorph _

  have hφU : tsupport φ ⊆ U := by
    intro x hx
    rw [tsupport_comp_eq_preimage] at hx
    simpa using hζU _ hx

  have hDφ : ∀ x, fderiv ℝ φ x = fderiv ℝ ζ (x - s • e) := fun x =>
    fderiv_comp_sub (f := ζ) (s • e)


  have key : ∀ ω : EuclideanSpace ℝ (Fin n) → (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin ℓ)) →L[ℝ] ℝ,
      ∫ x in U, ω x (fderiv ℝ φ x) = ∫ y, ω (y + s • e) (fderiv ℝ ζ y) := by
    intro ω
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
    · rw [← integral_add_right_eq_self (fun x => ω x (fderiv ℝ φ x)) (s • e)]
      congr 1
      funext y
      rw [hDφ, add_sub_cancel_right]
    · intro x hx
      have hx' : x - s • e ∉ tsupport ζ := fun h => hx (by simpa using hζU _ h)
      rw [hDφ, fderiv_of_notMem_tsupport ℝ hx', map_zero]

  rw [← key ω₁, ← key ω₂]
  exact hweak φ hφC hφc hφU

private theorem differentiated_linear_weak_eq_aux : ∀ (n ℓ : ℕ) (U : Set (EuclideanSpace ℝ (Fin n))) (ω₁ ω₂ : EuclideanSpace ℝ (Fin n) → (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin ℓ)) →L[ℝ] ℝ) (e : EuclideanSpace ℝ (Fin n)), IsOpen U → ContDiffOn ℝ 1 ω₁ U → ContDiffOn ℝ 1 ω₂ U → (∀ φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin ℓ), ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ U → ∫ x in U, ω₁ x (fderiv ℝ φ x) = ∫ x in U, ω₂ x (fderiv ℝ φ x)) → ∀ ζ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin ℓ), ContDiff ℝ 1 ζ → HasCompactSupport ζ → tsupport ζ ⊆ U → IntegrableOn (fun x => fderiv ℝ ω₁ x e (fderiv ℝ ζ x)) U ∧ IntegrableOn (fun x => fderiv ℝ ω₂ x e (fderiv ℝ ζ x)) U ∧ ∫ x in U, fderiv ℝ ω₁ x e (fderiv ℝ ζ x) = ∫ x in U, fderiv ℝ ω₂ x e (fderiv ℝ ζ x) := by
  intro n ℓ U ω₁ ω₂ e hU hω₁ hω₂ hweak ζ hζ hζc hζU


  have hK : IsCompact (tsupport ζ) := hζc
  obtain ⟨δ, hδ, hδU⟩ := hK.exists_cthickening_subset_open hU hζU
  have hK₁ : IsCompact (cthickening δ (tsupport ζ)) := hK.cthickening
  have he1 : 0 < ‖e‖ + 1 := by positivity
  obtain ⟨ε, hε, hεδ⟩ : ∃ ε : ℝ, 0 < ε ∧ ε * (‖e‖ + 1) = δ :=
    ⟨δ / (‖e‖ + 1), div_pos hδ he1, div_mul_cancel₀ δ he1.ne'⟩
  have hmemK₁ : ∀ y ∈ tsupport ζ, ∀ s ∈ ball (0 : ℝ) ε,
      y + s • e ∈ cthickening δ (tsupport ζ) := by
    intro y hy s hs
    refine mem_cthickening_of_dist_le _ y δ _ hy ?_
    rw [mem_ball, Real.dist_eq, sub_zero] at hs
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, ← hεδ]
    exact mul_le_mul hs.le (by linarith) (norm_nonneg e) hε.le
  have hmemU : ∀ y ∈ tsupport ζ, ∀ s ∈ ball (0 : ℝ) ε, y + s • e ∈ U :=
    fun y hy s hs => hδU (hmemK₁ y hy s hs)

  have hDζc : Continuous (fderiv ℝ ζ) := hζ.continuous_fderiv one_ne_zero
  have hDζ0 : ∀ y, y ∉ tsupport ζ → fderiv ℝ ζ y = 0 := fun y hy => fderiv_of_notMem_tsupport ℝ hy
  have hDζint : Integrable (fun y => ‖fderiv ℝ ζ y‖) :=
    (hDζc.integrable_of_hasCompactSupport (hζc.fderiv ℝ)).norm

  have hsupp : ∀ G : EuclideanSpace ℝ (Fin n) → (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin ℓ)) →L[ℝ] ℝ,
      Function.support (fun y => G y (fderiv ℝ ζ y)) ⊆ tsupport ζ := by
    intro G y hy
    by_contra hyK
    exact hy (by simp only [hDζ0 y hyK, ContinuousLinearMap.map_zero])

  have hcont : ∀ s ∈ ball (0 : ℝ) ε, ∀ g : EuclideanSpace ℝ (Fin n) → (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin ℓ)) →L[ℝ] ℝ, ContinuousOn g U →
      Continuous (fun y => g (y + s • e) (fderiv ℝ ζ y)) := by
    intro s hs g hg
    have htr : Continuous (fun y : EuclideanSpace ℝ (Fin n) => y + s • e) := continuous_id.add continuous_const
    refine ContinuousOn.continuous_of_tsupport_subset (s := (fun y => y + s • e) ⁻¹' U)
      ((hg.comp htr.continuousOn (fun y hy => hy)).clm_apply hDζc.continuousOn)
      (hU.preimage htr) ?_
    exact (closure_minimal (hsupp (fun y => g (y + s • e))) (isClosed_tsupport ζ)).trans
      (fun y hy => hmemU y hy s hs)


  have key : ∀ ω : EuclideanSpace ℝ (Fin n) → (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin ℓ)) →L[ℝ] ℝ, ContDiffOn ℝ 1 ω U →
      Integrable (fun y => fderiv ℝ ω y e (fderiv ℝ ζ y)) ∧
      HasDerivAt (fun s : ℝ => ∫ y, ω (y + s • e) (fderiv ℝ ζ y))
        (∫ y, fderiv ℝ ω y e (fderiv ℝ ζ y)) 0 := by
    intro ω hω

    have hωc : ContinuousOn ω U := hω.continuousOn
    have hDωe : ContinuousOn (fun z => fderiv ℝ ω z e) U :=
      (hω.continuousOn_fderiv_of_isOpen hU le_rfl).clm_apply continuousOn_const
    obtain ⟨C, hC⟩ := hK₁.exists_bound_of_continuousOn (E := (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin ℓ)) →L[ℝ] ℝ)
      (hDωe.mono hδU)
    have hball : ball (0 : ℝ) ε ∈ 𝓝 (0 : ℝ) := ball_mem_nhds 0 hε
    have h0 : (0 : ℝ) ∈ ball (0 : ℝ) ε := mem_ball_self hε

    have hderiv : ∀ y : EuclideanSpace ℝ (Fin n), ∀ s ∈ ball (0 : ℝ) ε,
        HasDerivAt (fun σ : ℝ => ω (y + σ • e) (fderiv ℝ ζ y))
          (fderiv ℝ ω (y + s • e) e (fderiv ℝ ζ y)) s := by
      intro y s hs
      by_cases hy : y ∈ tsupport ζ
      · have hz := ((hω.differentiableOn one_ne_zero _ (hmemU y hy s hs)).differentiableAt
          (hU.mem_nhds (hmemU y hy s hs))).hasFDerivAt
        have hline : HasDerivAt (fun σ : ℝ => y + σ • e) e s :=
          (((hasDerivAt_id' s).smul_const e).const_add y).congr_deriv (one_smul ℝ e)
        refine (HasDerivAt.clm_apply (c := fun σ : ℝ => ω (y + σ • e))
          (u := fun _ : ℝ => fderiv ℝ ζ y) (hz.comp_hasDerivAt s hline)
          (hasDerivAt_const s (fderiv ℝ ζ y))).congr_deriv ?_
        simp only [ContinuousLinearMap.map_zero, add_zero]
      · simp only [hDζ0 y hy, ContinuousLinearMap.map_zero]
        exact hasDerivAt_const s 0

    have hbound : ∀ y : EuclideanSpace ℝ (Fin n), ∀ s ∈ ball (0 : ℝ) ε,
        ‖fderiv ℝ ω (y + s • e) e (fderiv ℝ ζ y)‖ ≤ C * ‖fderiv ℝ ζ y‖ := by
      intro y s hs
      by_cases hy : y ∈ tsupport ζ
      · have h1 := hC (y + s • e) (hmemK₁ y hy s hs)
        calc ‖fderiv ℝ ω (y + s • e) e (fderiv ℝ ζ y)‖
            ≤ ‖fderiv ℝ ω (y + s • e) e‖ * ‖fderiv ℝ ζ y‖ :=
              (fderiv ℝ ω (y + s • e) e).le_opNorm _
          _ ≤ C * ‖fderiv ℝ ζ y‖ := mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
      · rw [hDζ0 y hy, ContinuousLinearMap.map_zero, norm_zero, norm_zero, mul_zero]

    obtain ⟨hint, hder⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
      (F := fun (s : ℝ) (y : EuclideanSpace ℝ (Fin n)) => ω (y + s • e) (fderiv ℝ ζ y))
      (F' := fun (s : ℝ) (y : EuclideanSpace ℝ (Fin n)) => fderiv ℝ ω (y + s • e) e (fderiv ℝ ζ y))
      (bound := fun y => C * ‖fderiv ℝ ζ y‖) hball
      (Filter.eventually_of_mem hball fun s hs => (hcont s hs ω hωc).aestronglyMeasurable)
      ((hcont 0 h0 ω hωc).integrable_of_hasCompactSupport (hζc.mono' (hsupp _)))
      (hcont 0 h0 _ hDωe).aestronglyMeasurable
      (Filter.Eventually.of_forall fun y s hs => hbound y s hs)
      (hDζint.const_mul C)
      (Filter.Eventually.of_forall fun y s hs => hderiv y s hs)
    simp only [zero_smul, add_zero] at hint hder
    exact ⟨hint, hder⟩
  obtain ⟨hint₁, hder₁⟩ := key ω₁ hω₁
  obtain ⟨hint₂, hder₂⟩ := key ω₂ hω₂

  have heq : (fun s : ℝ => ∫ y, ω₁ (y + s • e) (fderiv ℝ ζ y)) =ᶠ[𝓝 0]
      (fun s : ℝ => ∫ y, ω₂ (y + s • e) (fderiv ℝ ζ y)) := by
    filter_upwards [ball_mem_nhds (0 : ℝ) hε] with s hs
    exact translated_linear_weak_eq n ℓ U ω₁ ω₂ e s ζ hweak hζ hζc
      (fun y hy => hmemU y hy s hs)

  have hD : ∫ y, fderiv ℝ ω₁ y e (fderiv ℝ ζ y) = ∫ y, fderiv ℝ ω₂ y e (fderiv ℝ ζ y) :=
    (hder₁.congr_of_eventuallyEq heq.symm).unique hder₂

  have hzero : ∀ (ω : EuclideanSpace ℝ (Fin n) → (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin ℓ)) →L[ℝ] ℝ) (x : EuclideanSpace ℝ (Fin n)), x ∉ U →
      fderiv ℝ ω x e (fderiv ℝ ζ x) = 0 := by
    intro ω x hx
    rw [hDζ0 x (fun hxK => hx (hζU hxK)), ContinuousLinearMap.map_zero]
  refine ⟨hint₁.integrableOn, hint₂.integrableOn, ?_⟩
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (hzero ω₁),
    setIntegral_eq_integral_of_forall_compl_eq_zero (hzero ω₂)]
  exact hD

private theorem linearSystem_differentiated_weak_eq : ∀ (n ℓ : ℕ) (U : Set (EuclideanSpace ℝ (Fin n))) (a : EuclideanSpace ℝ (Fin n) → (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin ℓ)) →L[ℝ] (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin ℓ)) →L[ℝ] ℝ) (Φ : EuclideanSpace ℝ (Fin n) → (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin ℓ)) →L[ℝ] ℝ) (v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin ℓ)) (e : EuclideanSpace ℝ (Fin n)), IsOpen U → (∀ P Q : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin ℓ), ContDiffOn ℝ 1 (fun x => a x P Q) U) → (∀ P : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin ℓ), ContDiffOn ℝ 1 (fun x => Φ x P) U) → ContDiffOn ℝ 2 v U → (∀ ζ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin ℓ), ContDiff ℝ 1 ζ → HasCompactSupport ζ → tsupport ζ ⊆ U → ∫ x in U, a x (fderiv ℝ v x) (fderiv ℝ ζ x) = ∫ x in U, Φ x (fderiv ℝ ζ x)) → ∃ Ψ : EuclideanSpace ℝ (Fin n) → (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin ℓ)) →L[ℝ] ℝ, (∀ x ∈ U, ∀ P : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin ℓ), Ψ x P = fderiv ℝ (fun z => Φ z P) x e - fderiv ℝ (fun z => a z (fderiv ℝ v x) P) x e) ∧ ∀ ζ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin ℓ), ContDiff ℝ 1 ζ → HasCompactSupport ζ → tsupport ζ ⊆ U → ∫ x in U, a x (fderiv ℝ (fun z => fderiv ℝ v z e) x) (fderiv ℝ ζ x) = ∫ x in U, Ψ x (fderiv ℝ ζ x) := by
  intro n ℓ U a Φ v e hU ha hΦ hv hweak


  obtain ⟨hΦ1, hΦd⟩ := linearFormFamily_dirDeriv_continuousOn n ℓ U Φ hU hΦ
  have hfrozen : ∀ x ∈ U, ∀ P : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin ℓ),
      fderiv ℝ (fun z => a z (fderiv ℝ v x)) x e P =
        fderiv ℝ (fun z => a z (fderiv ℝ v x) P) x e := fun x hx P =>
    (linearFormFamily_dirDeriv_continuousOn n ℓ U (fun z => a z (fderiv ℝ v x)) hU
      (fun Q => ha (fderiv ℝ v x) Q)).2 x hx e P

  have hDv : ContDiffOn ℝ 1 (fderiv ℝ v) U := hv.fderiv_of_isOpen hU (by norm_num)
  obtain ⟨hω₁, hω₁d⟩ := bilinearFormFamily_dirDeriv_leibniz n ℓ U a (fderiv ℝ v) e hU ha hDv

  refine ⟨fun x => fderiv ℝ Φ x e - fderiv ℝ (fun z => a z (fderiv ℝ v x)) x e, ?_, ?_⟩
  · intro x hx P
    rw [sub_apply, hΦd x hx e P, hfrozen x hx P]
  intro ζ hζ hζc hζU

  obtain ⟨hF₁, hF₂, hF⟩ := differentiated_linear_weak_eq_aux n ℓ U
    (fun x => a x (fderiv ℝ v x)) Φ e hU hω₁ hΦ1 hweak ζ hζ hζc hζU

  obtain ⟨c, hc⟩ : ∃ c : EuclideanSpace ℝ (Fin n) → ℝ,
      c = fun x => fderiv ℝ (fun z => a z (fderiv ℝ v x) (fderiv ℝ ζ x)) x e := ⟨_, rfl⟩
  have hU' : MeasurableSet U := hU.measurableSet
  have h₁ : EqOn (fun x => a x (fderiv ℝ (fun z => fderiv ℝ v z e) x) (fderiv ℝ ζ x))
      (fun x => fderiv ℝ (fun x => a x (fderiv ℝ v x)) x e (fderiv ℝ ζ x) - c x) U := by
    intro x hx
    simp only [hc]
    rw [hω₁d x hx (fderiv ℝ ζ x), fderiv_dirDeriv_eq_dirDeriv_fderiv n ℓ U v e hU hv x hx,
      add_sub_cancel_right]
  have h₂ : EqOn (fun x => (fderiv ℝ Φ x e - fderiv ℝ (fun z => a z (fderiv ℝ v x)) x e)
      (fderiv ℝ ζ x)) (fun x => fderiv ℝ Φ x e (fderiv ℝ ζ x) - c x) U := by
    intro x hx
    simp only [hc]
    rw [sub_apply, hfrozen x hx (fderiv ℝ ζ x)]
  rw [setIntegral_congr_fun hU' h₁, setIntegral_congr_fun hU' h₂]

  by_cases hcI : IntegrableOn c U
  · rw [integral_sub hF₁ hcI, integral_sub hF₂ hcI, hF]
  · have hn₁ : ¬ IntegrableOn
        (fun x => fderiv ℝ (fun x => a x (fderiv ℝ v x)) x e (fderiv ℝ ζ x) - c x) U :=
      fun h => hcI ((hF₁.sub h).congr_fun (fun x _ => sub_sub_cancel _ _) hU')
    have hn₂ : ¬ IntegrableOn (fun x => fderiv ℝ Φ x e (fderiv ℝ ζ x) - c x) U :=
      fun h => hcI ((hF₂.sub h).congr_fun (fun x _ => sub_sub_cancel _ _) hU')
    rw [integral_undef hn₁, integral_undef hn₂]

private theorem isLocallyHolderCk_sub_sum : ∀ (n : ℕ) (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (j N : ℕ) (α : ℝ) (U : Set (EuclideanSpace ℝ (Fin n))) (h g : EuclideanSpace ℝ (Fin n) → E) (f : Fin N → EuclideanSpace ℝ (Fin n) → E), IsOpen U → ContDiffOn ℝ j h U → (∀ K : Set (EuclideanSpace ℝ (Fin n)), IsCompact K → K ⊆ U → ∃ C : ℝ, ∀ x ∈ K, ∀ y ∈ K, ‖iteratedFDeriv ℝ j h x - iteratedFDeriv ℝ j h y‖ ≤ C * ‖x - y‖ ^ α) → (∀ i : Fin N, ContDiffOn ℝ j (f i) U ∧ ∀ K : Set (EuclideanSpace ℝ (Fin n)), IsCompact K → K ⊆ U → ∃ C : ℝ, ∀ x ∈ K, ∀ y ∈ K, ‖iteratedFDeriv ℝ j (f i) x - iteratedFDeriv ℝ j (f i) y‖ ≤ C * ‖x - y‖ ^ α) → (∀ x ∈ U, g x = h x - ∑ i, f i x) → ContDiffOn ℝ j g U ∧ ∀ K : Set (EuclideanSpace ℝ (Fin n)), IsCompact K → K ⊆ U → ∃ C : ℝ, ∀ x ∈ K, ∀ y ∈ K, ‖iteratedFDeriv ℝ j g x - iteratedFDeriv ℝ j g y‖ ≤ C * ‖x - y‖ ^ α := by
  intro n E _ _ j N α U h g f hU hh hhol hf hg

  have hG : ContDiffOn ℝ j (fun x => h x - ∑ i, f i x) U :=
    hh.sub (ContDiffOn.sum fun i _ => (hf i).1)

  have hiter : ∀ x ∈ U, iteratedFDeriv ℝ j g x
      = iteratedFDeriv ℝ j h x - ∑ i, iteratedFDeriv ℝ j (f i) x := by
    intro x hx
    have hxU : U ∈ 𝓝 x := hU.mem_nhds hx
    have heq : g =ᶠ[𝓝 x] fun z => h z - ∑ i, f i z := Filter.eventually_of_mem hxU hg
    have hfx : ∀ i ∈ (Finset.univ : Finset (Fin N)), ContDiffAt ℝ j (f i) x :=
      fun i _ => (hf i).1.contDiffAt hxU
    rw [(heq.iteratedFDeriv ℝ j).eq_of_nhds,
      fun_iteratedFDeriv_sub_apply (hh.contDiffAt hxU) (ContDiffAt.sum hfx),
      iteratedFDeriv_fun_sum_apply hfx]
  refine ⟨hG.congr hg, fun K hK hKU => ?_⟩

  obtain ⟨Ch, hCh⟩ := hhol K hK hKU
  choose Cf hCf using fun i => (hf i).2 K hK hKU
  refine ⟨max Ch 0 + ∑ i, max (Cf i) 0, fun x hx y hy => ?_⟩
  have hr : 0 ≤ ‖x - y‖ ^ α := Real.rpow_nonneg (norm_nonneg _) α

  rw [hiter x (hKU hx), hiter y (hKU hy)]
  calc ‖(iteratedFDeriv ℝ j h x - ∑ i, iteratedFDeriv ℝ j (f i) x)
        - (iteratedFDeriv ℝ j h y - ∑ i, iteratedFDeriv ℝ j (f i) y)‖
      = ‖(iteratedFDeriv ℝ j h x - iteratedFDeriv ℝ j h y)
          - ∑ i, (iteratedFDeriv ℝ j (f i) x - iteratedFDeriv ℝ j (f i) y)‖ := by
        rw [Finset.sum_sub_distrib]; congr 1; abel
    _ ≤ ‖iteratedFDeriv ℝ j h x - iteratedFDeriv ℝ j h y‖
          + ∑ i, ‖iteratedFDeriv ℝ j (f i) x - iteratedFDeriv ℝ j (f i) y‖ :=
        (norm_sub_le _ _).trans (add_le_add le_rfl (norm_sum_le _ _))
    _ ≤ max Ch 0 * ‖x - y‖ ^ α + ∑ i, max (Cf i) 0 * ‖x - y‖ ^ α := by
        gcongr with i
        · exact (hCh x hx y hy).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hr)
        · exact (hCf i x hx y hy).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hr)
    _ = (max Ch 0 + ∑ i, max (Cf i) 0) * ‖x - y‖ ^ α := by
        rw [add_mul, Finset.sum_mul]

theorem isLocallyHolderCk_bilinear : ∀ (E₁ E₂ E₃ E₄ : Type) [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [NormedAddCommGroup E₃] [NormedSpace ℝ E₃] [NormedAddCommGroup E₄] [NormedSpace ℝ E₄] (m : ℕ) (α : ℝ) (B : E₂ →L[ℝ] E₃ →L[ℝ] E₄) (f : E₁ → E₂) (g : E₁ → E₃) (U : Set E₁), 0 < α → α ≤ 1 → IsOpen U → ContDiffOn ℝ m f U → (∀ K : Set E₁, IsCompact K → K ⊆ U → ∃ C : ℝ, ∀ x ∈ K, ∀ y ∈ K, ‖iteratedFDeriv ℝ m f x - iteratedFDeriv ℝ m f y‖ ≤ C * ‖x - y‖ ^ α) → ContDiffOn ℝ m g U → (∀ K : Set E₁, IsCompact K → K ⊆ U → ∃ C : ℝ, ∀ x ∈ K, ∀ y ∈ K, ‖iteratedFDeriv ℝ m g x - iteratedFDeriv ℝ m g y‖ ≤ C * ‖x - y‖ ^ α) → ContDiffOn ℝ m (fun x => B (f x) (g x)) U ∧ ∀ K : Set E₁, IsCompact K → K ⊆ U → ∃ C : ℝ, ∀ x ∈ K, ∀ y ∈ K, ‖iteratedFDeriv ℝ m (fun x => B (f x) (g x)) x - iteratedFDeriv ℝ m (fun x => B (f x) (g x)) y‖ ≤ C * ‖x - y‖ ^ α := by
  intro E₁ E₂ E₃ E₄ _ _ _ _ _ _ _ _ m α B f g U hα hα1 hU hf hfH hg hgH


  have hβ : ∀ k : WithTop ℕ∞, ContDiffOn ℝ k (fun q : E₂ × E₃ => B q.1 q.2) univ := fun _ =>
    B.isBoundedBilinearMap.contDiff.contDiffOn
  have hβH := isLocallyHolderCk_of_contDiffOn_succ (E₂ × E₃) E₄ m α
    (fun q : E₂ × E₃ => B q.1 q.2) univ hα hα1 isOpen_univ (hβ _)


  have hpH : ∀ K : Set E₁, IsCompact K → K ⊆ U → ∃ C : ℝ, ∀ x ∈ K, ∀ y ∈ K,
      ‖iteratedFDeriv ℝ m (fun x => (f x, g x)) x - iteratedFDeriv ℝ m (fun x => (f x, g x)) y‖ ≤
        C * ‖x - y‖ ^ α := by
    intro K hK hKU
    obtain ⟨Cf, hCf⟩ := hfH K hK hKU
    obtain ⟨Cg, hCg⟩ := hgH K hK hKU
    have hD : ∀ x ∈ K, iteratedFDeriv ℝ m (fun x => (f x, g x)) x =
        (iteratedFDeriv ℝ m f x).prod (iteratedFDeriv ℝ m g x) := fun x hx =>
      iteratedFDeriv_prodMk (hf.contDiffAt (hU.mem_nhds (hKU hx)))
        (hg.contDiffAt (hU.mem_nhds (hKU hx))) le_rfl
    refine ⟨max Cf Cg, fun x hx y hy => ?_⟩
    have hxy : 0 ≤ ‖x - y‖ ^ α := Real.rpow_nonneg (norm_nonneg _) α
    rw [hD x hx, hD y hy, ← ContinuousMultilinearMap.sub_prod_sub,
      ContinuousMultilinearMap.opNorm_prod]
    exact max_le ((hCf x hx y hy).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hxy))
      ((hCg x hx y hy).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hxy))


  exact isLocallyHolderCk_comp E₁ (E₂ × E₃) E₄ m α (fun x => (f x, g x))
    (fun q : E₂ × E₃ => B q.1 q.2) U univ hα hα1 hU isOpen_univ (mapsTo_univ _ _)
    (Or.inr (Or.inr (hβ _))) (hf.prodMk hg) hpH (hβ _) hβH

theorem legendre_system_higher_regularity : ∀ n ℓ : ℕ, 1 ≤ n → ∀ α : ℝ, 0 < α → α < 1 → ∀ m : ℕ, 1 ≤ m → ∀ (U : Set (EuclideanSpace ℝ (Fin n))) (lam : ℝ) (a : EuclideanSpace ℝ (Fin n) → (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin ℓ)) →L[ℝ] (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin ℓ)) →L[ℝ] ℝ) (Φ : EuclideanSpace ℝ (Fin n) → (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin ℓ)) →L[ℝ] ℝ) (v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin ℓ)), IsOpen U → 0 < lam → (∀ x ∈ U, ∀ P : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin ℓ), lam * ‖P‖ ^ 2 ≤ a x P P) → (∀ P Q : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin ℓ), ContDiffOn ℝ m (fun x => a x P Q) U ∧ ∀ K : Set (EuclideanSpace ℝ (Fin n)), IsCompact K → K ⊆ U → ∃ C : ℝ, ∀ x ∈ K, ∀ y ∈ K, ‖iteratedFDeriv ℝ m (fun z => a z P Q) x - iteratedFDeriv ℝ m (fun z => a z P Q) y‖ ≤ C * ‖x - y‖ ^ α) → (∀ P : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin ℓ), ContDiffOn ℝ m (fun x => Φ x P) U ∧ ∀ K : Set (EuclideanSpace ℝ (Fin n)), IsCompact K → K ⊆ U → ∃ C : ℝ, ∀ x ∈ K, ∀ y ∈ K, ‖iteratedFDeriv ℝ m (fun z => Φ z P) x - iteratedFDeriv ℝ m (fun z => Φ z P) y‖ ≤ C * ‖x - y‖ ^ α) → isLocallyHolderCkAlpha m α v U → (∀ ζ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin ℓ), ContDiff ℝ 1 ζ → HasCompactSupport ζ → tsupport ζ ⊆ U → ∫ x in U, a x (fderiv ℝ v x) (fderiv ℝ ζ x) = ∫ x in U, Φ x (fderiv ℝ ζ x)) → isLocallyHolderCkAlpha (m + 1) α v U := by
  intro n ℓ hn α hα hα1 m hm
  induction m, hm using Nat.le_induction with
  | base =>

    intro U lam a Φ v hU hlam hell ha hΦ hv hweak
    have ha1 : ∀ P Q : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin ℓ), ContDiffOn ℝ 1 (fun x => a x P Q) U ∧
        ∀ K : Set (EuclideanSpace ℝ (Fin n)), IsCompact K → K ⊆ U → ∃ C : ℝ, ∀ x ∈ K, ∀ y ∈ K,
          ‖iteratedFDeriv ℝ 1 (fun z => a z P Q) x - iteratedFDeriv ℝ 1 (fun z => a z P Q) y‖ ≤
            C * ‖x - y‖ ^ α := fun P Q => ⟨by exact_mod_cast (ha P Q).1, (ha P Q).2⟩
    have hΦ1 : ∀ P : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin ℓ), ContDiffOn ℝ 1 (fun x => Φ x P) U ∧
        ∀ K : Set (EuclideanSpace ℝ (Fin n)), IsCompact K → K ⊆ U → ∃ C : ℝ, ∀ x ∈ K, ∀ y ∈ K,
          ‖iteratedFDeriv ℝ 1 (fun z => Φ z P) x - iteratedFDeriv ℝ 1 (fun z => Φ z P) y‖ ≤
            C * ‖x - y‖ ^ α := fun P => ⟨by exact_mod_cast (hΦ P).1, (hΦ P).2⟩
    have hvC1 : ContDiffOn ℝ 1 v U := by exact_mod_cast hv.1

    refine (isLocallyHolderCk_succ_iff_fderiv n (EuclideanSpace ℝ (Fin ℓ)) 1 α v U hU).2.2
      ⟨hvC1, fun k => ?_⟩

    have hloc : ∀ xb ∈ U, ∃ R : ℝ, 0 < R ∧ ball xb R ⊆ U ∧
        ContDiffOn ℝ 1 (fun x => fderiv ℝ v x (EuclideanSpace.single k (1 : ℝ))) (ball xb R) ∧
        ∃ C : ℝ, ∀ y ∈ ball xb R, ∀ z ∈ ball xb R,
          ‖fderiv ℝ (fun x => fderiv ℝ v x (EuclideanSpace.single k (1 : ℝ))) y -
            fderiv ℝ (fun x => fderiv ℝ v x (EuclideanSpace.single k (1 : ℝ))) z‖ ≤
            C * ‖y - z‖ ^ α := by
      intro xb hxb

      obtain ⟨ε, hε, hεU⟩ := Metric.isOpen_iff.1 hU xb hxb
      obtain ⟨R, hR, hball⟩ : ∃ R : ℝ, 0 < R ∧ closedBall xb (4 * R) ⊆ U :=
        ⟨ε / 8, by positivity, (closedBall_subset_ball (by linarith)).trans hεU⟩
      have h2R : ball xb (2 * R) ⊆ closedBall xb (4 * R) :=
        ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith))
      have hR2R : ball xb R ⊆ ball xb (2 * R) := ball_subset_ball (by linarith)
      have he : ‖(EuclideanSpace.single k (1 : ℝ) : EuclideanSpace ℝ (Fin n))‖ = 1 := by simp

      obtain ⟨M₁, hM₁⟩ := linearSystem_diff_quot_uniform_bounds n ℓ α U a Φ v xb
        (EuclideanSpace.single k (1 : ℝ)) R hα hα1.le hU hR hball he.le ha1 hΦ1 hv
      obtain ⟨M₂, hM₂⟩ := bilinearCoeff_uniform_bounds_on_compact n ℓ α U
        (closedBall xb (4 * R)) a hα hα1.le hU (isCompact_closedBall _ _) (convex_closedBall _ _)
        hball fun P Q => (ha1 P Q).1

      obtain ⟨C, hC⟩ := legendre_system_interior_c1alpha_estimate n ℓ hn α hα hα1 lam
        (max M₁ M₂) (2 * R) hlam (by positivity)
      have hdq : ∀ d : ℝ, d ≠ 0 → |d| < R →
          (∀ x ∈ ball xb R, ‖d⁻¹ • (fderiv ℝ v (x + d • EuclideanSpace.single k (1 : ℝ)) -
            fderiv ℝ v x)‖ ≤ C) ∧
          ∀ x ∈ ball xb R, ∀ y ∈ ball xb R,
            ‖d⁻¹ • (fderiv ℝ v (x + d • EuclideanSpace.single k (1 : ℝ)) - fderiv ℝ v x) -
              d⁻¹ • (fderiv ℝ v (y + d • EuclideanSpace.single k (1 : ℝ)) - fderiv ℝ v y)‖ ≤
              C * ‖x - y‖ ^ α := by
        intro d hd hdR
        obtain ⟨hw, hwC1, hwD, hwH, hΨH⟩ := hM₁ d hd hdR

        obtain ⟨Ψ, hΨ, hΨweak⟩ := linearSystem_diff_quot_weak_eq n ℓ U a Φ v xb
          (EuclideanSpace.single k (1 : ℝ)) R d hU hR hball he.le hd hdR
          (fun P Q => (ha1 P Q).1.continuousOn) (fun P => (hΦ1 P).1.continuousOn) hvC1 hweak

        obtain ⟨hS1, hS2⟩ := hC xb a Ψ
          (fun z => d⁻¹ • (v (z + d • EuclideanSpace.single k (1 : ℝ)) - v z))
          (fun x hx P => hell x (hball (h2R hx)) P)
          (fun x hx P Q => (hM₂ x (h2R hx) x (h2R hx) P Q).1.trans
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _)
              (norm_nonneg _)) (norm_nonneg _)))
          (fun x hx y hy P Q => (hM₂ x (h2R hx) y (h2R hy) P Q).2.trans
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
              (le_max_right _ _) (Real.rpow_nonneg (norm_nonneg _) _)) (norm_nonneg _))
              (norm_nonneg _)))
          (fun x hx y hy P => by
            rw [hΨ x P, hΨ y P]
            exact (hΨH x hx y hy P).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
              (le_max_left _ _) (Real.rpow_nonneg (norm_nonneg _) _)) (norm_nonneg _)))
          (fun x hx => (hw x hx).trans (le_max_left _ _)) hwC1 hwH hΨweak
        rw [show 2 * R / 2 = R by ring] at hS1 hS2
        refine ⟨fun x hx => ?_, fun x hx y hy => ?_⟩
        · rw [← hwD x (hR2R hx)]
          exact hS1 x hx
        · rw [← hwD x (hR2R hx), ← hwD y (hR2R hy)]
          exact hS2 x hx y hy

      have hvB :
          ContDiffOn ℝ 1 v (ball xb (R + R * ‖(EuclideanSpace.single k (1 : ℝ) : EuclideanSpace ℝ (Fin n))‖)) :=
        hvC1.mono ((ball_subset_ball (by rw [he]; linarith)).trans
          (ball_subset_closedBall.trans hball))
      obtain ⟨hk1, -, hk3⟩ := contDiff_one_holder_fderiv_of_diff_quot_bound n ℓ α v xb
        (EuclideanSpace.single k (1 : ℝ)) R R C hα hα1.le hR hvB
        (fun d hd hdR => (hdq d hd hdR).1) (fun d hd hdR => (hdq d hd hdR).2)
      exact ⟨R, hR, hR2R.trans (h2R.trans hball), hk1, C, hk3⟩

    obtain ⟨hk1, hk2⟩ := isLocallyHolderC1_of_ball_cover n (EuclideanSpace ℝ (Fin ℓ)) α U
      (fun x => fderiv ℝ v x (EuclideanSpace.single k (1 : ℝ))) hα hU hloc
    exact ⟨by exact_mod_cast hk1, hk2⟩
  | succ m hm IH =>

    intro U lam a Φ v hU hlam hell ha hΦ hv hweak
    have h1 : (1 : WithTop ℕ∞) ≤ ((m + 1 : ℕ) : WithTop ℕ∞) := by
      exact_mod_cast Nat.le_add_left 1 m
    have h2 : (2 : WithTop ℕ∞) ≤ ((m + 1 : ℕ) : WithTop ℕ∞) := by
      exact_mod_cast Nat.succ_le_succ hm
    have hmm : ((m : ℕ) : WithTop ℕ∞) ≤ ((m + 1 : ℕ) : WithTop ℕ∞) := by
      exact_mod_cast Nat.le_succ m

    have hvC1 : ContDiffOn ℝ 1 v U := hv.1.of_le h1
    have hvC2 : ContDiffOn ℝ 2 v U := hv.1.of_le h2
    have ha1 : ∀ P Q : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin ℓ), ContDiffOn ℝ 1 (fun x => a x P Q) U := fun P Q =>
      (ha P Q).1.of_le h1
    have hΦ1 : ∀ P : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin ℓ), ContDiffOn ℝ 1 (fun x => Φ x P) U := fun P =>
      (hΦ P).1.of_le h1

    obtain ⟨-, hDv, hDvH⟩ :=
      (isLocallyHolderCk_succ_iff_fderiv n (EuclideanSpace ℝ (Fin ℓ)) m α v U hU).1.1 hv
    have hvs := ((isLocallyHolderCk_succ_iff_fderiv n (EuclideanSpace ℝ (Fin ℓ)) m α v U hU).2.1 hv).2

    refine (isLocallyHolderCk_succ_iff_fderiv n (EuclideanSpace ℝ (Fin ℓ)) (m + 1) α v U hU).2.2
      ⟨hvC1, fun s => ?_⟩

    obtain ⟨Ψ, hΨ, hΨweak⟩ := linearSystem_differentiated_weak_eq n ℓ U a Φ v
      (EuclideanSpace.single s (1 : ℝ)) hU ha1 hΦ1 hvC2 hweak



    have hΨm : ∀ P : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin ℓ), ContDiffOn ℝ m (fun x => Ψ x P) U ∧
        ∀ K : Set (EuclideanSpace ℝ (Fin n)), IsCompact K → K ⊆ U → ∃ C : ℝ, ∀ x ∈ K, ∀ y ∈ K,
          ‖iteratedFDeriv ℝ m (fun z => Ψ z P) x - iteratedFDeriv ℝ m (fun z => Ψ z P) y‖ ≤
            C * ‖x - y‖ ^ α := by
      intro P
      let b := Module.finBasis ℝ (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin ℓ))
      let B : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin ℓ))) →
          (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin ℓ)) →L[ℝ] ℝ →L[ℝ] ℝ := fun r =>
        (ContinuousLinearMap.mul ℝ ℝ).comp (LinearMap.toContinuousLinearMap (b.coord r))
      have hB : ∀ r Q t, B r Q t = b.repr Q r * t := fun r Q t => by simp [B]
      have hΦs := ((isLocallyHolderCk_succ_iff_fderiv n ℝ m α (fun z => Φ z P) U hU).2.1
        (hΦ P)).2 s
      have has := fun r => ((isLocallyHolderCk_succ_iff_fderiv n ℝ m α
        (fun z => a z (b r) P) U hU).2.1 (ha (b r) P)).2 s
      refine isLocallyHolderCk_sub_sum n ℝ m _ α U
        (fun x => fderiv ℝ (fun z => Φ z P) x (EuclideanSpace.single s (1 : ℝ))) (fun x => Ψ x P)
        (fun r x => B r (fderiv ℝ v x)
          (fderiv ℝ (fun z => a z (b r) P) x (EuclideanSpace.single s (1 : ℝ))))
        hU hΦs.1 hΦs.2 (fun r => isLocallyHolderCk_bilinear (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin ℓ)) ℝ ℝ
          m α (B r) (fderiv ℝ v) _ U hα hα1.le hU hDv hDvH (has r).1 (has r).2) fun x hx => ?_
      rw [hΨ x hx P]
      congr 1

      have hfun : (fun z => a z (fderiv ℝ v x) P) =
          fun z => ∑ r, b.repr (fderiv ℝ v x) r * a z (b r) P := by
        funext z
        conv_lhs => rw [← b.sum_repr (fderiv ℝ v x)]
        simp only [map_sum, map_smul, FunLike.coe_sum, Finset.sum_apply,
          FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
      have hsum : HasFDerivAt (fun z => a z (fderiv ℝ v x) P)
          (∑ r, b.repr (fderiv ℝ v x) r • fderiv ℝ (fun z => a z (b r) P) x) x := by
        rw [hfun]
        exact HasFDerivAt.fun_sum fun r _ =>
          ((((ha1 (b r) P).differentiableOn one_ne_zero) x hx).differentiableAt
            (hU.mem_nhds hx)).hasFDerivAt.const_mul _
      rw [hsum.fderiv]
      simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul,
        Pi.smul_apply, smul_eq_mul, hB]

    exact IH U lam a Ψ (fun z => fderiv ℝ v z (EuclideanSpace.single s (1 : ℝ))) hU hlam hell
      (fun P Q => ⟨(ha P Q).1.of_le hmm, isLocallyHolderCk_of_contDiffOn_succ (EuclideanSpace ℝ (Fin n)) ℝ m α
        _ U hα hα1.le hU (ha P Q).1⟩) hΨm (hvs s) hΨweak

end DifferentialGeometry.Analysis.Schauder
