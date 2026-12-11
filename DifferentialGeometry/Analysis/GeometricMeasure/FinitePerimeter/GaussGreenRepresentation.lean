/-
Copyright (c) 2026 Zhengyang Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhengyang Zhang
-/
module

public import DifferentialGeometry.Analysis.GeometricMeasure.FinitePerimeter.Defs
public import DifferentialGeometry.Analysis.Integration.Measure.OuterMeasure.Lusin
public import DifferentialGeometry.Analysis.Integration.Measure.Radon.PolarRepresentation
public import Mathlib.Analysis.Convolution
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import Mathlib.MeasureTheory.Integral.CompactlySupported
public import Mathlib.Topology.EMetricSpace.Lipschitz
public import Mathlib.Geometry.Euclidean.Volume.Measure
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace

@[expose] public section

open Filter MeasureTheory Module Set
open scoped CompactlySupported ENNReal NNReal Topology

namespace DifferentialGeometry.Analysis.GeometricMeasure.FinitePerimeter

private def GaussGreenRepresentation : Prop :=
  ∀ (n : ℕ) (U E : Set (EuclideanSpace ℝ (Fin (n + 1)))), IsOpen U →
    NullMeasurableSet E volume →
      (HasLocallyFinitePerimeter U E ↔
          ∃ (μ : Measure (EuclideanSpace ℝ (Fin (n + 1))))
            (ν : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))),
            IsGaussGreenPair U E μ ν) ∧
        ∀ (μ μ' : Measure (EuclideanSpace ℝ (Fin (n + 1))))
          (ν ν' : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))),
          IsGaussGreenPair U E μ ν → IsGaussGreenPair U E μ' ν' → μ = μ' ∧ ν =ᵐ[μ] ν'

private theorem setIntegral_divergence_add : ∀ (N : ℕ) (S : Set (EuclideanSpace ℝ (Fin N))), (∀ g h : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N), ContDiff ℝ 1 g → HasCompactSupport g → ContDiff ℝ 1 h → HasCompactSupport h → ∫ x in S, DifferentialGeometry.Analysis.GeometricMeasure.BoundedVariation.euclideanDivergence (g + h) x = (∫ x in S, DifferentialGeometry.Analysis.GeometricMeasure.BoundedVariation.euclideanDivergence g x) + ∫ x in S, DifferentialGeometry.Analysis.GeometricMeasure.BoundedVariation.euclideanDivergence h x) ∧ ∀ (c : ℝ) (g : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)), ContDiff ℝ 1 g → ∫ x in S, DifferentialGeometry.Analysis.GeometricMeasure.BoundedVariation.euclideanDivergence (c • g) x = c * ∫ x in S, DifferentialGeometry.Analysis.GeometricMeasure.BoundedVariation.euclideanDivergence g x := by
  intro N S
  have hint : ∀ g : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N), ContDiff ℝ 1 g → HasCompactSupport g →
      IntegrableOn (DifferentialGeometry.Analysis.GeometricMeasure.BoundedVariation.euclideanDivergence g) S := by
    intro g hg hgc
    have hcont : Continuous (DifferentialGeometry.Analysis.GeometricMeasure.BoundedVariation.euclideanDivergence g) := by
      have hDg := hg.continuous_fderiv one_ne_zero
      simp only [funext (DifferentialGeometry.Analysis.GeometricMeasure.BoundedVariation.euclideanDivergence_eq_sum_inner
        (stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin N))) g)]
      exact continuous_finsetSum _ fun i _ ↦ continuous_const.inner (hDg.clm_apply continuous_const)
    have hsupp : HasCompactSupport (DifferentialGeometry.Analysis.GeometricMeasure.BoundedVariation.euclideanDivergence g) :=
      hgc.mono' (DifferentialGeometry.Analysis.GeometricMeasure.BoundedVariation.support_euclideanDivergence_subset g)
    exact (hcont.integrable_of_hasCompactSupport hsupp).integrableOn
  refine ⟨fun g h hg hgc hh hhc ↦ ?_, fun c g hg ↦ ?_⟩
  · have hpt : ∀ x, DifferentialGeometry.Analysis.GeometricMeasure.BoundedVariation.euclideanDivergence (g + h) x =
        DifferentialGeometry.Analysis.GeometricMeasure.BoundedVariation.euclideanDivergence g x +
          DifferentialGeometry.Analysis.GeometricMeasure.BoundedVariation.euclideanDivergence h x := by
      intro x
      simp only [DifferentialGeometry.Analysis.GeometricMeasure.BoundedVariation.euclideanDivergence,
        fderiv_add (hg.differentiable one_ne_zero x) (hh.differentiable one_ne_zero x),
        ContinuousLinearMap.toLinearMap_add, map_add]
    simp only [hpt]
    exact integral_add (hint g hg hgc) (hint h hh hhc)
  · have hpt : ∀ x, DifferentialGeometry.Analysis.GeometricMeasure.BoundedVariation.euclideanDivergence (c • g) x =
        c * DifferentialGeometry.Analysis.GeometricMeasure.BoundedVariation.euclideanDivergence g x := by
      intro x
      simp only [DifferentialGeometry.Analysis.GeometricMeasure.BoundedVariation.euclideanDivergence,
        fderiv_const_smul (hg.differentiable one_ne_zero x) c,
        ContinuousLinearMap.toLinearMap_smul, map_smul, smul_eq_mul]
    simp only [hpt]
    exact integral_const_mul c _
private theorem divergence_integral_bound : ∀ (N : ℕ) (U E : Set (EuclideanSpace ℝ (Fin N))), IsOpen U → NullMeasurableSet E volume → HasLocallyFinitePerimeter U E → ∀ K : Set (EuclideanSpace ℝ (Fin N)), IsCompact K → K ⊆ U → ∃ C : ℝ, 0 ≤ C ∧ ∀ g : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N), ContDiff ℝ 1 g → HasCompactSupport g → tsupport g ⊆ K → ∀ M : ℝ, (∀ x, ‖g x‖ ≤ M) → |∫ x in E ∩ U, DifferentialGeometry.Analysis.GeometricMeasure.BoundedVariation.euclideanDivergence g x| ≤ C * M := by
  intro N U E hU hE hBV K hK hKU
  obtain ⟨-, -, hbound⟩ := hBV
  obtain ⟨W, hWo, hKW, hWU, hWc⟩ := exists_open_between_and_isCompact_closure hK hU hKU
  obtain ⟨c, hc, hcW⟩ := hbound W hWo ⟨hWc, hWU⟩
  refine ⟨c, hc, ?_⟩
  have hupper : ∀ g : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N), ContDiff ℝ 1 g → HasCompactSupport g → tsupport g ⊆ K →
      ∀ M : ℝ, (∀ x, ‖g x‖ ≤ M) →
        ∫ x in E ∩ U, DifferentialGeometry.Analysis.GeometricMeasure.BoundedVariation.euclideanDivergence g x ≤ c * M := by
    intro g hg hgc hgK M hM
    let G : C_c(EuclideanSpace ℝ (Fin N), EuclideanSpace ℝ (Fin N)) := ⟨⟨g, hg.continuous⟩, hgc⟩
    have ha := hcW G hg (hgK.trans hKW)
    have hb : ∫ x in W, E.indicator (fun _ ↦ (1 : ℝ)) x *
          DifferentialGeometry.Analysis.GeometricMeasure.BoundedVariation.euclideanDivergence g x =
        ∫ x in E ∩ U, DifferentialGeometry.Analysis.GeometricMeasure.BoundedVariation.euclideanDivergence g x := by
      rw [← integral_indicator hWo.measurableSet,
        ← integral_indicator₀ (hE.inter hU.measurableSet.nullMeasurableSet)]
      congr 1
      ext x
      by_cases hxW : x ∈ W
      · have hxU : x ∈ U := hWU (subset_closure hxW)
        by_cases hxE : x ∈ E <;> simp [hxW, hxU, hxE]
      · have hx0 : DifferentialGeometry.Analysis.GeometricMeasure.BoundedVariation.euclideanDivergence g x = 0 :=
          Function.notMem_support.mp fun hx ↦
            hxW (hKW (hgK (DifferentialGeometry.Analysis.GeometricMeasure.BoundedVariation.support_euclideanDivergence_subset g hx)))
        rw [Set.indicator_of_notMem hxW, eq_comm, Set.indicator_apply_eq_zero]
        exact fun _ ↦ hx0
    have hsup : DifferentialGeometry.Analysis.GeometricMeasure.BoundedVariation.compactlySupportedSupNorm G ≤ M :=
      csSup_le (Set.range_nonempty _) (by rintro _ ⟨x, rfl⟩; exact hM x)
    calc ∫ x in E ∩ U, DifferentialGeometry.Analysis.GeometricMeasure.BoundedVariation.euclideanDivergence g x
        = ∫ x in W, E.indicator (fun _ ↦ (1 : ℝ)) x *
            DifferentialGeometry.Analysis.GeometricMeasure.BoundedVariation.euclideanDivergence g x := hb.symm
      _ ≤ c * DifferentialGeometry.Analysis.GeometricMeasure.BoundedVariation.compactlySupportedSupNorm G := ha
      _ ≤ c * M := mul_le_mul_of_nonneg_left hsup hc
  intro g hg hgc hgK M hM
  have hneg : ∀ x, DifferentialGeometry.Analysis.GeometricMeasure.BoundedVariation.euclideanDivergence (-g) x =
      -DifferentialGeometry.Analysis.GeometricMeasure.BoundedVariation.euclideanDivergence g x := by
    intro x
    simp only [DifferentialGeometry.Analysis.GeometricMeasure.BoundedVariation.euclideanDivergence, fderiv_neg,
      ContinuousLinearMap.toLinearMap_neg, map_neg]
  have hlower := hupper (-g) hg.neg hgc.neg (by rwa [tsupport_neg]) M (by simpa using hM)
  simp only [hneg, integral_neg] at hlower
  exact abs_le.mpr ⟨by linarith, hupper g hg hgc hgK M hM⟩
private theorem exists_extend_C1_functional : ∀ (N : ℕ) (U : Set (EuclideanSpace ℝ (Fin N)))
    (Λ₀ : (EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)) → ℝ), IsOpen U →
    (∀ (g : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)) (W : Set (EuclideanSpace ℝ (Fin N))), Continuous g → HasCompactSupport g → IsOpen W →
      tsupport g ⊆ W → ∃ K : Set (EuclideanSpace ℝ (Fin N)), IsCompact K ∧ tsupport g ⊆ K ∧ K ⊆ W ∧
        ∃ h : ℕ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N), (∀ k, ContDiff ℝ 1 (h k) ∧ HasCompactSupport (h k) ∧
          tsupport (h k) ⊆ K) ∧ TendstoUniformly h g atTop) →
    (∀ g h : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N), ContDiff ℝ 1 g → HasCompactSupport g → tsupport g ⊆ U →
      ContDiff ℝ 1 h → HasCompactSupport h → tsupport h ⊆ U → Λ₀ (g + h) = Λ₀ g + Λ₀ h) →
    (∀ (c : ℝ) (g : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)), ContDiff ℝ 1 g → HasCompactSupport g → tsupport g ⊆ U →
      Λ₀ (c • g) = c * Λ₀ g) →
    (∀ K : Set (EuclideanSpace ℝ (Fin N)), IsCompact K → K ⊆ U → ∃ C : ℝ, 0 ≤ C ∧ ∀ g : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N),
      ContDiff ℝ 1 g → HasCompactSupport g → tsupport g ⊆ K → ∀ M : ℝ, (∀ x, ‖g x‖ ≤ M) →
        |Λ₀ g| ≤ C * M) →
    ∃ Λ : (EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)) → ℝ,
      (∀ g h : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N), Continuous g → HasCompactSupport g → tsupport g ⊆ U →
        Continuous h → HasCompactSupport h → tsupport h ⊆ U → Λ (g + h) = Λ g + Λ h) ∧
      (∀ (c : ℝ) (g : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)), Continuous g → HasCompactSupport g → tsupport g ⊆ U →
        Λ (c • g) = c * Λ g) ∧
      (∀ K : Set (EuclideanSpace ℝ (Fin N)), IsCompact K → K ⊆ U → ∃ C : ℝ, ∀ g : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N), Continuous g →
        tsupport g ⊆ K → (∀ x, ‖g x‖ ≤ 1) → Λ g ≤ C) ∧
      ∀ g : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N), ContDiff ℝ 1 g → HasCompactSupport g → tsupport g ⊆ U → Λ g = Λ₀ g := by
  intro N U Λ₀ hU happ hadd hhom hbd
  have hclose : ∀ (g : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)) (s s' : ℕ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)) (L : Set (EuclideanSpace ℝ (Fin N))),
      IsCompact L → L ⊆ U →
      (∀ k, ContDiff ℝ 1 (s k) ∧ HasCompactSupport (s k) ∧ tsupport (s k) ⊆ L) →
      (∀ k, ContDiff ℝ 1 (s' k) ∧ HasCompactSupport (s' k) ∧ tsupport (s' k) ⊆ L) →
      TendstoUniformly s g atTop → TendstoUniformly s' g atTop →
      ∀ ε > 0, ∃ k₀ : ℕ, ∀ m ≥ k₀, ∀ n ≥ k₀, |Λ₀ (s m) - Λ₀ (s' n)| < ε := by
    intro g s s' L hL hLU hs hs' hsg hs'g ε hε
    obtain ⟨C, hC0, hC⟩ := hbd L hL hLU
    have hC1 : 0 < C + 1 := by linarith
    have hδ : 0 < ε / (2 * (C + 1)) := div_pos hε (by linarith)
    obtain ⟨k₁, hk₁⟩ := eventually_atTop.mp (Metric.tendstoUniformly_iff.mp hsg _ hδ)
    obtain ⟨k₂, hk₂⟩ := eventually_atTop.mp (Metric.tendstoUniformly_iff.mp hs'g _ hδ)
    refine ⟨max k₁ k₂, fun m hm n hn => ?_⟩
    have hm' := hk₁ m (le_of_max_le_left hm)
    have hn' := hk₂ n (le_of_max_le_right hn)
    have hd : ContDiff ℝ 1 (s m - s' n) := (hs m).1.sub (hs' n).1
    have hdc : HasCompactSupport (s m - s' n) := (hs m).2.1.sub (hs' n).2.1
    have hdL : tsupport (s m - s' n) ⊆ L :=
      (tsupport_sub (s m) (s' n)).trans (union_subset (hs m).2.2 (hs' n).2.2)
    have hsplit := hadd (s m - s' n) (s' n) hd hdc (hdL.trans hLU) (hs' n).1 (hs' n).2.1
      ((hs' n).2.2.trans hLU)
    rw [sub_add_cancel] at hsplit
    have hle := hC (s m - s' n) hd hdc hdL (2 * (ε / (2 * (C + 1)))) fun x => by
      rw [Pi.sub_apply, ← dist_eq_norm]
      linarith [dist_triangle_left (s m x) (s' n x) (g x), hm' x, hn' x]
    rw [hsplit, add_sub_cancel_right]
    refine hle.trans_lt ?_
    rw [show C * (2 * (ε / (2 * (C + 1)))) = C / (C + 1) * ε by field_simp]
    exact mul_lt_of_lt_one_left hε ((div_lt_one hC1).mpr (lt_add_one C))
  have hseq : ∀ g : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N), ∃ s : ℕ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N),
      Continuous g → HasCompactSupport g → tsupport g ⊆ U → ∃ L : Set (EuclideanSpace ℝ (Fin N)), IsCompact L ∧
        L ⊆ U ∧ (∀ k, ContDiff ℝ 1 (s k) ∧ HasCompactSupport (s k) ∧ tsupport (s k) ⊆ L) ∧
          TendstoUniformly s g atTop := by
    intro g
    by_cases hg : Continuous g ∧ HasCompactSupport g ∧ tsupport g ⊆ U
    · obtain ⟨K, hK, -, hKU, h, hh, hhg⟩ := happ g U hg.1 hg.2.1 hU hg.2.2
      exact ⟨h, fun _ _ _ => ⟨K, hK, hKU, hh, hhg⟩⟩
    · exact ⟨0, fun h₁ h₂ h₃ => absurd ⟨h₁, h₂, h₃⟩ hg⟩
  choose S hS using hseq
  have hstar : ∀ g : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N), Continuous g → HasCompactSupport g → tsupport g ⊆ U →
      ∀ (s : ℕ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)) (L : Set (EuclideanSpace ℝ (Fin N))), IsCompact L → L ⊆ U →
      (∀ k, ContDiff ℝ 1 (s k) ∧ HasCompactSupport (s k) ∧ tsupport (s k) ⊆ L) →
      TendstoUniformly s g atTop →
      Tendsto (fun k => Λ₀ (s k)) atTop (𝓝 (limUnder atTop fun k => Λ₀ (S g k))) := by
    intro g hg hgc hgU s L hL hLU hs hsg
    obtain ⟨L', hL', hL'U, hSg, hSgt⟩ := hS g hg hgc hgU
    have hLL : IsCompact (L ∪ L') := hL.union hL'
    have hLLU : L ∪ L' ⊆ U := union_subset hLU hL'U
    have hs2 : ∀ k, ContDiff ℝ 1 (s k) ∧ HasCompactSupport (s k) ∧ tsupport (s k) ⊆ L ∪ L' :=
      fun k => ⟨(hs k).1, (hs k).2.1, (hs k).2.2.trans subset_union_left⟩
    have hS2 : ∀ k, ContDiff ℝ 1 (S g k) ∧ HasCompactSupport (S g k) ∧
        tsupport (S g k) ⊆ L ∪ L' :=
      fun k => ⟨(hSg k).1, (hSg k).2.1, (hSg k).2.2.trans subset_union_right⟩
    have hcauchy : CauchySeq fun k => Λ₀ (S g k) := by
      rw [Metric.cauchySeq_iff]
      intro ε hε
      obtain ⟨k₀, hk₀⟩ := hclose g (S g) (S g) _ hLL hLLU hS2 hS2 hSgt hSgt ε hε
      exact ⟨k₀, fun m hm n hn => by rw [Real.dist_eq]; exact hk₀ m hm n hn⟩
    have hlim := Metric.tendsto_atTop.mp hcauchy.tendsto_limUnder
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨k₁, hk₁⟩ := hlim (ε / 2) (half_pos hε)
    obtain ⟨k₀, hk₀⟩ := hclose g s (S g) _ hLL hLLU hs2 hS2 hsg hSgt (ε / 2) (half_pos hε)
    refine ⟨max k₀ k₁, fun n hn => ?_⟩
    have h₁ := hk₁ n (le_of_max_le_right hn)
    have h₂ := hk₀ n (le_of_max_le_left hn) n (le_of_max_le_left hn)
    rw [Real.dist_eq] at h₁ ⊢
    calc |Λ₀ (s n) - limUnder atTop (fun k => Λ₀ (S g k))|
        ≤ |Λ₀ (s n) - Λ₀ (S g n)| + |Λ₀ (S g n) - limUnder atTop (fun k => Λ₀ (S g k))| :=
          abs_sub_le _ _ _
      _ < ε / 2 + ε / 2 := add_lt_add h₂ h₁
      _ = ε := add_halves ε
  refine ⟨fun g => limUnder atTop fun k => Λ₀ (S g k), ?_, ?_, ?_, ?_⟩
  · intro g h hg hgc hgU hh hhc hhU
    obtain ⟨L, hL, hLU, hSg, hSgt⟩ := hS g hg hgc hgU
    obtain ⟨L', hL', hL'U, hSh, hSht⟩ := hS h hh hhc hhU
    have h₁ := hstar (g + h) (hg.add hh) (hgc.add hhc)
      ((tsupport_add g h).trans (union_subset hgU hhU)) (fun k => S g k + S h k) (L ∪ L')
      (hL.union hL') (union_subset hLU hL'U)
      (fun k => ⟨(hSg k).1.add (hSh k).1, (hSg k).2.1.add (hSh k).2.1,
        (tsupport_add (S g k) (S h k)).trans (union_subset_union (hSg k).2.2 (hSh k).2.2)⟩)
      (hSgt.add hSht)
    have h₂ := (hstar g hg hgc hgU (S g) L hL hLU hSg hSgt).add
      (hstar h hh hhc hhU (S h) L' hL' hL'U hSh hSht)
    refine tendsto_nhds_unique h₁ (h₂.congr fun k => ?_)
    exact (hadd _ _ (hSg k).1 (hSg k).2.1 ((hSg k).2.2.trans hLU) (hSh k).1 (hSh k).2.1
      ((hSh k).2.2.trans hL'U)).symm
  · intro c g hg hgc hgU
    obtain ⟨L, hL, hLU, hSg, hSgt⟩ := hS g hg hgc hgU
    have hcs : TendstoUniformly (fun k => c • S g k) (c • g) atTop := by
      rw [Metric.tendstoUniformly_iff] at hSgt ⊢
      intro ε hε
      have hc1 : 0 < ‖c‖ + 1 := by positivity
      filter_upwards [hSgt (ε / (‖c‖ + 1)) (div_pos hε hc1)] with k hk x
      change dist (c • g x) (c • S g k x) < ε
      rw [dist_smul₀]
      calc ‖c‖ * dist (g x) (S g k x) ≤ ‖c‖ * (ε / (‖c‖ + 1)) :=
            mul_le_mul_of_nonneg_left (hk x).le (norm_nonneg c)
        _ < (‖c‖ + 1) * (ε / (‖c‖ + 1)) :=
            mul_lt_mul_of_pos_right (lt_add_one _) (div_pos hε hc1)
        _ = ε := by field_simp
    have h₁ := hstar (c • g) (hg.const_smul c) (hgc.mono (Function.support_const_smul_subset c g))
      ((closure_mono (Function.support_const_smul_subset c g)).trans hgU) (fun k => c • S g k) L
      hL hLU (fun k => ⟨(hSg k).1.const_smul c,
        (hSg k).2.1.mono (Function.support_const_smul_subset c (S g k)),
        (closure_mono (Function.support_const_smul_subset c (S g k))).trans (hSg k).2.2⟩) hcs
    have h₂ := (hstar g hg hgc hgU (S g) L hL hLU hSg hSgt).const_mul c
    refine tendsto_nhds_unique h₁ (h₂.congr fun k => ?_)
    exact (hhom c _ (hSg k).1 (hSg k).2.1 ((hSg k).2.2.trans hLU)).symm
  · intro K hK hKU
    obtain ⟨W, hW, hKW, hWU, hWc⟩ := exists_open_between_and_isCompact_closure hK hU hKU
    obtain ⟨C, hC0, hC⟩ := hbd (closure W) hWc hWU
    refine ⟨C, fun g hg hgK hg1 => ?_⟩
    have hgc : HasCompactSupport g := hK.of_isClosed_subset (isClosed_tsupport g) hgK
    obtain ⟨K', hK', -, hK'W, h, hh, hhg⟩ := happ g W hg hgc hW (hgK.trans hKW)
    have hlim := hstar g hg hgc (hgK.trans hKU) h K' hK' (hK'W.trans (subset_closure.trans hWU))
      hh hhg
    have hC1 : 0 < C + 1 := by linarith
    refine le_of_forall_pos_le_add fun ε hε => le_of_tendsto hlim ?_
    filter_upwards [Metric.tendstoUniformly_iff.mp hhg (ε / (C + 1)) (div_pos hε hC1)] with k hk
    have hbound := hC (h k) (hh k).1 (hh k).2.1 ((hh k).2.2.trans (hK'W.trans subset_closure))
      (1 + ε / (C + 1)) fun x => by
        have h₁ := norm_sub_norm_le (h k x) (g x)
        rw [← dist_eq_norm, dist_comm] at h₁
        linarith [hg1 x, hk x]
    have h₃ : C * (ε / (C + 1)) ≤ ε := by
      rw [mul_div_assoc', div_le_iff₀ hC1]
      nlinarith
    calc Λ₀ (h k) ≤ |Λ₀ (h k)| := le_abs_self _
      _ ≤ C * (1 + ε / (C + 1)) := hbound
      _ ≤ C + ε := by rw [mul_add, mul_one]; linarith
  · intro g hg hgc hgU
    have h₁ := hstar g hg.continuous hgc hgU (fun _ => g) (tsupport g) hgc.isCompact hgU
      (fun _ => ⟨hg, hgc, subset_rfl⟩)
      (Metric.tendstoUniformly_iff.mpr fun ε hε => Eventually.of_forall fun _ x => by
        simpa using hε)
    exact tendsto_nhds_unique h₁ tendsto_const_nhds
private theorem exists_c1_uniform_approx : ∀ (N : ℕ) (g : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (W : Set (EuclideanSpace ℝ (Fin N))), Continuous g → HasCompactSupport g → IsOpen W → tsupport g ⊆ W →
    ∃ K : Set (EuclideanSpace ℝ (Fin N)), IsCompact K ∧ tsupport g ⊆ K ∧ K ⊆ W ∧ ∃ h : ℕ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N),
      (∀ k, ContDiff ℝ 1 (h k) ∧ HasCompactSupport (h k) ∧ tsupport (h k) ⊆ K) ∧
        TendstoUniformly h g atTop := by
  intro N g W hg hgc hW hgW
  obtain ⟨δ, hδ, hδW⟩ := hgc.isCompact.exists_cthickening_subset_open hW hgW
  refine ⟨Metric.cthickening δ (tsupport g), hgc.isCompact.cthickening,
    Metric.self_subset_cthickening _, hδW, ?_⟩
  have hu := hgc.uniformContinuous_of_continuous hg
  have hη : ∀ k : ℕ, ∃ ε > 0, ε ≤ δ ∧
      ∀ a b, dist a b < ε → dist (g a) (g b) < 1 / ((k : ℝ) + 1) := by
    intro k
    obtain ⟨ε, hε, hεg⟩ := Metric.uniformContinuous_iff.mp hu _ (Nat.one_div_pos_of_nat (n := k))
    exact ⟨min ε δ, lt_min hε hδ, min_le_right _ _,
      fun a b hab => hεg (hab.trans_le (min_le_left _ _))⟩
  choose ε hε hεδ hεg using hη
  have hφ : ∀ k : ℕ, ∃ φ : EuclideanSpace ℝ (Fin N) → ℝ, ContDiff ℝ 1 φ ∧ HasCompactSupport φ ∧ (∀ x, 0 ≤ φ x) ∧
      ∫ x, φ x = 1 ∧ Function.support φ ⊆ Metric.ball 0 (ε k) := by
    intro k
    let b : ContDiffBump (0 : EuclideanSpace ℝ (Fin N)) := ⟨ε k / 2, ε k, half_pos (hε k), half_lt_self (hε k)⟩
    have hpos : 0 < ∫ x, b x :=
      b.continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero b.hasCompactSupport
        (fun x => b.nonneg) (x := 0)
        (by rw [b.one_of_mem_closedBall (Metric.mem_closedBall_self (half_pos (hε k)).le)]
            exact one_ne_zero)
    refine ⟨fun x => (∫ y, b y)⁻¹ * b x, contDiff_const.mul b.contDiff,
      b.hasCompactSupport.mono (Function.support_mul_subset_right _ _),
      fun x => mul_nonneg (inv_nonneg.2 hpos.le) b.nonneg, ?_, ?_⟩
    · rw [integral_const_mul, inv_mul_cancel₀ hpos.ne']
    · exact (Function.support_mul_subset_right _ _).trans b.support_eq.subset
  choose φ hφc hφs hφn hφi hφb using hφ
  refine ⟨fun k => convolution (φ k) g (ContinuousLinearMap.lsmul ℝ ℝ) volume, fun k => ?_, ?_⟩
  · have hsupp : Function.support (convolution (φ k) g (ContinuousLinearMap.lsmul ℝ ℝ) volume) ⊆
        Metric.thickening (ε k) (tsupport g) := by
      intro x hx
      by_contra hxt
      apply hx
      refine dist_le_zero.1 (dist_convolution_le (μ := volume) (z₀ := 0) le_rfl (hφb k) (hφn k)
        (hφi k) hg.aestronglyMeasurable fun y hy => ?_)
      have hyS : y ∉ tsupport g := fun hyS =>
        hxt (Metric.mem_thickening_iff.2 ⟨y, hyS, by rw [dist_comm]; exact hy⟩)
      rw [image_eq_zero_of_notMem_tsupport hyS, dist_self]
    have htsupp : tsupport (convolution (φ k) g (ContinuousLinearMap.lsmul ℝ ℝ) volume) ⊆
        Metric.cthickening δ (tsupport g) :=
      closure_minimal (hsupp.trans ((Metric.thickening_subset_cthickening _ _).trans
        (Metric.cthickening_mono (hεδ k) _))) Metric.isClosed_cthickening
    exact ⟨(hφs k).contDiff_convolution_left _ (hφc k) hg.locallyIntegrable,
      hgc.isCompact.cthickening.of_isClosed_subset (isClosed_tsupport _) htsupp, htsupp⟩
  · rw [Metric.tendstoUniformly_iff]
    intro η hη
    obtain ⟨k₀, hk₀⟩ := exists_nat_one_div_lt hη
    filter_upwards [eventually_ge_atTop k₀] with k hk x
    rw [dist_comm]
    refine lt_of_le_of_lt ?_ ((Nat.one_div_le_one_div hk).trans_lt hk₀)
    exact dist_convolution_le (μ := volume) (z₀ := g x) Nat.one_div_pos_of_nat.le (hφb k)
      (hφn k) (hφi k) hg.aestronglyMeasurable fun y hy => (hεg k y x hy).le
private theorem isLocallyBV_of_isGaussGreenPair : ∀ (N : ℕ) (U E : Set (EuclideanSpace ℝ (Fin N)))
    (μ : Measure (EuclideanSpace ℝ (Fin N))) (ν : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)), IsOpen U → NullMeasurableSet E volume →
    IsGaussGreenPair U E μ ν → HasLocallyFinitePerimeter U E := by
  intro N U E μ ν hU hE hpair
  obtain ⟨-, hμK, -, hν, hGG⟩ := hpair
  refine ⟨hU, ?_, fun W hWo hWU ↦ ⟨(μ (closure W)).toReal, ENNReal.toReal_nonneg,
    fun g hg hgW ↦ ?_⟩⟩
  · exact (((locallyIntegrable_const (1 : ℝ)).indicator
      (measurableSet_toMeasurable volume E)).congr
        (indicator_ae_eq_of_ae_eq_set hE.toMeasurable_ae_eq)).locallyIntegrableOn U
  have hgU : tsupport g ⊆ U := hgW.trans (subset_closure.trans hWU.2)
  have hdiv : ∀ x, x ∉ tsupport g →
      DifferentialGeometry.Analysis.GeometricMeasure.BoundedVariation.euclideanDivergence (⇑g) x = 0 := fun x hx ↦
    Function.notMem_support.1 fun h ↦
      hx (DifferentialGeometry.Analysis.GeometricMeasure.BoundedVariation.support_euclideanDivergence_subset _ h)
  have hR1 : ∫ x in W, E.indicator (fun _ ↦ (1 : ℝ)) x *
        DifferentialGeometry.Analysis.GeometricMeasure.BoundedVariation.euclideanDivergence (⇑g) x =
      ∫ x in E ∩ U, DifferentialGeometry.Analysis.GeometricMeasure.BoundedVariation.euclideanDivergence (⇑g) x := by
    rw [← integral_indicator hWo.measurableSet,
      ← integral_indicator₀ (hE.inter hU.measurableSet.nullMeasurableSet)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    by_cases hx : x ∈ tsupport g
    · by_cases hxE : x ∈ E <;> simp [hgW hx, hgU hx, hxE]
    · rw [Set.indicator_apply_eq_zero.2 fun _ ↦ by simp [hdiv x hx],
        Set.indicator_apply_eq_zero.2 fun _ ↦ hdiv x hx]
  set M := DifferentialGeometry.Analysis.GeometricMeasure.BoundedVariation.compactlySupportedSupNorm g
  have hM : ∀ x, ‖g x‖ ≤ M := fun x ↦
    le_csSup ((map_continuous g).norm.bddAbove_range_of_hasCompactSupport
      g.hasCompactSupport.norm) (Set.mem_range_self x)
  have hbound : ∀ᵐ x ∂μ, ‖inner ℝ (g x) (ν x)‖ ≤ (closure W).indicator (fun _ ↦ M) x := by
    filter_upwards [hν] with x hx
    by_cases hxW : x ∈ closure W
    · rw [Set.indicator_of_mem hxW]
      calc ‖inner ℝ (g x) (ν x)‖ ≤ ‖g x‖ * ‖ν x‖ := norm_inner_le_norm _ _
        _ = ‖g x‖ := by rw [hx, mul_one]
        _ ≤ M := hM x
    · have hgx : g x = 0 :=
        image_eq_zero_of_notMem_tsupport fun h ↦ hxW (subset_closure (hgW h))
      simp [Set.indicator_of_notMem hxW, hgx]
  have hint : Integrable ((closure W).indicator fun _ ↦ M) μ :=
    (integrable_indicator_iff isClosed_closure.measurableSet).2
      (integrableOn_const (hμK _ hWU.1 hWU.2).ne)
  calc ∫ x in W, E.indicator (fun _ ↦ (1 : ℝ)) x *
        DifferentialGeometry.Analysis.GeometricMeasure.BoundedVariation.euclideanDivergence (⇑g) x
      = -∫ x, inner ℝ (g x) (ν x) ∂μ := by rw [hR1, hGG g hg g.hasCompactSupport hgU]
    _ ≤ ‖∫ x, inner ℝ (g x) (ν x) ∂μ‖ := (neg_le_abs _).trans_eq (Real.norm_eq_abs _).symm
    _ ≤ ∫ x, (closure W).indicator (fun _ ↦ M) x ∂μ := norm_integral_le_of_norm_le hint hbound
    _ = (μ (closure W)).toReal * M := by
      rw [integral_indicator_const _ isClosed_closure.measurableSet, smul_eq_mul, measureReal_def]
private theorem exists_bv_functional_extension : ∀ (N : ℕ) (U E : Set (EuclideanSpace ℝ (Fin N))), IsOpen U → NullMeasurableSet E volume → HasLocallyFinitePerimeter U E → ∃ Λ : (EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)) → ℝ, (∀ g h : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N), Continuous g → HasCompactSupport g → tsupport g ⊆ U → Continuous h → HasCompactSupport h → tsupport h ⊆ U → Λ (g + h) = Λ g + Λ h) ∧ (∀ (c : ℝ) (g : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)), Continuous g → HasCompactSupport g → tsupport g ⊆ U → Λ (c • g) = c * Λ g) ∧ (∀ K : Set (EuclideanSpace ℝ (Fin N)), IsCompact K → K ⊆ U → ∃ C : ℝ, ∀ g : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N), Continuous g → tsupport g ⊆ K → (∀ x, ‖g x‖ ≤ 1) → Λ g ≤ C) ∧ ∀ g : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N), ContDiff ℝ 1 g → HasCompactSupport g → tsupport g ⊆ U → Λ g = ∫ x in E ∩ U, DifferentialGeometry.Analysis.GeometricMeasure.BoundedVariation.euclideanDivergence g x := by
  intro N U E hU hE hBV
  obtain ⟨hadd, hsmul⟩ := setIntegral_divergence_add N (E ∩ U)
  exact exists_extend_C1_functional N U
    (fun g ↦ ∫ x in E ∩ U, DifferentialGeometry.Analysis.GeometricMeasure.BoundedVariation.euclideanDivergence g x) hU
    (exists_c1_uniform_approx N)
    (fun g h hg hgc _ hh hhc _ ↦ hadd g h hg hgc hh hhc) (fun c g hg _ _ ↦ hsmul c g hg)
    (divergence_integral_bound N U E hU hE hBV)
private theorem exists_riesz_measure_sigmaCompact : ∀ (X : Type) [TopologicalSpace X]
    [T2Space X] [LocallyCompactSpace X] [SigmaCompactSpace X] [MeasurableSpace X] [BorelSpace X]
    (N : ℕ) (L : C_c(X, EuclideanSpace ℝ (Fin N)) →ₗ[ℝ] ℝ), (∀ K : Set X, IsCompact K → ∃ C : ℝ,
      ∀ f : C_c(X, EuclideanSpace ℝ (Fin N)), (∀ x, ‖f x‖ ≤ 1) → tsupport f ⊆ K → L f ≤ C) →
    ∃ (μ : Measure X) (ν : X → EuclideanSpace ℝ (Fin N)), (∀ K : Set X, IsCompact K → μ K < ∞) ∧
      StronglyMeasurable ν ∧ (∀ᵐ x ∂μ, ‖ν x‖ = 1) ∧
      ∀ f : C_c(X, EuclideanSpace ℝ (Fin N)), L f = ∫ x, inner ℝ (f x) (ν x) ∂μ := by
  intro X _ _ _ _ mX _ N L hbound
  have hL : IsLocallyBoundedCcFunctional L := fun K hK ↦ by
    obtain ⟨C, hC⟩ := hbound K hK
    exact ⟨C, by rintro _ ⟨f, ⟨hf1, hfK⟩, rfl⟩; exact hC f hf1 hfK⟩
  obtain ⟨μ, hμ, ν, hν, hunit, hrep⟩ := riesz_representation L hL
  have hle : mX ≤ μ.caratheodory :=
    (BorelSpace.measurable_eq (α := X)).le.trans hμ.borel_regular.borel_le_caratheodory
  have hν' : Measurable[μ.caratheodory] ν := hν.mono le_rfl (BorelSpace.measurable_eq).le
  set μc := μ.toCaratheodoryMeasure
  have hopen := isOpenSigmaFinite_of_finite_compacts hμ.finite_compacts
  have hnull : NullMeasurable ν (μc.trim hle) := fun T hT ↦ by
    obtain ⟨B, hBA, hB, hAB, -⟩ := hμ.borel_regular.exists_borel_subset_mod_null hopen (hν' hT)
    obtain ⟨C, hABC, hC, hC0⟩ := hμ.borel_regular.exists_borel_superset (ν ⁻¹' T \ B)
    have hBm : MeasurableSet B := (BorelSpace.measurable_eq (α := X)) ▸ hB
    have hCm : MeasurableSet C := (BorelSpace.measurable_eq (α := X)) ▸ hC
    have h0 : μc.trim hle (ν ⁻¹' T \ B) = 0 := by
      refine measure_mono_null hABC ?_
      rw [trim_measurableSet_eq hle hCm, hμ.toCaratheodoryMeasure_apply_all, hC0, hAB]
    rw [← union_sdiff_cancel hBA]
    exact hBm.nullMeasurableSet.union (NullMeasurableSet.of_null h0)
  have hae := hnull.aemeasurable
  have hνμc : ν =ᵐ[μc] hae.mk ν := ae_eq_of_ae_eq_trim hae.ae_eq_mk
  refine ⟨μc.trim hle, hae.mk ν, fun K hK ↦ ?_, hae.measurable_mk.stronglyMeasurable, ?_, fun f ↦ ?_⟩
  · rw [trim_measurableSet_eq hle hK.isClosed.measurableSet, hμ.toCaratheodoryMeasure_apply_all]
    exact hμ.finite_compacts hK
  · have hm : MeasurableSet {x | ¬‖hae.mk ν x‖ = 1} :=
      (measurableSet_eq_fun hae.measurable_mk.norm measurable_const).compl
    rw [ae_iff, trim_measurableSet_eq hle hm, ← ae_iff]
    filter_upwards [hunit, hνμc] with x hx hxe
    rwa [← hxe]
  · rw [hrep f, ← integral_trim hle ((map_continuous f).stronglyMeasurable.inner
      hae.measurable_mk.stronglyMeasurable)]
    exact integral_congr_ae (hνμc.mono fun x hx ↦ congrArg (inner ℝ (f x)) hx)
private theorem exists_zero_extension_functional : ∀ (N : ℕ) (U : Set (EuclideanSpace ℝ (Fin N))) (Λ : (EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)) → ℝ), IsOpen U → (∀ g h : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N), Continuous g → HasCompactSupport g → tsupport g ⊆ U → Continuous h → HasCompactSupport h → tsupport h ⊆ U → Λ (g + h) = Λ g + Λ h) → (∀ (c : ℝ) (g : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)), Continuous g → HasCompactSupport g → tsupport g ⊆ U → Λ (c • g) = c * Λ g) → (∀ K : Set (EuclideanSpace ℝ (Fin N)), IsCompact K → K ⊆ U → ∃ C : ℝ, ∀ g : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N), Continuous g → tsupport g ⊆ K → (∀ x, ‖g x‖ ≤ 1) → Λ g ≤ C) → ∃ L : C_c(U, EuclideanSpace ℝ (Fin N)) →ₗ[ℝ] ℝ, (∀ K : Set U, IsCompact K → ∃ C : ℝ, ∀ f : C_c(U, EuclideanSpace ℝ (Fin N)), (∀ x, ‖f x‖ ≤ 1) → tsupport f ⊆ K → L f ≤ C) ∧ ∀ g : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N), Continuous g → HasCompactSupport g → tsupport g ⊆ U → ∃ f : C_c(U, EuclideanSpace ℝ (Fin N)), (∀ y : U, f y = g ↑y) ∧ L f = Λ g := by
  intro N U Λ hU hadd hsmul hbd
  let E : C_c(U, EuclideanSpace ℝ (Fin N)) → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N) := fun f ↦ Subtype.val.extend (⇑f) 0
  have hEval : ∀ (f : C_c(U, EuclideanSpace ℝ (Fin N))) (y : U), E f y = f y := fun f y ↦
    Subtype.val_injective.extend_apply _ _ y
  have hEout : ∀ (f : C_c(U, EuclideanSpace ℝ (Fin N))) (x : EuclideanSpace ℝ (Fin N)), x ∉ U → E f x = 0 := fun f x hx ↦
    Function.extend_apply' _ _ x fun ⟨y, hy⟩ ↦ hx (hy ▸ y.2)
  have hEcont : ∀ f : C_c(U, EuclideanSpace ℝ (Fin N)), Continuous (E f) := fun f ↦
    HasCompactSupport.continuous_extend_zero hU f.continuous f.hasCompactSupport
  have hEcs : ∀ f : C_c(U, EuclideanSpace ℝ (Fin N)), HasCompactSupport (E f) := fun f ↦
    f.hasCompactSupport.extend_zero continuous_subtype_val
  have hEsupp : ∀ f : C_c(U, EuclideanSpace ℝ (Fin N)), tsupport (E f) ⊆ Subtype.val '' tsupport f := fun f ↦
    f.hasCompactSupport.tsupport_extend_zero_subset continuous_subtype_val
  have hEU : ∀ f : C_c(U, EuclideanSpace ℝ (Fin N)), tsupport (E f) ⊆ U := fun f ↦
    (hEsupp f).trans (Subtype.coe_image_subset _ _)
  have hEadd : ∀ f f' : C_c(U, EuclideanSpace ℝ (Fin N)), E (f + f') = E f + E f' := by
    intro f f'
    funext x
    by_cases hx : x ∈ U
    · lift x to U using hx
      simp [hEval]
    · simp [hEout _ _ hx]
  have hEsmul : ∀ (c : ℝ) (f : C_c(U, EuclideanSpace ℝ (Fin N))), E (c • f) = c • E f := by
    intro c f
    funext x
    by_cases hx : x ∈ U
    · lift x to U using hx
      simp [hEval]
    · simp [hEout _ _ hx]
  refine ⟨{ toFun := fun f ↦ Λ (E f)
            map_add' := fun f f' ↦ by
              simp only [hEadd]
              exact hadd _ _ (hEcont f) (hEcs f) (hEU f) (hEcont f') (hEcs f') (hEU f')
            map_smul' := fun c f ↦ by
              simp only [hEsmul, RingHom.id_apply, smul_eq_mul]
              exact hsmul c _ (hEcont f) (hEcs f) (hEU f) }, ?_, ?_⟩
  · intro K hK
    obtain ⟨C, hC⟩ := hbd (Subtype.val '' K) (hK.image continuous_subtype_val)
      (Subtype.coe_image_subset _ _)
    refine ⟨C, fun f hf1 hfK ↦ hC (E f) (hEcont f) ((hEsupp f).trans (image_mono hfK)) ?_⟩
    intro x
    by_cases hx : x ∈ U
    · lift x to U using hx
      rw [hEval]
      exact hf1 x
    · rw [hEout _ _ hx, norm_zero]
      exact zero_le_one
  · intro g hg hgc hgU
    have hK₀ : IsCompact (Subtype.val ⁻¹' tsupport g : Set U) := by
      rw [Subtype.isCompact_iff, Subtype.image_preimage_coe, inter_eq_right.mpr hgU]
      exact hgc
    let f : C_c(U, EuclideanSpace ℝ (Fin N)) :=
      ⟨⟨g ∘ Subtype.val, hg.comp continuous_subtype_val⟩,
        HasCompactSupport.intro hK₀ fun y hy ↦ image_eq_zero_of_notMem_tsupport (f := g) hy⟩
    have hEf : E f = g := by
      funext x
      by_cases hx : x ∈ U
      · lift x to U using hx
        rw [hEval]
        rfl
      · rw [hEout _ _ hx]
        exact (image_eq_zero_of_notMem_tsupport fun h ↦ hx (hgU h)).symm
    exact ⟨f, fun y ↦ rfl, show Λ (E f) = Λ g by rw [hEf]⟩
private theorem exists_pushforward_subtype : ∀ (N : ℕ) (U : Set (EuclideanSpace ℝ (Fin N))) (μ₀ : Measure U) (ν₀ : U → EuclideanSpace ℝ (Fin N)), MeasurableSet U → (∀ K : Set U, IsCompact K → μ₀ K < ∞) → AEStronglyMeasurable ν₀ μ₀ → (∀ᵐ y ∂μ₀, ‖ν₀ y‖ = 1) → ∃ (μ : Measure (EuclideanSpace ℝ (Fin N))) (ν : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)), μ Uᶜ = 0 ∧ (∀ K : Set (EuclideanSpace ℝ (Fin N)), IsCompact K → K ⊆ U → μ K < ∞) ∧ AEStronglyMeasurable ν μ ∧ (∀ᵐ x ∂μ, ‖ν x‖ = 1) ∧ ∀ g : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N), ∫ x, inner ℝ (g x) (ν x) ∂μ = ∫ y, inner ℝ (g ↑y) (ν₀ y) ∂μ₀ := by
  intro N U μ₀ ν₀ hU hfin hν₀ hnorm
  have hι : MeasurableEmbedding ((↑) : U → EuclideanSpace ℝ (Fin N)) := MeasurableEmbedding.subtype_coe hU
  have hνι : (Function.extend ((↑) : U → EuclideanSpace ℝ (Fin N)) ν₀ 0) ∘ ((↑) : U → EuclideanSpace ℝ (Fin N)) = ν₀ :=
    funext fun y ↦ Subtype.val_injective.extend_apply ν₀ 0 y
  refine ⟨μ₀.map (↑), Function.extend ((↑) : U → EuclideanSpace ℝ (Fin N)) ν₀ 0, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hι.map_apply, preimage_compl, Subtype.coe_preimage_self, compl_univ, measure_empty]
  · intro K hK hKU
    rw [hι.map_apply]
    refine hfin _ ?_
    rwa [Subtype.isCompact_iff, Subtype.image_preimage_coe, inter_eq_right.2 hKU]
  · rw [hι.aestronglyMeasurable_map_iff, hνι]
    exact hν₀
  · rw [hι.ae_map_iff]
    filter_upwards [hnorm] with y hy
    rwa [Subtype.val_injective.extend_apply]
  · intro g
    rw [hι.integral_map]
    simp only [Subtype.val_injective.extend_apply]
private theorem exists_riesz_measure_on_open : ∀ (N : ℕ) (U : Set (EuclideanSpace ℝ (Fin N))) (Λ : (EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)) → ℝ), IsOpen U → (∀ g h : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N), Continuous g → HasCompactSupport g → tsupport g ⊆ U → Continuous h → HasCompactSupport h → tsupport h ⊆ U → Λ (g + h) = Λ g + Λ h) → (∀ (c : ℝ) (g : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)), Continuous g → HasCompactSupport g → tsupport g ⊆ U → Λ (c • g) = c * Λ g) → (∀ K : Set (EuclideanSpace ℝ (Fin N)), IsCompact K → K ⊆ U → ∃ C : ℝ, ∀ g : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N), Continuous g → tsupport g ⊆ K → (∀ x, ‖g x‖ ≤ 1) → Λ g ≤ C) → ∃ (μ : Measure (EuclideanSpace ℝ (Fin N))) (ν : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)), μ Uᶜ = 0 ∧ (∀ K : Set (EuclideanSpace ℝ (Fin N)), IsCompact K → K ⊆ U → μ K < ∞) ∧ AEStronglyMeasurable ν μ ∧ (∀ᵐ x ∂μ, ‖ν x‖ = 1) ∧ ∀ g : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N), Continuous g → HasCompactSupport g → tsupport g ⊆ U → Λ g = ∫ x, inner ℝ (g x) (ν x) ∂μ := by
  intro N U Λ hU hadd hsmul hbd
  obtain ⟨L, hLbd, hLres⟩ :=
    exists_zero_extension_functional N U Λ hU hadd hsmul hbd
  have : LocallyCompactSpace U := hU.locallyCompactSpace
  have : SigmaCompactSpace U := sigmaCompactSpace_of_locallyCompact_secondCountable
  obtain ⟨μ₀, ν₀, hμ₀, hν₀, hν₀1, hL⟩ :=
    exists_riesz_measure_sigmaCompact U N L hLbd
  obtain ⟨μ, ν, hμU, hμK, hν, hν1, hint⟩ :=
    exists_pushforward_subtype N U μ₀ ν₀ hU.measurableSet hμ₀
      hν₀.aestronglyMeasurable hν₀1
  refine ⟨μ, ν, hμU, hμK, hν, hν1, fun g hg hgc hgU ↦ ?_⟩
  obtain ⟨f, hf, hLf⟩ := hLres g hg hgc hgU
  calc Λ g = L f := hLf.symm
    _ = ∫ y, inner ℝ (f y) (ν₀ y) ∂μ₀ := hL f
    _ = ∫ y, inner ℝ (g ↑y) (ν₀ y) ∂μ₀ := by simp only [hf]
    _ = ∫ x, inner ℝ (g x) (ν x) ∂μ := (hint g).symm
private theorem pairing_eq_of_continuous : ∀ (N : ℕ) (U E : Set (EuclideanSpace ℝ (Fin N)))
    (μ μ' : Measure (EuclideanSpace ℝ (Fin N))) (ν ν' : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)), IsOpen U → IsGaussGreenPair U E μ ν →
    IsGaussGreenPair U E μ' ν' → ∀ g : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N), Continuous g → HasCompactSupport g →
    tsupport g ⊆ U → ∫ x, inner ℝ (g x) (ν x) ∂μ = ∫ x, inner ℝ (g x) (ν' x) ∂μ' := by
  rintro N U E μ μ' ν ν' hU ⟨-, hμK, hνm, hν, hGG⟩ ⟨-, hμK', hνm', hν', hGG'⟩ g hg hgc hgU
  have hC1 : ∀ h : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N), ContDiff ℝ 1 h → HasCompactSupport h → tsupport h ⊆ U →
      ∫ x, inner ℝ (h x) (ν x) ∂μ = ∫ x, inner ℝ (h x) (ν' x) ∂μ' := fun h h1 hc hU' ↦
    neg_inj.1 ((hGG h h1 hc hU').symm.trans (hGG' h h1 hc hU'))
  obtain ⟨K, hK, -, hKU, h, hh, hlim⟩ :=
    exists_c1_uniform_approx N g U hg hgc hU hgU
  obtain ⟨C, hC⟩ := hg.bounded_above_of_compact_support hgc
  have hev : ∀ᶠ k in atTop, ∀ x, dist (g x) (h k x) < 1 :=
    Metric.tendstoUniformly_iff.1 hlim 1 one_pos
  have hlimit : ∀ (m : Measure (EuclideanSpace ℝ (Fin N))) (n : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)), m K < ∞ → AEStronglyMeasurable n m →
      (∀ᵐ x ∂m, ‖n x‖ = 1) → Tendsto (fun k ↦ ∫ x, inner ℝ (h k x) (n x) ∂m) atTop
        (𝓝 (∫ x, inner ℝ (g x) (n x) ∂m)) := by
    intro m n hmK hnm hn
    refine tendsto_integral_filter_of_dominated_convergence (K.indicator fun _ ↦ C + 1)
      (Eventually.of_forall fun k ↦ ?_) ?_ ?_ (Eventually.of_forall fun x ↦ ?_)
    · exact continuous_inner.comp_aestronglyMeasurable
        ((hh k).1.continuous.aestronglyMeasurable.prodMk hnm)
    · filter_upwards [hev] with k hk
      filter_upwards [hn] with x hx
      by_cases hxK : x ∈ K
      · rw [indicator_of_mem hxK]
        calc ‖inner ℝ (h k x) (n x)‖ ≤ ‖h k x‖ * ‖n x‖ := norm_inner_le_norm _ _
          _ ≤ C + 1 := by
            rw [hx, mul_one]
            linarith [hC x, hk x, norm_sub_norm_le (h k x) (g x), dist_eq_norm (g x) (h k x),
              norm_sub_rev (h k x) (g x)]
      · have h0 : h k x = 0 := image_eq_zero_of_notMem_tsupport fun hx' ↦ hxK ((hh k).2.2 hx')
        rw [indicator_of_notMem hxK, h0, inner_zero_left, norm_zero]
    · exact (integrable_indicator_iff hK.measurableSet).2 (integrableOn_const hmK.ne)
    · exact (hlim.tendsto_at x).inner tendsto_const_nhds
  exact tendsto_nhds_unique
    ((hlimit μ ν (hμK K hK hKU) hνm hν).congr fun k ↦
      hC1 (h k) (hh k).1 (hh k).2.1 ((hh k).2.2.trans hKU))
    (hlimit μ' ν' (hμK' K hK hKU) hνm' hν')
private theorem ofReal_integral_inner_le_measure : ∀ (N : ℕ) (O : Set (EuclideanSpace ℝ (Fin N))) (μ : Measure (EuclideanSpace ℝ (Fin N))) (ν g : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)), MeasurableSet O → (∀ᵐ x ∂μ, ‖ν x‖ ≤ 1) → tsupport g ⊆ O → (∀ x, ‖g x‖ ≤ 1) → ENNReal.ofReal (∫ x, inner ℝ (g x) (ν x) ∂μ) ≤ μ O := by
  intro N O μ ν g hO hν hgO hg
  have hbound : ∀ᵐ x ∂μ, ‖inner ℝ (g x) (ν x)‖ₑ ≤ O.indicator 1 x := by
    filter_upwards [hν] with x hx
    by_cases hxO : x ∈ O
    · rw [indicator_of_mem hxO, Pi.one_apply, Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_le_one]
      calc |inner ℝ (g x) (ν x)| ≤ ‖g x‖ * ‖ν x‖ := abs_real_inner_le_norm _ _
        _ ≤ 1 * 1 := mul_le_mul (hg x) hx (norm_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    · rw [image_eq_zero_of_notMem_tsupport fun h ↦ hxO (hgO h), inner_zero_left, eNorm_zero]
      exact zero_le
  calc ENNReal.ofReal (∫ x, inner ℝ (g x) (ν x) ∂μ) ≤ ‖∫ x, inner ℝ (g x) (ν x) ∂μ‖ₑ := by
        rw [Real.eNorm_eq_ofReal_abs]
        exact ENNReal.ofReal_le_ofReal (le_abs_self _)
    _ ≤ ∫⁻ x, ‖inner ℝ (g x) (ν x)‖ₑ ∂μ := eNorm_integral_le_lintegral_eNorm _
    _ ≤ ∫⁻ x, O.indicator 1 x ∂μ := lintegral_mono_ae hbound
    _ = μ O := lintegral_indicator_one hO
private theorem measure_isOpen_le_of_isCompact : ∀ (N : ℕ) (O : Set (EuclideanSpace ℝ (Fin N))) (μ : Measure (EuclideanSpace ℝ (Fin N))) (c : ℝ≥0∞), IsOpen O → (∀ K : Set (EuclideanSpace ℝ (Fin N)), IsCompact K → K ⊆ O → μ K ≤ c) → μ O ≤ c := by
  intro N O μ c hO hK
  obtain ⟨F, hFc, hFO, hFU, hFm⟩ := hO.exists_iUnion_isClosed
  let K : ℕ → Set (EuclideanSpace ℝ (Fin N)) := fun n ↦ F n ∩ Metric.closedBall 0 n
  have hKc : ∀ n, IsCompact (K n) := fun n ↦ (isCompact_closedBall 0 (n : ℝ)).inter_left (hFc n)
  have hKO : ∀ n, K n ⊆ O := fun n ↦ inter_subset_left.trans (hFO n)
  have hKm : Monotone K := fun m n hmn ↦
    inter_subset_inter (hFm hmn) (Metric.closedBall_subset_closedBall (by exact_mod_cast hmn))
  have hKU : ⋃ n, K n = O := by
    refine Subset.antisymm (iUnion_subset hKO) fun x hx ↦ ?_
    rw [← hFU] at hx
    obtain ⟨n, hn⟩ := mem_iUnion.1 hx
    obtain ⟨m, hm⟩ := exists_nat_ge ‖x‖
    refine mem_iUnion.2 ⟨max n m, hFm (le_max_left n m) hn, ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    exact hm.trans (by exact_mod_cast le_max_right n m)
  rw [← hKU, hKm.measure_iUnion]
  exact iSup_le fun n ↦ hK (K n) (hKc n) (hKO n)
private theorem exists_isOpen_superset_measure_sdiff_lt : ∀ (N : ℕ) (O K : Set (EuclideanSpace ℝ (Fin N))) (μ : Measure (EuclideanSpace ℝ (Fin N))), IsOpen O → IsCompact K → K ⊆ O → (∀ L : Set (EuclideanSpace ℝ (Fin N)), IsCompact L → L ⊆ O → μ L < ∞) → ∀ ε : ℝ≥0∞, 0 < ε → ∃ V : Set (EuclideanSpace ℝ (Fin N)), IsOpen V ∧ K ⊆ V ∧ V ⊆ O ∧ μ V < ∞ ∧ μ (V \ K) < ε := by
  intro N O K μ hO hK hKO hfin ε hε
  obtain ⟨δ, hδ, hδO⟩ := hK.exists_cthickening_subset_open hO hKO
  have hL₀ : μ (Metric.cthickening δ K) < ∞ := hfin _ hK.cthickening hδO
  have hKfin : μ K < ∞ := hfin K hK hKO
  have htend : Tendsto (fun r ↦ μ (Metric.thickening r K)) (𝓝[>] 0) (𝓝 (μ K)) :=
    tendsto_measure_thickening_of_isClosed
      ⟨δ, hδ, ((measure_mono (Metric.thickening_subset_cthickening δ K)).trans_lt hL₀).ne⟩
      hK.isClosed
  have hlt : μ K < μ K + ε := ENNReal.lt_add_right hKfin.ne hε.ne'
  have h₁ : ∀ᶠ r in 𝓝[>] (0 : ℝ), μ (Metric.thickening r K) < μ K + ε := htend (Iio_mem_nhds hlt)
  have h₂ : ∀ᶠ r in 𝓝[>] (0 : ℝ), r < δ := nhdsWithin_le_nhds (Iio_mem_nhds hδ)
  have h₃ : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < r := self_mem_nhdsWithin
  obtain ⟨r, hrμ, hrδ, hr⟩ := (h₁.and (h₂.and h₃)).exists
  have hKV : K ⊆ Metric.thickening r K := Metric.self_subset_thickening hr K
  have hVL₀ : Metric.thickening r K ⊆ Metric.cthickening δ K :=
    Metric.thickening_subset_cthickening_of_le (le_of_lt hrδ) K
  refine ⟨Metric.thickening r K, Metric.isOpen_thickening, hKV, hVL₀.trans hδO,
    (measure_mono hVL₀).trans_lt hL₀, ?_⟩
  rw [measure_sdiff hKV hK.isClosed.measurableSet.nullMeasurableSet hKfin.ne]
  exact ENNReal.sub_lt_of_lt_add (measure_mono hKV) (by rwa [add_comm] at hrμ)
private theorem exists_closed_subset_continuousOn : ∀ (N : ℕ) (μ : Measure (EuclideanSpace ℝ (Fin N))) (f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)) (A : Set (EuclideanSpace ℝ (Fin N))), Measurable f → MeasurableSet A → μ A ≠ ∞ → ∀ ε : ℝ≥0∞, 0 < ε → ∃ C ⊆ A, IsClosed C ∧ μ (A \ C) < ε ∧ ContinuousOn f C := by
  intro N μ f A hf hA hAfin ε hε
  have hμ := OuterMeasure.measure_toOuterMeasure_isBorelRegular μ
  have hX : OuterMeasure.ClosedSetsAreGDelta (EuclideanSpace ℝ (Fin N)) := by
    intro C hC
    exact hC.isGδ
  have hAc : μ.toOuterMeasure.IsCaratheodory A := le_toOuterMeasure_caratheodory μ A hA
  obtain ⟨δ, hδ, hδε⟩ := ENNReal.exists_pos_mul_lt (a := (N + 1 : ℝ≥0∞)) (by simp) hε.ne'
  obtain ⟨C₀, hC₀A, hC₀, hC₀δ⟩ :=
    hμ.exists_isClosed_sdiff_lt_of_finite hX hAc hAfin.lt_top hδ.ne'
  have hC₀δ' : μ (A \ C₀) < δ := hC₀δ
  have hcoord : ∀ i : Fin N, ∃ C ⊆ A, IsClosed C ∧ μ (A \ C) < δ ∧
      ContinuousOn (fun x ↦ WithLp.ofLp (f x) i) C := fun i ↦
    hμ.exists_isClosed_continuousOn hX hAc hAfin.lt_top
      (((PiLp.continuous_apply (p := 2) (β := fun _ : Fin N ↦ ℝ) i).measurable.comp hf).mono
        (le_toOuterMeasure_caratheodory μ) (BorelSpace.measurable_eq (α := ℝ)).ge) hδ.ne'
  choose C hCA hC hCδ hCf using hcoord
  refine ⟨C₀ ∩ ⋂ i, C i, inter_subset_left.trans hC₀A, hC₀.inter (isClosed_iInter hC), ?_, ?_⟩
  · calc μ (A \ (C₀ ∩ ⋂ i, C i)) = μ (A \ C₀ ∪ ⋃ i, A \ C i) := by
          rw [Set.sdiff_inter, Set.sdiff_iInter]
      _ ≤ μ (A \ C₀) + ∑ i, μ (A \ C i) :=
          (measure_union_le _ _).trans (add_le_add le_rfl (measure_iUnion_fintype_le μ _))
      _ ≤ δ + ∑ _i : Fin N, δ := add_le_add hC₀δ'.le (Finset.sum_le_sum fun i _ ↦ (hCδ i).le)
      _ = δ * (N + 1) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
      _ < ε := hδε
  · have hcont : ContinuousOn (fun x ↦ WithLp.toLp 2 (WithLp.ofLp (f x))) (C₀ ∩ ⋂ i, C i) :=
      (PiLp.continuous_toLp (p := 2) (β := fun _ : Fin N ↦ ℝ)).comp_continuousOn
        (continuousOn_pi.2 fun i ↦ (hCf i).mono (inter_subset_right.trans (iInter_subset C i)))
    simpa only [WithLp.toLp_ofLp] using hcont
private theorem exists_unit_field_eqOn_compact : ∀ (N : ℕ) (C V : Set (EuclideanSpace ℝ (Fin N)))
    (f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)), IsCompact C → IsOpen V → C ⊆ V → ContinuousOn f C →
    (∀ x ∈ C, ‖f x‖ ≤ 1) → ∃ g : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N), Continuous g ∧ HasCompactSupport g ∧
      tsupport g ⊆ V ∧ (∀ x, ‖g x‖ ≤ 1) ∧ ∀ x ∈ C, g x = f x := by
  intro N C V f hC hV hCV hf hf1
  have hCc : IsClosed C := hC.isClosed
  have step : ∀ (h : EuclideanSpace ℝ (Fin N) → ℝ) (r : ℝ), 0 < r → ContinuousOn h C → (∀ x ∈ C, |h x| ≤ r) →
      ∃ u : EuclideanSpace ℝ (Fin N) → ℝ, Continuous u ∧ (∀ x, |u x| ≤ r / 3) ∧
        ∀ x ∈ C, |h x - u x| ≤ 2 / 3 * r := by
    intro h r hr hhc hhr
    obtain ⟨φ, hφA, hφB, hφ01⟩ := exists_continuous_zero_one_of_isClosed
      (hhc.preimage_isClosed_of_isClosed hCc isClosed_Iic :
        IsClosed (C ∩ h ⁻¹' Iic (-(r / 3))))
      (hhc.preimage_isClosed_of_isClosed hCc isClosed_Ici : IsClosed (C ∩ h ⁻¹' Ici (r / 3)))
      (Set.disjoint_left.mpr fun x hx1 hx2 => by
        have h1 : h x ≤ -(r / 3) := hx1.2
        have h2 : r / 3 ≤ h x := hx2.2
        linarith)
    refine ⟨fun x => r / 3 * (2 * φ x - 1), by fun_prop, fun x => ?_, fun x hx => ?_⟩
    · obtain ⟨h0, h1⟩ := hφ01 x
      rw [abs_le]
      constructor <;> nlinarith [mul_nonneg hr.le h0, mul_nonneg hr.le (sub_nonneg.mpr h1)]
    · change |h x - r / 3 * (2 * φ x - 1)| ≤ 2 / 3 * r
      obtain ⟨hb1, hb2⟩ := abs_le.mp (hhr x hx)
      rw [abs_le]
      by_cases h1 : h x ≤ -(r / 3)
      · rw [show φ x = 0 from hφA ⟨hx, h1⟩]
        constructor <;> linarith
      · by_cases h2 : r / 3 ≤ h x
        · rw [show φ x = 1 from hφB ⟨hx, h2⟩]
          constructor <;> linarith
        · obtain ⟨h0, h1'⟩ := hφ01 x
          have h1 := not_le.mp h1
          have h2 := not_le.mp h2
          constructor <;> nlinarith [mul_nonneg hr.le h0, mul_nonneg hr.le (sub_nonneg.mpr h1')]
  have tietze : ∀ h : EuclideanSpace ℝ (Fin N) → ℝ, ContinuousOn h C → (∀ x ∈ C, |h x| ≤ 1) →
      ∃ H : EuclideanSpace ℝ (Fin N) → ℝ, Continuous H ∧ ∀ x ∈ C, H x = h x := by
    intro h hhc hh1
    choose! u hu using step
    obtain ⟨R, hR0, hRs⟩ : ∃ R : ℕ → EuclideanSpace ℝ (Fin N) → ℝ,
        R 0 = h ∧ ∀ n, R (n + 1) = R n - u (R n) ((2 / 3 : ℝ) ^ n) :=
      ⟨fun n => Nat.rec h (fun k Rk => Rk - u Rk ((2 / 3 : ℝ) ^ k)) n, rfl, fun _ => rfl⟩
    have hR : ∀ n, ContinuousOn (R n) C ∧ ∀ x ∈ C, |R n x| ≤ (2 / 3 : ℝ) ^ n := by
      intro n
      induction n with
      | zero => rw [hR0]; exact ⟨hhc, fun x hx => by simpa using hh1 x hx⟩
      | succ k ih =>
        obtain ⟨hc, -, hb⟩ := hu (R k) ((2 / 3 : ℝ) ^ k) (by positivity) ih.1 ih.2
        rw [hRs k]
        refine ⟨ih.1.sub hc.continuousOn, fun x hx => ?_⟩
        rw [pow_succ, Pi.sub_apply]
        linarith [hb x hx]
    have hv : ∀ n, Continuous (u (R n) ((2 / 3 : ℝ) ^ n)) ∧
        ∀ x, ‖u (R n) ((2 / 3 : ℝ) ^ n) x‖ ≤ (2 / 3 : ℝ) ^ n / 3 := fun n => by
      obtain ⟨hc, hb, -⟩ := hu (R n) ((2 / 3 : ℝ) ^ n) (by positivity) (hR n).1 (hR n).2
      exact ⟨hc, fun x => by rw [Real.norm_eq_abs]; exact hb x⟩
    have hgeom : Summable fun n : ℕ => (2 / 3 : ℝ) ^ n / 3 :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).div_const 3
    refine ⟨fun x => ∑' n, u (R n) ((2 / 3 : ℝ) ^ n) x,
      continuous_tsum (fun n => (hv n).1) hgeom (fun n x => (hv n).2 x), fun x hx => ?_⟩
    have hpart : ∀ n, ∑ k ∈ Finset.range n, u (R k) ((2 / 3 : ℝ) ^ k) x = h x - R n x := by
      intro n
      induction n with
      | zero => simp [hR0]
      | succ k ih => rw [Finset.sum_range_succ, ih, hRs k, Pi.sub_apply]; ring
    have hRx : Tendsto (fun n => R n x) atTop (𝓝 0) :=
      squeeze_zero_norm (fun n => by rw [Real.norm_eq_abs]; exact (hR n).2 x hx)
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
    have hlim : Tendsto (fun n => ∑ k ∈ Finset.range n, u (R k) ((2 / 3 : ℝ) ^ k) x) atTop
        (𝓝 (h x)) := by
      simp_rw [hpart]
      simpa using (tendsto_const_nhds (x := h x)).sub hRx
    exact tendsto_nhds_unique
      (Summable.of_norm_bounded hgeom (fun n => (hv n).2 x)).hasSum.tendsto_sum_nat hlim
  have hcoord : ∀ i : Fin N, ∃ H : EuclideanSpace ℝ (Fin N) → ℝ, Continuous H ∧ ∀ x ∈ C, H x = f x i := by
    intro i
    refine tietze (fun x => f x i) ((PiLp.continuous_apply 2 _ i).comp_continuousOn hf)
      (fun x hx => ?_)
    rw [← Real.norm_eq_abs]
    exact (PiLp.norm_apply_le (f x) i).trans (hf1 x hx)
  choose H hHc hHC using hcoord
  let G₁ : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N) := fun x => WithLp.toLp 2 fun i => H i x
  have hG₁c : Continuous G₁ := (PiLp.continuous_toLp 2 _).comp (continuous_pi hHc)
  have hG₁C : ∀ x ∈ C, G₁ x = f x := fun x hx => PiLp.ext fun i => hHC i x hx
  have hmax : ∀ x, 0 < max 1 ‖G₁ x‖ := fun x => lt_of_lt_of_le one_pos (le_max_left _ _)
  let G : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N) := fun x => (max 1 ‖G₁ x‖)⁻¹ • G₁ x
  have hGc : Continuous G :=
    ((continuous_const.max hG₁c.norm).inv₀ fun x => (hmax x).ne').smul hG₁c
  have hG1 : ∀ x, ‖G x‖ ≤ 1 := by
    intro x
    simp only [G]
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (hmax x), inv_mul_le_iff₀ (hmax x),
      mul_one]
    exact le_max_right _ _
  have hGC : ∀ x ∈ C, G x = f x := by
    intro x hx
    simp only [G, hG₁C x hx, max_eq_left (hf1 x hx), inv_one, one_smul]
  obtain ⟨χ, hχ1, hχcs, hχV, hχ01⟩ := exists_continuousMap_one_of_isCompact_subset_isOpen hC hV hCV
  refine ⟨fun x => χ x • G x, χ.continuous.smul hGc,
    HasCompactSupport.smul_right (f := ⇑χ) (f' := G) hχcs,
    (tsupport_smul_subset_left _ _).trans hχV, fun x => ?_, fun x hx => ?_⟩
  · have h1 : ‖χ x‖ ≤ 1 := by
      rw [Real.norm_eq_abs, abs_le]
      constructor <;> linarith [(hχ01 x).1, (hχ01 x).2]
    rw [norm_smul]
    calc ‖χ x‖ * ‖G x‖ ≤ 1 * 1 := mul_le_mul h1 (hG1 x) (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  · simp only
    rw [hχ1 hx, Pi.one_apply, one_smul, hGC x hx]
private theorem measure_le_ofReal_integral_inner_add : ∀ (N : ℕ) (μ : Measure (EuclideanSpace ℝ (Fin N))) (ν g : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)) (C V : Set (EuclideanSpace ℝ (Fin N))), MeasurableSet C → MeasurableSet V → C ⊆ V → μ V ≠ ∞ → AEStronglyMeasurable ν μ → Continuous g → (∀ᵐ x ∂μ, ‖ν x‖ ≤ 1) → (∀ x, ‖g x‖ ≤ 1) → (∀ x, x ∉ V → g x = 0) → (∀ᵐ x ∂μ, x ∈ C → inner ℝ (g x) (ν x) = 1) → μ C ≤ ENNReal.ofReal (∫ x, inner ℝ (g x) (ν x) ∂μ) + μ (V \ C) := by
  intro N μ ν g C V hC hV hCV hμV hν hg hν1 hg1 hg0 hgC
  have hfm : AEStronglyMeasurable (fun x ↦ inner ℝ (g x) (ν x)) μ :=
    continuous_inner.comp_aestronglyMeasurable (hg.aestronglyMeasurable.prodMk hν)
  have habs : ∀ x, ‖ν x‖ ≤ 1 → |inner ℝ (g x) (ν x)| ≤ 1 := fun x hx ↦
    (abs_real_inner_le_norm _ _).trans
      ((mul_le_mul (hg1 x) hx (norm_nonneg _) zero_le_one).trans_eq (one_mul 1))
  have hbound : ∀ᵐ x ∂μ, ‖inner ℝ (g x) (ν x)‖ ≤ V.indicator 1 x := by
    filter_upwards [hν1] with x hx
    by_cases hxV : x ∈ V
    · rw [indicator_of_mem hxV, Pi.one_apply, Real.norm_eq_abs]
      exact habs x hx
    · rw [indicator_of_notMem hxV, hg0 x hxV, inner_zero_left, norm_zero]
  have hμC : μ C ≠ ∞ := ne_top_of_le_ne_top hμV (measure_mono hCV)
  have hμVC : μ (V \ C) ≠ ∞ := ne_top_of_le_ne_top hμV (measure_mono sdiff_subset)
  have hVint : Integrable (V.indicator (1 : EuclideanSpace ℝ (Fin N) → ℝ)) μ :=
    (integrableOn_const hμV).integrable_indicator hV
  have hCint : Integrable (C.indicator (1 : EuclideanSpace ℝ (Fin N) → ℝ)) μ :=
    (integrableOn_const hμC).integrable_indicator hC
  have hVCint : Integrable ((V \ C).indicator (1 : EuclideanSpace ℝ (Fin N) → ℝ)) μ :=
    (integrableOn_const hμVC).integrable_indicator (hV.diff hC)
  have hfint : Integrable (fun x ↦ inner ℝ (g x) (ν x)) μ := hVint.mono' hfm hbound
  have hlow : (fun x ↦ C.indicator 1 x - (V \ C).indicator 1 x) ≤ᵐ[μ]
      fun x ↦ inner ℝ (g x) (ν x) := by
    filter_upwards [hν1, hgC] with x hx hxC
    by_cases h1 : x ∈ C
    · rw [indicator_of_mem h1, indicator_of_notMem (fun h ↦ by exact h.2 h1), hxC h1, Pi.one_apply,
        sub_zero]
    · by_cases h2 : x ∈ V
      · rw [indicator_of_notMem h1, indicator_of_mem (show x ∈ V \ C from ⟨h2, h1⟩),
          Pi.one_apply, zero_sub]
        exact neg_le_of_abs_le (habs x hx)
      · rw [indicator_of_notMem h1, indicator_of_notMem (fun h ↦ by exact h2 h.1), hg0 x h2,
          inner_zero_left, sub_zero]
  have hint : μ.real C - μ.real (V \ C) ≤ ∫ x, inner ℝ (g x) (ν x) ∂μ := by
    rw [← integral_indicator_one hC, ← integral_indicator_one (hV.diff hC),
      ← integral_sub hCint hVCint]
    exact integral_mono_ae (hCint.sub hVCint) hfint hlow
  calc μ C = ENNReal.ofReal (μ.real C) := (ofReal_measureReal hμC).symm
    _ ≤ ENNReal.ofReal (∫ x, inner ℝ (g x) (ν x) ∂μ + μ.real (V \ C)) :=
      ENNReal.ofReal_le_ofReal (by linarith)
    _ ≤ ENNReal.ofReal (∫ x, inner ℝ (g x) (ν x) ∂μ) + ENNReal.ofReal (μ.real (V \ C)) :=
      ENNReal.ofReal_add_le
    _ = ENNReal.ofReal (∫ x, inner ℝ (g x) (ν x) ∂μ) + μ (V \ C) := by
      rw [ofReal_measureReal hμVC]
private theorem measure_eq_iSup_pairing : ∀ (N : ℕ) (O : Set (EuclideanSpace ℝ (Fin N))) (μ : Measure (EuclideanSpace ℝ (Fin N))) (ν : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)), IsOpen O → (∀ K : Set (EuclideanSpace ℝ (Fin N)), IsCompact K → K ⊆ O → μ K < ∞) → AEStronglyMeasurable ν μ → (∀ᵐ x ∂μ, ‖ν x‖ = 1) → μ O = ⨆ (g : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)) (_ : Continuous g) (_ : HasCompactSupport g) (_ : tsupport g ⊆ O) (_ : ∀ x, ‖g x‖ ≤ 1), ENNReal.ofReal (∫ x, inner ℝ (g x) (ν x) ∂μ) := by
  intro N O μ ν hO hfin hν hν1
  have hν1' : ∀ᵐ x ∂μ, ‖ν x‖ ≤ 1 := hν1.mono fun x hx ↦ hx.le
  set S := ⨆ (g : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)) (_ : Continuous g) (_ : HasCompactSupport g)
    (_ : tsupport g ⊆ O) (_ : ∀ x, ‖g x‖ ≤ 1), ENNReal.ofReal (∫ x, inner ℝ (g x) (ν x) ∂μ)
  refine le_antisymm ?_ ?_
  · refine measure_isOpen_le_of_isCompact N O μ S hO fun K hK hKO ↦ ?_
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
    obtain ⟨η, hη, hη3⟩ : ∃ η : ℝ≥0∞, 0 < η ∧ η + η + η = ε :=
      ⟨ε / 3, ENNReal.div_pos (ENNReal.coe_ne_zero.2 hε.ne') ENNReal.ofNat_ne_top,
        ENNReal.add_thirds _⟩
    obtain ⟨V, hVo, hKV, hVO, hVfin, hVK⟩ :=
      exists_isOpen_superset_measure_sdiff_lt N O K μ hO hK hKO hfin η hη
    obtain ⟨ν₀, hν₀m, hνν₀⟩ : ∃ ν₀ : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N), Measurable ν₀ ∧ ν =ᵐ[μ] ν₀ :=
      ⟨hν.mk ν, hν.measurable_mk, hν.ae_eq_mk⟩
    set A := K ∩ {x | ‖ν₀ x‖ = 1}
    have hAm : MeasurableSet A :=
      hK.isClosed.measurableSet.inter (hν₀m.norm (measurableSet_singleton 1))
    have hAfin : μ A ≠ ∞ := ((measure_mono inter_subset_left).trans_lt (hfin K hK hKO)).ne
    have hKA : μ (K \ A) = 0 := by
      have h : ∀ᵐ x ∂μ, ‖ν₀ x‖ = 1 := by
        filter_upwards [hνν₀, hν1] with x hx hx1
        rwa [← hx]
      exact measure_mono_null (t := {x | ¬‖ν₀ x‖ = 1}) (fun x hx h1 ↦ hx.2 ⟨hx.1, h1⟩)
        (ae_iff.1 h)
    obtain ⟨C, hCA, hCc, hAC, hν₀C⟩ :=
      exists_closed_subset_continuousOn N μ ν₀ A hν₀m hAm hAfin η hη
    have hCK : C ⊆ K := hCA.trans inter_subset_left
    have hCV : C ⊆ V := hCK.trans hKV
    have hC1 : ∀ x ∈ C, ‖ν₀ x‖ = 1 := fun x hx ↦ (hCA hx).2
    obtain ⟨g, hgc, hgcs, hgV, hg1, hgC⟩ :=
      exists_unit_field_eqOn_compact N C V ν₀
        (hK.of_isClosed_subset hCc hCK) hVo hCV hν₀C fun x hx ↦ (hC1 x hx).le
    have hgS : ENNReal.ofReal (∫ x, inner ℝ (g x) (ν x) ∂μ) ≤ S :=
      le_iSup_of_le g <| le_iSup_of_le hgc <| le_iSup_of_le hgcs <|
        le_iSup_of_le (hgV.trans hVO) <| le_iSup_of_le hg1 le_rfl
    have hg0 : ∀ x, x ∉ V → g x = 0 := fun x hx ↦
      image_eq_zero_of_notMem_tsupport fun h ↦ hx (hgV h)
    have hgν : ∀ᵐ x ∂μ, x ∈ C → inner ℝ (g x) (ν x) = 1 := by
      filter_upwards [hνν₀] with x hx hxC
      rw [hx, hgC x hxC, real_inner_self_eq_norm_sq, hC1 x hxC, one_pow]
    have hlow : μ C ≤ ENNReal.ofReal (∫ x, inner ℝ (g x) (ν x) ∂μ) + μ (V \ C) :=
      measure_le_ofReal_integral_inner_add N μ ν g C V
        hCc.measurableSet hVo.measurableSet hCV hVfin.ne hν hgc hν1' hg1 hg0 hgν
    have hKC : μ (K \ C) ≤ η :=
      calc μ (K \ C) ≤ μ (K \ A ∪ A \ C) := measure_mono (sdiff_triangle K A C)
        _ ≤ μ (K \ A) + μ (A \ C) := measure_union_le _ _
        _ ≤ η := by rw [hKA, zero_add]; exact hAC.le
    have hVC : μ (V \ C) ≤ η + η :=
      calc μ (V \ C) ≤ μ (V \ K ∪ K \ C) := measure_mono (sdiff_triangle V K C)
        _ ≤ μ (V \ K) + μ (K \ C) := measure_union_le _ _
        _ ≤ η + η := add_le_add hVK.le hKC
    calc μ K ≤ μ (K ∩ C) + μ (K \ C) := measure_le_inter_add_sdiff μ K C
      _ = μ C + μ (K \ C) := by rw [inter_eq_right.2 hCK]
      _ ≤ ENNReal.ofReal (∫ x, inner ℝ (g x) (ν x) ∂μ) + μ (V \ C) + μ (K \ C) :=
        add_le_add hlow le_rfl
      _ ≤ S + (η + η) + η := add_le_add (add_le_add hgS hVC) hKC
      _ = S + ε := by rw [add_assoc, hη3]
  · refine iSup_le fun g ↦ iSup_le fun _ ↦ iSup_le fun _ ↦ iSup_le fun hgO ↦ iSup_le fun hg1 ↦ ?_
    exact ofReal_integral_inner_le_measure N O μ ν g hO.measurableSet
      hν1' hgO hg1
private theorem measure_eq_of_agree_on_open : ∀ (N : ℕ) (U : Set (EuclideanSpace ℝ (Fin N)))
    (μ μ' : Measure (EuclideanSpace ℝ (Fin N))), IsOpen U → μ Uᶜ = 0 → μ' Uᶜ = 0 →
    (∀ K : Set (EuclideanSpace ℝ (Fin N)), IsCompact K → K ⊆ U → μ K < ∞) →
    (∀ O : Set (EuclideanSpace ℝ (Fin N)), IsOpen O → O ⊆ U → μ O = μ' O) → μ = μ' := by
  intro N U μ μ' hU hμ hμ' hfin hopen
  have hSU : ⋃₀ {V : Set (EuclideanSpace ℝ (Fin N)) | IsOpen V ∧ V ⊆ U ∧ μ V < ∞} = U := by
    refine subset_antisymm (sUnion_subset fun V hV => hV.2.1) fun x hx => ?_
    obtain ⟨r, hr, hxr⟩ := Metric.isOpen_iff.1 hU x hx
    have hcl : Metric.closedBall x (r / 2) ⊆ U :=
      (Metric.closedBall_subset_ball (half_lt_self hr)).trans hxr
    exact mem_sUnion_of_mem (Metric.mem_ball_self (half_pos hr))
      ⟨Metric.isOpen_ball, Metric.ball_subset_closedBall.trans hcl,
        (measure_mono Metric.ball_subset_closedBall).trans_lt
          (hfin _ (isCompact_closedBall x (r / 2)) hcl)⟩
  obtain ⟨T, hTc, hTS, hTU⟩ := TopologicalSpace.isOpen_sUnion_countable
    {V : Set (EuclideanSpace ℝ (Fin N)) | IsOpen V ∧ V ⊆ U ∧ μ V < ∞} fun V hV => hV.1
  refine Measure.ext_of_generateFrom_of_cover (S := {s | IsOpen s}) (T := insert Uᶜ T)
    BorelSpace.measurable_eq (hTc.insert _) isPiSystem_isOpen ?_ ?_ ?_ ?_
  · rw [sUnion_insert, hTU, hSU, compl_union_self]
  · rintro t (rfl | ht)
    · rw [hμ]
      exact ENNReal.zero_ne_top
    · exact (hTS ht).2.2.ne
  · rintro t (rfl | ht) s (hs : IsOpen s)
    · rw [measure_mono_null inter_subset_right hμ, measure_mono_null inter_subset_right hμ']
    · exact hopen _ (hs.inter (hTS ht).1) (inter_subset_right.trans (hTS ht).2.1)
  · rintro t (rfl | ht)
    · rw [hμ, hμ']
    · exact hopen _ (hTS ht).1 (hTS ht).2.1
private theorem normal_ae_eq_of_pairing : ∀ (N : ℕ) (U : Set (EuclideanSpace ℝ (Fin N)))
    (μ : Measure (EuclideanSpace ℝ (Fin N))) (ν ν' : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)), IsOpen U → μ Uᶜ = 0 →
    (∀ K : Set (EuclideanSpace ℝ (Fin N)), IsCompact K → K ⊆ U → μ K < ∞) → AEStronglyMeasurable ν μ →
    AEStronglyMeasurable ν' μ → (∀ᵐ x ∂μ, ‖ν x‖ ≤ 1) → (∀ᵐ x ∂μ, ‖ν' x‖ ≤ 1) →
    (∀ g : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N), Continuous g → HasCompactSupport g → tsupport g ⊆ U →
      ∫ x, inner ℝ (g x) (ν x) ∂μ = ∫ x, inner ℝ (g x) (ν' x) ∂μ) → ν =ᵐ[μ] ν' := by
  intro N U μ ν ν' hU hUc hK hν hν' hν1 hν'1 hpair
  have hloc : ∀ w : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N), AEStronglyMeasurable w μ → (∀ᵐ x ∂μ, ‖w x‖ ≤ 1) →
      LocallyIntegrableOn w U μ := fun w hw hw1 =>
    (locallyIntegrableOn_iff hU.isLocallyClosed).2 fun k hkU hk =>
      Measure.integrableOn_of_bounded (hK k hk hkU).ne hw (ae_restrict_of_ae hw1)
  have hint : ∀ w : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N), LocallyIntegrableOn w U μ → ∀ g : EuclideanSpace ℝ (Fin N) → ℝ, Continuous g →
      HasCompactSupport g → tsupport g ⊆ U → Integrable (fun x => g x • w x) μ := by
    intro w hw g hg hgc hgU
    refine (integrableOn_iff_integrable_of_support_subset
      ((Function.support_smul_subset_left g w).trans (subset_tsupport g))).1 ?_
    exact (hw.integrableOn_compact_subset hgU hgc.isCompact).continuousOn_smul hg.continuousOn
      hgc.isCompact
  have hlν := hloc ν hν hν1
  have hlν' := hloc ν' hν' hν'1
  have h0 : ∀ᵐ x ∂μ, x ∈ U → (ν - ν') x = 0 := by
    refine hU.ae_eq_zero_of_integral_contDiff_smul_eq_zero (hlν.sub hlν') fun g hg hgc hgU => ?_
    have hgν := hint ν hlν g hg.continuous hgc hgU
    have hgν' := hint ν' hlν' g hg.continuous hgc hgU
    simp only [Pi.sub_apply, smul_sub]
    rw [integral_sub hgν hgν', sub_eq_zero]
    refine ext_inner_left ℝ fun v => ?_
    have e := (innerSL ℝ v).integral_comp_comm hgν
    have e' := (innerSL ℝ v).integral_comp_comm hgν'
    simp only [innerSL_apply_apply] at e e'
    rw [← e, ← e']
    have h := hpair (fun x => g x • v) (hg.continuous.smul continuous_const) hgc.smul_right
      ((tsupport_smul_subset_left _ _).trans hgU)
    simpa only [real_inner_smul_left, real_inner_smul_right] using h
  filter_upwards [h0, mem_ae_iff.2 hUc] with x hx hxU
  exact sub_eq_zero.1 (hx hxU)
private theorem gaussGreenRepresentation : GaussGreenRepresentation := by
  intro n U E hU hE
  refine ⟨⟨fun hBV ↦ ?_, fun ⟨μ, ν, h⟩ ↦
    isLocallyBV_of_isGaussGreenPair (n + 1) U E μ ν hU hE h⟩, ?_⟩
  · obtain ⟨Λ, hadd, hsmul, hbdd, hΛ⟩ :=
      exists_bv_functional_extension (n + 1) U E hU hE hBV
    obtain ⟨μ, ν, hμU, hμK, hν, hν1, hrep⟩ :=
      exists_riesz_measure_on_open (n + 1) U Λ hU hadd hsmul hbdd
    refine ⟨μ, -ν, hμU, hμK, hν.neg, ?_, fun g hg hgc hgU ↦ ?_⟩
    · filter_upwards [hν1] with x hx
      rwa [Pi.neg_apply, norm_neg]
    · rw [← hΛ g hg hgc hgU, hrep g hg.continuous hgc hgU]
      simp only [Pi.neg_apply, inner_neg_right, integral_neg, neg_neg]
  · intro μ μ' ν ν' h h'
    have hpair := pairing_eq_of_continuous (n + 1) U E μ μ' ν ν' hU h h'
    obtain ⟨hμU, hμK, hν, hν1, -⟩ := h
    obtain ⟨hμU', hμK', hν', hν1', -⟩ := h'
    have hopen : ∀ O : Set (EuclideanSpace ℝ (Fin (n + 1))), IsOpen O → O ⊆ U → μ O = μ' O := by
      intro O hO hOU
      rw [measure_eq_iSup_pairing (n + 1) O μ ν hO
          (fun K hK hKO ↦ hμK K hK (hKO.trans hOU)) hν hν1,
        measure_eq_iSup_pairing (n + 1) O μ' ν' hO
          (fun K hK hKO ↦ hμK' K hK (hKO.trans hOU)) hν' hν1']
      refine iSup_congr fun g ↦ iSup_congr fun hg ↦ iSup_congr fun hgc ↦ iSup_congr fun hgO ↦ ?_
      rw [hpair g hg hgc (hgO.trans hOU)]
    have hμμ' : μ = μ' :=
      measure_eq_of_agree_on_open (n + 1) U μ μ' hU hμU hμU' hμK hopen
    subst hμμ'
    exact ⟨rfl, normal_ae_eq_of_pairing (n + 1) U _ ν ν' hU hμU hμK hν
      hν' (hν1.mono fun _ hx ↦ hx.le) (hν1'.mono fun _ hx ↦ hx.le) hpair⟩
theorem hasLocallyFinitePerimeter_iff_exists_isGaussGreenPair (n : ℕ) (U E : Set (EuclideanSpace ℝ (Fin (n + 1))))
    (hU : IsOpen U) (hE : NullMeasurableSet E volume) :
    HasLocallyFinitePerimeter U E ↔
      ∃ (μ : Measure (EuclideanSpace ℝ (Fin (n + 1))))
        (ν : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))),
        IsGaussGreenPair U E μ ν :=
  (gaussGreenRepresentation n U E hU hE).1
theorem isGaussGreenPair_unique (n : ℕ) (U E : Set (EuclideanSpace ℝ (Fin (n + 1))))
    (hU : IsOpen U) (hE : NullMeasurableSet E volume)
    (μ μ' : Measure (EuclideanSpace ℝ (Fin (n + 1))))
    (ν ν' : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)))
    (h : IsGaussGreenPair U E μ ν) (h' : IsGaussGreenPair U E μ' ν') :
    μ = μ' ∧ ν =ᵐ[μ] ν' :=
  (gaussGreenRepresentation n U E hU hE).2 μ μ' ν ν' h h'
end DifferentialGeometry.Analysis.GeometricMeasure.FinitePerimeter
