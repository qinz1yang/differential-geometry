/-
Copyright (c) 2026 Zhengyang Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhengyang Zhang
-/
module

public import DifferentialGeometry.Analysis.GeometricMeasure.Rectifiable.Basic
public import DifferentialGeometry.Analysis.GeometricMeasure.Submanifold.Basic
public import Mathlib.MeasureTheory.Integral.CompactlySupported
public import DifferentialGeometry.Analysis.Calculus.WhitneyExtension
public import Mathlib.Analysis.Calculus.FDeriv.Measurable
public import Mathlib.Analysis.Calculus.Rademacher
public import Mathlib.MeasureTheory.Function.Egorov
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Calculus.FDeriv.WithLp
public import Mathlib.Topology.Compactness.Lindelof

@[expose] public section
section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal

namespace DifferentialGeometry.Analysis.GeometricMeasure.Lipschitz

private theorem exists_isClosed_continuousOn_volume_sdiff_lt
    {n m : ℕ} {S : Set (EuclideanSpace ℝ (Fin n))}
    {ν : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hS : MeasurableSet S) (hν : Measurable ν) {ε : ℝ} (hε : 0 < ε) :
    ∃ C ⊆ S, IsClosed C ∧ ContinuousOn ν C ∧ volume (S \ C) < ENNReal.ofReal ε := by
  have fin_lusin : ∀ E : Set (EuclideanSpace ℝ (Fin n)), MeasurableSet E → volume E ≠ ∞ →
      ∀ δ : ℝ≥0∞, δ ≠ 0 → ∃ F ⊆ E, IsClosed F ∧ ContinuousOn ν F ∧ volume (E \ F) < δ := by
    intro E hE hEfin δ hδ
    obtain ⟨b, hbc, -, hb⟩ := TopologicalSpace.exists_countable_basis (EuclideanSpace ℝ (Fin m))
    have : Countable b := hbc.to_subtype
    have hδ2 : δ / 2 ≠ 0 := (ENNReal.half_pos hδ).ne'
    obtain ⟨η, hηpos, hηsum⟩ := ENNReal.exists_pos_sum_of_countable' hδ2 b
    have hAB : ∀ U : b, ∃ A B : Set (EuclideanSpace ℝ (Fin n)),
        A ⊆ E ∩ ν ⁻¹' (U : Set (EuclideanSpace ℝ (Fin m))) ∧
        B ⊆ E \ ν ⁻¹' (U : Set (EuclideanSpace ℝ (Fin m))) ∧
        IsClosed A ∧ IsClosed B ∧ volume (E \ (A ∪ B)) < η U := by
      intro U
      have hU : MeasurableSet (ν ⁻¹' (U : Set (EuclideanSpace ℝ (Fin m)))) :=
        hν (hb.isOpen U.2).measurableSet
      have hη2 : η U / 2 ≠ 0 := (ENNReal.half_pos (hηpos U).ne').ne'
      obtain ⟨A, hAsub, hAc, hAμ⟩ := (hE.inter hU).exists_isClosed_sdiff_lt
        (ne_top_of_le_ne_top hEfin (measure_mono inter_subset_left)) hη2
      obtain ⟨B, hBsub, hBc, hBμ⟩ := (hE.diff hU).exists_isClosed_sdiff_lt
        (ne_top_of_le_ne_top hEfin (measure_mono sdiff_subset)) hη2
      refine ⟨A, B, hAsub, hBsub, hAc, hBc, ?_⟩
      have hsub : E \ (A ∪ B) ⊆
          ((E ∩ ν ⁻¹' (U : Set (EuclideanSpace ℝ (Fin m)))) \ A) ∪
          ((E \ ν ⁻¹' (U : Set (EuclideanSpace ℝ (Fin m)))) \ B) := by
        rintro x ⟨hxE, hxAB⟩
        by_cases hx : x ∈ ν ⁻¹' (U : Set (EuclideanSpace ℝ (Fin m)))
        · exact Or.inl ⟨⟨hxE, hx⟩, fun h ↦ hxAB (Or.inl h)⟩
        · exact Or.inr ⟨⟨hxE, hx⟩, fun h ↦ hxAB (Or.inr h)⟩
      calc volume (E \ (A ∪ B))
          ≤ volume ((E ∩ ν ⁻¹' (U : Set (EuclideanSpace ℝ (Fin m)))) \ A) +
              volume ((E \ ν ⁻¹' (U : Set (EuclideanSpace ℝ (Fin m)))) \ B) :=
            (measure_mono hsub).trans (measure_union_le _ _)
        _ < η U / 2 + η U / 2 := ENNReal.add_lt_add hAμ hBμ
        _ = η U := ENNReal.add_halves _
    choose A B hAsub hBsub hAc hBc hABμ using hAB
    obtain ⟨F0, hF0sub, hF0c, hF0μ⟩ := hE.exists_isClosed_sdiff_lt hEfin hδ2
    refine ⟨F0 ∩ ⋂ U, (A U ∪ B U), inter_subset_left.trans hF0sub,
      hF0c.inter (isClosed_iInter fun U ↦ (hAc U).union (hBc U)), ?_, ?_⟩
    · rw [_root_.continuousOn_iff]
      intro x _ t ht hxt
      obtain ⟨U, hUb, hxU, hUt⟩ := hb.exists_subset_of_mem_open hxt ht
      refine ⟨(B ⟨U, hUb⟩)ᶜ, (hBc _).isOpen_compl, fun hxB ↦ (hBsub _ hxB).2 hxU, ?_⟩
      rintro y ⟨hyB, -, hy⟩
      rcases mem_iInter.1 hy ⟨U, hUb⟩ with hyA | hyB'
      · exact hUt (hAsub _ hyA).2
      · exact absurd hyB' hyB
    · have hsub : E \ (F0 ∩ ⋂ U, (A U ∪ B U)) ⊆ (E \ F0) ∪ ⋃ U, E \ (A U ∪ B U) := by
        rintro x ⟨hxE, hx⟩
        by_cases h0 : x ∈ F0
        · obtain ⟨U, hU⟩ : ∃ U, x ∉ A U ∪ B U := by
            by_contra! hcon
            exact hx ⟨h0, mem_iInter.2 hcon⟩
          exact Or.inr (mem_iUnion.2 ⟨U, hxE, hU⟩)
        · exact Or.inl ⟨hxE, h0⟩
      calc volume (E \ (F0 ∩ ⋂ U, (A U ∪ B U)))
          ≤ volume (E \ F0) + volume (⋃ U, E \ (A U ∪ B U)) :=
            (measure_mono hsub).trans (measure_union_le _ _)
        _ ≤ volume (E \ F0) + ∑' U, volume (E \ (A U ∪ B U)) := by
            gcongr; exact measure_iUnion_le _
        _ < δ / 2 + δ / 2 :=
            ENNReal.add_lt_add hF0μ ((ENNReal.tsum_le_tsum fun U ↦ (hABμ U).le).trans_lt hηsum)
        _ = δ := ENNReal.add_halves δ
  let P : ℕ → Set (EuclideanSpace ℝ (Fin n)) :=
    fun j ↦ ball (0 : EuclideanSpace ℝ (Fin n)) ((j : ℝ) + 1) \ ball 0 (j : ℝ)
  have hPmeas : ∀ j, MeasurableSet (P j) := fun j ↦ measurableSet_ball.diff measurableSet_ball
  have hPfin : ∀ j, volume (S ∩ P j) ≠ ∞ := fun j ↦
    ((measure_mono (inter_subset_right.trans sdiff_subset)).trans_lt measure_ball_lt_top).ne
  have hcover : ∀ x : EuclideanSpace ℝ (Fin n), ∃ j, x ∈ P j := by
    intro x
    refine ⟨⌊‖x‖⌋₊, ?_, ?_⟩
    · simp only [mem_ball, dist_zero_right]; exact Nat.lt_floor_add_one _
    · simp only [mem_ball, dist_zero_right, not_lt]; exact Nat.floor_le (norm_nonneg _)
  obtain ⟨δ, hδpos, hδsum⟩ :=
    ENNReal.exists_pos_sum_of_countable' (ENNReal.ofReal_pos.2 hε).ne' ℕ
  have hpiece : ∀ j, ∃ F ⊆ S ∩ P j, IsClosed F ∧ ContinuousOn ν F ∧
      volume ((S ∩ P j) \ F) < δ j :=
    fun j ↦ fin_lusin _ (hS.inter (hPmeas j)) (hPfin j) _ (hδpos j).ne'
  choose C hCsub hCclosed hCcont hCμ using hpiece
  have hlf : LocallyFinite C := by
    intro x
    refine ⟨ball x 1, ball_mem_nhds x one_pos, (Set.finite_Iio ⌈‖x‖ + 1⌉₊).subset ?_⟩
    rintro j ⟨y, hyC, hyx⟩
    have hyP := (hCsub j hyC).2
    simp only [P, Set.mem_sdiff, mem_ball, dist_zero_right, not_lt] at hyP
    rw [mem_ball, dist_eq_norm] at hyx
    have hy : ‖y‖ < ‖x‖ + 1 := by linarith [norm_sub_norm_le y x]
    exact Nat.lt_ceil.2 (lt_of_le_of_lt hyP.2 hy)
  refine ⟨⋃ j, C j, iUnion_subset fun j ↦ (hCsub j).trans inter_subset_left,
    hlf.isClosed_iUnion hCclosed, hlf.continuousOn_iUnion hCclosed hCcont, ?_⟩
  have hsub : S \ ⋃ j, C j ⊆ ⋃ j, (S ∩ P j) \ C j := by
    rintro x ⟨hxS, hxC⟩
    obtain ⟨j, hj⟩ := hcover x
    exact mem_iUnion.2 ⟨j, ⟨hxS, hj⟩, fun h ↦ hxC (mem_iUnion.2 ⟨j, h⟩)⟩
  calc volume (S \ ⋃ j, C j) ≤ ∑' j, volume ((S ∩ P j) \ C j) :=
        (measure_mono hsub).trans (measure_iUnion_le _)
    _ ≤ ∑' j, δ j := ENNReal.tsum_le_tsum fun j ↦ (hCμ j).le
    _ < ENNReal.ofReal ε := hδsum

private theorem measurable_remainder_modulus
    {n : ℕ} {K : ℝ≥0} (C : Set (EuclideanSpace ℝ (Fin n)))
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {ν : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hf : LipschitzWith K f) (hν : Measurable ν) :
    ∃ η : ℕ → EuclideanSpace ℝ (Fin n) → ℝ, (∀ k, Measurable (η k)) ∧
      (∀ k : ℕ, ∀ x ∈ C, ∀ y ∈ C, 0 < ‖y - x‖ → ‖y - x‖ < 1 / ((k : ℝ) + 1) →
        |f y - f x - inner ℝ (ν x) (y - x)| ≤ η k x * ‖y - x‖) ∧
      ∀ x ∈ C, HasFDerivAt f (innerSL ℝ (ν x)) x → Tendsto (fun k ↦ η k x) atTop (𝓝 0) := by
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense (EuclideanSpace ℝ (Fin n))
  have : Countable D := hDc.to_subtype
  have : Nonempty D := hDd.nonempty.to_subtype
  let ρ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ :=
    fun x q ↦ |f q - f x - inner ℝ (ν x) (q - x)| / ‖q - x‖
  have hρ0 (x q : EuclideanSpace ℝ (Fin n)) : 0 ≤ ρ x q := by positivity
  have hρK (x q : EuclideanSpace ℝ (Fin n)) : ρ x q ≤ K + ‖ν x‖ := by
    refine div_le_of_le_mul₀ (norm_nonneg _) (by positivity) ?_
    calc |f q - f x - inner ℝ (ν x) (q - x)| ≤ |f q - f x| + |inner ℝ (ν x) (q - x)| := abs_sub _ _
      _ ≤ K * ‖q - x‖ + ‖ν x‖ * ‖q - x‖ := by
        gcongr
        · rw [← Real.dist_eq, ← dist_eq_norm]
          exact hf.dist_le_mul q x
        · exact abs_real_inner_le_norm _ _
      _ = (K + ‖ν x‖) * ‖q - x‖ := by ring
  let U : ℕ → EuclideanSpace ℝ (Fin n) → Set (EuclideanSpace ℝ (Fin n)) :=
    fun k q ↦ {x | 0 < ‖q - x‖ ∧ ‖q - x‖ < 1 / ((k : ℝ) + 1)}
  have hU (k : ℕ) (q : EuclideanSpace ℝ (Fin n)) : IsOpen (U k q) :=
    (isOpen_lt continuous_const (continuous_const.sub continuous_id).norm).inter
      (isOpen_lt (continuous_const.sub continuous_id).norm continuous_const)
  let φ : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ :=
    fun k q ↦ (U k q).indicator fun x ↦ ρ x q
  have hφ0 (k : ℕ) (q x : EuclideanSpace ℝ (Fin n)) : 0 ≤ φ k q x :=
    indicator_nonneg (fun x _ ↦ hρ0 x q) x
  have hbdd (k : ℕ) (x : EuclideanSpace ℝ (Fin n)) : BddAbove (range fun q : D ↦ φ k q x) := by
    refine ⟨K + ‖ν x‖, ?_⟩
    rintro _ ⟨q, rfl⟩
    exact (indicator_le_self' (fun x _ ↦ hρ0 x q) x).trans (hρK x q)
  let η : ℕ → EuclideanSpace ℝ (Fin n) → ℝ := fun k x ↦ ⨆ q : D, φ k q x
  refine ⟨η, fun k ↦ ?_, fun k x _ y _ hpos hlt ↦ ?_, fun x _ hfd ↦ ?_⟩
  · refine Measurable.iSup fun q ↦ Measurable.indicator ?_ (hU k q).measurableSet
    have hfm : Measurable f := hf.continuous.measurable
    exact (continuous_abs.measurable.comp ((measurable_const.sub hfm).sub
      (hν.inner (measurable_const.sub measurable_id)))).div (measurable_const.sub measurable_id).norm
  · have hF : IsClosed {q : EuclideanSpace ℝ (Fin n) |
        |f q - f x - inner ℝ (ν x) (q - x)| ≤ η k x * ‖q - x‖} :=
      isClosed_le ((hf.continuous.sub continuous_const).sub
        (continuous_const.inner (continuous_id.sub continuous_const))).abs
        (continuous_const.mul (continuous_id.sub continuous_const).norm)
    have hV : IsOpen {q : EuclideanSpace ℝ (Fin n) |
        0 < ‖q - x‖ ∧ ‖q - x‖ < 1 / ((k : ℝ) + 1)} :=
      (isOpen_lt continuous_const (continuous_id.sub continuous_const).norm).inter
        (isOpen_lt (continuous_id.sub continuous_const).norm continuous_const)
    refine closure_minimal (fun q hq ↦ ?_) hF (hDd.open_subset_closure_inter hV ⟨hpos, hlt⟩)
    have hle : φ k q x ≤ η k x := le_ciSup (hbdd k x) ⟨q, hq.2⟩
    rw [show φ k q x = ρ x q from indicator_of_mem hq.1 _] at hle
    exact (div_le_iff₀ hq.1.1).1 hle
  · refine Metric.tendsto_atTop.2 fun δ hδ ↦ ?_
    obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1 (hfd.isLittleO.bound (half_pos hδ))
    obtain ⟨k₀, hk₀⟩ := exists_nat_one_div_lt hr
    refine ⟨k₀, fun k hk ↦ ?_⟩
    have hle : η k x ≤ δ / 2 := by
      refine ciSup_le fun q ↦ indicator_apply_le' (fun hq ↦ ?_) fun _ ↦ (half_pos hδ).le
      have hqr : dist (q : EuclideanSpace ℝ (Fin n)) x < r := by
        rw [dist_eq_norm]
        exact hq.2.trans_le ((Nat.one_div_le_one_div hk).trans hk₀.le)
      have h := hball hqr
      rw [innerSL_apply_apply, Real.norm_eq_abs] at h
      exact (div_le_iff₀ hq.1).2 h
    have h0 : 0 ≤ η k x := Real.iSup_nonneg fun q ↦ hφ0 k q x
    rw [Real.dist_eq, sub_zero, abs_of_nonneg h0]
    exact hle.trans_lt (half_lt_self hδ)

private theorem exists_isClosed_tendstoUniformlyOn_of_ae_tendsto
    {n : ℕ} {C : Set (EuclideanSpace ℝ (Fin n))} {F : ℕ → EuclideanSpace ℝ (Fin n) → ℝ}
    {G : EuclideanSpace ℝ (Fin n) → ℝ}
    (hC : MeasurableSet C) (hF : ∀ k, Measurable (F k)) (hG : Measurable G)
    (hconv : ∀ x ∈ C, Tendsto (fun k ↦ F k x) atTop (𝓝 (G x)))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ A ⊆ C, IsClosed A ∧ volume (C \ A) < ENNReal.ofReal ε ∧
      ∀ K ⊆ A, IsCompact K → TendstoUniformlyOn F G atTop K := by
  let P : ℕ → Set (EuclideanSpace ℝ (Fin n)) := fun j ↦ {x | (j : ℝ) ≤ ‖x‖ ∧ ‖x‖ < j + 1}
  have hPmeas (j : ℕ) : MeasurableSet (P j) :=
    (measurableSet_le measurable_const measurable_norm).inter
      (measurableSet_lt measurable_norm measurable_const)
  have hCP (j : ℕ) : MeasurableSet (C ∩ P j) := hC.inter (hPmeas j)
  have hCPfin (j : ℕ) : volume (C ∩ P j) ≠ ∞ :=
    ((measure_mono fun x hx ↦ mem_closedBall_zero_iff.2 hx.2.2.le).trans_lt
      measure_closedBall_lt_top).ne
  have hmemP (x : EuclideanSpace ℝ (Fin n)) : x ∈ P ⌊‖x‖⌋₊ :=
    ⟨Nat.floor_le (norm_nonneg x), Nat.lt_floor_add_one _⟩
  let η : ℕ → ℝ≥0∞ := fun j ↦ ENNReal.ofReal (ε / 2 ^ (j + 3))
  have hη (j : ℕ) : 0 < η j := ENNReal.ofReal_pos.2 (by positivity)
  have hEg (j : ℕ) : ∃ t ⊆ C ∩ P j, MeasurableSet t ∧ volume t ≤ η j ∧
      TendstoUniformlyOn F G atTop ((C ∩ P j) \ t) :=
    tendstoUniformlyOn_of_ae_tendsto (fun k ↦ (hF k).stronglyMeasurable) hG.stronglyMeasurable
      (hCP j) (hCPfin j) (ae_of_all _ fun x hx ↦ hconv x hx.1) (hη j)
  choose t _ ht htη htunif using hEg
  have hcl (j : ℕ) : ∃ Fc ⊆ (C ∩ P j) \ t j, IsClosed Fc ∧ volume (((C ∩ P j) \ t j) \ Fc) < η j :=
    ((hCP j).diff (ht j)).exists_isClosed_sdiff_lt
      ((measure_mono sdiff_subset).trans_lt (hCPfin j).lt_top).ne (hη j).ne'
  choose Fc hFc hFcc hFcη using hcl
  have hFcP (j : ℕ) : Fc j ⊆ P j := (hFc j).trans (sdiff_subset.trans inter_subset_right)
  refine ⟨⋃ j, Fc j, iUnion_subset fun j ↦ (hFc j).trans (sdiff_subset.trans inter_subset_left),
    ?_, ?_, ?_⟩
  · refine LocallyFinite.isClosed_iUnion (fun x ↦ ?_) hFcc
    refine ⟨ball x 1, ball_mem_nhds x one_pos, (finite_lt_nat (⌈‖x‖⌉₊ + 1)).subset ?_⟩
    rintro j ⟨y, hyF, hyx⟩
    have hj : (j : ℝ) ≤ ‖y‖ := (hFcP j hyF).1
    have hy : ‖y‖ - ‖x‖ < 1 := (norm_sub_norm_le y x).trans_lt (mem_ball_iff_norm.1 hyx)
    have hx := Nat.le_ceil ‖x‖
    have : (j : ℝ) < ⌈‖x‖⌉₊ + 1 := by linarith
    exact_mod_cast this
  · have hsub : C \ ⋃ j, Fc j ⊆ ⋃ j, (t j ∪ (((C ∩ P j) \ t j) \ Fc j)) := by
      rintro x ⟨hxC, hxA⟩
      refine mem_iUnion.2 ⟨⌊‖x‖⌋₊, ?_⟩
      by_cases hxt : x ∈ t ⌊‖x‖⌋₊
      · exact Or.inl hxt
      · exact Or.inr ⟨⟨⟨hxC, hmemP x⟩, hxt⟩, fun hxF ↦ hxA (mem_iUnion.2 ⟨_, hxF⟩)⟩
    have h2η (j : ℕ) : η j + η j = ENNReal.ofReal (ε / 2 / 2 / 2 ^ j) := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      ring
    have hsum : ∑' j, (η j + η j) = ENNReal.ofReal (ε / 2) := by
      rw [tsum_congr h2η, ← ENNReal.ofReal_tsum_of_nonneg (fun j ↦ by positivity)
        (summable_geometric_two' _), tsum_geometric_two']
    calc volume (C \ ⋃ j, Fc j)
        ≤ volume (⋃ j, (t j ∪ (((C ∩ P j) \ t j) \ Fc j))) := measure_mono hsub
      _ ≤ ∑' j, volume (t j ∪ (((C ∩ P j) \ t j) \ Fc j)) := measure_iUnion_le _
      _ ≤ ∑' j, (η j + η j) := ENNReal.tsum_le_tsum fun j ↦
          (measure_union_le _ _).trans (add_le_add (htη j) (hFcη j).le)
      _ = ENNReal.ofReal (ε / 2) := hsum
      _ < ENNReal.ofReal ε := (ENNReal.ofReal_lt_ofReal_iff hε).2 (by linarith)
  · intro K hKA hK
    obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall 0
    obtain ⟨J, hJ⟩ := exists_nat_ge R
    intro u hu
    have hev : ∀ᶠ k in atTop, ∀ j ∈ Finset.range (J + 1), ∀ x, x ∈ (C ∩ P j) \ t j →
        (G x, F k x) ∈ u :=
      (eventually_all_finset _).2 fun j _ ↦ htunif j u hu
    filter_upwards [hev] with k hk x hx
    obtain ⟨j, hj⟩ := mem_iUnion.1 (hKA hx)
    have h1 : (j : ℝ) ≤ ‖x‖ := (hFcP j hj).1
    have h2 : ‖x‖ ≤ R := mem_closedBall_zero_iff.1 (hR hx)
    have hjJ : (j : ℝ) ≤ J := by linarith
    exact hk j (Finset.mem_range_succ_iff.2 (by exact_mod_cast hjJ)) x (hFc j hj)

theorem exists_contDiff_one_approx_measure_ne_lt_of_lipschitzWith
    {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ} {K : ℝ≥0} (hf : LipschitzWith K f)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ g : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ 1 g ∧
      volume ({x | f x ≠ g x} ∪ {x | ¬ HasFDerivAt f (fderiv ℝ g x) x}) < ENNReal.ofReal ε := by
  have hB : MeasurableSet {x : EuclideanSpace ℝ (Fin n) | DifferentiableAt ℝ f x} :=
    measurableSet_of_differentiableAt ℝ f
  have hB_null : volume {x : EuclideanSpace ℝ (Fin n) | ¬ DifferentiableAt ℝ f x} = 0 :=
    ae_iff.1 hf.ae_differentiableAt
  obtain ⟨ν, hν, hν_fderiv⟩ : ∃ ν : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n),
      Measurable ν ∧ ∀ x, innerSL ℝ (ν x) = fderiv ℝ f x :=
    ⟨fun x ↦ (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm (fderiv ℝ f x),
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.continuous.measurable.comp
        (measurable_fderiv ℝ f),
      fun x ↦ ContinuousLinearMap.ext fun v ↦ by
        rw [innerSL_apply_apply, InnerProductSpace.toDual_symm_apply]⟩
  obtain ⟨C, hCB, hC, hνC, hBC⟩ :=
    exists_isClosed_continuousOn_volume_sdiff_lt hB hν (half_pos hε)
  have hCf : ∀ x ∈ C, HasFDerivAt f (fderiv ℝ f x) x := fun x hx ↦
    DifferentiableAt.hasFDerivAt (hCB hx)
  obtain ⟨η, hη, hη_le, hη_lim⟩ := measurable_remainder_modulus C hf hν
  obtain ⟨A, hAC, hA, hCA, hA_unif⟩ :=
    exists_isClosed_tendstoUniformlyOn_of_ae_tendsto hC.measurableSet hη
      measurable_const (fun x hx ↦ hη_lim x hx (by rw [hν_fderiv]; exact hCf x hx)) (half_pos hε)
  have hW : ∀ L ⊆ A, IsCompact L → ∀ ε' : ℝ, 0 < ε' → ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ L, ∀ y ∈ A,
      0 < ‖y - x‖ → ‖y - x‖ < δ → |f y - f x - inner ℝ (ν x) (y - x)| ≤ ε' * ‖y - x‖ := by
    intro L hLA hL ε' hε'
    obtain ⟨k, hk⟩ := eventually_atTop.1
      (Metric.tendstoUniformlyOn_iff.1 (hA_unif L hLA hL) ε' hε')
    refine ⟨1 / ((k : ℝ) + 1), by positivity, fun x hx y hy hxy hxyk ↦ ?_⟩
    have hηk : η k x < ε' := by
      have h := hk k le_rfl x hx
      simp only [Real.dist_eq, zero_sub, abs_neg] at h
      exact (le_abs_self _).trans_lt h
    calc |f y - f x - inner ℝ (ν x) (y - x)| ≤ η k x * ‖y - x‖ :=
          hη_le k x (hAC (hLA hx)) y (hAC hy) hxy hxyk
      _ ≤ ε' * ‖y - x‖ := mul_le_mul_of_nonneg_right hηk.le (norm_nonneg _)
  obtain ⟨g, hg, hgA⟩ :=
    DifferentialGeometry.Analysis.Calculus.exists_contDiff_one_extension_of_whitney_jet_of_isClosed
      hA f ν (hνC.mono hAC) hW
  refine ⟨g, hg, ?_⟩
  have hsub : {x | f x ≠ g x} ∪ {x | ¬ HasFDerivAt f (fderiv ℝ g x) x} ⊆
      {x | ¬ DifferentiableAt ℝ f x} ∪ ({x | DifferentiableAt ℝ f x} \ C) ∪ (C \ A) := by
    intro x hx
    by_cases hxA : x ∈ A
    · obtain ⟨hgx, hDg⟩ := hgA x hxA
      have hfg : fderiv ℝ g x = fderiv ℝ f x := by
        rw [← hν_fderiv]
        ext v
        rw [hDg v, innerSL_apply_apply]
      rcases hx with hx | hx
      · exact (hx hgx.symm).elim
      · exact (hx (hfg ▸ hCf x (hAC hxA))).elim
    · by_cases hxC : x ∈ C
      · exact Or.inr ⟨hxC, hxA⟩
      · by_cases hxB : DifferentiableAt ℝ f x
        · exact Or.inl (Or.inr ⟨hxB, hxC⟩)
        · exact Or.inl (Or.inl hxB)
  calc volume ({x | f x ≠ g x} ∪ {x | ¬ HasFDerivAt f (fderiv ℝ g x) x})
      ≤ volume ({x | ¬ DifferentiableAt ℝ f x} ∪ ({x | DifferentiableAt ℝ f x} \ C) ∪ (C \ A)) :=
        measure_mono hsub
    _ ≤ volume {x | ¬ DifferentiableAt ℝ f x} + volume ({x | DifferentiableAt ℝ f x} \ C) +
          volume (C \ A) :=
        (measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl)
    _ < ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) := by
        rw [hB_null, zero_add]
        exact ENNReal.add_lt_add hBC hCA
    _ = ENNReal.ofReal ε := by
        rw [← ENNReal.ofReal_add (half_pos hε).le (half_pos hε).le, add_halves]

end DifferentialGeometry.Analysis.GeometricMeasure.Lipschitz
end

open Filter MeasureTheory Module Set
open scoped CompactlySupported ENNReal NNReal Topology

namespace DifferentialGeometry.Analysis.GeometricMeasure.Rectifiable

open DifferentialGeometry.Analysis.GeometricMeasure.Submanifold
open DifferentialGeometry.Analysis.GeometricMeasure.Lipschitz

section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

def IsC1EmbeddedSubmanifold (n : ℕ) (S : Set E) : Prop :=
  Submanifold.IsEuclideanSubmanifold (E := EuclideanSpace ℝ (Fin n)) 1 S

end

private theorem measurableSet_of_isSigmaCompact {X : Type*} [TopologicalSpace X] [T2Space X]
    [MeasurableSpace X] [BorelSpace X] {S : Set X} (hS : IsSigmaCompact S) :
    MeasurableSet S := by
  obtain ⟨K, hK, rfl⟩ := hS
  exact MeasurableSet.iUnion fun j ↦ (hK j).measurableSet

private theorem exists_pos_ofReal_lt {η : ℝ≥0∞} (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ENNReal.ofReal δ < η := by
  rcases eq_or_ne η ∞ with rfl | htop
  · exact ⟨1, one_pos, ENNReal.ofReal_lt_top⟩
  · have h0 : η ≠ 0 := ne_of_gt hη
    have hpos : 0 < η.toReal := ENNReal.toReal_pos h0 htop
    refine ⟨η.toReal / 2, half_pos hpos, ?_⟩
    rw [ENNReal.ofReal_lt_iff_lt_toReal (by positivity) htop]
    linarith

theorem exists_contDiff_one_approx_of_lipschitz :
    ∀ (n p : ℕ) (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p)) (K : ℝ≥0),
      LipschitzWith K f → ∀ ε : ℝ≥0∞, 0 < ε →
        ∃ g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p), ContDiff ℝ 1 g ∧
          volume {x | f x ≠ g x ∨ fderiv ℝ f x ≠ fderiv ℝ g x} < ε := by
  intro n p f K hf ε hε
  rcases p with _ | p
  · refine ⟨fun _ ↦ f 0, contDiff_const, ?_⟩
    have hempty : {x : EuclideanSpace ℝ (Fin n) |
        f x ≠ (fun _ ↦ f 0) x ∨ fderiv ℝ f x ≠ fderiv ℝ (fun _ ↦ f 0) x} = ∅ := by
      ext x
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_or, not_not]
      constructor
      · exact Subsingleton.elim _ _
      · exact Subsingleton.elim _ _
    rw [hempty, measure_empty]
    exact hε
  · obtain ⟨δ, hδ0, hδε⟩ := exists_pos_ofReal_lt
      (ENNReal.div_pos hε.ne' (ENNReal.natCast_ne_top (p + 1)))
    have hcomp : ∀ i : Fin (p + 1), ∃ gi : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ 1 gi ∧
        volume ({x | f x i ≠ gi x} ∪
          {x | ¬ HasFDerivAt (fun y ↦ f y i) (fderiv ℝ gi x) x}) < ε / (p + 1) := by
      intro i
      obtain ⟨gi, hgiC, hgiε⟩ := exists_contDiff_one_approx_measure_ne_lt_of_lipschitzWith
        (f := fun y ↦ f y i) ((EuclideanSpace.proj (𝕜 := ℝ) i).lipschitzWith.comp hf) hδ0
      refine ⟨gi, hgiC, ?_⟩
      simpa only [Nat.cast_add, Nat.cast_one] using hgiε.trans hδε
    choose G hG hGε using hcomp
    let g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (p + 1)) :=
      fun x ↦ WithLp.toLp 2 fun i ↦ G i x
    have hgC : ContDiff ℝ 1 g := contDiff_euclidean.2 hG
    refine ⟨g, hgC, ?_⟩
    have hsub : {x | f x ≠ g x ∨ fderiv ℝ f x ≠ fderiv ℝ g x} ⊆
        ⋃ i, ({x | f x i ≠ G i x} ∪
          {x | ¬ HasFDerivAt (fun y ↦ f y i) (fderiv ℝ (G i) x) x}) := by
      intro x hx
      by_contra hx'
      rw [mem_iUnion] at hx'
      simp only [not_exists, mem_union, not_or, not_not, mem_ofPred_eq] at hx'
      have hfx : ∀ i, (f x).ofLp i = G i x := fun i ↦ (hx' i).1
      have hE : ∀ i, HasFDerivAt (fun y ↦ (f y).ofLp i) (fderiv ℝ (G i) x) x := fun i ↦ (hx' i).2
      have hdf : DifferentiableAt ℝ f x :=
        (differentiableAt_piLp (𝕜 := ℝ) (p := 2)).2 fun i ↦ (hE i).differentiableAt
      have hD : ∀ i, (EuclideanSpace.proj i).comp (fderiv ℝ f x) =
          (EuclideanSpace.proj i).comp (fderiv ℝ g x) := by
        intro i
        have hfi : HasFDerivAt (fun y ↦ (f y).ofLp i)
            ((EuclideanSpace.proj i).comp (fderiv ℝ f x)) x :=
          (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp x hdf.hasFDerivAt
        have hgi : HasFDerivAt (G i) ((EuclideanSpace.proj i).comp (fderiv ℝ g x)) x :=
          (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp x
            (hgC.differentiable one_ne_zero x).hasFDerivAt
        exact hfi.fderiv.symm.trans ((hE i).fderiv.trans hgi.fderiv)
      rcases hx with hx | hx
      · exact hx (by ext i; simpa [g] using hfx i)
      · exact hx (ContinuousLinearMap.ext fun v ↦ PiLp.ext fun i ↦
          congrArg (fun L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ ↦ L v) (hD i))
    calc volume {x | f x ≠ g x ∨ fderiv ℝ f x ≠ fderiv ℝ g x}
        ≤ volume (⋃ i, ({x | f x i ≠ G i x} ∪
            {x | ¬ HasFDerivAt (fun y ↦ f y i) (fderiv ℝ (G i) x) x})) :=
          measure_mono hsub
      _ ≤ ∑ i, volume ({x | f x i ≠ G i x} ∪
            {x | ¬ HasFDerivAt (fun y ↦ f y i) (fderiv ℝ (G i) x) x}) :=
          measure_iUnion_fintype_le volume _
      _ < ∑ _i : Fin (p + 1), ε / (p + 1) :=
          ENNReal.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ ↦ hGε i
      _ = (p + 1) * (ε / (p + 1)) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            Nat.cast_add, Nat.cast_one]
      _ ≤ ε := ENNReal.mul_div_le

theorem countablyRectifiable_image_contDiffOn_open
    {n : ℕ} {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
    {V : Set (EuclideanSpace ℝ (Fin n))}
    {phi : EuclideanSpace ℝ (Fin n) → F} (hV : IsOpen V)
    (hphi : ContDiffOn ℝ 1 phi V) :
    CountablyRectifiable n (phi '' V) := by
  let _ : LocallyCompactSpace V := hV.locallyCompactSpace
  let _ : SigmaCompactSpace V := inferInstance
  obtain ⟨K, hKcompact, hKcover⟩ := SigmaCompactSpace.exists_compact_covering (X := V)
  let C : ℕ → Set (EuclideanSpace ℝ (Fin n)) := fun j ↦ ((↑) : V → _) '' K j
  have hCcompact : ∀ j, IsCompact (C j) := by
    intro j
    exact (hKcompact j).image continuous_subtype_val
  have hCsub : ∀ j, C j ⊆ V := by
    intro j x hx
    obtain ⟨y, _, rfl⟩ := hx
    exact y.2
  have hCcover : ⋃ j, C j = V := by
    ext x
    constructor
    · intro hx
      obtain ⟨j, hxj⟩ := mem_iUnion.mp hx
      exact hCsub j hxj
    · intro hx
      have hx' : (⟨x, hx⟩ : V) ∈ ⋃ j, K j := by simp [hKcover]
      obtain ⟨j, hxj⟩ := mem_iUnion.mp hx'
      exact mem_iUnion_of_mem j ⟨⟨x, hx⟩, hxj, rfl⟩
  have hLip : ∀ j, ∃ L : ℝ≥0, LipschitzOnWith L phi (C j) := by
    intro j
    apply LocallyLipschitzOn.exists_lipschitzOnWith_of_compact (hCcompact j)
    intro x hx
    obtain ⟨L, t, ht, hphit⟩ :=
      (hphi.contDiffAt (hV.mem_nhds (hCsub j hx))).exists_lipschitzOnWith
    exact ⟨L, t, mem_nhdsWithin_of_mem_nhds ht, hphit⟩
  choose L hLip using hLip
  choose g hgLip hgEq using fun j ↦ (hLip j).extend_finite_dimension
  apply (countablyRectifiable_iUnion (fun j ↦ range (g j))
    (fun j ↦ countablyRectifiable_range (hgLip j))).mono
  intro y hy
  obtain ⟨x, hxV, rfl⟩ := hy
  have hxC : x ∈ ⋃ j, C j := by simpa [hCcover] using hxV
  obtain ⟨j, hxj⟩ := mem_iUnion.mp hxC
  exact mem_iUnion_of_mem j ⟨x, (hgEq j hxj).symm⟩

theorem countablyRectifiable_of_isEuclideanSubmanifold
    {n : ℕ} {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
    {N : Set F}
    (hN : Submanifold.IsEuclideanSubmanifold (E := EuclideanSpace ℝ (Fin n)) 1 N) :
    CountablyRectifiable n N := by
  rcases N.eq_empty_or_nonempty with rfl | hne
  · exact countablyRectifiable_of_measure_zero measure_empty
  let _ : Nonempty N := hne.to_subtype
  choose V W phi hyW hrep using fun y : N ↦ hN.exists_localParametrization y.2
  have hcover : N ⊆ ⋃ y : N, W y := by
    intro y hy
    exact mem_iUnion_of_mem ⟨y, hy⟩ (hyW ⟨y, hy⟩)
  obtain ⟨c, hc⟩ :=
    (HereditarilyLindelofSpace.isLindelof N).indexed_countable_subcover
      W (fun y ↦ (hrep y).isOpen_target) hcover
  have hrect : ∀ j, CountablyRectifiable n (W (c j) ∩ N) := by
    intro j
    have h := countablyRectifiable_image_contDiffOn_open
      (hrep (c j)).isOpen_source (hrep (c j)).contDiffOn
    rwa [(hrep (c j)).image_eq] at h
  apply (countablyRectifiable_iUnion (fun j ↦ W (c j) ∩ N) hrect).mono
  intro y hy
  obtain ⟨j, hyW⟩ := mem_iUnion.mp (hc hy)
  exact mem_iUnion_of_mem j ⟨hyW, hy⟩

theorem measurableSet_of_isEuclideanSubmanifold
    {n : ℕ} {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
    {N : Set F}
    (hN : Submanifold.IsEuclideanSubmanifold (E := EuclideanSpace ℝ (Fin n)) 1 N) :
    MeasurableSet N := by
  rcases N.eq_empty_or_nonempty with rfl | hne
  · exact MeasurableSet.empty
  let _ : Nonempty N := hne.to_subtype
  choose V W phi hyW hrep using fun y : N ↦ hN.exists_localParametrization y.2
  have hcover : N ⊆ ⋃ y : N, W y := by
    intro y hy
    exact mem_iUnion_of_mem ⟨y, hy⟩ (hyW ⟨y, hy⟩)
  obtain ⟨c, hc⟩ :=
    (HereditarilyLindelofSpace.isLindelof N).indexed_countable_subcover
      W (fun y ↦ (hrep y).isOpen_target) hcover
  have hpiece : ∀ j, MeasurableSet (W (c j) ∩ N) := by
    intro j
    rw [← (hrep (c j)).image_eq]
    apply measurableSet_of_isSigmaCompact
    let _ : LocallyCompactSpace (V (c j)) := (hrep (c j)).isOpen_source.locallyCompactSpace
    let _ : SigmaCompactSpace (V (c j)) := inferInstance
    exact (isSigmaCompact_iff_sigmaCompactSpace.mpr (by infer_instance)).image_of_continuousOn
      (hrep (c j)).contDiffOn.continuousOn
  have hEq : N = ⋃ j, W (c j) ∩ N := by
    apply Subset.antisymm
    · intro y hy
      obtain ⟨j, hyW⟩ := mem_iUnion.mp (hc hy)
      exact mem_iUnion_of_mem j ⟨hyW, hy⟩
    · exact iUnion_subset fun _ ↦ inter_subset_right
  rw [hEq]
  exact MeasurableSet.iUnion hpiece

theorem countablyRectifiable_of_submanifold_cover
    {n : ℕ} {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
    {M N0 : Set F} {N : ℕ → Set F}
    (hN0 : μHE[n] N0 = 0)
    (hN : ∀ j, Submanifold.IsEuclideanSubmanifold
      (E := EuclideanSpace ℝ (Fin n)) 1 (N j))
    (hcover : M ⊆ N0 ∪ ⋃ j, N j) :
    CountablyRectifiable n M := by
  have hN0rect : CountablyRectifiable n N0 :=
    countablyRectifiable_of_measure_zero hN0
  let C : ℕ → Set F := fun k ↦ match k with
    | 0 => N0
    | j + 1 => N j
  have hC : ∀ k, CountablyRectifiable n (C k) := by
    intro k
    cases k with
    | zero => exact hN0rect
    | succ j => exact countablyRectifiable_of_isEuclideanSubmanifold (hN j)
  have hall : CountablyRectifiable n (N0 ∪ ⋃ j, N j) := by
    have hEq : (⋃ k, C k) = N0 ∪ ⋃ j, N j := by
      ext x
      constructor
      · intro hx
        obtain ⟨k, hxk⟩ := mem_iUnion.mp hx
        cases k with
        | zero => exact Or.inl hxk
        | succ j => exact Or.inr (mem_iUnion_of_mem j hxk)
      · rintro (hx0 | hxN)
        · exact mem_iUnion_of_mem 0 hx0
        · obtain ⟨j, hxj⟩ := mem_iUnion.mp hxN
          exact mem_iUnion_of_mem (j + 1) hxj
    rw [← hEq]
    exact countablyRectifiable_iUnion C hC
  exact hall.mono hcover

private theorem c1_injective_fderiv_local_lower_bounds : ∀ (n p : ℕ) (G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p))
    (U : Set (EuclideanSpace ℝ (Fin n))), IsOpen U → ContDiffOn ℝ 1 G U → ∀ x ∈ U,
    Function.Injective (fderiv ℝ G x) → ∃ r : ℝ, 0 < r ∧ Metric.closedBall x r ⊆ U ∧
      ∃ c : ℝ, 0 < c ∧ (∀ z ∈ Metric.closedBall x r, ∀ z' ∈ Metric.closedBall x r,
        c * ‖z - z'‖ ≤ ‖G z - G z'‖) ∧
        ∀ z ∈ Metric.closedBall x r, ∀ v : EuclideanSpace ℝ (Fin n), c * ‖v‖ ≤ ‖fderiv ℝ G z v‖ := by
  intro n p G U hU hG x hx hinj
  have hdiff : ∀ z ∈ U, DifferentiableAt ℝ G z := fun z hz ↦
    (hG.differentiableOn one_ne_zero z hz).differentiableAt (hU.mem_nhds hz)
  have hcont : ContinuousOn (fderiv ℝ G) U := hG.continuousOn_fderiv_of_isOpen hU le_rfl
  obtain ⟨K, hK, hKL⟩ := (fderiv ℝ G x).injective_iff_antilipschitz.mp hinj
  have hKpos : (0 : ℝ) < K := NNReal.coe_pos.mpr hK
  have hc₀ : 0 < (K : ℝ)⁻¹ := inv_pos.mpr hKpos
  have hL : ∀ v, (K : ℝ)⁻¹ * ‖v‖ ≤ ‖fderiv ℝ G x v‖ := fun v ↦
    (inv_mul_le_iff₀ hKpos).mpr ((fderiv ℝ G x).bound_of_antilipschitz hKL v)
  obtain ⟨δ₁, hδ₁, hball⟩ := Metric.isOpen_iff.mp hU x hx
  obtain ⟨δ₂, hδ₂, hnear⟩ :=
    Metric.continuousOn_iff.mp hcont x hx ((K : ℝ)⁻¹ / 2) (half_pos hc₀)
  have hδ : 0 < min δ₁ δ₂ := lt_min hδ₁ hδ₂
  have hr : ∀ z ∈ Metric.closedBall x (min δ₁ δ₂ / 2), dist z x < min δ₁ δ₂ := fun z hz ↦
    (Metric.mem_closedBall.mp hz).trans_lt (half_lt_self hδ)
  have hsub : Metric.closedBall x (min δ₁ δ₂ / 2) ⊆ U := fun z hz ↦
    hball (Metric.mem_ball.mpr ((hr z hz).trans_le (min_le_left _ _)))
  have hDG : ∀ z ∈ Metric.closedBall x (min δ₁ δ₂ / 2),
      ‖fderiv ℝ G z - fderiv ℝ G x‖ ≤ (K : ℝ)⁻¹ / 2 := fun z hz ↦ by
    have h := hnear z (hsub hz) ((hr z hz).trans_le (min_le_right _ _))
    rw [dist_eq_norm] at h
    exact h.le
  refine ⟨min δ₁ δ₂ / 2, half_pos hδ, hsub, (K : ℝ)⁻¹ / 2, half_pos hc₀, ?_, ?_⟩
  · intro z hz z' hz'
    have hmvt := (convex_closedBall x (min δ₁ δ₂ / 2)).norm_image_sub_le_of_norm_fderiv_le'
      (fun w hw ↦ hdiff w (hsub hw)) hDG hz' hz
    have htri : ‖fderiv ℝ G x (z - z')‖ ≤
        ‖G z - G z'‖ + ‖G z - G z' - fderiv ℝ G x (z - z')‖ := by
      calc ‖fderiv ℝ G x (z - z')‖
          = ‖(G z - G z') - (G z - G z' - fderiv ℝ G x (z - z'))‖ := by rw [sub_sub_cancel]
        _ ≤ _ := norm_sub_le _ _
    linarith [hL (z - z')]
  · intro z hz v
    have hop : ‖(fderiv ℝ G z - fderiv ℝ G x) v‖ ≤ (K : ℝ)⁻¹ / 2 * ‖v‖ :=
      ((fderiv ℝ G z - fderiv ℝ G x).le_opNorm v).trans
        (mul_le_mul_of_nonneg_right (hDG z hz) (norm_nonneg v))
    have htri : ‖fderiv ℝ G x v‖ ≤ ‖fderiv ℝ G z v‖ + ‖(fderiv ℝ G z - fderiv ℝ G x) v‖ := by
      calc ‖fderiv ℝ G x v‖ = ‖fderiv ℝ G z v - (fderiv ℝ G z - fderiv ℝ G x) v‖ := by
            rw [sub_apply, sub_sub_cancel]
        _ ≤ _ := norm_sub_le _ _
    linarith [hL v]

private theorem isC1EmbeddedSubmanifold_image_ball_of_injOn_closedBall : ∀ (n p : ℕ)
    (G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p)) (x : EuclideanSpace ℝ (Fin n)) (r : ℝ), ContDiffOn ℝ 1 G (Metric.closedBall x r) →
    Set.InjOn G (Metric.closedBall x r) → (∀ z ∈ Metric.ball x r, Function.Injective
    (fderiv ℝ G z)) → IsC1EmbeddedSubmanifold n (G '' Metric.ball x r) := by
  intro n p G x r hG hinj hD
  have hGc : ContinuousOn G (Metric.closedBall x r) := hG.continuousOn
  have hW : IsOpen (G '' (Metric.closedBall x r \ Metric.ball x r))ᶜ :=
    (((isCompact_closedBall x r).diff Metric.isOpen_ball).image_of_continuousOn
      (hGc.mono sdiff_subset)).isClosed.isOpen_compl
  have hsub : G '' Metric.ball x r ⊆ (G '' (Metric.closedBall x r \ Metric.ball x r))ᶜ := by
    rintro _ ⟨z, hz, rfl⟩ ⟨a, ha, hGa⟩
    exact ha.2 ((hinj ha.1 (Metric.ball_subset_closedBall hz) hGa).symm ▸ hz)
  refine ⟨le_rfl, fun y hy ↦ ⟨Metric.ball x r,
    (G '' (Metric.closedBall x r \ Metric.ball x r))ᶜ, G, hsub hy,
    Metric.isOpen_ball, hW, hG.mono Metric.ball_subset_closedBall,
    hinj.mono Metric.ball_subset_closedBall, (inter_eq_right.2 hsub).symm,
    fun K hK hKW ↦ ?_, hD⟩⟩
  have heq : Metric.ball x r ∩ G ⁻¹' K = Metric.closedBall x r ∩ G ⁻¹' K := by
    refine Subset.antisymm (inter_subset_inter_left _ Metric.ball_subset_closedBall) ?_
    rintro z ⟨hz, hzK⟩
    refine ⟨?_, hzK⟩
    by_contra hzb
    exact hKW hzK ⟨z, ⟨hz, hzb⟩, rfl⟩
  rw [heq]
  exact (isCompact_closedBall x r).of_isClosed_subset
    (hGc.preimage_isClosed_of_isClosed Metric.isClosed_closedBall hK.isClosed) inter_subset_left

private theorem regular_point_ball_image_isC1EmbeddedSubmanifold : ∀ (n p : ℕ) (G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p)),
    ContDiff ℝ 1 G → ∀ x : EuclideanSpace ℝ (Fin n), Function.Injective (fderiv ℝ G x) →
      ∃ σ : ℝ, 0 < σ ∧ IsC1EmbeddedSubmanifold n (G '' Metric.ball x σ) := by
  intro n p G hG x hx
  obtain ⟨σ, hσ, -, c, hc, hG_lower, hDG_lower⟩ :=
    c1_injective_fderiv_local_lower_bounds n p G univ isOpen_univ hG.contDiffOn x
      (mem_univ x) hx
  refine ⟨σ, hσ, isC1EmbeddedSubmanifold_image_ball_of_injOn_closedBall n p G x σ
    hG.contDiffOn (fun z hz z' hz' hzz' ↦ ?_) fun z hz ↦ ?_⟩
  · have h := hG_lower z hz z' hz'
    rw [hzz', sub_self, norm_zero] at h
    exact sub_eq_zero.1 (norm_le_zero_iff.1 (nonpos_of_mul_nonpos_right h hc))
  · refine (injective_iff_map_eq_zero (fderiv ℝ G z)).2 fun v hv ↦ ?_
    have h := hDG_lower z (Metric.ball_subset_closedBall hz) v
    rw [hv, norm_zero] at h
    exact norm_le_zero_iff.1 (nonpos_of_mul_nonpos_right h hc)

private theorem range_null_union_submanifolds : ∀ (n p : ℕ) (G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p)),
    ContDiff ℝ 1 G → ∃ (N₀ : Set (EuclideanSpace ℝ (Fin p))) (N : ℕ → Set (EuclideanSpace ℝ (Fin p))), μHE[n] N₀ = 0 ∧
      (∀ k, IsC1EmbeddedSubmanifold n (N k)) ∧ Set.range G ⊆ N₀ ∪ ⋃ k, N k := by
  intro n p G hG
  have hlocal : ∀ (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin p)) (δ : ℝ≥0) (P : Set (EuclideanSpace ℝ (Fin n))), ¬ Function.Injective A →
      0 < δ → δ ≤ 1 → ApproximatesLinearOn G A P δ →
      μHE[n] (G '' P) ≤ (((‖A‖₊ + 1) ^ n * δ : ℝ≥0) : ℝ≥0∞) * volume P := by
    intro A δ P hA hδ hδ1 hGA
    obtain ⟨v, hv, hv0⟩ : ∃ v, A v = 0 ∧ v ≠ 0 := by
      by_contra! h
      exact hA ((injective_iff_map_eq_zero A).2 h)
    have hu : ‖‖v‖⁻¹ • v‖ = 1 := norm_smul_inv_norm hv0
    have hAu : A (‖v‖⁻¹ • v) = 0 := by rw [map_smul, hv, smul_zero]
    generalize ‖v‖⁻¹ • v = u at hu hAu
    have huu : inner ℝ u u = 1 := by rw [real_inner_self_eq_norm_sq, hu, one_pow]
    have hstretch : ∀ a : ℝ, ∃ S : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n),
        (∀ w, S w = w + ((a - 1) * inner ℝ u w) • u) ∧
          LinearMap.det (S : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) = a := by
      intro a
      classical
      refine ⟨ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) + (a - 1) • (innerSL ℝ u).smulRight u,
        fun w ↦ by simp [mul_smul], ?_⟩
      rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin n) ℝ).toBasis]
      have h : LinearMap.toMatrix (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
          (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
          ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) + (a - 1) • (innerSL ℝ u).smulRight u :
            EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) =
          1 + Matrix.replicateCol Unit (fun i ↦ (a - 1) * u i) *
            Matrix.replicateRow Unit (fun j ↦ u j) := by
        ext i j
        simp [LinearMap.toMatrix_apply, Matrix.one_apply, Matrix.mul_apply,
          EuclideanSpace.inner_single_right]
        ring
      have h1 : ∑ i, u i ^ 2 = 1 := by
        have h2 := real_inner_self_eq_norm_sq u
        rw [hu, PiLp.inner_apply] at h2
        simpa using h2
      rw [h, Matrix.det_one_add_replicateCol_mul_replicateRow, dotProduct]
      simp_rw [mul_left_comm _ (a - 1), ← sq, ← Finset.mul_sum, h1]
      ring
    choose S hS hdet using hstretch
    have hSS : ∀ a b w, S a (S b w) = S (a * b) w := by
      intro a b w
      simp only [hS, inner_add_right, inner_smul_right, huu]
      rw [add_assoc, ← add_smul]
      congr 2
      ring
    have hS1 : ∀ w, S 1 w = w := by intro w; simp [hS]
    have hAS : ∀ a w, A (S a w) = A w := by
      intro a w; rw [hS, map_add, map_smul, hAu, smul_zero, add_zero]
    have hSle : ∀ a, 1 ≤ a → ∀ w, ‖S a w‖ ≤ a * ‖w‖ := by
      intro a ha w
      rw [hS]
      calc ‖w + ((a - 1) * inner ℝ u w) • u‖ ≤ ‖w‖ + ‖((a - 1) * inner ℝ u w) • u‖ :=
            norm_add_le _ _
        _ = ‖w‖ + |a - 1| * |inner ℝ u w| := by
            rw [norm_smul, hu, mul_one, Real.norm_eq_abs, abs_mul]
        _ ≤ ‖w‖ + (a - 1) * ‖w‖ := by
            rw [abs_of_nonneg (by linarith)]
            gcongr
            exact (abs_real_inner_le_norm u w).trans (by rw [hu, one_mul])
        _ = a * ‖w‖ := by ring
    have hδ0 : (δ : ℝ) ≠ 0 := by exact_mod_cast hδ.ne'
    have hinv : ∀ z, S (δ : ℝ)⁻¹ (S δ z) = z := by
      intro z; rw [hSS, inv_mul_cancel₀ hδ0, hS1]
    have hlip : LipschitzOnWith (‖A‖₊ + 1) (G ∘ S (δ : ℝ)⁻¹) (S δ '' P) := by
      refine LipschitzOnWith.of_dist_le_mul fun w hw w' hw' ↦ ?_
      obtain ⟨z, hz, rfl⟩ := hw
      obtain ⟨z', hz', rfl⟩ := hw'
      simp only [Function.comp_apply, hinv, dist_eq_norm]
      have hzz : z - z' = S (δ : ℝ)⁻¹ (S δ z - S δ z') := by rw [map_sub, hinv, hinv]
      have h1 : ‖A (z - z')‖ ≤ ‖A‖ * ‖S δ z - S δ z'‖ := by
        rw [hzz, hAS]; exact A.le_opNorm _
      have h2 : (δ : ℝ) * ‖z - z'‖ ≤ ‖S δ z - S δ z'‖ := by
        rw [hzz]
        calc (δ : ℝ) * ‖S (δ : ℝ)⁻¹ (S δ z - S δ z')‖
            ≤ δ * ((δ : ℝ)⁻¹ * ‖S δ z - S δ z'‖) := by
              gcongr
              exact hSle _ (one_le_inv₀ (by exact_mod_cast hδ) |>.2 (by exact_mod_cast hδ1)) _
          _ = ‖S δ z - S δ z'‖ := by rw [← mul_assoc, mul_inv_cancel₀ hδ0, one_mul]
      calc ‖G z - G z'‖ ≤ ‖A (z - z')‖ + ‖G z - G z' - A (z - z')‖ := norm_le_insert' _ _
        _ ≤ ‖A‖ * ‖S δ z - S δ z'‖ + δ * ‖z - z'‖ := add_le_add h1 (hGA z hz z' hz')
        _ ≤ ‖A‖ * ‖S δ z - S δ z'‖ + ‖S δ z - S δ z'‖ := by linarith
        _ = ((‖A‖₊ + 1 : ℝ≥0) : ℝ) * ‖S δ z - S δ z'‖ := by push_cast; ring
    have himage : (G ∘ S (δ : ℝ)⁻¹) '' (S δ '' P) = G '' P := by
      rw [image_image]; simp only [Function.comp_apply, hinv]
    calc μHE[n] (G '' P) = μHE[n] ((G ∘ S (δ : ℝ)⁻¹) '' (S δ '' P)) := by rw [himage]
      _ ≤ ((‖A‖₊ + 1 : ℝ≥0) : ℝ≥0∞) ^ n * μHE[n] (S δ '' P) :=
          LipschitzOnWith.euclideanHausdorffMeasure_image_le n hlip
      _ = ((‖A‖₊ + 1 : ℝ≥0) : ℝ≥0∞) ^ n * (ENNReal.ofReal |(δ : ℝ)| * volume P) := by
          rw [EuclideanSpace.euclideanHausdorffMeasure_eq_volume,
            Measure.addHaar_image_continuousLinearMap, hdet]
      _ = _ := by
          rw [abs_of_nonneg δ.coe_nonneg, ENNReal.ofReal_coe_nnreal]; push_cast; ring
  have hN₀ : μHE[n] (G '' {x | ¬ Function.Injective (fderiv ℝ G x)}) = 0 := by
    set C : Set (EuclideanSpace ℝ (Fin n)) := {x | ¬ Function.Injective (fderiv ℝ G x)}
    have hball : ∀ m : ℕ, μHE[n] (G '' (C ∩ Metric.ball 0 m)) = 0 := by
      intro m
      have hbound : ∀ ε : ℝ≥0, 0 < ε → ε ≤ 1 →
          μHE[n] (G '' (C ∩ Metric.ball 0 m)) ≤ ε * volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) m) := by
        intro ε hε hε1
        obtain ⟨t, A, t_disj, t_meas, t_cover, ht, hAf⟩ :=
          exists_partition_approximatesLinearOn_of_hasFDerivWithinAt G (C ∩ Metric.ball 0 m)
            (fderiv ℝ G)
            (fun x _ ↦ (hG.differentiable one_ne_zero x).hasFDerivAt.hasFDerivWithinAt)
            (fun A ↦ ε / (‖A‖₊ + 1) ^ n) fun A ↦ (div_pos hε (by positivity)).ne'
        have hpiece : ∀ k, μHE[n] (G '' (C ∩ Metric.ball 0 m ∩ t k)) ≤
            ε * volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) m ∩ t k) := by
          intro k
          rcases (C ∩ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) m).eq_empty_or_nonempty with h | h
          · simp [h]
          obtain ⟨y, hy, hAy⟩ := hAf h k
          have hc : (1 : ℝ≥0) ≤ (‖A k‖₊ + 1) ^ n := one_le_pow₀ (le_add_of_nonneg_left zero_le)
          calc μHE[n] (G '' (C ∩ Metric.ball 0 m ∩ t k))
              ≤ (((‖A k‖₊ + 1) ^ n * (ε / (‖A k‖₊ + 1) ^ n) : ℝ≥0) : ℝ≥0∞) *
                  volume (C ∩ Metric.ball 0 m ∩ t k) :=
                hlocal (A k) _ _ (hAy ▸ hy.1) (div_pos hε (zero_lt_one.trans_le hc))
                  (div_le_one_of_le₀ (hε1.trans hc) zero_le) (ht k)
            _ ≤ ε * volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) m ∩ t k) := by
                rw [mul_div_cancel₀ _ (zero_lt_one.trans_le hc).ne']
                gcongr
                exact inter_subset_right
        calc μHE[n] (G '' (C ∩ Metric.ball 0 m))
            ≤ μHE[n] (⋃ k, G '' (C ∩ Metric.ball 0 m ∩ t k)) := by
              refine measure_mono ?_
              rw [← image_iUnion, ← inter_iUnion]
              exact image_mono (subset_inter subset_rfl t_cover)
          _ ≤ ∑' k, μHE[n] (G '' (C ∩ Metric.ball 0 m ∩ t k)) := measure_iUnion_le _
          _ ≤ ∑' k, (ε : ℝ≥0∞) * volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) m ∩ t k) :=
              ENNReal.tsum_le_tsum hpiece
          _ = ε * volume (⋃ k, Metric.ball (0 : EuclideanSpace ℝ (Fin n)) m ∩ t k) := by
              rw [ENNReal.tsum_mul_left, measure_iUnion
                (fun i j hij ↦ (t_disj hij).mono inter_subset_right inter_subset_right)
                fun k ↦ measurableSet_ball.inter (t_meas k)]
          _ ≤ ε * volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) m) := by
              gcongr
              exact iUnion_subset fun k ↦ inter_subset_left
      have hlim : Tendsto (fun ε : ℝ≥0 ↦ (ε : ℝ≥0∞) * volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) m))
          (𝓝[>] 0) (𝓝 0) := by
        have h1 : Tendsto (fun ε : ℝ≥0 ↦ (ε : ℝ≥0∞)) (𝓝[>] 0) (𝓝 0) := by
          simpa using (ENNReal.continuous_coe.tendsto (0 : ℝ≥0)).mono_left nhdsWithin_le_nhds
        simpa using ENNReal.Tendsto.mul_const h1
          (Or.inr (measure_ball_lt_top (μ := (volume : Measure (EuclideanSpace ℝ (Fin n)))) (x := 0) (r := m)).ne)
      refine le_antisymm (ge_of_tendsto hlim ?_) zero_le
      filter_upwards [Ioc_mem_nhdsGT one_pos] with ε hε
      exact hbound ε hε.1 hε.2
    have hU : G '' C = ⋃ m : ℕ, G '' (C ∩ Metric.ball 0 m) := by
      rw [← image_iUnion, ← inter_iUnion, Metric.iUnion_ball_nat, inter_univ]
    rw [hU]
    exact measure_iUnion_null hball
  have hradius : ∀ x : EuclideanSpace ℝ (Fin n), ∃ σ : ℝ, 0 < σ ∧
      (Function.Injective (fderiv ℝ G x) → IsC1EmbeddedSubmanifold n (G '' Metric.ball x σ)) := by
    intro x
    by_cases hx : Function.Injective (fderiv ℝ G x)
    · obtain ⟨σ, hσ, hS⟩ := regular_point_ball_image_isC1EmbeddedSubmanifold n p G hG x hx
      exact ⟨σ, hσ, fun _ ↦ hS⟩
    · exact ⟨1, one_pos, fun h ↦ absurd h hx⟩
  choose σ hσ hS using hradius
  obtain ⟨T, hTR, hTc, hTU⟩ := TopologicalSpace.isOpen_biUnion_countable
    {x | Function.Injective (fderiv ℝ G x)} (fun x ↦ Metric.ball x (σ x))
    fun x _ ↦ Metric.isOpen_ball
  obtain ⟨N, hN⟩ := ((hTc.image fun x ↦ G '' Metric.ball x (σ x)).insert ∅).exists_eq_range
    (insert_nonempty _ _)
  refine ⟨G '' {x | ¬ Function.Injective (fderiv ℝ G x)}, N, hN₀, fun k ↦ ?_, ?_⟩
  · have hk : N k ∈ insert ∅ ((fun x ↦ G '' Metric.ball x (σ x)) '' T) := by
      rw [hN]
      exact mem_range_self k
    rcases hk with hk | ⟨x, hxT, hx⟩
    · rw [hk]
      exact ⟨le_rfl, fun y hy ↦ absurd hy (notMem_empty y)⟩
    · rw [← hx]
      exact hS x (hTR hxT)
  · rintro _ ⟨z, rfl⟩
    by_cases hz : Function.Injective (fderiv ℝ G z)
    · have hzT : z ∈ ⋃ x ∈ {x | Function.Injective (fderiv ℝ G x)}, Metric.ball x (σ x) :=
        mem_biUnion hz (Metric.mem_ball_self (hσ z))
      rw [← hTU] at hzT
      obtain ⟨x, hxT, hzx⟩ := mem_iUnion₂.1 hzT
      have hx : G '' Metric.ball x (σ x) ∈ range N := by
        rw [← hN]
        exact mem_insert_of_mem _ (mem_image_of_mem _ hxT)
      obtain ⟨k, hk⟩ := hx
      exact Or.inr (mem_iUnion.2 ⟨k, by rw [hk]; exact mem_image_of_mem G hzx⟩)
    · exact Or.inl ⟨z, hz, rfl⟩

theorem countablyRectifiable_iff_submanifold_cover : ∀ (n ℓ : ℕ) (M : Set (EuclideanSpace ℝ (Fin (n + ℓ)))),
    CountablyRectifiable n M ↔
      ∃ (N₀ : Set (EuclideanSpace ℝ (Fin (n + ℓ)))) (N : ℕ → Set (EuclideanSpace ℝ (Fin (n + ℓ)))),
        μHE[n] N₀ = 0 ∧ (∀ j, IsC1EmbeddedSubmanifold n (N j)) ∧ M ⊆ N₀ ∪ ⋃ j, N j := by
  intro n ℓ M
  constructor
  · rintro ⟨M₀, hM₀, F, hF, hM⟩
    choose K hK using hF
    choose G hG hGF using fun j (i : ℕ) ↦ exists_contDiff_one_approx_of_lipschitz n (n + ℓ) (F j)
      (K j) (hK j) (i : ℝ≥0∞)⁻¹ (ENNReal.inv_pos.2 (ENNReal.natCast_ne_top i))
    have hZ : ∀ j, volume {x | ∀ i, F j x ≠ G j i x} = 0 := fun j ↦ by
      by_contra h
      obtain ⟨i, hi⟩ := ENNReal.exists_inv_nat_lt h
      have hsub : {x | ∀ i, F j x ≠ G j i x} ⊆
          {x | F j x ≠ G j i x ∨ fderiv ℝ (F j) x ≠ fderiv ℝ (G j i) x} :=
        fun x hx ↦ Or.inl (hx i)
      exact lt_irrefl _ (((measure_mono hsub).trans_lt (hGF j i)).trans hi)
    have hE : ∀ j, μHE[n] (F j '' {x | ∀ i, F j x ≠ G j i x}) = 0 := fun j ↦ by
      refine le_antisymm ?_ zero_le
      calc _ ≤ (K j : ℝ≥0∞) ^ n * μHE[n] {x | ∀ i, F j x ≠ G j i x} :=
            LipschitzOnWith.euclideanHausdorffMeasure_image_le n
              (hK j).lipschitzOnWith
        _ = 0 := by rw [EuclideanSpace.euclideanHausdorffMeasure_eq_volume, hZ j, mul_zero]
    choose C S hC hS hGS using fun j i ↦
      range_null_union_submanifolds n (n + ℓ) (G j i) (hG j i)
    refine ⟨M₀ ∪ (⋃ j, F j '' {x | ∀ i, F j x ≠ G j i x}) ∪ ⋃ j, ⋃ i, C j i,
      fun k ↦ S k.unpair.1 k.unpair.2.unpair.1 k.unpair.2.unpair.2,
      measure_union_null (measure_union_null hM₀ (measure_iUnion_null hE))
        (measure_iUnion_null fun j ↦ measure_iUnion_null (hC j)),
      fun k ↦ hS _ _ _, fun y hy ↦ ?_⟩
    rcases hM hy with hy | hy
    · exact Or.inl (Or.inl (Or.inl hy))
    obtain ⟨j, z, rfl⟩ := mem_iUnion.1 hy
    rcases em (∃ i, F j z = G j i z) with ⟨i, hi⟩ | hz
    · rw [hi]
      rcases hGS j i (mem_range_self z) with h | h
      · exact Or.inl (Or.inr (mem_iUnion₂.2 ⟨j, i, h⟩))
      obtain ⟨k, hk⟩ := mem_iUnion.1 h
      exact Or.inr (mem_iUnion.2
        ⟨Nat.pair j (Nat.pair i k), by simpa only [Nat.unpair_pair] using hk⟩)
    · exact Or.inl (Or.inl (Or.inr (mem_iUnion.2 ⟨j, z, fun i hi ↦ hz ⟨i, hi⟩, rfl⟩)))
  · rintro ⟨N₀, N, hN₀, hN, hM⟩
    exact countablyRectifiable_of_submanifold_cover hN₀ hN hM

end DifferentialGeometry.Analysis.GeometricMeasure.Rectifiable
