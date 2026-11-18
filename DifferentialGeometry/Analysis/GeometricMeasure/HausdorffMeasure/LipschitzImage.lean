/-
Copyright (c) 2026 Zhengyang Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhengyang Zhang
-/
module

public import DifferentialGeometry.Analysis.GeometricMeasure.HausdorffMeasure.Measure
public import DifferentialGeometry.Analysis.GeometricMeasure.Lipschitz.Basic
public import Mathlib.MeasureTheory.Measure.Regular
public import Mathlib.Data.Set.Card

@[expose] public section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace DifferentialGeometry.Analysis.GeometricMeasure.HausdorffMeasure

theorem normalizedHausdorffMeasureReal_image_le
    {X Y : Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (m : ℝ) (hm : 0 ≤ m) (E : Set X) (f : X → Y) (K : ℝ≥0)
    (hf : LipschitzOnWith K f E) :
    normalizedHausdorffMeasureReal m hm (f '' E) ≤
      (K : ℝ≥0∞) ^ m * normalizedHausdorffMeasureReal m hm E := by
  have h := hf.hausdorffMeasure_image_le hm
  simp only [normalizedHausdorffMeasureReal, Measure.smul_apply, smul_eq_mul]
  calc realUnitBallVolume m hm / 2 ^ m * μH[m] (f '' E)
      ≤ realUnitBallVolume m hm / 2 ^ m * ((K : ℝ≥0∞) ^ m * μH[m] E) := by gcongr
    _ = (K : ℝ≥0∞) ^ m * (realUnitBallVolume m hm / 2 ^ m * μH[m] E) :=
      mul_left_comm _ _ _

theorem nullMeasurableSet_image_of_lipschitzOn
    {X Y : Type} [MetricSpace X] [SigmaCompactSpace X] [MeasurableSpace X] [BorelSpace X]
    [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (m : ℝ) (hm : 0 ≤ m) (A : Set X) (f : X → Y) (K : ℝ≥0)
    (hA : NullMeasurableSet A (normalizedHausdorffMeasureReal m hm))
    (hAfin : normalizedHausdorffMeasureReal m hm A < ⊤)
    (hf : LipschitzOnWith K f A) :
    NullMeasurableSet (f '' A) (normalizedHausdorffMeasureReal m hm) := by
  have hnull (E : Set X) (hEA : E ⊆ A)
      (hE : normalizedHausdorffMeasureReal m hm E = 0) :
      normalizedHausdorffMeasureReal m hm (f '' E) = 0 := by
    have h := normalizedHausdorffMeasureReal_image_le m hm E f K (hf.mono hEA)
    rwa [hE, mul_zero, nonpos_iff_eq_zero] at h
  obtain ⟨B, hBA, hBmeas, hBae⟩ := hA.exists_measurable_subset_ae_eq
  have hAB : normalizedHausdorffMeasureReal m hm (A \ B) = 0 :=
    ae_le_set.mp hBae.symm.le
  have hBfin : normalizedHausdorffMeasureReal m hm B ≠ ⊤ :=
    ne_top_of_le_ne_top hAfin.ne (measure_mono hBA)
  let ν : Measure X := (normalizedHausdorffMeasureReal m hm).restrict B
  have : IsFiniteMeasure ν := isFiniteMeasure_restrict.2 hBfin
  have : ν.Regular := inferInstance
  choose C hCB hCc hBC using fun j : ℕ ↦
    hBmeas.exists_isCompact_sdiff_lt (μ := ν) (measure_ne_top ν B)
      (show ((j : ℝ≥0∞)⁻¹) ≠ 0 by simp)
  have hCA (j : ℕ) : C j ⊆ A := (hCB j).trans hBA
  have hBCmeas : MeasurableSet (B \ ⋃ j, C j) :=
    hBmeas.diff (MeasurableSet.iUnion fun j ↦ (hCc j).measurableSet)
  have hBC0 : normalizedHausdorffMeasureReal m hm (B \ ⋃ j, C j) = 0 := by
    have h : ν (B \ ⋃ j, C j) = 0 := by
      refine le_antisymm (ge_of_tendsto ENNReal.tendsto_inv_nat_nhds_zero ?_) bot_le
      filter_upwards [] with j
      exact (measure_mono (show B \ ⋃ i, C i ⊆ B \ C j from
        fun x hx ↦ ⟨hx.1, fun hxC ↦ hx.2 (mem_iUnion.2 ⟨j, hxC⟩)⟩)).trans (hBC j).le
    change (normalizedHausdorffMeasureReal m hm).restrict B (B \ ⋃ j, C j) = 0 at h
    rwa [Measure.restrict_apply hBCmeas, inter_eq_left.2 sdiff_subset] at h
  have hD : normalizedHausdorffMeasureReal m hm (A \ ⋃ j, C j) = 0 := by
    refine measure_mono_null (show A \ ⋃ j, C j ⊆ (A \ B) ∪ (B \ ⋃ j, C j) from
      fun x hx ↦ ?_) (measure_union_null hAB hBC0)
    by_cases hxB : x ∈ B
    · exact mem_union_right _ ⟨hxB, hx.2⟩
    · exact mem_union_left _ ⟨hx.1, hxB⟩
  have hGmeas : MeasurableSet (⋃ j, f '' C j) :=
    MeasurableSet.iUnion fun j ↦
      ((hCc j).image_of_continuousOn (hf.mono (hCA j)).continuousOn).measurableSet
  have hGA : (⋃ j, f '' C j) ⊆ f '' A := iUnion_subset fun j ↦ image_mono (hCA j)
  have hrest : f '' A \ ⋃ j, f '' C j ⊆ f '' (A \ ⋃ j, C j) := by
    rintro y ⟨⟨x, hxA, rfl⟩, hy⟩
    refine ⟨x, ⟨hxA, fun hxC ↦ ?_⟩, rfl⟩
    obtain ⟨j, hxj⟩ := mem_iUnion.1 hxC
    exact hy (mem_iUnion.2 ⟨j, mem_image_of_mem f hxj⟩)
  rw [← union_sdiff_cancel hGA]
  exact hGmeas.nullMeasurableSet.union
    (NullMeasurableSet.of_null (measure_mono_null hrest (hnull _ sdiff_subset hD)))

private theorem exists_nested_partitions
    (X : Type) [MetricSpace X] [TopologicalSpace.SeparableSpace X]
    [MeasurableSpace X] [BorelSpace X] :
    ∃ P : ℕ → ℕ → Set X, (∀ i j, MeasurableSet (P i j)) ∧
      (∀ i j k, j ≠ k → Disjoint (P i j) (P i k)) ∧ (∀ i, ⋃ j, P i j = Set.univ) ∧
      (∀ i j, ∀ x ∈ P i j, ∀ x' ∈ P i j, dist x x' < 1 / ((i : ℝ) + 1)) ∧
      (∀ i j, ∃ k, P (i + 1) j ⊆ P i k) := by
  rcases isEmpty_or_nonempty X with hX | hX
  · exact ⟨fun _ _ ↦ ∅, fun _ _ ↦ MeasurableSet.empty, fun _ _ _ _ ↦ empty_disjoint _,
      fun _ ↦ eq_univ_of_forall isEmptyElim, fun _ _ x ↦ isEmptyElim x,
      fun _ _ ↦ ⟨0, subset_rfl⟩⟩
  obtain ⟨q, hq⟩ := TopologicalSpace.exists_dense_seq X
  obtain ⟨Q, hQmeas, hQdisj, hQcov, hQball⟩ : ∃ Q : ℕ → ℕ → Set X,
      (∀ i l, MeasurableSet (Q i l)) ∧
      (∀ i l l', l ≠ l' → Disjoint (Q i l) (Q i l')) ∧
      (∀ i (x : X), ∃ l, x ∈ Q i l) ∧
      ∀ i l, Q i l ⊆ ball (q l) (1 / ((i : ℝ) + 1) / 3) := by
    refine ⟨fun i ↦ disjointed fun l ↦ ball (q l) (1 / ((i : ℝ) + 1) / 3),
      fun i ↦ MeasurableSet.disjointed fun _ ↦ measurableSet_ball,
      fun i _ _ h ↦ disjoint_disjointed _ h, fun i x ↦ ?_,
      fun i ↦ disjointed_subset fun l ↦ ball (q l) (1 / ((i : ℝ) + 1) / 3)⟩
    obtain ⟨l, hl⟩ := hq.exists_dist_lt x (by positivity : (0 : ℝ) < 1 / ((i : ℝ) + 1) / 3)
    have hx : x ∈ ⋃ l, ball (q l) (1 / ((i : ℝ) + 1) / 3) :=
      mem_iUnion.2 ⟨l, mem_ball.2 hl⟩
    rw [← iUnion_disjointed] at hx
    exact mem_iUnion.1 hx
  obtain ⟨P, hP0, hPsucc⟩ : ∃ P : ℕ → ℕ → Set X, (∀ n, P 0 n = Q 0 n) ∧
      ∀ i n, P (i + 1) n = P i (Nat.unpair n).1 ∩ Q (i + 1) (Nat.unpair n).2 :=
    ⟨fun i ↦ Nat.rec (motive := fun _ ↦ ℕ → Set X) (Q 0)
      (fun i Pi n ↦ Pi (Nat.unpair n).1 ∩ Q (i + 1) (Nat.unpair n).2) i, fun _ ↦ rfl,
      fun _ _ ↦ rfl⟩
  have hPcov : ∀ i (x : X), ∃ j, x ∈ P i j := by
    intro i x
    induction i with
    | zero =>
      obtain ⟨l, hl⟩ := hQcov 0 x
      exact ⟨l, (hP0 l).symm ▸ hl⟩
    | succ i ih =>
      obtain ⟨j, hj⟩ := ih
      obtain ⟨l, hl⟩ := hQcov (i + 1) x
      refine ⟨Nat.pair j l, ?_⟩
      rw [hPsucc, Nat.unpair_pair]
      exact ⟨hj, hl⟩
  refine ⟨P, fun i ↦ ?_, fun i ↦ ?_, fun i ↦ eq_univ_of_forall fun x ↦ mem_iUnion.2 (hPcov i x),
    fun i n x hx x' hx' ↦ ?_,
    fun i n ↦ ⟨(Nat.unpair n).1, (hPsucc i n).subset.trans inter_subset_left⟩⟩
  · induction i with
    | zero => exact fun n ↦ (hP0 n).symm ▸ hQmeas 0 n
    | succ i ih => exact fun n ↦ (hPsucc i n).symm ▸ (ih _).inter (hQmeas _ _)
  · induction i with
    | zero => intro j k hjk; rw [hP0, hP0]; exact hQdisj 0 j k hjk
    | succ i ih =>
      intro j k hjk
      rw [hPsucc, hPsucc]
      by_cases hu : (Nat.unpair j).1 = (Nat.unpair k).1
      · have hv : (Nat.unpair j).2 ≠ (Nat.unpair k).2 := fun hv ↦
          hjk (by rw [← Nat.pair_unpair j, ← Nat.pair_unpair k, hu, hv])
        exact (hQdisj _ _ _ hv).mono inter_subset_right inter_subset_right
      · exact (ih _ _ hu).mono inter_subset_left inter_subset_left
  · obtain ⟨l, hl⟩ : ∃ l, P i n ⊆ Q i l := by
      cases i with
      | zero => exact ⟨n, (hP0 n).subset⟩
      | succ i => exact ⟨(Nat.unpair n).2, (hPsucc i n).subset.trans inter_subset_right⟩
    have h₁ := mem_ball.1 (hQball i l (hl hx))
    have h₂ := mem_ball.1 (hQball i l (hl hx'))
    have hi : (0 : ℝ) < 1 / ((i : ℝ) + 1) := by positivity
    linarith [dist_triangle_right x x' (q l)]

private theorem iSup_pieceCount_eq_encard
    (X Y : Type) [MetricSpace X] (A : Set X) (f : X → Y) (P : ℕ → ℕ → Set X)
    (hdisj : ∀ i j k, j ≠ k → Disjoint (P i j) (P i k))
    (hcov : ∀ i, ⋃ j, P i j = Set.univ)
    (hdiam : ∀ i j, ∀ x ∈ P i j, ∀ x' ∈ P i j, dist x x' < 1 / ((i : ℝ) + 1))
    (hnest : ∀ i j, ∃ k, P (i + 1) j ⊆ P i k) (y : Y) :
    Monotone (fun i ↦ ∑' j, (f '' (A ∩ P i j)).indicator (1 : Y → ℝ≥0∞) y) ∧
      ⨆ i, ∑' j, (f '' (A ∩ P i j)).indicator (1 : Y → ℝ≥0∞) y =
        ENat.toENNReal (A ∩ f ⁻¹' {y}).encard := by
  have hmem : ∀ i (x : X), ∃ j, x ∈ P i j := fun i x ↦ by
    have hx : x ∈ ⋃ j, P i j := by rw [hcov i]; exact Set.mem_univ x
    exact Set.mem_iUnion.1 hx
  have uniq : ∀ {i j k : ℕ} {x : X}, x ∈ P i j → x ∈ P i k → j = k := by
    intro i j k x hj hk
    by_contra hne
    exact Set.disjoint_left.1 (hdisj i j k hne) hj hk
  choose p hp using hmem
  choose q hq using hnest
  set S := A ∩ f ⁻¹' {y}
  have hiff : ∀ i j, y ∈ f '' (A ∩ P i j) ↔ j ∈ p i '' S := by
    intro i j
    constructor
    · rintro ⟨x, ⟨hxA, hxP⟩, hfx⟩
      exact ⟨x, ⟨hxA, hfx⟩, uniq (hp i x) hxP⟩
    · rintro ⟨x, ⟨hxA, hfx⟩, rfl⟩
      exact ⟨x, ⟨hxA, hp i x⟩, hfx⟩
  have hN : ∀ i, ∑' j, (f '' (A ∩ P i j)).indicator (1 : Y → ℝ≥0∞) y =
      ((p i '' S).encard : ℝ≥0∞) := by
    intro i
    have hind : ∀ j, (f '' (A ∩ P i j)).indicator (1 : Y → ℝ≥0∞) y =
        (p i '' S).indicator (fun _ ↦ (1 : ℝ≥0∞)) j := by
      intro j
      by_cases hj : j ∈ p i '' S
      · rw [Set.indicator_of_mem hj, Set.indicator_of_mem ((hiff i j).2 hj), Pi.one_apply]
      · rw [Set.indicator_of_notMem hj, Set.indicator_of_notMem (mt (hiff i j).1 hj)]
    rw [tsum_congr hind, ← tsum_subtype, ENNReal.tsum_set_one]
  have hmono : ∀ i, (p i '' S).encard ≤ (p (i + 1) '' S).encard := by
    intro i
    have himage : p i '' S = q i '' (p (i + 1) '' S) := by
      rw [Set.image_image]
      exact Set.image_congr fun x _ ↦ uniq (hp i x) (hq i (p (i + 1) x) (hp (i + 1) x))
    rw [himage]
    exact Set.encard_image_le _ _
  have hexh : ∀ n : ℕ, (n : ℕ∞) ≤ S.encard → ∃ i, (n : ℕ∞) ≤ (p i '' S).encard := by
    intro n hn
    obtain ⟨F, hFS, hFn⟩ := Set.exists_subset_encard_eq hn
    have hFfin : F.Finite := Set.finite_of_encard_eq_coe hFn
    have hev : ∀ᶠ i : ℕ in atTop,
        ∀ z ∈ F ×ˢ F, z.1 ≠ z.2 → 1 / ((i : ℝ) + 1) < dist z.1 z.2 := by
      rw [Filter.eventually_all_finite (hFfin.prod hFfin)]
      intro z _
      by_cases hz : z.1 = z.2
      · exact Filter.Eventually.of_forall fun _ h ↦ absurd hz h
      · filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually
          (gt_mem_nhds (dist_pos.2 hz))] with i hi _
        exact hi
    obtain ⟨i, hi⟩ := hev.exists
    have hinj : Set.InjOn (p i) F := by
      intro x hx x' hx' hxx'
      by_contra hne
      have hx'P : x' ∈ P i (p i x) := by rw [hxx']; exact hp i x'
      exact absurd
        ((hi (x, x') ⟨hx, hx'⟩ hne).trans (hdiam i (p i x) x (hp i x) x' hx'P))
        (lt_irrefl _)
    refine ⟨i, ?_⟩
    calc (n : ℕ∞) = F.encard := hFn.symm
      _ = (p i '' F).encard := hinj.encard_image.symm
      _ ≤ (p i '' S).encard := Set.encard_le_encard (Set.image_mono hFS)
  simp only [hN]
  refine ⟨monotone_nat_of_le_succ fun i ↦ ENat.toENNReal_le.2 (hmono i), ?_⟩
  show ⨆ i, ((p i '' S).encard : ℝ≥0∞) = ((S.encard : ℕ∞) : ℝ≥0∞)
  refine le_antisymm (iSup_le fun i ↦ ENat.toENNReal_le.2 (Set.encard_image_le _ _)) ?_
  rcases eq_or_ne S.encard ⊤ with htop | htop
  · rw [htop, ENat.toENNReal_top]
    refine top_le_iff.2 (ENNReal.eq_top_of_forall_nnreal_le fun r ↦ ?_)
    obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt (ENNReal.coe_ne_top : (r : ℝ≥0∞) ≠ ⊤)
    obtain ⟨i, hi⟩ := hexh n (by rw [htop]; exact le_top)
    calc (r : ℝ≥0∞) ≤ n := hn.le
      _ = ((n : ℕ∞) : ℝ≥0∞) := (ENat.toENNReal_coe n).symm
      _ ≤ ((p i '' S).encard : ℝ≥0∞) := ENat.toENNReal_le.2 hi
      _ ≤ ⨆ i, ((p i '' S).encard : ℝ≥0∞) := le_iSup (fun i ↦ ((p i '' S).encard : ℝ≥0∞)) i
  · obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.1 htop
    obtain ⟨i, hi⟩ := hexh k hk.le
    calc ((S.encard : ℕ∞) : ℝ≥0∞) = ((k : ℕ∞) : ℝ≥0∞) := by rw [hk]
      _ ≤ ((p i '' S).encard : ℝ≥0∞) := ENat.toENNReal_le.2 hi
      _ ≤ ⨆ i, ((p i '' S).encard : ℝ≥0∞) := le_iSup (fun i ↦ ((p i '' S).encard : ℝ≥0∞)) i

theorem aemeasurable_encard_fiber
    {X Y : Type} [MetricSpace X] [SigmaCompactSpace X] [MeasurableSpace X] [BorelSpace X]
    [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (m : ℝ) (hm : 0 ≤ m) (A : Set X) (f : X → Y) (K : ℝ≥0)
    (hA : NullMeasurableSet A (normalizedHausdorffMeasureReal m hm))
    (hAfin : normalizedHausdorffMeasureReal m hm A < ⊤) (hf : LipschitzOnWith K f A) :
    AEMeasurable (fun y ↦ ENat.toENNReal (A ∩ f ⁻¹' {y}).encard)
      (normalizedHausdorffMeasureReal m hm) := by
  obtain ⟨P, hPmeas, hPdisj, hPcover, hPdiam, hPnest⟩ := exists_nested_partitions X
  have hcount := iSup_pieceCount_eq_encard X Y A f P hPdisj hPcover hPdiam hPnest
  have hpiece (i j : ℕ) :
      NullMeasurableSet (A ∩ P i j) (normalizedHausdorffMeasureReal m hm) :=
    hA.inter (hPmeas i j).nullMeasurableSet
  have himage (i j : ℕ) :
      NullMeasurableSet (f '' (A ∩ P i j)) (normalizedHausdorffMeasureReal m hm) :=
    nullMeasurableSet_image_of_lipschitzOn m hm (A ∩ P i j) f K (hpiece i j)
      ((measure_mono Set.inter_subset_left).trans_lt hAfin) (hf.mono Set.inter_subset_left)
  have hind (i j : ℕ) : AEMeasurable ((f '' (A ∩ P i j)).indicator (1 : Y → ℝ≥0∞))
      (normalizedHausdorffMeasureReal m hm) :=
    aemeasurable_one.indicator₀ (himage i j)
  have hN (i : ℕ) :
      AEMeasurable (fun y ↦ ∑' j, (f '' (A ∩ P i j)).indicator (1 : Y → ℝ≥0∞) y)
        (normalizedHausdorffMeasureReal m hm) :=
    AEMeasurable.tsum (hind i)
  have hfib : (fun y ↦ ENat.toENNReal (A ∩ f ⁻¹' {y}).encard) =
      fun y ↦ ⨆ i, ∑' j, (f '' (A ∩ P i j)).indicator (1 : Y → ℝ≥0∞) y :=
    funext fun y ↦ (hcount y).2.symm
  rw [hfib]
  exact AEMeasurable.iSup hN

theorem lintegral_encard_fiber_le
    {X Y : Type} [MetricSpace X] [SigmaCompactSpace X] [MeasurableSpace X] [BorelSpace X]
    [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (m : ℝ) (hm : 0 ≤ m) (A : Set X) (f : X → Y) (K : ℝ≥0)
    (hA : NullMeasurableSet A (normalizedHausdorffMeasureReal m hm))
    (hAfin : normalizedHausdorffMeasureReal m hm A < ⊤) (hf : LipschitzOnWith K f A) :
    ∫⁻ y, ENat.toENNReal (A ∩ f ⁻¹' {y}).encard ∂normalizedHausdorffMeasureReal m hm ≤
      (K : ℝ≥0∞) ^ m * normalizedHausdorffMeasureReal m hm A := by
  obtain ⟨P, hPmeas, hPdisj, hPcover, hPdiam, hPnest⟩ := exists_nested_partitions X
  have hcount := iSup_pieceCount_eq_encard X Y A f P hPdisj hPcover hPdiam hPnest
  have hpiece (i j : ℕ) :
      NullMeasurableSet (A ∩ P i j) (normalizedHausdorffMeasureReal m hm) :=
    hA.inter (hPmeas i j).nullMeasurableSet
  have himage (i j : ℕ) :
      NullMeasurableSet (f '' (A ∩ P i j)) (normalizedHausdorffMeasureReal m hm) :=
    nullMeasurableSet_image_of_lipschitzOn m hm (A ∩ P i j) f K (hpiece i j)
      ((measure_mono Set.inter_subset_left).trans_lt hAfin) (hf.mono Set.inter_subset_left)
  have hind (i j : ℕ) : AEMeasurable ((f '' (A ∩ P i j)).indicator (1 : Y → ℝ≥0∞))
      (normalizedHausdorffMeasureReal m hm) :=
    aemeasurable_one.indicator₀ (himage i j)
  have hN (i : ℕ) :
      AEMeasurable (fun y ↦ ∑' j, (f '' (A ∩ P i j)).indicator (1 : Y → ℝ≥0∞) y)
        (normalizedHausdorffMeasureReal m hm) :=
    AEMeasurable.tsum (hind i)
  have hfib : (fun y ↦ ENat.toENNReal (A ∩ f ⁻¹' {y}).encard) =
      fun y ↦ ⨆ i, ∑' j, (f '' (A ∩ P i j)).indicator (1 : Y → ℝ≥0∞) y :=
    funext fun y ↦ (hcount y).2.symm
  calc ∫⁻ y, ENat.toENNReal (A ∩ f ⁻¹' {y}).encard
        ∂normalizedHausdorffMeasureReal m hm
      = ⨆ i, ∫⁻ y, ∑' j, (f '' (A ∩ P i j)).indicator (1 : Y → ℝ≥0∞) y
          ∂normalizedHausdorffMeasureReal m hm := by
        rw [hfib]
        exact lintegral_iSup' hN (ae_of_all _ fun y ↦ (hcount y).1)
    _ ≤ (K : ℝ≥0∞) ^ m * normalizedHausdorffMeasureReal m hm A := by
        refine iSup_le fun i ↦ ?_
        calc ∫⁻ y, ∑' j, (f '' (A ∩ P i j)).indicator (1 : Y → ℝ≥0∞) y
              ∂normalizedHausdorffMeasureReal m hm
            = ∑' j, normalizedHausdorffMeasureReal m hm (f '' (A ∩ P i j)) := by
              rw [lintegral_tsum (hind i)]
              exact tsum_congr fun j ↦ lintegral_indicator_one₀ (himage i j)
          _ ≤ ∑' j, (K : ℝ≥0∞) ^ m *
                normalizedHausdorffMeasureReal m hm (A ∩ P i j) :=
              ENNReal.tsum_le_tsum fun j ↦ normalizedHausdorffMeasureReal_image_le m hm
                (A ∩ P i j) f K (hf.mono Set.inter_subset_left)
          _ = (K : ℝ≥0∞) ^ m * normalizedHausdorffMeasureReal m hm A := by
              rw [ENNReal.tsum_mul_left, ← measure_iUnion₀ (f := fun j ↦ A ∩ P i j)
                (fun j k hjk ↦ ((hPdisj i j k hjk).mono Set.inter_subset_right
                  Set.inter_subset_right).aedisjoint) (hpiece i), ← Set.inter_iUnion, hPcover i,
                Set.inter_univ]

end DifferentialGeometry.Analysis.GeometricMeasure.HausdorffMeasure
