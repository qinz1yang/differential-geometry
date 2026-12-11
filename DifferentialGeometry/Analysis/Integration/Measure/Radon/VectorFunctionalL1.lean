/-
Copyright (c) 2026 Zhengyang Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhengyang Zhang
-/
module

public import DifferentialGeometry.Analysis.Integration.Measure.Radon.VectorFunctionalEnvelope
public import Mathlib.Analysis.Normed.Operator.Extend
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.Topology.PartitionOfUnity
public import Mathlib.Order.Filter.Bases.Finite
public import Mathlib.MeasureTheory.Function.ContinuousMapDense
public import Mathlib.Topology.ContinuousMap.CompactlySupported
public import DifferentialGeometry.Analysis.Integration.Measure.Radon.OuterMeasure

@[expose] public section
section

open Filter Set TopologicalSpace
open scoped Topology

namespace DifferentialGeometry.Analysis.Integration.Measure.Radon

universe u

variable {X : Type u} [TopologicalSpace X] [T2Space X]

private theorem exists_disjoint_open_nhds {ι : Type*} [Finite ι] (K : ι → Set X)
    (hK : ∀ i, IsCompact (K i)) (hd : Pairwise fun i j => Disjoint (K i) (K j)) :
    ∃ U : ι → Set X, (∀ i, IsOpen (U i) ∧ K i ⊆ U i) ∧
      Pairwise fun i j => Disjoint (U i) (U j) := by
  have hn : Pairwise fun i j => Disjoint (𝓝ˢ (K i)) (𝓝ˢ (K j)) := by
    intro i j hij
    exact (SeparatedNhds.of_isCompact_isCompact_isClosed
      (hK i) (hK j) (hK j).isClosed (hd hij)).disjoint_nhdsSet
  exact hn.exists_mem_filter_basis_of_disjoint (fun i => hasBasis_nhdsSet (K i))

variable [LocallyCompactSpace X]

theorem exists_disjoint_compact_nhds {ι : Type*} [Finite ι] (K : ι → Set X)
    (hK : ∀ i, IsCompact (K i)) (hd : Pairwise fun i j => Disjoint (K i) (K j)) :
    ∃ U : ι → Set X,
      (∀ i, IsOpen (U i) ∧ K i ⊆ U i ∧ IsCompact (closure (U i))) ∧
      Pairwise fun i j => Disjoint (closure (U i)) (closure (U j)) := by
  obtain ⟨V, hV, hdV⟩ := exists_disjoint_open_nhds K hK hd
  choose U hU hKU hUV hUc using fun i =>
    exists_open_between_and_isCompact_closure (hK i) (hV i).1 (hV i).2
  exact ⟨U, fun i => ⟨hU i, hKU i, hUc i⟩,
    fun i j hij => (hdV hij).mono (hUV i) (hUV j)⟩

theorem exists_continuous_zero_one_of_isCompact_subset_isOpen {K V : Set X}
    (hK : IsCompact K) (hV : IsOpen V) (hKV : K ⊆ V) :
    ∃ (U W : Set X) (f : C(X, ℝ)),
      IsOpen U ∧ K ⊆ U ∧ IsCompact (closure U) ∧ closure U ⊆ V ∧
      IsOpen W ∧ K ⊆ W ∧ EqOn f 1 W ∧ EqOn f 0 Uᶜ ∧
      (∀ x, f x ∈ Icc (0 : ℝ) 1) ∧ HasCompactSupport f := by
  obtain ⟨U, hU, hKU, hUV, hUc⟩ :=
    exists_open_between_and_isCompact_closure hK hV hKV
  obtain ⟨W, hW, hKW, hWU, hWc⟩ :=
    exists_open_between_and_isCompact_closure hK hU hKU
  obtain ⟨f, hfW, hfc, hfU, hfI⟩ :=
    exists_continuousMap_one_of_isCompact_subset_isOpen hWc hU hWU
  refine ⟨U, W, f, hU, hKU, hUc, hUV, hW, hKW,
    hfW.mono subset_closure, ?_, hfI, hfc⟩
  intro x hx
  exact image_eq_zero_of_notMem_tsupport (fun h => hx (hfU h))

theorem exists_continuous_partitionOfUnity {n : ℕ} {K : Set X} {U : Fin n → Set X}
    (hK : IsCompact K) (hU : ∀ i, IsOpen (U i)) (hcover : K ⊆ ⋃ i, U i) :
    ∃ (W : Set X) (φ : Fin n → C(X, ℝ)),
      IsOpen W ∧ K ⊆ W ∧ EqOn (∑ i, φ i) 1 W ∧
      (∀ i, HasCompactSupport (φ i) ∧ tsupport (φ i) ⊆ U i) ∧
      ∀ i x, φ i x ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨W, hW, hKW, hWU, hWc⟩ :=
    exists_open_between_and_isCompact_closure hK (isOpen_iUnion hU) hcover
  obtain ⟨φ, hφU, hφsum, hφI, hφc⟩ :=
    exists_continuous_sum_one_of_isOpen_isCompact hU hWc hWU
  exact ⟨W, φ, hW, hKW, hφsum.mono subset_closure,
    fun i => ⟨hφc i, hφU i⟩, hφI⟩

end DifferentialGeometry.Analysis.Integration.Measure.Radon
end

section

open MeasureTheory Set TopologicalSpace
open scoped CompactlySupported ENNReal Topology

namespace MeasureTheory

universe u

variable {X : Type u} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]

section MeasureDensity

variable [MeasurableSpace X] [OpensMeasurableSpace X]
  {ν : Measure X} [ν.Regular] {p : ℝ≥0∞}

private theorem exists_compactlySupported_eLpNorm_sub_indicator_le
    (hp : p ≠ ∞) {K : Set X} (hK : IsCompact K) (c : ℝ)
    {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ g : X → ℝ, Continuous g ∧ HasCompactSupport g ∧
      eLpNorm (g - K.indicator (fun _ => c)) p ν ≤ ε := by
  obtain ⟨η, hηpos, hη⟩ := exists_eLpNorm_indicator_le (μ := ν) hp c hε
  have hηpos' : (0 : ℝ≥0∞) < η := ENNReal.coe_pos.mpr hηpos
  obtain ⟨V, hKV, hV, _, hVsmall⟩ :=
    hK.measurableSet.exists_isOpen_sdiff_lt (μ := ν)
      (hK.measure_lt_top (μ := ν)).ne hηpos'.ne'
  obtain ⟨f, hfK, hfc, hfV, hfI⟩ :=
    exists_continuousMap_one_of_isCompact_subset_isOpen hK hV hKV
  have hfzero : ∀ x ∉ V, f x = 0 := by
    intro x hx
    exact image_eq_zero_of_notMem_tsupport (fun h => hx (hfV h))
  have hgc : HasCompactSupport (fun x => f x * c) :=
    (show HasCompactSupport f from hfc).mul_right
  have hgcont : Continuous (fun x => f x * c) := f.continuous.mul continuous_const
  have hgmem : MemLp (fun x => f x * c) p ν :=
    hgcont.memLp_of_hasCompactSupport hgc
  have hgbound : ∀ x, ‖f x * c‖ ≤ ‖c‖ := by
    intro x
    rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (hfI x).1]
    exact mul_le_of_le_one_left (norm_nonneg c) (hfI x).2
  have hdiff : ∀ x,
      ‖f x * c - K.indicator (fun _ => c) x‖ ≤
        ‖(V \ K).indicator (fun _ => c) x‖ := by
    intro x
    by_cases hxK : x ∈ K
    · simp [hxK, hfK hxK]
    · by_cases hxV : x ∈ V
      · simpa [hxK, hxV] using hgbound x
      · simp [hxK, hxV, hfzero x hxV]
  refine ⟨_, hgcont, hgc, ?_⟩
  exact (eLpNorm_mono (hgmem.aestronglyMeasurable.sub
    (aestronglyMeasurable_const.indicator hK.measurableSet)) hdiff).trans
      (hη _ hVsmall.le (hV.measurableSet.diff hK.measurableSet).nullMeasurableSet)

private theorem exists_hasCompactSupport_eLpNorm_sub_le_of_radon
    (hp : p ≠ ∞) {f : X → ℝ} (hf : MemLp f p ν)
    {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ g : X → ℝ, eLpNorm (f - g) p ν ≤ ε ∧ Continuous g ∧ HasCompactSupport g := by
  apply hf.induction_dense hp (fun g => Continuous g ∧ HasCompactSupport g) ?_ ?_ hε
  · intro c A hA hAfin δ hδ
    obtain ⟨η, hηpos, hη⟩ := exists_Lp_half ℝ ν p hδ
    obtain ⟨ζ, hζpos, hζ⟩ := exists_eLpNorm_indicator_le (μ := ν) hp c hηpos.ne'
    have hζpos' : (0 : ℝ≥0∞) < ζ := ENNReal.coe_pos.mpr hζpos
    obtain ⟨K, hKA, hK, hsmall⟩ :=
      hA.exists_isCompact_sdiff_lt hAfin.ne hζpos'.ne'
    have herror : eLpNorm (K.indicator (fun _ => c) - A.indicator (fun _ => c)) p ν ≤ η := by
      rw [← eLpNorm_neg, neg_sub, ← indicator_sdiff hKA]
      exact hζ _ hsmall.le (hA.diff hK.measurableSet).nullMeasurableSet
    obtain ⟨g, hgcont, hgc, hg⟩ :=
      exists_compactlySupported_eLpNorm_sub_indicator_le (ν := ν) hp hK c hηpos.ne'
    refine ⟨g, ?_, hgcont, hgc⟩
    convert (hη _ _ hg herror).le using 2
    ext x
    simp
  · intro f g hf hg
    exact ⟨hf.1.add hg.1, hf.2.add hg.2⟩

theorem compactlySupportedContinuous_dense_Lp {p : ℝ≥0∞} (hpfin : p < ∞)
    {f : X → ℝ} (hf : MemLp f p ν) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ g : C_c(X, ℝ), eLpNorm (f - (g : X → ℝ)) p ν < ε := by
  obtain ⟨δ, hδpos, hδε⟩ := exists_between hε
  obtain ⟨g, hg, hgcont, hgc⟩ :=
    exists_hasCompactSupport_eLpNorm_sub_le_of_radon hpfin.ne hf hδpos.ne'
  exact ⟨⟨⟨g, hgcont⟩, hgc⟩, hg.trans_lt hδε⟩

end MeasureDensity

theorem IsRadonOuterMeasure.compactlySupportedContinuous_dense_Lp
    {μ : OuterMeasure X} (hμ : IsRadonOuterMeasure μ)
    {p : ℝ≥0∞} (hpfin : p < ∞) {f : X → ℝ}
    (hf : @MemLp X ℝ μ.caratheodory _ _ f p μ.toCaratheodoryMeasure)
    {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ g : C_c(X, ℝ),
      @eLpNorm X ℝ _ _ μ.caratheodory (f - (g : X → ℝ)) p
        μ.toCaratheodoryMeasure < ε := by
  let _ : MeasurableSpace X := μ.caratheodory
  let _ : OpensMeasurableSpace X := ⟨hμ.borel_regular.borel_le_caratheodory⟩
  let _ : Measure.Regular μ.toCaratheodoryMeasure := hμ.toCaratheodoryMeasure_regular
  exact MeasureTheory.compactlySupportedContinuous_dense_Lp hpfin hf hε

theorem compactlySupportedContinuous_dense_L1_and_isRadon
    [MeasurableSpace X] [BorelSpace X]
    (hX : OpenSetsAreSigmaCompact X) (ν : Measure X)
    (hfin : ∀ ⦃K : Set X⦄, IsCompact K → ν K < ∞) :
    (∀ (f : X → ℝ), MemLp f 1 ν → ∀ ε : ℝ≥0∞, 0 < ε →
      ∃ g : C_c(X, ℝ), eLpNorm (f - (g : X → ℝ)) 1 ν < ε) ∧
    ∃ μ : OuterMeasure X, IsRadonOuterMeasure μ ∧
      ∀ B : Set X, MeasurableSet B → μ B = ν B := by
  have hRadon :=
    isRadonOuterMeasure_of_openSigmaCompact hX (OuterMeasure.measure_toOuterMeasure_isBorelRegular ν) hfin
  let _ : ν.Regular := hRadon.regular_of_toOuterMeasure
  exact ⟨fun _ hf _ hε => compactlySupportedContinuous_dense_Lp (by simp) hf hε,
    ν.toOuterMeasure, hRadon, fun _ _ => rfl⟩

end MeasureTheory
end


open CompactlySupportedContinuousMap Set MeasureTheory TopologicalSpace
open scoped CompactlySupported ENNReal Topology

namespace MeasureTheory

universe u v

variable {X : Type u} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
  [MeasurableSpace X] [OpensMeasurableSpace X]
  {H : Type v} [NormedAddCommGroup H] [NormedSpace ℝ H]

section Density

variable {μ : Measure X} [μ.Regular] {p : ℝ≥0∞}

private theorem exists_compactlySupported_vector_eLpNorm_sub_indicator_le
    (hp : p ≠ ∞) {K : Set X} (hK : IsCompact K) (c : H)
    {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ g : X → H, Continuous g ∧ HasCompactSupport g ∧
      eLpNorm (g - K.indicator (fun _ => c)) p μ ≤ ε := by
  obtain ⟨η, hηpos, hη⟩ := exists_eLpNorm_indicator_le (μ := μ) hp c hε
  have hηpos' : (0 : ℝ≥0∞) < η := ENNReal.coe_pos.mpr hηpos
  obtain ⟨V, hKV, hV, _, hVsmall⟩ :=
    hK.measurableSet.exists_isOpen_sdiff_lt (μ := μ)
      (hK.measure_lt_top (μ := μ)).ne hηpos'.ne'
  obtain ⟨f, hfK, hfc, hfV, hfI⟩ :=
    exists_continuousMap_one_of_isCompact_subset_isOpen hK hV hKV
  have hfzero : ∀ x ∉ V, f x = 0 := by
    intro x hx
    exact image_eq_zero_of_notMem_tsupport (fun h => hx (hfV h))
  have hgc : HasCompactSupport (fun x => f x • c) :=
    (show HasCompactSupport f from hfc).smul_right
  have hgcont : Continuous (fun x => f x • c) := f.continuous.smul continuous_const
  have hgmem : MemLp (fun x => f x • c) p μ :=
    hgcont.memLp_of_hasCompactSupport hgc
  have hgbound : ∀ x, ‖f x • c‖ ≤ ‖c‖ := by
    intro x
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hfI x).1]
    exact mul_le_of_le_one_left (norm_nonneg c) (hfI x).2
  have hdiff : ∀ x,
      ‖f x • c - K.indicator (fun _ => c) x‖ ≤
        ‖(V \ K).indicator (fun _ => c) x‖ := by
    intro x
    by_cases hxK : x ∈ K
    · simp [hxK, hfK hxK]
    · by_cases hxV : x ∈ V
      · simpa [hxK, hxV] using hgbound x
      · simp [hxK, hxV, hfzero x hxV]
  refine ⟨_, hgcont, hgc, ?_⟩
  exact (eLpNorm_mono (hgmem.aestronglyMeasurable.sub
    (aestronglyMeasurable_const.indicator hK.measurableSet)) hdiff).trans
      (hη _ hVsmall.le (hV.measurableSet.diff hK.measurableSet).nullMeasurableSet)

private theorem exists_hasCompactSupport_vector_eLpNorm_sub_le_of_radon
    (hp : p ≠ ∞) {f : X → H} (hf : MemLp f p μ)
    {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ g : X → H, eLpNorm (f - g) p μ ≤ ε ∧ Continuous g ∧ HasCompactSupport g := by
  apply hf.induction_dense hp (fun g => Continuous g ∧ HasCompactSupport g) ?_ ?_ hε
  · intro c A hA hAfin δ hδ
    obtain ⟨η, hηpos, hη⟩ := exists_Lp_half H μ p hδ
    obtain ⟨ζ, hζpos, hζ⟩ := exists_eLpNorm_indicator_le (μ := μ) hp c hηpos.ne'
    have hζpos' : (0 : ℝ≥0∞) < ζ := ENNReal.coe_pos.mpr hζpos
    obtain ⟨K, hKA, hK, hsmall⟩ :=
      hA.exists_isCompact_sdiff_lt hAfin.ne hζpos'.ne'
    have herror : eLpNorm (K.indicator (fun _ => c) - A.indicator (fun _ => c)) p μ ≤ η := by
      rw [← eLpNorm_neg, neg_sub, ← indicator_sdiff hKA]
      exact hζ _ hsmall.le (hA.diff hK.measurableSet).nullMeasurableSet
    obtain ⟨g, hgcont, hgc, hg⟩ :=
      exists_compactlySupported_vector_eLpNorm_sub_indicator_le (μ := μ) hp hK c hηpos.ne'
    refine ⟨g, ?_, hgcont, hgc⟩
    convert (hη _ _ hg herror).le using 2
    ext x
    simp
  · intro f g hf hg
    exact ⟨hf.1.add hg.1, hf.2.add hg.2⟩

end Density

noncomputable def compactlySupportedToL1 (μ : Measure X) [IsFiniteMeasureOnCompacts μ] :
    C_c(X, H) →ₗ[ℝ] Lp H 1 μ where
  toFun f := (f.continuous.memLp_of_hasCompactSupport f.hasCompactSupport).toLp f
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [T2Space X] [LocallyCompactSpace X] in
theorem compactlySupportedToL1_coeFn (μ : Measure X) [IsFiniteMeasureOnCompacts μ]
    (f : C_c(X, H)) : compactlySupportedToL1 μ f =ᵐ[μ] f :=
  MemLp.coeFn_toLp (f.continuous.memLp_of_hasCompactSupport f.hasCompactSupport)

omit [T2Space X] [LocallyCompactSpace X] in
theorem compactlySupportedToL1_norm (μ : Measure X) [IsFiniteMeasureOnCompacts μ]
    (f : C_c(X, H)) : ‖compactlySupportedToL1 μ f‖ = ∫ x, ‖f x‖ ∂μ := by
  rw [L1.norm_eq_integral_norm]
  apply integral_congr_ae
  filter_upwards [compactlySupportedToL1_coeFn μ f] with x hx
  rw [hx]

theorem compactlySupportedToL1_denseRange (μ : Measure X) [μ.Regular] :
    DenseRange (compactlySupportedToL1 μ (H := H)) := by
  intro F
  refine (mem_closure_iff_nhds_basis Metric.nhds_basis_closedEBall).2 fun ε hε => ?_
  obtain ⟨g, hg, hgcont, hgc⟩ :=
    exists_hasCompactSupport_vector_eLpNorm_sub_le_of_radon (by simp)
      (Lp.memLp F) hε.ne'
  let gCc : C_c(X, H) := ⟨⟨g, hgcont⟩, hgc⟩
  refine ⟨compactlySupportedToL1 μ gCc, mem_range_self gCc, ?_⟩
  rw [Metric.mem_closedEBall']
  change edist F ((hgcont.memLp_of_hasCompactSupport hgc).toLp g) ≤ ε
  rw [← Lp.toLp_coeFn F (Lp.memLp F), Lp.edist_toLp_toLp]
  exact hg

section Extension

variable [BorelSpace X]

theorem riesz_representation_l1_extension (L : C_c(X, H) →ₗ[ℝ] ℝ)
    (hL : IsLocallyBoundedCcFunctional L) :
    ∃ Lbar : Lp H 1 (vectorFunctionalEnvelopeMeasure L hL) →L[ℝ] ℝ,
      ‖Lbar‖ ≤ 1 ∧
      ∀ f : C_c(X, H),
        Lbar (compactlySupportedToL1 (vectorFunctionalEnvelopeMeasure L hL) f) = L f := by
  let μ := vectorFunctionalEnvelopeMeasure L hL
  let e : C_c(X, H) →ₗ[ℝ] Lp H 1 μ := compactlySupportedToL1 μ
  have hdense : DenseRange e := compactlySupportedToL1_denseRange μ
  have hnorm : ∀ f : C_c(X, H), ‖L f‖ ≤ 1 * ‖e f‖ := by
    intro f
    rw [one_mul, compactlySupportedToL1_norm]
    exact norm_apply_le_integral_norm_vectorFunctionalEnvelopeMeasure L hL f
  exact ⟨L.extendOfNorm e, LinearMap.opNorm_extendOfNorm_le hdense zero_le_one hnorm,
    LinearMap.extendOfNorm_eq hdense ⟨1, hnorm⟩⟩

end Extension

end MeasureTheory
