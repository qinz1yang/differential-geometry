module

public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.Topology.Compactness.SigmaCompact
public import DifferentialGeometry.Analysis.Calculus.Cutoff.Compact

@[expose] public section

noncomputable section

open Set Filter Topology Manifold
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Analysis

set_option autoImplicit false

variable {E H M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

include I

noncomputable def manifoldCompactExhaustion : CompactExhaustion M :=
  letI : LocallyCompactSpace H := I.locallyCompactSpace
  letI : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  CompactExhaustion.choice M

noncomputable def compactExhaustionCutoff
    (K : CompactExhaustion M) (n : ℕ) : M → ℝ :=
  Classical.choose (exists_mfd_bump (I := I) (M := M)
    (K.isCompact n)
    isOpen_interior
    (K.subset_interior_succ n))

theorem compactExhaustionCutoff_spec (K : CompactExhaustion M) (n : ℕ) :
    ContMDiff I 𝓘(ℝ, ℝ) ∞ (compactExhaustionCutoff (I := I) (M := M) K n) ∧
      HasCompactSupport (compactExhaustionCutoff (I := I) (M := M) K n) ∧
      (∀ x ∈ K n, compactExhaustionCutoff (I := I) (M := M) K n x = 1) ∧
      tsupport (compactExhaustionCutoff (I := I) (M := M) K n) ⊆
        interior (K (n + 1)) ∧
      Set.range (compactExhaustionCutoff (I := I) (M := M) K n) ⊆ Set.Icc 0 1 := by
  classical
  let hB := exists_mfd_bump (I := I) (M := M)
    (K.isCompact n)
    isOpen_interior
    (K.subset_interior_succ n)
  let χ := Classical.choose hB
  have hχ := Classical.choose_spec hB
  change ContMDiff I 𝓘(ℝ, ℝ) ∞ χ ∧ HasCompactSupport χ ∧
    (∀ x ∈ K n, χ x = 1) ∧
    tsupport χ ⊆ interior (K (n + 1)) ∧
    Set.range χ ⊆ Set.Icc 0 1
  rcases hχ with ⟨hχsmooth, hχsupport, hχone, hχsubset, hχrange⟩
  refine ⟨hχsmooth, hχsupport, ?_, hχsubset, hχrange⟩
  intro x hx
  have hxmem : {y : M | χ y = (1 : M → ℝ) y} ∈ 𝓝 x :=
    (mem_nhdsSet_iff_forall.mp hχone) x hx
  change x ∈ {y : M | χ y = (1 : M → ℝ) y}
  exact mem_of_mem_nhds hxmem

theorem compactExhaustionCutoff_eventually_one_on_compact
    (K : CompactExhaustion M) (s : Set M) (hs : IsCompact s) :
    ∀ᶠ n in atTop, ∀ x ∈ s,
      compactExhaustionCutoff (I := I) (M := M) K n x = 1 := by
  obtain ⟨n₀, hn₀⟩ :=
    K.exists_superset_of_isCompact hs
  filter_upwards [eventually_ge_atTop n₀] with n hn x hx
  exact (compactExhaustionCutoff_spec (I := I) (M := M) K n).2.2.1 x
    ((K.subset hn) (hn₀ hx))

end DifferentialGeometry.Analysis

noncomputable section

namespace DifferentialGeometry.Analysis.Integration

open Filter MeasureTheory Manifold Set _root_.Topology
open scoped Manifold _root_.Topology ContDiff ENNReal

open DifferentialGeometry.Analysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
  [MeasurableSpace M] [BorelSpace M]

theorem tendsto_cutoff_lintegral_of_nonnegative
    (K : CompactExhaustion M) {μ : Measure M} {f : M → ℝ}
    (hf : Measurable f) (hfnn : ∀ x, 0 ≤ f x) :
    Tendsto
      (fun n => ∫⁻ x,
        ENNReal.ofReal
          (compactExhaustionCutoff (I := I) (M := M) K n x * f x) ∂μ)
      atTop
      (𝓝 (∫⁻ x, ENNReal.ofReal (f x) ∂μ)) := by
  have hcover : MeasureTheory.AECover μ atTop (fun n => K n) := by
    refine ⟨?_, fun n => (K.isCompact n).measurableSet⟩
    filter_upwards [Filter.Eventually.of_forall fun x => K.exists_mem x] with x hx
    obtain ⟨n₀, hn₀⟩ := hx
    filter_upwards [eventually_ge_atTop n₀] with n hn
    exact K.subset hn hn₀
  have hf_ennreal : AEMeasurable (fun x => ENNReal.ofReal (f x)) μ :=
    (hf.ennreal_ofReal).aemeasurable
  have hlower : ∀ n,
      (∫⁻ x in K n, ENNReal.ofReal (f x) ∂μ) ≤
        ∫⁻ x, ENNReal.ofReal
          (compactExhaustionCutoff (I := I) (M := M) K n x * f x) ∂μ := by
    intro n
    rw [← MeasureTheory.lintegral_indicator (K.isCompact n).measurableSet]
    apply MeasureTheory.lintegral_mono
    intro x
    by_cases hx : x ∈ K n
    · rw [Set.indicator_of_mem hx]
      have hχ := (compactExhaustionCutoff_spec (I := I) (M := M) K n).2.2.1 x hx
      simp [hχ]
    · rw [Set.indicator_of_notMem hx]
      exact bot_le
  have hupper : ∀ n,
      (∫⁻ x, ENNReal.ofReal
          (compactExhaustionCutoff (I := I) (M := M) K n x * f x) ∂μ) ≤
        ∫⁻ x, ENNReal.ofReal (f x) ∂μ := by
    intro n
    apply MeasureTheory.lintegral_mono
    intro x
    apply ENNReal.ofReal_le_ofReal
    have hχ := (compactExhaustionCutoff_spec (I := I) (M := M) K n).2.2.2.2
      (show compactExhaustionCutoff (I := I) (M := M) K n x ∈
        Set.range (compactExhaustionCutoff (I := I) (M := M) K n) from ⟨x, rfl⟩)
    exact mul_le_of_le_one_left (hfnn x) hχ.2
  have hlower_tendsto :
      Tendsto (fun n => ∫⁻ x in K n, ENNReal.ofReal (f x) ∂μ) atTop
        (𝓝 (∫⁻ x, ENNReal.ofReal (f x) ∂μ)) :=
    hcover.lintegral_tendsto_of_nat hf_ennreal
  exact hlower_tendsto.squeeze'
    tendsto_const_nhds
    (Filter.Eventually.of_forall hlower)
    (Filter.Eventually.of_forall hupper)

end DifferentialGeometry.Analysis.Integration

end
