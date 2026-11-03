module

public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Geometry.Manifold.ContMDiff.Basic
public import Mathlib.Geometry.Manifold.VectorBundle.Tangent
public import DifferentialGeometry.Geometry.Bundle.Section.SectionBumpExtension

@[expose] public section

set_option autoImplicit false
noncomputable section

open Set Filter Bundle
open scoped Topology Manifold ContDiff

namespace DifferentialGeometry.Analysis.ODE

private def cutoffWindow (a b δ : ℝ) (s : ℝ) : ℝ :=
  Real.smoothTransition ((s - (a - 2 * δ)) / δ) *
    Real.smoothTransition (((b + 2 * δ) - s) / δ)

private theorem cutoffWindow_contDiff (a b δ : ℝ) : ContDiff ℝ ∞ (cutoffWindow a b δ) := by
  unfold cutoffWindow
  exact (Real.smoothTransition.contDiff.comp (by fun_prop)).mul
    (Real.smoothTransition.contDiff.comp (by fun_prop))

private theorem cutoffWindow_eq_one (a b δ s : ℝ) (hδ : 0 < δ) (hs : s ∈ Set.Ioo (a - δ) (b + δ)) :
    cutoffWindow a b δ s = 1 := by
  obtain ⟨hs1, hs2⟩ := hs
  unfold cutoffWindow
  rw [Real.smoothTransition.one_of_one_le, Real.smoothTransition.one_of_one_le, mul_one]
  · rw [le_div_iff₀ hδ]; linarith
  · rw [le_div_iff₀ hδ]; linarith

private theorem cutoffWindow_mem_Icc_of_ne_zero (a b δ s : ℝ) (hδ : 0 < δ)
    (hs : cutoffWindow a b δ s ≠ 0) : s ∈ Set.Icc (a - 2 * δ) (b + 2 * δ) := by
  unfold cutoffWindow at hs
  refine ⟨?_, ?_⟩
  · by_contra h
    have hlt : s < a - 2 * δ := lt_of_not_ge h
    have hnum : s - (a - 2 * δ) < 0 := by linarith
    have hle : (s - (a - 2 * δ)) / δ ≤ 0 := (div_neg_of_neg_of_pos hnum hδ).le
    rw [Real.smoothTransition.zero_of_nonpos hle, zero_mul] at hs
    exact hs rfl
  · by_contra h
    have hlt : b + 2 * δ < s := lt_of_not_ge h
    have hnum : (b + 2 * δ) - s < 0 := by linarith
    have hle : ((b + 2 * δ) - s) / δ ≤ 0 := (div_neg_of_neg_of_pos hnum hδ).le
    rw [Real.smoothTransition.zero_of_nonpos hle, mul_zero] at hs
    exact hs rfl

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

omit [IsManifold I ∞ M] in
private theorem cutoffWindow_section_contMDiff (a b δ : ℝ) :
    ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (fun q : ℝ × M => cutoffWindow a b δ q.1) :=
  (cutoffWindow_contDiff a b δ).contMDiff.comp contMDiff_fst

theorem contMDiff_smul_tangentBundleSection_of_tsupport_subset
    (X : ℝ → ∀ x : M, TangentSpace I x) (η : ℝ → ℝ) (T : ℝ)
    (hηsm : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (fun q : ℝ × M => η q.1))
    (hX : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E)) ∞
      (fun q : ℝ × M => (TotalSpace.mk' E q.2 (X q.1 q.2) : TangentBundle I M))
      (Set.Ioo (0 : ℝ) T ×ˢ Set.univ))
    (htsupp : tsupport (fun q : ℝ × M => η q.1) ⊆
      Set.Ioo (0 : ℝ) T ×ˢ (Set.univ : Set M)) :
    ContMDiff (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E)) ∞
      (fun q : ℝ × M =>
        (TotalSpace.mk' E q.2 (η q.1 • X q.1 q.2) : TangentBundle I M)) := by
  let IB : ModelWithCorners ℝ (ℝ × E) (ModelProd ℝ H) := 𝓘(ℝ, ℝ).prod I
  let f : ContMDiffMap IB I (ℝ × M) M ∞ := ContMDiffMap.snd
  let s : (q : ℝ × M) → TangentSpace I (f q) := fun q => X q.1 q.2
  have hsec : ContMDiffOn IB (IB.prod 𝓘(ℝ, E)) ∞
      (fun q : ℝ × M => (⟨q, s q⟩ : TotalSpace E (f *ᵖ (TangentSpace I))))
      (Set.Ioo (0 : ℝ) T ×ˢ Set.univ) := by
    rw [ContMDiffSection.contMDiffOn_pullback_section_iff (f := f) (s := s)]
    exact hX
  obtain ⟨B, hB, hBmem, hBout⟩ :=
    ContMDiffSection.exists_eq_smul_on_open_of_tsupport_subset
      (I := IB) (F := E) (V := f *ᵖ (TangentSpace I)) (n := ∞)
      (Set.Ioo (0 : ℝ) T ×ˢ Set.univ) (isOpen_Ioo.prod isOpen_univ)
      s hsec (fun q => η q.1) hηsm htsupp
  let B' : (q : ℝ × M) → TangentSpace I (f q) := fun q => B q
  have htarget : ContMDiff IB (I.prod 𝓘(ℝ, E)) ∞
      (fun q : ℝ × M => (⟨f q, B' q⟩ : TotalSpace E (TangentSpace I))) := by
    rw [← contMDiffOn_univ]
    rw [← ContMDiffSection.contMDiffOn_pullback_section_iff (f := f) (s := B')]
    exact hB.contMDiffOn
  refine htarget.congr (fun q => ?_)
  by_cases hq : q.1 ∈ Set.Ioo (0 : ℝ) T
  · have hmem : q ∈ Set.Ioo (0 : ℝ) T ×ˢ (Set.univ : Set M) := ⟨hq, Set.mem_univ _⟩
    have hBq : B' q = η q.1 • s q := hBmem q hmem
    rw [hBq]
    rfl
  · have hqU : q ∉ Set.Ioo (0 : ℝ) T ×ˢ (Set.univ : Set M) := fun h => hq h.1
    have hq' : q ∉ tsupport (fun q : ℝ × M => η q.1) := fun h => hqU (htsupp h)
    have hη0 : η q.1 = 0 :=
      image_eq_zero_of_notMem_tsupport (f := fun q : ℝ × M => η q.1) hq'
    have hBq : B' q = 0 := hBout q hqU
    rw [hBq, hη0, zero_smul]
    rfl

end DifferentialGeometry.Analysis.ODE

namespace DifferentialGeometry.Analysis

open ODE
open Set Filter Bundle
open scoped Topology Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

theorem exists_global_contMDiff_extension_of_contMDiffOn_Ioo
    (X : ℝ → ∀ x : M, TangentSpace I x) {T a b : ℝ}
    (hint : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E)) ∞
      (fun q : ℝ × M => (TotalSpace.mk' E q.2 (X q.1 q.2) : TangentBundle I M))
      (Set.Ioo 0 T ×ˢ Set.univ))
    (ha : 0 < a) (hb : b < T) :
    ∃ X' : ℝ → ∀ x : M, TangentSpace I x, ∃ δ : ℝ, 0 < δ ∧
      (∀ t ∈ Set.Ioo (a - δ) (b + δ), X' t = X t) ∧
      ContMDiff (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E)) ∞
        (fun q : ℝ × M => (TotalSpace.mk' E q.2 (X' q.1 q.2) : TangentBundle I M)) ∧
      (∀ t : ℝ, t ∉ Set.Ioo (0 : ℝ) T → X' t = 0) := by
  set δ : ℝ := min a (T - b) / 3 with hδ_def
  have hTb : 0 < T - b := by linarith
  have hmin_pos : 0 < min a (T - b) := lt_min ha hTb
  have hle_a : min a (T - b) ≤ a := min_le_left _ _
  have hle_Tb : min a (T - b) ≤ T - b := min_le_right _ _
  have hδ_pos : 0 < δ := by rw [hδ_def]; positivity
  have hlo : 0 < a - 2 * δ := by
    rw [hδ_def]
    have : 2 * (min a (T - b) / 3) ≤ 2 * (a / 3) :=
      mul_le_mul_of_nonneg_left (by linarith) (by norm_num)
    linarith
  have hhi : b + 2 * δ < T := by
    rw [hδ_def]
    have : 2 * (min a (T - b) / 3) ≤ 2 * ((T - b) / 3) :=
      mul_le_mul_of_nonneg_left (by linarith) (by norm_num)
    linarith
  refine ⟨fun t x => cutoffWindow a b δ t • X t x, δ, hδ_pos, ?_, ?_, ?_⟩
  · intro t ht
    funext x
    change cutoffWindow a b δ t • X t x = X t x
    rw [cutoffWindow_eq_one a b δ t hδ_pos ht, one_smul]
  · have hηsm : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
        (fun q : ℝ × M => cutoffWindow a b δ q.1) := cutoffWindow_section_contMDiff a b δ
    have htsupp : tsupport (fun q : ℝ × M => cutoffWindow a b δ q.1) ⊆
        Set.Ioo (0 : ℝ) T ×ˢ (Set.univ : Set M) := by
      have hclosed : IsClosed (Set.Icc (a - 2 * δ) (b + 2 * δ) ×ˢ (Set.univ : Set M)) :=
        isClosed_Icc.prod isClosed_univ
      have hsupp_sub : Function.support (fun q : ℝ × M => cutoffWindow a b δ q.1) ⊆
          Set.Icc (a - 2 * δ) (b + 2 * δ) ×ˢ (Set.univ : Set M) := by
        intro q hq
        rw [Function.mem_support] at hq
        exact ⟨cutoffWindow_mem_Icc_of_ne_zero a b δ q.1 hδ_pos hq, Set.mem_univ _⟩
      refine (closure_minimal hsupp_sub hclosed).trans ?_
      exact Set.prod_mono (fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩)
        (subset_refl _)
    exact contMDiff_smul_tangentBundleSection_of_tsupport_subset X
      (cutoffWindow a b δ) T hηsm hint htsupp
  · intro t ht
    funext x
    have htIcc : t ∉ Set.Icc (a - 2 * δ) (b + 2 * δ) := by
      intro h
      exact ht ⟨by linarith [h.1], by linarith [h.2]⟩
    have hzero : cutoffWindow a b δ t = 0 := by
      by_contra h
      exact htIcc (cutoffWindow_mem_Icc_of_ne_zero a b δ t hδ_pos h)
    change cutoffWindow a b δ t • X t x = (0 : TangentSpace I x)
    rw [hzero, zero_smul]

end DifferentialGeometry.Analysis
