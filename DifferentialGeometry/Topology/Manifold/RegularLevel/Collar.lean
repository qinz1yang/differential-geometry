module

public import DifferentialGeometry.Topology.Morse.RegularLevel.Band

@[expose] public section

set_option autoImplicit false

open Set Manifold
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology

noncomputable section

private def levelSetHomeomorphOfFlow
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless] [IsManifold I ∞ M] [T2Space M]
    (f : M → ℝ) {a b : ℝ} (hab : a ≤ b)
    (Φ : ℝ → Diffeomorph I I M M ∞)
    (hΦ : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun p : ℝ × M => Φ p.1 p.2))
    (hzero : ∀ x, Φ 0 x = x)
    (hadd : ∀ s t x, Φ (s + t) x = Φ t (Φ s x))
    (hvalue : ∀ x, f x ∈ Set.Icc a b → ∀ c ∈ Set.Icc a b, f (Φ (f x - c) x) = c) :
    {x : M // f x = a} ≃ₜ {x : M // f x = b} :=
  { toFun := fun x => ⟨Φ (a - b) x.1, by
      have hx : f x.1 ∈ Set.Icc a b := by
        constructor
        · rw [x.2]
        · rw [x.2]
          exact hab
      have hb : b ∈ Set.Icc a b := ⟨hab, le_rfl⟩
      simpa [x.2] using hvalue x.1 hx b hb⟩
    invFun := fun y => ⟨Φ (b - a) y.1, by
      have hy : f y.1 ∈ Set.Icc a b := by
        constructor
        · rw [y.2]
          exact hab
        · rw [y.2]
      have ha : a ∈ Set.Icc a b := ⟨le_rfl, hab⟩
      simpa [y.2] using hvalue y.1 hy a ha⟩
    left_inv := by
      intro x
      apply Subtype.ext
      have h := hadd (a - b) (b - a) x.1
      have hsum : (a - b) + (b - a) = 0 := by ring
      rw [hsum] at h
      simpa [hzero] using h.symm
    right_inv := by
      intro y
      apply Subtype.ext
      have h := hadd (b - a) (a - b) y.1
      have hsum : (b - a) + (a - b) = 0 := by ring
      rw [hsum] at h
      simpa [hzero] using h.symm
    continuous_toFun := by
      have hc : Continuous (fun x : {x : M // f x = a} => Φ (a - b) x.1) :=
        hΦ.continuous.comp (continuous_const.prodMk continuous_subtype_val)
      exact Continuous.subtype_mk hc _
    continuous_invFun := by
      have hc : Continuous (fun y : {x : M // f x = b} => Φ (b - a) y.1) :=
        hΦ.continuous.comp (continuous_const.prodMk continuous_subtype_val)
      exact Continuous.subtype_mk hc _ }

private theorem exists_levelSetHomeomorph_of_compact_regular
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless] [IsManifold I ∞ M] [T2Space M]
    (f : M → ℝ) (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) {a b : ℝ} (hab : a ≤ b)
    (hcompact : IsCompact (f ⁻¹' Set.Icc a b))
    (hregular : ∀ x ∈ f ⁻¹' Set.Icc a b, mfderiv I 𝓘(ℝ, ℝ) f x ≠ 0) :
    Nonempty ({x : M // f x = a} ≃ₜ {x : M // f x = b}) := by
  obtain ⟨Φ, hzero, hΦ, _, hadd, hvalue, _, _, _, _, _, _, _⟩ :=
    DifferentialGeometry.Morse.exists_regular_band_product hf hab hcompact hregular
      isOpen_univ (subset_univ _)
  exact ⟨levelSetHomeomorphOfFlow f hab Φ hΦ (fun x => by rw [hzero]; rfl) hadd hvalue⟩

theorem exists_collarHomeomorph_of_proper_submersion
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless] [IsManifold I ∞ M] [T2Space M]
    (f : M → ℝ) (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (hproper : IsProperMap f)
    {a b : ℝ} (hab : a ≤ b)
    (hsub : ∀ x, a ≤ f x → f x ≤ b → mfderiv I 𝓘(ℝ, ℝ) f x ≠ 0) :
    Nonempty ({x : M // f x = a} × Set.Icc (0 : ℝ) (b - a) ≃ₜ
      {x : M // f x ∈ Set.Icc a b}) := by
  have hcompact : IsCompact (f ⁻¹' Set.Icc a b) :=
    hproper.isCompact_preimage isCompact_Icc
  have hregular : ∀ x ∈ f ⁻¹' Set.Icc a b, mfderiv I 𝓘(ℝ, ℝ) f x ≠ 0 := by
    intro x hx
    exact hsub x hx.1 hx.2
  obtain ⟨Φ, hzero, hΦ, _, hadd, hvalue, _, e, _, _, _, _, _⟩ :=
    DifferentialGeometry.Morse.exists_regular_band_product hf hab hcompact hregular
      isOpen_univ (subset_univ _)
  let hlev := levelSetHomeomorphOfFlow f hab Φ hΦ (fun x => by rw [hzero]; rfl) hadd hvalue
  let htime : Set.Icc (0 : ℝ) (b - a) ≃ₜ Set.Icc a b :=
    { toFun := fun t => ⟨a + t.1, by
        constructor <;> linarith [t.2.1, t.2.2]⟩
      invFun := fun t => ⟨t.1 - a, by
        constructor <;> linarith [t.2.1, t.2.2]⟩
      left_inv := by
        intro t
        apply Subtype.ext
        simp
      right_inv := by
        intro t
        apply Subtype.ext
        simp
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  exact ⟨(hlev.prodCongr htime).trans e⟩

theorem exists_levelSetHomeomorph_of_proper_submersion
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless] [IsManifold I ∞ M] [T2Space M]
    (f : M → ℝ) (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (hproper : IsProperMap f)
    {a b : ℝ} (hab : a ≤ b)
    (hsub : ∀ x, a ≤ f x → f x ≤ b → mfderiv I 𝓘(ℝ, ℝ) f x ≠ 0) :
    Nonempty ({x : M // f x = a} ≃ₜ {x : M // f x = b}) := by
  have hcompact : IsCompact (f ⁻¹' Set.Icc a b) :=
    hproper.isCompact_preimage isCompact_Icc
  have hregular : ∀ x ∈ f ⁻¹' Set.Icc a b, mfderiv I 𝓘(ℝ, ℝ) f x ≠ 0 := by
    intro x hx
    exact hsub x hx.1 hx.2
  exact exists_levelSetHomeomorph_of_compact_regular f hf hab hcompact hregular

end

end DifferentialGeometry.Topology
