module

public import DifferentialGeometry.Analysis.ODE.Flow.Complete
public import DifferentialGeometry.Topology.Morse.RegularLevel.Flow
public import DifferentialGeometry.Topology.Morse.RegularLevel.VectorField

@[expose] public section

open Set Manifold
open scoped ContDiff
open DifferentialGeometry.Analysis.ODE

namespace DifferentialGeometry.Topology.Morse

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

omit [SigmaCompactSpace M] in
theorem curveAtDiffeomorph_image_level
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) {a b : ℝ} (hab : a ≤ b)
    (V : (x : M) → TangentSpace I x)
    (hV : ContMDiff I I.tangent ∞ (fun x => (⟨x, V x⟩ : TangentBundle I M)))
    (hsupp : IsCompact (tsupport V))
    (hdf : ∀ x ∈ f ⁻¹' Icc a b,
      (NormedSpace.fromTangentSpace (f x)) (mfderiv I 𝓘(ℝ, ℝ) f x (V x)) = -1)
    (hrate : ∀ x, -1 ≤ (NormedSpace.fromTangentSpace (f x)) (mfderiv I 𝓘(ℝ, ℝ) f x (V x)) ∧
      (NormedSpace.fromTangentSpace (f x)) (mfderiv I 𝓘(ℝ, ℝ) f x (V x)) ≤ 0) :
    let hc := exists_globalIntegralCurve_of_compactSupport V hV hsupp
    curveAtDiffeomorph V hV hc (a - b) '' (f ⁻¹' {a}) = f ⁻¹' {b} := by
  let hc := exists_globalIntegralCurve_of_compactSupport V hV hsupp
  let φ : ℝ → M → M := fun t x => curveAt V hc x t
  have hzero : ∀ x : M, φ 0 x = x := by
    intro x
    exact curveAt_zero V hc x
  have hv1 : CMDiff 1 (fun x : M => (⟨x, V x⟩ : TangentBundle I M)) :=
    hV.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ (↑(⊤ : ℕ∞) : WithTop ℕ∞))
  have hadd : ∀ s t : ℝ, ∀ x : M, φ (s + t) x = φ t (φ s x) := by
    intro s t x
    exact curveAt_add V hv1 hc x s t
  have hstrip : ∀ x : M, f x ≤ b → ∀ t : ℝ, 0 ≤ t → a ≤ f x - t →
      f (φ t x) = f x - t := by
    intro x hxb t ht ha
    have hstay : ∀ s ∈ Set.Icc (0 : ℝ) t, φ s x ∈ f ⁻¹' Set.Icc a b := by
      intro s hs
      have hrb := f_rate_bounds_of_integralCurve f hf V hrate
        (curveAt_integralCurve V hc x) hs.1
      constructor
      · have hle : f x - s ≤ f (φ s x) := by
          simpa [φ, curveAt_zero V hc x] using hrb.1
        linarith [ha, hs.2, hle]
      · have hle : f (φ s x) ≤ f x := by
          simpa [φ, curveAt_zero V hc x] using hrb.2
        linarith
    have heq := f_eq_sub_of_integralCurve_on_strip f hf V hdf
      (curveAt_integralCurve V hc x) ht hstay
    simpa [φ, curveAt_zero V hc x] using heq
  have hback : ∀ x : M, f x ≤ b → ∀ t : ℝ, 0 ≤ t → a ≤ f x → f x + t ≤ b →
      f (φ (-t) x) = f x + t := by
    intro x hxb t ht ha hb
    have hstay : ∀ s ∈ Set.Icc (0 : ℝ) t, φ (-s) x ∈ f ⁻¹' Set.Icc a b := by
      intro s hs
      have hrb := f_rate_bounds_of_integralCurve_back f hf V hrate
        (curveAt_integralCurve V hc x) hs.1
      constructor
      · have hle : f x ≤ f (φ (-s) x) := by
          simpa [φ, curveAt_zero V hc x] using hrb.1
        linarith
      · have hle : f (φ (-s) x) ≤ f x + s := by
          simpa [φ, curveAt_zero V hc x] using hrb.2
        linarith [hb, hs.2]
    have heq := f_add_of_integralCurve_back f hf V hdf
      (curveAt_integralCurve V hc x) ht hstay
    simpa [φ, curveAt_zero V hc x] using heq
  have hgen := DifferentialGeometry.Analysis.flow_image_level_eq_of_rate
    (φ := φ) hzero hadd hab (D := Set.univ)
    (by intro t x _; trivial)
    (by
      intro x _ hxb t ht ha
      exact hstrip x hxb t ht ha)
    (by
      intro x _ hxb t ht ha hb
      exact hback x hxb t ht ha hb)
  change (fun x : M => curveAt V hc x (a - b)) '' (f ⁻¹' {a}) = f ⁻¹' {b}
  simpa [Set.univ_inter] using hgen

theorem exists_diffeomorph_family_level_transport
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) {a b : ℝ}
    (hcompact : IsCompact (f ⁻¹' Icc a b))
    (hregular : ∀ x ∈ f ⁻¹' Icc a b, ¬ IsCriticalPointAt I f x) :
    ∃ Φ : ℝ → M ≃ₘ⟮I, I⟯ M,
      ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun p : ℝ × M => Φ p.1 p.2) ∧
      ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun p : ℝ × M => (Φ p.1).symm p.2) ∧
      Φ a = Diffeomorph.refl I M ∞ ∧
      ∀ t ∈ Icc a b, (Φ t '' (f ⁻¹' {a}) = f ⁻¹' {t}) ∧
        (Φ t '' sublevel f a = sublevel f t) := by
  obtain ⟨V, hV, hsupp, hdf, hrate⟩ :=
    exists_unitSpeedVectorField_on_strip I f hf a b hcompact hregular
  let hc := exists_globalIntegralCurve_of_compactSupport V hV hsupp
  let Φ : ℝ → M ≃ₘ⟮I, I⟯ M := fun t => curveAtDiffeomorph V hV hc (a - t)
  have hflow := contMDiff_curveAt V hV hc
  refine ⟨Φ, ?_, ?_, ?_, ?_⟩
  · exact hflow.comp ((contMDiff_const.sub contMDiff_fst).prodMk contMDiff_snd)
  · exact hflow.comp ((contMDiff_const.sub contMDiff_fst).neg.prodMk contMDiff_snd)
  · change curveAtDiffeomorph V hV hc (a - a) = _
    rw [sub_self, curveAtDiffeomorph_zero]
  · intro t ht
    have hdf' : ∀ x ∈ f ⁻¹' Icc a t,
        (NormedSpace.fromTangentSpace (f x)) (mfderiv I 𝓘(ℝ, ℝ) f x (V x)) = -1 :=
      fun x hx => hdf x ⟨hx.1, hx.2.trans ht.2⟩
    refine ⟨?_, ?_⟩
    · exact curveAtDiffeomorph_image_level hf ht.1 V hV hsupp hdf' hrate
    · exact sublevel_transport_of_stripUnitSpeedVectorField f hf ht.1 V
        (hV.of_le (by norm_num)) hdf' hrate hc

end DifferentialGeometry.Topology.Morse
