module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.DerivativeTest
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import DifferentialGeometry.Analysis.Integration.Measure.Parametric.FiniteIntegral
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import DifferentialGeometry.Geometry.Bundle.PartialMfderiv.Basic

public section

noncomputable section

open Set Filter MeasureTheory
open scoped Topology ContDiff Manifold

namespace DifferentialGeometry.Analysis.Integration.Measure.Parametric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M]

omit [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M] in
private theorem iteratedDeriv_fst_jointSmooth
    {F : ℝ → M → ℝ} {U : Set ℝ} (hU : IsOpen U)
    (hF : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun q : ℝ × M => F q.1 q.2) (U ×ˢ Set.univ))
    (r : ℕ) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun q : ℝ × M => iteratedDeriv r (fun s : ℝ => F s q.2) q.1)
      (U ×ˢ Set.univ) := by
  classical
  induction r with
  | zero =>
      intro p hp
      have hAt : ContMDiffAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
          (fun q : ℝ × M => F q.1 q.2) p :=
        (hF p hp).contMDiffAt ((hU.prod isOpen_univ).mem_nhds hp)
      have hAt0 : ContMDiffAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
          (fun q : ℝ × M => iteratedDeriv 0 (fun s : ℝ => F s q.2) q.1) p := by
        simpa [iteratedDeriv_zero] using hAt
      exact (ContMDiffAt.contMDiffWithinAt hAt0).mono (by intro q hq; exact Set.mem_univ q)
  | succ r ih =>
      intro p hp
      have hAt : ContMDiffAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
          (fun q : ℝ × M => iteratedDeriv r (fun s : ℝ => F s q.2) q.1) p :=
        (ih p hp).contMDiffAt ((hU.prod isOpen_univ).mem_nhds hp)
      have hder : ContMDiffAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
          (fun q : ℝ × M => deriv (fun t : ℝ =>
            iteratedDeriv r (fun s : ℝ => F s q.2) t) q.1) p :=
        timeDeriv_smoothAt (F := fun q : ℝ × M =>
          iteratedDeriv r (fun s : ℝ => F s q.2) q.1) (p0 := p) hAt
          (by simp : (∞ : WithTop ℕ∞) + 1 ≤ (∞ : WithTop ℕ∞))
      have hcongr : (fun q : ℝ × M => deriv (fun t : ℝ =>
            iteratedDeriv r (fun s : ℝ => F s q.2) t) q.1) =
          (fun q : ℝ × M => iteratedDeriv (r + 1) (fun s : ℝ => F s q.2) q.1) := by
        funext q
        rw [iteratedDeriv_succ]
      have hder' : ContMDiffAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
          (fun q : ℝ × M => iteratedDeriv (r + 1) (fun s : ℝ => F s q.2) q.1) p := by
        rw [← hcongr]
        exact hder
      exact (ContMDiffAt.contMDiffWithinAt hder').mono (by intro q hq; exact Set.mem_univ q)

omit [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M] in
private theorem iteratedDeriv_fst_slice_hasDerivAt
    {F : ℝ → M → ℝ} {U : Set ℝ} (hU : IsOpen U)
    (hF : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun q : ℝ × M => F q.1 q.2) (U ×ˢ Set.univ))
    (r : ℕ) (x : M) {t : ℝ} (ht : t ∈ U) :
    HasDerivAt (fun s : ℝ => iteratedDeriv r (fun u : ℝ => F u x) s)
      (iteratedDeriv (r + 1) (fun u : ℝ => F u x) t) t := by
  have hjoint := iteratedDeriv_fst_jointSmooth (I := I) (M := M) hU hF r
  have hAt : ContMDiffAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun q : ℝ × M => iteratedDeriv r (fun s : ℝ => F s q.2) q.1) (t, x) :=
    (hjoint (t, x) ⟨ht, Set.mem_univ x⟩).contMDiffAt
      ((hU.prod isOpen_univ).mem_nhds ⟨ht, Set.mem_univ x⟩)
  have harg : ContMDiffAt 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod I) ∞ (fun v : ℝ => (v, x)) t :=
    contMDiffAt_id.prodMk contMDiffAt_const
  have hcomp := hAt.comp (x := t) harg
  have hcd : ContDiffAt ℝ ∞ (fun v : ℝ => iteratedDeriv r (fun s : ℝ => F s x) v) t := by
    rw [show (fun v : ℝ => iteratedDeriv r (fun s : ℝ => F s x) v) =
      (fun q : ℝ × M => iteratedDeriv r (fun s : ℝ => F s q.2) q.1) ∘
        (fun v : ℝ => (v, x)) by rfl]
    exact contMDiffAt_iff_contDiffAt.mp hcomp
  have hd := (hcd.differentiableAt (by norm_num : (∞ : WithTop ℕ∞) ≠ 0)).hasDerivAt
  simpa [iteratedDeriv_succ] using hd

theorem hasDerivAt_integral_iteratedDeriv_fst
    (μ : Measure M) [hμ : IsFiniteMeasure μ] [hM : SecondCountableTopology M]
    {F : ℝ → M → ℝ} {U : Set ℝ} (hU : IsOpen U)
    (hF : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun q : ℝ × M => F q.1 q.2) (U ×ˢ Set.univ))
    {φ : M → ℝ} (hφ : Continuous φ) {t : ℝ} (ht : t ∈ U) (r : ℕ) :
    HasDerivAt (fun s : ℝ => ∫ x, φ x * iteratedDeriv r (fun u : ℝ => F u x) s ∂μ)
      (∫ x, φ x * iteratedDeriv (r + 1) (fun u : ℝ => F u x) t ∂μ) t := by
  classical
  let Fv : ℝ → M → ℝ := fun v x => φ x *
    iteratedDeriv r (fun u : ℝ => F u x) v
  let F' : ℝ → M → (ℝ →L[ℝ] ℝ) := fun v x =>
    ContinuousLinearMap.toSpanSingleton ℝ
      (φ x * iteratedDeriv (r + 1) (fun u : ℝ => F u x) v)
  have hjointr : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun q : ℝ × M => iteratedDeriv r (fun s : ℝ => F s q.2) q.1)
      (U ×ˢ Set.univ) :=
    iteratedDeriv_fst_jointSmooth (I := I) (M := M) hU hF r
  have hjointr1 : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun q : ℝ × M => iteratedDeriv (r + 1) (fun s : ℝ => F s q.2) q.1)
      (U ×ˢ Set.univ) :=
    iteratedDeriv_fst_jointSmooth (I := I) (M := M) hU hF (r + 1)
  have hφcont : Continuous (fun p : ℝ × M => φ p.2) :=
    hφ.comp continuous_snd
  have hFcont : ContinuousOn (fun p : ℝ × M => Fv p.1 p.2) (U ×ˢ Set.univ) := by
    rw [show (fun p : ℝ × M => Fv p.1 p.2) =
      (fun p => φ p.2) *
        (fun q => iteratedDeriv r (fun s : ℝ => F s q.2) q.1) by rfl]
    exact (hφcont.continuousOn.mono (by intro p hp; exact Set.mem_univ p)).mul
      hjointr.continuousOn
  have hF'cont : ContinuousOn (fun p : ℝ × M => F' p.1 p.2) (U ×ˢ Set.univ) := by
    have hts : ContinuousOn (fun p : ℝ × M =>
        ContinuousLinearMap.toSpanSingleton ℝ
          (φ p.2 * iteratedDeriv (r + 1) (fun u : ℝ => F u p.2) p.1))
        (U ×ˢ Set.univ) :=
      (ContinuousLinearMap.toSpanSingletonCLE (𝕜 := ℝ) (E := ℝ)).continuous.comp_continuousOn
        ((hφcont.continuousOn.mono (by intro p hp; exact Set.mem_univ p)).mul
          hjointr1.continuousOn)
    exact hts
  have hdiff : ∀ u : ℝ, u ∈ U → ∀ x : M,
      HasFDerivAt (fun v : ℝ => Fv v x) (F' u x) u := by
    intro u hu x
    have hder := iteratedDeriv_fst_slice_hasDerivAt (I := I) (M := M) hU hF r x (t := u) hu
    have hderφ : HasDerivAt
        (fun v : ℝ => φ x * iteratedDeriv r (fun s : ℝ => F s x) v)
        (φ x * iteratedDeriv (r + 1) (fun s : ℝ => F s x) u) u :=
      hder.const_mul (φ x)
    exact hderφ.hasFDerivAt
  have hmain := hasFDerivAt_integral_compactOn
    (μ := μ) (V := ℝ) (W := ℝ) (U := U) hU Fv F' hFcont hF'cont hdiff t ht
  have hL : (fderiv ℝ (fun s : ℝ => ∫ x, Fv s x ∂μ) t) 1 =
      deriv (fun s : ℝ => ∫ x, Fv s x ∂μ) t :=
    fderiv_apply_one_eq_deriv
  have hR : (∫ x, F' t x ∂μ) 1 =
      ∫ x, F' t x 1 ∂μ := by
    have hcont : Continuous (fun x : M => F' t x) := by
      rw [← continuousOn_univ]
      exact hF'cont.comp
        ((continuous_const : Continuous (fun _ : M => t)).continuousOn.prodMk continuousOn_id)
        (by intro x hx; exact ⟨ht, Set.mem_univ x⟩)
    have hint : Integrable (fun x : M => F' t x) μ :=
      hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    exact ContinuousLinearMap.integral_apply (μ := μ) hint (1 : ℝ)
  have hderiv : HasDerivAt (fun s : ℝ => ∫ x, Fv s x ∂μ)
      (∫ x, F' t x 1 ∂μ) t := by
    rw [hasDerivAt_iff_hasFDerivAt]
    have hconv : (ContinuousLinearMap.toSpanSingleton ℝ
          ((∫ x, F' t x ∂μ) 1)) =
        (∫ x, F' t x ∂μ) := by
      apply ContinuousLinearMap.ext_ring
      simp [ContinuousLinearMap.toSpanSingleton]
    have hconv' : (ContinuousLinearMap.toSpanSingleton ℝ
          (∫ x, F' t x 1 ∂μ)) =
        (∫ x, F' t x ∂μ) := by
      rw [← hR]
      exact hconv
    simpa [hconv'] using hmain
  simpa [Fv, F', ContinuousLinearMap.toSpanSingleton] using hderiv

end DifferentialGeometry.Analysis.Integration.Measure.Parametric

end
