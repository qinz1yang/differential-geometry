import DifferentialGeometry.Geometry.Metric.Comparison.DistanceScaling
import DifferentialGeometry.Geometry.Metric.Pullback.PartialDiffeomorph.OpenSubtype

set_option autoImplicit false

noncomputable section

open Bundle MeasureTheory
open scoped Manifold ContDiff ENNReal Topology

namespace DifferentialGeometry.Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

theorem riemannianEDistOf_map_le_sqrt_mul_of_inner_le
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {H' : Type*} [TopologicalSpace H']
    {J : ModelWithCorners ℝ E' H'}
    {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]
    (g : SmoothRiemannianMetric I M) (h : SmoothRiemannianMetric J N)
    (f : N → M) (hf : ContMDiff J I ∞ f) {c : ℝ} (hc : 0 < c)
    (hcomp : ∀ (x : N) (v : TangentSpace J x),
      g.inner (f x) (mfderiv J I f x v) (mfderiv J I f x v) ≤
        c * h.inner x v v)
    (x y : N) :
    riemannianEDistOf g (f x) (f y) ≤
      ENNReal.ofReal (Real.sqrt c) * riemannianEDistOf h x y := by
  rw [edistOf_iInf (I := I) g (f x) (f y), edistOf_iInf (I := J) h x y]
  let a : ℝ≥0∞ := ENNReal.ofReal (Real.sqrt c)
  have ha0 : a ≠ 0 := ne_of_gt (ENNReal.ofReal_pos.mpr (Real.sqrt_pos.2 hc))
  have hatop : a ≠ (∞ : ℝ≥0∞) := ENNReal.ofReal_ne_top
  change (⨅ (gamma : Path (f x) (f y)) (_ : CMDiff 1 gamma),
      ∫⁻ t, ENNReal.ofReal (Real.sqrt
        (g.inner (gamma t) (mfderiv% gamma t 1) (mfderiv% gamma t 1)))) ≤
    a * (⨅ (gamma : Path x y) (_ : CMDiff 1 gamma),
      ∫⁻ t, ENNReal.ofReal (Real.sqrt
        (h.inner (gamma t) (mfderiv% gamma t 1) (mfderiv% gamma t 1))))
  rw [ENNReal.mul_iInf_of_ne ha0 hatop]
  refine le_iInf fun gamma => ?_
  rw [ENNReal.mul_iInf_of_ne ha0 hatop]
  refine le_iInf fun hgamma => ?_
  let phi : Path (f x) (f y) := gamma.map hf.continuous
  have hphi : CMDiff 1 phi :=
    (hf.of_le (by simp : (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞))).comp hgamma
  refine iInf_le_of_le phi (iInf_le_of_le hphi ?_)
  have hpoint : ∀ t,
      ENNReal.ofReal (Real.sqrt
        (g.inner (phi t) (mfderiv (𝓡∂ 1) I phi t (1 : TangentSpace (𝓡∂ 1) t))
          (mfderiv (𝓡∂ 1) I phi t (1 : TangentSpace (𝓡∂ 1) t)))) ≤
      a *
        ENNReal.ofReal (Real.sqrt
          (h.inner (gamma t)
            (mfderiv (𝓡∂ 1) J gamma t (1 : TangentSpace (𝓡∂ 1) t))
            (mfderiv (𝓡∂ 1) J gamma t (1 : TangentSpace (𝓡∂ 1) t)))) := by
    intro t
    have hf_at : MDifferentiableAt J I f (gamma t) :=
      hf.contMDiffAt.mdifferentiableAt (by simp : (∞ : WithTop ℕ∞) ≠ 0)
    have hgamma_at : MDifferentiableAt (𝓡∂ 1) J gamma t :=
      hgamma.mdifferentiableAt (by norm_num : (1 : WithTop ℕ∞) ≠ 0)
    have hchain := mfderiv_comp_apply t hf_at hgamma_at
      (1 : TangentSpace (𝓡∂ 1) t)
    change mfderiv (𝓡∂ 1) I phi t (1 : TangentSpace (𝓡∂ 1) t) =
      mfderiv J I f (gamma t)
        (mfderiv (𝓡∂ 1) J gamma t (1 : TangentSpace (𝓡∂ 1) t)) at hchain
    rw [hchain]
    change ENNReal.ofReal (Real.sqrt
      (g.inner (f (gamma t))
        (mfderiv J I f (gamma t)
          (mfderiv (𝓡∂ 1) J gamma t (1 : TangentSpace (𝓡∂ 1) t)))
        (mfderiv J I f (gamma t)
          (mfderiv (𝓡∂ 1) J gamma t (1 : TangentSpace (𝓡∂ 1) t))))) ≤
      a * ENNReal.ofReal (Real.sqrt
        (h.inner (gamma t)
          (mfderiv (𝓡∂ 1) J gamma t (1 : TangentSpace (𝓡∂ 1) t))
          (mfderiv (𝓡∂ 1) J gamma t (1 : TangentSpace (𝓡∂ 1) t))))
    rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg c)]
    apply ENNReal.ofReal_le_ofReal
    rw [← Real.sqrt_mul hc.le]
    apply Real.sqrt_le_sqrt
    exact hcomp (gamma t) (mfderiv (𝓡∂ 1) J gamma t (1 : TangentSpace (𝓡∂ 1) t))
  calc
    (∫⁻ t, ENNReal.ofReal (Real.sqrt
      (g.inner (phi t) (mfderiv (𝓡∂ 1) I phi t (1 : TangentSpace (𝓡∂ 1) t))
        (mfderiv (𝓡∂ 1) I phi t (1 : TangentSpace (𝓡∂ 1) t))))) ≤
        ∫⁻ t, ENNReal.ofReal (Real.sqrt c) *
          ENNReal.ofReal (Real.sqrt
            (h.inner (gamma t)
              (mfderiv (𝓡∂ 1) J gamma t (1 : TangentSpace (𝓡∂ 1) t))
              (mfderiv (𝓡∂ 1) J gamma t (1 : TangentSpace (𝓡∂ 1) t)))) :=
      lintegral_mono hpoint
    _ = a *
        ∫⁻ t, ENNReal.ofReal (Real.sqrt
          (h.inner (gamma t)
            (mfderiv (𝓡∂ 1) J gamma t (1 : TangentSpace (𝓡∂ 1) t))
            (mfderiv (𝓡∂ 1) J gamma t (1 : TangentSpace (𝓡∂ 1) t)))) :=
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top

theorem riemannianEDistOf_le_sqrt_mul_of_inner_le
    (g h : SmoothRiemannianMetric I M) {c : ℝ} (hc : 0 < c)
    (hcomp : ∀ (x : M) (v : TangentSpace I x), g.inner x v v ≤ c * h.inner x v v)
    (x y : M) :
    riemannianEDistOf g x y ≤ ENNReal.ofReal (Real.sqrt c) * riemannianEDistOf h x y :=
  edistOf_le_of_quad h g hc hcomp x y

end DifferentialGeometry.Geometry
