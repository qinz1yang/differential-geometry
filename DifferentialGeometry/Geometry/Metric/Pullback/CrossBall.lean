module

public import DifferentialGeometry.Geometry.Metric.Pullback.Cross
public import DifferentialGeometry.Geometry.Metric.Distance.Ball
public import DifferentialGeometry.Topology.LocalHomeomorph.LocalHomeomorphism

public section

noncomputable section

namespace DifferentialGeometry.Geometry.Metric

open _root_.Bundle _root_.Manifold MeasureTheory Set
open scoped _root_.Manifold ContDiff ENNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [IsManifold J ∞ N]

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
theorem riemannianEDistOf_le_of_pullback_inner
    (g : SmoothRiemannianMetric I M) (h : SmoothRiemannianMetric J N)
    (f : M → N) (hf : ContMDiff I J ∞ f)
    (hmetric : ∀ (x : M) (v w : TangentSpace I x),
      h.inner (f x) (mfderiv I J f x v) (mfderiv I J f x w) =
        g.inner x v w) (x y : M) :
    riemannianEDistOf (I := J) h (f x) (f y) ≤
      riemannianEDistOf (I := I) g x y := by
  rw [edistOf_iInf, edistOf_iInf]
  refine le_iInf fun gamma => le_iInf fun hgamma => ?_
  have hmap : ContMDiff (𝓡∂ 1) J 1 (gamma.map hf.continuous) := by
    change ContMDiff (𝓡∂ 1) J 1 (f ∘ gamma)
    exact (hf.of_le (by simp)).comp hgamma
  refine iInf_le_of_le (gamma.map hf.continuous) (iInf_le_of_le hmap ?_)
  apply le_of_eq
  apply lintegral_congr
  intro t
  have hderiv : mfderiv (𝓡∂ 1) J (gamma.map hf.continuous) t 1 =
      mfderiv I J f (gamma t) (mfderiv (𝓡∂ 1) I gamma t 1) := by
    change mfderiv (𝓡∂ 1) J (f ∘ gamma) t 1 = _
    exact mfderiv_comp_apply t (hf.mdifferentiable (by simp) (gamma t))
      (hgamma.mdifferentiable one_ne_zero t) 1
  change ENNReal.ofReal (Real.sqrt (h.inner (f (gamma t))
    (mfderiv (𝓡∂ 1) J (gamma.map hf.continuous) t 1)
    (mfderiv (𝓡∂ 1) J (gamma.map hf.continuous) t 1))) = _
  rw [hderiv, hmetric]

variable [FiniteDimensional ℝ E] [T2Space M]

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
theorem riemannianEDistOf_pullbackMetricCross
    (g : SmoothRiemannianMetric J N) (Phi : M ≃ₘ⟮I, J⟯ N) (x y : M) :
    riemannianEDistOf (I := I) (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross g Phi) x y =
      riemannianEDistOf (I := J) g (Phi x) (Phi y) := by
  have hsymm : ∀ (z : N) (v w : TangentSpace J z),
      (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross g Phi).inner (Phi.symm z)
        (mfderiv J I (Phi.symm : N → M) z v)
        (mfderiv J I (Phi.symm : N → M) z w) = g.inner z v w := by
    intro z v w
    have hd :=
      (Phi.toOpenPartialHomeomorph_mdifferentiable (by simp)).comp_symm_deriv
        (x := z) (by trivial)
    have hdv := congrArg (fun L => L v) hd
    have hdw := congrArg (fun L => L w) hd
    change mfderiv I J (Phi : M → N) (Phi.symm z)
      (mfderiv J I (Phi.symm : N → M) z v) = v at hdv
    change mfderiv I J (Phi : M → N) (Phi.symm z)
      (mfderiv J I (Phi.symm : N → M) z w) = w at hdw
    rw [DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross_inner, hdv, hdw]
    exact congrArg (fun q => (g.inner q : F →L[ℝ] F →L[ℝ] ℝ) v w)
      (Phi.apply_symm_apply z)
  apply le_antisymm
  · simpa only [Phi.symm_apply_apply] using
      riemannianEDistOf_le_of_pullback_inner g
        (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross g Phi) Phi.symm Phi.symm.contMDiff
        hsymm (Phi x) (Phi y)
  · apply riemannianEDistOf_le_of_pullback_inner
      (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross g Phi) g Phi Phi.contMDiff _ x y
    intro z v w
    exact (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross_inner g Phi z v w).symm

theorem preimage_riemannianBallOf_pullbackMetricCross
    (g : SmoothRiemannianMetric J N) (Phi : M ≃ₘ⟮I, J⟯ N)
    (x : M) (r : ℝ) :
    (Phi : M → N) ⁻¹' riemannianBallOf (I := J) g (Phi x) r =
      riemannianBallOf (I := I) (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross g Phi) x r := by
  ext y
  change (riemannianEDistOf (I := J) g (Phi x) (Phi y) < ENNReal.ofReal r) ↔
    (riemannianEDistOf (I := I) (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross g Phi) x y <
      ENNReal.ofReal r)
  rw [riemannianEDistOf_pullbackMetricCross]

theorem image_riemannianBallOf_pullbackMetricCross
    (g : SmoothRiemannianMetric J N) (Phi : M ≃ₘ⟮I, J⟯ N)
    (x : M) (r : ℝ) :
    (Phi : M → N) ''
        riemannianBallOf (I := I) (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross g Phi) x r =
      riemannianBallOf (I := J) g (Phi x) r := by
  ext y
  constructor
  · rintro ⟨z, hz, rfl⟩
    change riemannianEDistOf (I := J) g (Phi x) (Phi z) < ENNReal.ofReal r
    rw [← riemannianEDistOf_pullbackMetricCross]
    exact hz
  · intro hy
    refine ⟨Phi.symm y, ?_, Phi.apply_symm_apply y⟩
    change riemannianEDistOf (I := I) (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross g Phi)
      x (Phi.symm y) < ENNReal.ofReal r
    rw [riemannianEDistOf_pullbackMetricCross, Phi.apply_symm_apply]
    exact hy

end DifferentialGeometry.Geometry.Metric

end
