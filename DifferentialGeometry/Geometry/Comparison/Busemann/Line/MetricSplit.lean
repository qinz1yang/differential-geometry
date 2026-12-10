module

public import DifferentialGeometry.Geometry.Comparison.Busemann.Eikonal
public import DifferentialGeometry.Geometry.Comparison.Busemann.Line.Harmonic
public import DifferentialGeometry.Geometry.Curvature.Bochner.Scalar.Rigidity
public import DifferentialGeometry.Geometry.Exponential.Intrinsic.Geodesic.ParallelField
public import DifferentialGeometry.Geometry.Geodesic.Minimizing.Line.Speed
public import DifferentialGeometry.Geometry.Metric.ParallelFlow
public import DifferentialGeometry.Topology.Morse.CriticalPoint
public import DifferentialGeometry.Topology.Morse.RegularLevel.Sublevel
public import DifferentialGeometry.Geometry.Metric.Construction.CompactPerturbationCompleteness

@[expose] public section

section

set_option autoImplicit false

noncomputable section

open Bundle Filter Manifold
open scoped ContDiff Manifold Topology

namespace DifferentialGeometry.Geometry.Geodesic.Minimizing.Line.IsMinimizingLine

open Geometry.Connection Geometry.Curvature Geometry.Operator DifferentialGeometry.Geometry.Comparison.BonnetMyers

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
theorem covariantDerivative_gradFun_busemann_eq_zero
    [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    {g : SmoothRiemannianMetric I M} {γ : ℝ → M}
    (hγ : IsMinimizingLine (I := I) g γ)
    (hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) (M := M) g)
    (hd : 2 < Module.finrank ℝ E)
    (hRic : RicciBoundedBelow (I := I) g 0) (x : M) :
    (leviCivitaConnection (I := I) g).toFun
      (fun y : M ↦ gradFun (I := I) g (Comparison.Busemann.busemann (I := I) γ) y) x = 0 := by
  have hb := hγ.busemann_contMDiff (I := I) hEnorm hd hRic
  apply covariantDerivative_gradFun_eq_zero_of_harmonic_of_locally_constant_norm g hb x
    (c := 1)
  · apply Filter.Eventually.of_forall
    intro y
    simpa only [normGradSqFun_def, gradient_eq_gradFun] using
      Comparison.Busemann.normGradSqFun_busemann_eq_one (I := I) g hEnorm hγ.positive_ray y
        (hb.contMDiffAt.mdifferentiableAt (by simp))
  · exact Filter.Eventually.of_forall (hγ.busemann_laplacian_eq_zero hEnorm hd hRic)
  · simpa only [zero_mul] using hRic x (gradFun g (Comparison.Busemann.busemann (I := I) γ) x)

end DifferentialGeometry.Geometry.Geodesic.Minimizing.Line.IsMinimizingLine

end
end

section

set_option autoImplicit false

noncomputable section

open Bundle Manifold
open scoped Manifold Topology

namespace DifferentialGeometry

open Analysis.ODE
open Geometry.Connection
open Geometry.Operator
open DifferentialGeometry.Geometry.Comparison.Busemann
open DifferentialGeometry.Geometry.Comparison.BonnetMyers (RicciBoundedBelow)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ((⊤ : ℕ∞) : WithTop ℕ∞) M] [T2Space M]
  [SigmaCompactSpace M] [ConnectedSpace M]
variable [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

section

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace

private def smoothGradient
    (g : SmoothRiemannianMetric I M) {b : M → ℝ}
    (hb : ContMDiff I 𝓘(ℝ, ℝ) ((⊤ : ℕ∞) : WithTop ℕ∞) b) :
    ContMDiffSection I E ((⊤ : ℕ∞) : WithTop ℕ∞)
      (TangentSpace I : M → Type _) :=
  ⟨fun x : M ↦ gradFun (I := I) g b x,
    gradFun_contMDiff_total (I := I) g hb⟩

theorem exists_isMIntegralCurve_gradFun_busemann
    [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) (M := M) g)
    {γ : ℝ → M} (hγ : DifferentialGeometry.Geometry.Geodesic.Minimizing.Line.IsMinimizingLine (I := I) g γ)
    (hd : 2 < Module.finrank ℝ E)
    (hRic : RicciBoundedBelow (I := I) g 0) :
    ∀ x : M, ∃ c : ℝ → M, c 0 = x ∧
      IsMIntegralCurve c
        (fun y : M ↦ gradFun (I := I) g (busemann (I := I) γ) y) := by
  let _ : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    hEnorm.isContinuousRiemannianBundle
  classical
  let _ : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  let b : M → ℝ := busemann (I := I) γ
  have hb : ContMDiff I 𝓘(ℝ, ℝ) ((⊤ : ℕ∞) : WithTop ℕ∞) b := by
    simpa only [b] using hγ.busemann_contMDiff (I := I) hEnorm hd hRic
  let X : ContMDiffSection I E ((⊤ : ℕ∞) : WithTop ℕ∞)
      (TangentSpace I : M → Type _) := smoothGradient (I := I) g hb
  have hX : ∀ y : M,
      (leviCivitaConnection (I := I) g).toFun (fun z : M ↦ X z) y = 0 := by
    intro y
    simpa only [X, smoothGradient, ContMDiffSection.coeFn_mk, b] using
      hγ.covariantDerivative_gradFun_busemann_eq_zero (I := I) hEnorm hd hRic y
  intro x
  refine ⟨DifferentialGeometry.Geometry.Exponential.Intrinsic.Geodesic.intrinsicGeodesic
      (I := I) g hEnorm x (X x), ?_, ?_⟩
  · exact DifferentialGeometry.Geometry.Exponential.Intrinsic.Geodesic.intrinsicGeodesic_zero
      (I := I) g hEnorm x (X x)
  · simpa only [X, smoothGradient, ContMDiffSection.coeFn_mk, b] using
      DifferentialGeometry.Geometry.Exponential.Intrinsic.Geodesic.isMIntegralCurve_intrinsicGeodesic_of_parallel
        (I := I) g hEnorm X hX x

noncomputable def busemannFlow
    [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) (M := M) g)
    {γ : ℝ → M} (hγ : DifferentialGeometry.Geometry.Geodesic.Minimizing.Line.IsMinimizingLine (I := I) g γ)
    (hd : 2 < Module.finrank ℝ E)
    (hRic : RicciBoundedBelow (I := I) g 0) (t : ℝ) (x : M) : M :=
  curveAt
    (fun y : M ↦ gradFun (I := I) g (busemann (I := I) γ) y)
    (exists_isMIntegralCurve_gradFun_busemann (I := I) g hEnorm hγ hd hRic) x t

@[simp] theorem busemannFlow_zero
    [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) (M := M) g)
    {γ : ℝ → M} (hγ : DifferentialGeometry.Geometry.Geodesic.Minimizing.Line.IsMinimizingLine (I := I) g γ)
    (hd : 2 < Module.finrank ℝ E)
    (hRic : RicciBoundedBelow (I := I) g 0) (x : M) :
    busemannFlow (I := I) g hEnorm hγ hd hRic 0 x = x := by
  simpa only [busemannFlow] using
    curveAt_zero
      (fun y : M ↦ gradFun (I := I) g (busemann (I := I) γ) y)
      (exists_isMIntegralCurve_gradFun_busemann (I := I) g hEnorm hγ hd hRic) x

theorem isMIntegralCurve_busemannFlow
    [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) (M := M) g)
    {γ : ℝ → M} (hγ : DifferentialGeometry.Geometry.Geodesic.Minimizing.Line.IsMinimizingLine (I := I) g γ)
    (hd : 2 < Module.finrank ℝ E)
    (hRic : RicciBoundedBelow (I := I) g 0) (x : M) :
    IsMIntegralCurve
      (fun t : ℝ ↦ busemannFlow (I := I) g hEnorm hγ hd hRic t x)
      (fun y : M ↦ gradFun (I := I) g (busemann (I := I) γ) y) := by
  simpa only [busemannFlow] using
    curveAt_integralCurve
      (fun y : M ↦ gradFun (I := I) g (busemann (I := I) γ) y)
      (exists_isMIntegralCurve_gradFun_busemann (I := I) g hEnorm hγ hd hRic) x

theorem busemannFlow_add
    [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) (M := M) g)
    {γ : ℝ → M} (hγ : DifferentialGeometry.Geometry.Geodesic.Minimizing.Line.IsMinimizingLine (I := I) g γ)
    (hd : 2 < Module.finrank ℝ E)
    (hRic : RicciBoundedBelow (I := I) g 0)
    (x : M) (s t : ℝ) :
    busemannFlow (I := I) g hEnorm hγ hd hRic (s + t) x =
      busemannFlow (I := I) g hEnorm hγ hd hRic t
        (busemannFlow (I := I) g hEnorm hγ hd hRic s x) := by
  let _ : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    hEnorm.isContinuousRiemannianBundle
  have hb := hγ.busemann_contMDiff (I := I) hEnorm hd hRic
  have hv : ContMDiff I (I.prod 𝓘(ℝ, E)) (1 : WithTop ℕ∞)
      (fun y : M ↦
        (⟨y, gradFun (I := I) g (busemann (I := I) γ) y⟩ :
          TangentBundle I M)) :=
    (gradFun_contMDiff_total (I := I) g hb).of_le (by simp)
  simpa only [busemannFlow] using
    curveAt_add
      (fun y : M ↦ gradFun (I := I) g (busemann (I := I) γ) y)
      hv (exists_isMIntegralCurve_gradFun_busemann (I := I) g hEnorm hγ hd hRic) x s t

theorem contMDiff_busemannFlow
    [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) (M := M) g)
    {γ : ℝ → M} (hγ : DifferentialGeometry.Geometry.Geodesic.Minimizing.Line.IsMinimizingLine (I := I) g γ)
    (hd : 2 < Module.finrank ℝ E)
    (hRic : RicciBoundedBelow (I := I) g 0) :
    ContMDiff (𝓘(ℝ, ℝ).prod I) I ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun p : ℝ × M ↦
        busemannFlow (I := I) g hEnorm hγ hd hRic p.1 p.2) := by
  let _ : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    hEnorm.isContinuousRiemannianBundle
  have hb := hγ.busemann_contMDiff (I := I) hEnorm hd hRic
  have hv : ContMDiff I (I.prod 𝓘(ℝ, E))
      ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun y : M ↦
        (⟨y, gradFun (I := I) g (busemann (I := I) γ) y⟩ :
          TangentBundle I M)) :=
    gradFun_contMDiff_total (I := I) g hb
  simpa only [busemannFlow] using
    contMDiff_curveAt
      (fun y : M ↦ gradFun (I := I) g (busemann (I := I) γ) y)
      hv (exists_isMIntegralCurve_gradFun_busemann (I := I) g hEnorm hγ hd hRic)

theorem inner_mfderiv_busemannFlow
    [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) (M := M) g)
    {γ : ℝ → M} (hγ : DifferentialGeometry.Geometry.Geodesic.Minimizing.Line.IsMinimizingLine (I := I) g γ)
    (hd : 2 < Module.finrank ℝ E)
    (hRic : RicciBoundedBelow (I := I) g 0)
    (x : M) (v w : TangentSpace I x) (t : ℝ) :
    g.inner (busemannFlow (I := I) g hEnorm hγ hd hRic t x)
        (mfderiv I I
          (fun y ↦ busemannFlow (I := I) g hEnorm hγ hd hRic t y) x v)
        (mfderiv I I
          (fun y ↦ busemannFlow (I := I) g hEnorm hγ hd hRic t y) x w) =
      g.inner x v w := by
  let _ : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    hEnorm.isContinuousRiemannianBundle
  classical
  let b : M → ℝ := busemann (I := I) γ
  have hb : ContMDiff I 𝓘(ℝ, ℝ) ((⊤ : ℕ∞) : WithTop ℕ∞) b := by
    simpa only [b] using hγ.busemann_contMDiff (I := I) hEnorm hd hRic
  let X : ContMDiffSection I E ((⊤ : ℕ∞) : WithTop ℕ∞)
      (TangentSpace I : M → Type _) := smoothGradient (I := I) g hb
  have hcomplete : ∀ y : M, ∃ c : ℝ → M, c 0 = y ∧
      IsMIntegralCurve c (fun z : M ↦ X z) := by
    simpa only [X, smoothGradient, ContMDiffSection.coeFn_mk, b] using
      exists_isMIntegralCurve_gradFun_busemann (I := I) g hEnorm hγ hd hRic
  have hpar : ∀ y : M,
      (leviCivitaConnection (I := I) g).toFun (fun z : M ↦ X z) y = 0 := by
    intro y
    simpa only [X, smoothGradient, ContMDiffSection.coeFn_mk, b] using
      hγ.covariantDerivative_gradFun_busemann_eq_zero (I := I) hEnorm hd hRic y
  simpa only [busemannFlow, X, smoothGradient, ContMDiffSection.coeFn_mk, b] using!
    DifferentialGeometry.Geometry.Metric.inner_mfderiv_curveAt_eq_of_parallel (I := I) g X hcomplete hpar x v w t

theorem busemann_busemannFlow
    [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) (M := M) g)
    {γ : ℝ → M} (hγ : DifferentialGeometry.Geometry.Geodesic.Minimizing.Line.IsMinimizingLine (I := I) g γ)
    (hd : 2 < Module.finrank ℝ E)
    (hRic : RicciBoundedBelow (I := I) g 0) (t : ℝ) (x : M) :
    busemann (I := I) γ
        (busemannFlow (I := I) g hEnorm hγ hd hRic t x) =
      busemann (I := I) γ x + t := by
  let _ : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    hEnorm.isContinuousRiemannianBundle
  classical
  let _ : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  let b : M → ℝ := busemann (I := I) γ
  have hb : ContMDiff I 𝓘(ℝ, ℝ) ((⊤ : ℕ∞) : WithTop ℕ∞) b := by
    simpa only [b] using hγ.busemann_contMDiff (I := I) hEnorm hd hRic
  have hunit (y : M) :
      g.inner y (gradFun (I := I) g b y) (gradFun (I := I) g b y) = 1 := by
    simpa only [b, normGradSqFun, gradient_eq_gradFun] using
      normGradSqFun_busemann_eq_one (I := I) g hEnorm hγ.positive_ray y
        (hb.contMDiffAt.mdifferentiableAt (by simp))
  have hdf : ∀ y : M,
      (NormedSpace.fromTangentSpace ((-b) y))
        ((mfderiv I 𝓘(ℝ, ℝ) (-b) y) (gradFun (I := I) g b y)) = -1 := by
    intro y
    rw [mfderiv_neg]
    change -((mfderiv I 𝓘(ℝ, ℝ) b y)
      (gradFun (I := I) g b y)) = -1
    rw [← inner_gradFun (I := I) g b y]
    exact congrArg (fun z : ℝ ↦ -z) (hunit y)
  have hcurve : IsMIntegralCurve
      (fun s : ℝ ↦ busemannFlow (I := I) g hEnorm hγ hd hRic s x)
      (fun y : M ↦ gradFun (I := I) g b y) := by
    simpa only [b] using
      isMIntegralCurve_busemannFlow (I := I) g hEnorm hγ hd hRic x
  have htranslate := f_eq_sub_of_integralCurve (I := I)
    (-b) hb.neg (fun y : M ↦ gradFun (I := I) g b y) hdf hcurve t
  rw [busemannFlow_zero (I := I) g hEnorm hγ hd hRic x] at htranslate
  change -b (busemannFlow (I := I) g hEnorm hγ hd hRic t x) =
    -b x - t at htranslate
  change b (busemannFlow (I := I) g hEnorm hγ hd hRic t x) = b x + t
  linarith

theorem busemannFlow_neg_apply_line
    [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) (M := M) g)
    {γ : ℝ → M} (hγ : DifferentialGeometry.Geometry.Geodesic.Minimizing.Line.IsMinimizingLine (I := I) g γ)
    (hd : 2 < Module.finrank ℝ E)
    (hRic : RicciBoundedBelow (I := I) g 0) (t : ℝ) :
    busemannFlow (I := I) g hEnorm hγ hd hRic (-t) (γ 0) = γ t := by
  let _ : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    hEnorm.isContinuousRiemannianBundle
  classical
  let _ : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  let b : M → ℝ := busemann (I := I) γ
  let X : (y : M) → TangentSpace I y := fun y ↦
    gradFun (I := I) g b y
  have hb : ContMDiff I 𝓘(ℝ, ℝ) ((⊤ : ℕ∞) : WithTop ℕ∞) b := by
    simpa only [b] using hγ.busemann_contMDiff (I := I) hEnorm hd hRic
  have hγ_smooth : ContMDiff 𝓘(ℝ, ℝ) I
      ((⊤ : ℕ∞) : WithTop ℕ∞) γ := hγ.contMDiff
  have hbline (s : ℝ) : b (γ s) = -s := hγ.busemann_apply_line s
  have hgrad_unit (s : ℝ) :
      g.inner (γ s) (X (γ s)) (X (γ s)) = 1 := by
    simpa only [X, b, normGradSqFun, gradient_eq_gradFun] using
      normGradSqFun_busemann_eq_one (I := I) g hEnorm hγ.positive_ray (γ s)
        (hb.contMDiffAt.mdifferentiableAt (by simp))
  have hline_vel (s : ℝ) :
      mfderiv 𝓘(ℝ, ℝ) I γ s (1 : ℝ) = -X (γ s) := by
    let q : ℝ :=
      NormedSpace.fromTangentSpace (b (γ s))
        (mfderiv I 𝓘(ℝ, ℝ) b (γ s)
          (mfderiv 𝓘(ℝ, ℝ) I γ s (1 : ℝ)))
    have hcomp : HasDerivAt (fun r : ℝ ↦ b (γ r)) q s := by
      simpa only [q, Analysis.Calculus.realTangentOne] using!
        Analysis.Calculus.hasDerivAt_comp_mfderiv_along
          I b γ s (hb.contMDiffAt.mdifferentiableAt (by simp))
            (hγ_smooth.contMDiffAt.mdifferentiableAt (by simp))
    have hlinear : HasDerivAt (fun r : ℝ ↦ -r) (-1) s := by
      simpa only [Pi.neg_apply, id_eq] using! (hasDerivAt_id (x := s)).neg
    have hfun : (fun r : ℝ ↦ b (γ r)) = fun r : ℝ ↦ -r :=
      funext hbline
    rw [hfun] at hcomp
    have hq : q = -1 := hcomp.unique hlinear
    have hq_inner : q =
        g.inner (γ s) (X (γ s)) (mfderiv 𝓘(ℝ, ℝ) I γ s (1 : ℝ)) := by
      dsimp only [q]
      change mfderiv I 𝓘(ℝ, ℝ) b (γ s)
        (mfderiv 𝓘(ℝ, ℝ) I γ s (1 : ℝ)) = _
      exact (Geometry.Operator.inner_gradFun (I := I) g b (γ s)
        (mfderiv 𝓘(ℝ, ℝ) I γ s (1 : ℝ))).symm
    have hgrad_vel :
        g.inner (γ s) (X (γ s)) (mfderiv 𝓘(ℝ, ℝ) I γ s (1 : ℝ)) = -1 := by
      rw [← hq_inner]
      exact hq
    have hvel_grad :
        g.inner (γ s) (mfderiv 𝓘(ℝ, ℝ) I γ s (1 : ℝ)) (X (γ s)) = -1 :=
      (g.symm (γ s) (mfderiv 𝓘(ℝ, ℝ) I γ s (1 : ℝ)) (X (γ s))).trans
        hgrad_vel
    have hvel_unit :
        g.inner (γ s) (mfderiv 𝓘(ℝ, ℝ) I γ s (1 : ℝ))
          (mfderiv 𝓘(ℝ, ℝ) I γ s (1 : ℝ)) = 1 :=
      hγ.inner_mfderiv_self_eq_one hEnorm s
    have hsum_inner :
        g.inner (γ s)
            (mfderiv 𝓘(ℝ, ℝ) I γ s (1 : ℝ) + X (γ s))
            (mfderiv 𝓘(ℝ, ℝ) I γ s (1 : ℝ) + X (γ s)) = 0 := by
      rw [(g.inner (γ s)).map_add, add_apply,
        (g.inner (γ s) (mfderiv 𝓘(ℝ, ℝ) I γ s (1 : ℝ))).map_add,
        (g.inner (γ s) (X (γ s))).map_add,
        hvel_unit, hvel_grad, hgrad_vel, hgrad_unit]
      norm_num
    have hsum : mfderiv 𝓘(ℝ, ℝ) I γ s (1 : ℝ) + X (γ s) = 0 := by
      by_contra hne
      have hpos := g.pos (γ s)
        (mfderiv 𝓘(ℝ, ℝ) I γ s (1 : ℝ) + X (γ s)) hne
      rw [hsum_inner] at hpos
      exact (lt_irrefl 0 hpos)
    exact eq_neg_of_add_eq_zero_left hsum
  have hγ_curve : IsMIntegralCurve γ (fun y : M ↦ -X y) := by
    intro s
    have hγ_at : HasMFDerivAt 𝓘(ℝ, ℝ) I γ s
        (mfderiv 𝓘(ℝ, ℝ) I γ s) :=
      (hγ_smooth.mdifferentiableAt (by simp)).hasMFDerivAt
    have hmfderiv : mfderiv 𝓘(ℝ, ℝ) I γ s =
        (1 : ℝ →L[ℝ] ℝ).smulRight (-X (γ s)) := by
      apply ContinuousLinearMap.ext
      intro (r : ℝ)
      calc
        mfderiv 𝓘(ℝ, ℝ) I γ s r =
            r • mfderiv 𝓘(ℝ, ℝ) I γ s (1 : ℝ) := by
          have hmap : mfderiv 𝓘(ℝ, ℝ) I γ s (r * (1 : ℝ)) =
              r • mfderiv 𝓘(ℝ, ℝ) I γ s (1 : ℝ) :=
            (mfderiv 𝓘(ℝ, ℝ) I γ s).map_smul r (1 : ℝ)
          simpa only [mul_one] using! hmap
        _ = r • (-X (γ s)) := by rw [hline_vel s]
        _ = ((1 : ℝ →L[ℝ] ℝ).smulRight (-X (γ s))) r := by simp
    exact hγ_at.congr_mfderiv hmfderiv
  have hrev : IsMIntegralCurve (fun s : ℝ ↦ γ (-s)) X := by
    have hc := IsMIntegralCurve.comp_mul hγ_curve (-1)
    have hcurve : (γ ∘ fun s : ℝ ↦ s * (-1)) = fun s : ℝ ↦ γ (-s) := by
      funext s
      simp
    have hfield : ((-1 : ℝ) • fun y : M ↦ -X y) = X := by
      funext y
      simp
    rw [hcurve, hfield] at hc
    exact hc
  have hflow : IsMIntegralCurve
      (fun s : ℝ ↦ busemannFlow (I := I) g hEnorm hγ hd hRic s (γ 0)) X := by
    simpa only [X, b] using
      isMIntegralCurve_busemannFlow (I := I) g hEnorm hγ hd hRic (γ 0)
  have hX : ContMDiff I (I.prod 𝓘(ℝ, E)) (1 : WithTop ℕ∞)
      (fun y : M ↦ (⟨y, X y⟩ : TangentBundle I M)) := by
    simpa only [X] using
      (gradFun_contMDiff_total (I := I) g hb).of_le (by simp)
  have heq := integralCurve_eq_of_agree_zero X hX hflow hrev (by
    rw [busemannFlow_zero (I := I) g hEnorm hγ hd hRic]
    simp)
  have ht := congrFun heq (-t)
  simpa only [neg_neg] using ht

end

end DifferentialGeometry
end
end

section

set_option autoImplicit false

noncomputable section

open Bundle Manifold
open scoped Manifold Topology

namespace DifferentialGeometry

open Geometry.Operator
open DifferentialGeometry.Geometry.Comparison.Busemann
open DifferentialGeometry.Geometry.Comparison.BonnetMyers

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ((⊤ : ℕ∞) : WithTop ℕ∞) M] [T2Space M]
  [SigmaCompactSpace M] [ConnectedSpace M]
variable [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace in
def busemannProdEquiv
    [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) (M := M) g)
    {γ : ℝ → M} (hγ : DifferentialGeometry.Geometry.Geodesic.Minimizing.Line.IsMinimizingLine (I := I) g γ)
    (hd : 2 < Module.finrank ℝ E)
    (hRic : RicciBoundedBelow (I := I) g 0) :
    {x : M // busemann (I := I) γ x = 0} × ℝ ≃ M where
  toFun := fun p ↦
    busemannFlow (I := I) g hEnorm hγ hd hRic (-p.2) p.1.1
  invFun := fun y ↦
    (⟨busemannFlow (I := I) g hEnorm hγ hd hRic
        (-(busemann (I := I) γ y)) y, by
      rw [busemann_busemannFlow (I := I) g hEnorm hγ hd hRic]
      ring⟩,
      -(busemann (I := I) γ y))
  left_inv := by
    rintro ⟨z, t⟩
    have hb :
        busemann (I := I) γ
            (busemannFlow (I := I) g hEnorm hγ hd hRic (-t) z.1) = -t := by
      rw [busemann_busemannFlow (I := I) g hEnorm hγ hd hRic, z.2, zero_add]
    apply Prod.ext
    · apply Subtype.ext
      change busemannFlow (I := I) g hEnorm hγ hd hRic
          (-(busemann (I := I) γ
            (busemannFlow (I := I) g hEnorm hγ hd hRic (-t) z.1)))
          (busemannFlow (I := I) g hEnorm hγ hd hRic (-t) z.1) = z.1
      rw [hb, neg_neg]
      calc
        busemannFlow (I := I) g hEnorm hγ hd hRic t
              (busemannFlow (I := I) g hEnorm hγ hd hRic (-t) z.1) =
            busemannFlow (I := I) g hEnorm hγ hd hRic ((-t) + t) z.1 :=
          (busemannFlow_add (I := I) g hEnorm hγ hd hRic z.1 (-t) t).symm
        _ = z.1 := by rw [neg_add_cancel, busemannFlow_zero]
    · change -(busemann (I := I) γ
          (busemannFlow (I := I) g hEnorm hγ hd hRic (-t) z.1)) = t
      rw [hb, neg_neg]
  right_inv := by
    intro y
    change busemannFlow (I := I) g hEnorm hγ hd hRic
        (-(-(busemann (I := I) γ y)))
        (busemannFlow (I := I) g hEnorm hγ hd hRic
          (-(busemann (I := I) γ y)) y) = y
    rw [neg_neg]
    calc
      busemannFlow (I := I) g hEnorm hγ hd hRic
            (busemann (I := I) γ y)
            (busemannFlow (I := I) g hEnorm hγ hd hRic
              (-(busemann (I := I) γ y)) y) =
          busemannFlow (I := I) g hEnorm hγ hd hRic
            (-(busemann (I := I) γ y) + busemann (I := I) γ y) y :=
        (busemannFlow_add (I := I) g hEnorm hγ hd hRic y
          (-(busemann (I := I) γ y)) (busemann (I := I) γ y)).symm
      _ = y := by rw [neg_add_cancel, busemannFlow_zero]

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace in
def busemannProdHomeomorph
    [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) (M := M) g)
    {γ : ℝ → M} (hγ : DifferentialGeometry.Geometry.Geodesic.Minimizing.Line.IsMinimizingLine (I := I) g γ)
    (hd : 2 < Module.finrank ℝ E)
    (hRic : RicciBoundedBelow (I := I) g 0) :
    {x : M // busemann (I := I) γ x = 0} × ℝ ≃ₜ M where
  toEquiv := busemannProdEquiv (I := I) g hEnorm hγ hd hRic
  continuous_toFun := by
    exact (contMDiff_busemannFlow (I := I) g hEnorm hγ hd hRic).continuous.comp
      ((continuous_neg.comp continuous_snd).prodMk
        (continuous_subtype_val.comp continuous_fst))
  continuous_invFun := by
    let _ : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
      hEnorm.isContinuousRiemannianBundle
    have hb : Continuous (busemann (I := I) γ) :=
      (hγ.busemann_contMDiff (I := I) hEnorm hd hRic).continuous
    have ht : Continuous (fun y : M ↦ -(busemann (I := I) γ y)) :=
      continuous_neg.comp hb
    have hflow : Continuous (fun y : M ↦
        busemannFlow (I := I) g hEnorm hγ hd hRic
          (-(busemann (I := I) γ y)) y) :=
      (contMDiff_busemannFlow (I := I) g hEnorm hγ hd hRic).continuous.comp
        (ht.prodMk continuous_id)
    exact (Continuous.subtype_mk hflow (fun y ↦ by
      rw [busemann_busemannFlow (I := I) g hEnorm hγ hd hRic]
      ring)).prodMk ht

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace in
def busemannProdDiffeomorph
    [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) (M := M) g)
    {γ : ℝ → M} (hγ : DifferentialGeometry.Geometry.Geodesic.Minimizing.Line.IsMinimizingLine (I := I) g γ)
    (hd : 2 < Module.finrank ℝ E)
    (hRic : RicciBoundedBelow (I := I) g 0)
    {m : ℕ} (e : E ≃L[ℝ] Topology.Morse.MorseModel (m + 1)) :
    let _ : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
      hEnorm.isContinuousRiemannianBundle
    let b : M → ℝ := busemann (I := I) γ
    let J : ModelWithCorners ℝ (Topology.Morse.MorseModel (m + 1)) H :=
      I.transContinuousLinearEquiv e
    letI : J.Boundaryless := by
      constructor
      change Set.range (I.transContinuousLinearEquiv e) = Set.univ
      rw [ModelWithCorners.transContinuousLinearEquiv_range, I.range_eq_univ,
        Set.image_univ]
      exact Set.range_eq_univ.mpr e.surjective
    letI : IsManifold J ((⊤ : ℕ∞) : WithTop ℕ∞) M := by
      dsimp [J]
      infer_instance
    let hbJ : ContMDiff J 𝓘(ℝ, ℝ) ((⊤ : ℕ∞) : WithTop ℕ∞) b := by
      exact (ContinuousLinearEquiv.contMDiff_transContinuousLinearEquiv_left
        (I := I) (e := e)).2 (hγ.busemann_contMDiff (I := I) hEnorm hd hRic)
    let hregJ : ∀ x : M, b x = 0 → ¬ Topology.Morse.IsCriticalPointAt J b x := by
      intro x _ hx
      exact mfderiv_busemann_ne_zero (I := I) g hEnorm hγ.positive_ray x
        ((hγ.busemann_contMDiff hEnorm hd hRic).contMDiffAt.mdifferentiableAt (by simp))
        ((Topology.Morse.isCriticalPointAt_transContinuousLinearEquiv_iff I e b x).1 hx)
    letI : ChartedSpace (Topology.Morse.MorseModel m)
        (Topology.Morse.LevelSetSpace b 0) :=
      Topology.Morse.manifoldLevelSetChartedSpace J b 0 hbJ hregJ
    letI : IsManifold (𝓘(ℝ, Topology.Morse.MorseModel m)) (⊤ : ℕ∞)
        (Topology.Morse.LevelSetSpace b 0) :=
      Topology.Morse.manifoldLevelSetIsManifold J b 0 hbJ hregJ
    (Topology.Morse.LevelSetSpace b 0 × ℝ) ≃ₘ^((⊤ : ℕ∞) : WithTop ℕ∞)⟮
      (𝓘(ℝ, Topology.Morse.MorseModel m)).prod 𝓘(ℝ, ℝ), I⟯ M :=
  let _ : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    hEnorm.isContinuousRiemannianBundle
  let b : M → ℝ := busemann (I := I) γ
  let J : ModelWithCorners ℝ (Topology.Morse.MorseModel (m + 1)) H :=
    I.transContinuousLinearEquiv e
  letI : J.Boundaryless := by
    constructor
    change Set.range (I.transContinuousLinearEquiv e) = Set.univ
    rw [ModelWithCorners.transContinuousLinearEquiv_range, I.range_eq_univ,
      Set.image_univ]
    exact Set.range_eq_univ.mpr e.surjective
  letI : IsManifold J ((⊤ : ℕ∞) : WithTop ℕ∞) M := by
    dsimp [J]
    infer_instance
  let hbJ : ContMDiff J 𝓘(ℝ, ℝ) ((⊤ : ℕ∞) : WithTop ℕ∞) b := by
    exact (ContinuousLinearEquiv.contMDiff_transContinuousLinearEquiv_left
      (I := I) (e := e)).2 (hγ.busemann_contMDiff (I := I) hEnorm hd hRic)
  let hregJ : ∀ x : M, b x = 0 → ¬ Topology.Morse.IsCriticalPointAt J b x := by
    intro x _ hx
    exact mfderiv_busemann_ne_zero (I := I) g hEnorm hγ.positive_ray x
        ((hγ.busemann_contMDiff hEnorm hd hRic).contMDiffAt.mdifferentiableAt (by simp))
      ((Topology.Morse.isCriticalPointAt_transContinuousLinearEquiv_iff I e b x).1 hx)
  letI : ChartedSpace (Topology.Morse.MorseModel m)
      (Topology.Morse.LevelSetSpace b 0) :=
    Topology.Morse.manifoldLevelSetChartedSpace J b 0 hbJ hregJ
  letI : IsManifold (𝓘(ℝ, Topology.Morse.MorseModel m)) (⊤ : ℕ∞)
      (Topology.Morse.LevelSetSpace b 0) :=
    Topology.Morse.manifoldLevelSetIsManifold J b 0 hbJ hregJ
  { toEquiv := busemannProdEquiv (I := I) g hEnorm hγ hd hRic
    contMDiff_toFun := by
      have hlevelJ : ContMDiff (𝓘(ℝ, Topology.Morse.MorseModel m)) J
          ((⊤ : ℕ∞) : WithTop ℕ∞)
          (fun x : Topology.Morse.LevelSetSpace b 0 => x.1) :=
        Topology.Morse.contMDiff_levelSetInclusion J b 0 hbJ hregJ
      have hlevelI : ContMDiff (𝓘(ℝ, Topology.Morse.MorseModel m)) I
          ((⊤ : ℕ∞) : WithTop ℕ∞)
          (fun x : Topology.Morse.LevelSetSpace b 0 => x.1) :=
        (ContinuousLinearEquiv.contMDiff_transContinuousLinearEquiv_right
          (I := I) (e := e)).1 hlevelJ
      have htime : ContMDiff
          ((𝓘(ℝ, Topology.Morse.MorseModel m)).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ)
          ((⊤ : ℕ∞) : WithTop ℕ∞)
          (fun p : Topology.Morse.LevelSetSpace b 0 × ℝ => -p.2) :=
        contMDiff_snd.neg
      have hbase : ContMDiff
          ((𝓘(ℝ, Topology.Morse.MorseModel m)).prod 𝓘(ℝ, ℝ)) I
          ((⊤ : ℕ∞) : WithTop ℕ∞)
          (fun p : Topology.Morse.LevelSetSpace b 0 × ℝ => p.1.1) :=
        hlevelI.comp contMDiff_fst
      exact (contMDiff_busemannFlow (I := I) g hEnorm hγ hd hRic).comp
        (htime.prodMk hbase)
    contMDiff_invFun := by
      have hbI : ContMDiff I 𝓘(ℝ, ℝ) ((⊤ : ℕ∞) : WithTop ℕ∞) b :=
        hγ.busemann_contMDiff (I := I) hEnorm hd hRic
      have htime : ContMDiff I 𝓘(ℝ, ℝ) ((⊤ : ℕ∞) : WithTop ℕ∞)
          (fun y : M => -b y) := hbI.neg
      let F : M → M := fun y =>
        busemannFlow (I := I) g hEnorm hγ hd hRic (-b y) y
      have hFI : ContMDiff I I ((⊤ : ℕ∞) : WithTop ℕ∞) F := by
        exact (contMDiff_busemannFlow (I := I) g hEnorm hγ hd hRic).comp
          (htime.prodMk contMDiff_id)
      have hFJ : ContMDiff I J ((⊤ : ℕ∞) : WithTop ℕ∞) F :=
        (ContinuousLinearEquiv.contMDiff_transContinuousLinearEquiv_right
          (I := I) (e := e)).2 hFI
      have hFzero : ∀ y : M, b (F y) = 0 := by
        intro y
        dsimp [F, b]
        rw [busemann_busemannFlow (I := I) g hEnorm hγ hd hRic]
        ring
      have hfirst : ContMDiff I (𝓘(ℝ, Topology.Morse.MorseModel m))
          ((⊤ : ℕ∞) : WithTop ℕ∞)
          (fun y : M =>
            (⟨F y, hFzero y⟩ : Topology.Morse.LevelSetSpace b 0)) :=
        Topology.Morse.contMDiff_levelSet_factor J b 0 hbJ hregJ F hFJ hFzero
      exact hfirst.prodMk htime }

section Evaluation

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace

variable [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
  (g : SmoothRiemannianMetric I M) (hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) (M := M) g)
  {γ : ℝ → M} (hγ : DifferentialGeometry.Geometry.Geodesic.Minimizing.Line.IsMinimizingLine (I := I) g γ)
  (hd : 2 < Module.finrank ℝ E) (hRic : RicciBoundedBelow (I := I) g 0)

theorem busemannProdEquiv_apply
    (p : {x : M // busemann (I := I) γ x = 0} × ℝ) :
    busemannProdEquiv g hEnorm hγ hd hRic p =
      busemannFlow g hEnorm hγ hd hRic (-p.2) p.1.1 := rfl

@[simp]
theorem busemannProdEquiv_symm_apply_fst_coe (x : M) :
    ((busemannProdEquiv g hEnorm hγ hd hRic).symm x).1.1 =
      busemannFlow g hEnorm hγ hd hRic (-busemann (I := I) γ x) x := rfl

@[simp]
theorem busemannProdEquiv_symm_apply_snd (x : M) :
    ((busemannProdEquiv g hEnorm hγ hd hRic).symm x).2 =
      -busemann (I := I) γ x := rfl

@[simp]
theorem busemann_busemannProdEquiv
    (p : {x : M // busemann (I := I) γ x = 0} × ℝ) :
    busemann (I := I) γ (busemannProdEquiv g hEnorm hγ hd hRic p) = -p.2 := by
  rw [busemannProdEquiv_apply, busemann_busemannFlow, p.1.2, zero_add]

@[simp]
theorem busemannProdEquiv_apply_zero
    (z : {x : M // busemann (I := I) γ x = 0}) :
    busemannProdEquiv g hEnorm hγ hd hRic (z, 0) = z.1 := by
  rw [busemannProdEquiv_apply, neg_zero, busemannFlow_zero]

@[simp]
theorem busemannProdHomeomorph_toEquiv :
    (busemannProdHomeomorph g hEnorm hγ hd hRic).toEquiv =
      busemannProdEquiv g hEnorm hγ hd hRic := rfl

@[simp]
theorem busemannProdHomeomorph_apply
    (p : {x : M // busemann (I := I) γ x = 0} × ℝ) :
    busemannProdHomeomorph g hEnorm hγ hd hRic p =
      busemannFlow g hEnorm hγ hd hRic (-p.2) p.1.1 := rfl

@[simp]
theorem busemannProdDiffeomorph_toEquiv
    {m : ℕ} (e : E ≃L[ℝ] Topology.Morse.MorseModel (m + 1)) :
    let _ : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
      hEnorm.isContinuousRiemannianBundle
    let b : M → ℝ := busemann (I := I) γ
    let J : ModelWithCorners ℝ (Topology.Morse.MorseModel (m + 1)) H :=
      I.transContinuousLinearEquiv e
    letI : J.Boundaryless := by
      constructor
      change Set.range (I.transContinuousLinearEquiv e) = Set.univ
      rw [ModelWithCorners.transContinuousLinearEquiv_range, I.range_eq_univ,
        Set.image_univ]
      exact Set.range_eq_univ.mpr e.surjective
    letI : IsManifold J ((⊤ : ℕ∞) : WithTop ℕ∞) M := by
      dsimp [J]
      infer_instance
    let hbJ : ContMDiff J 𝓘(ℝ, ℝ) ((⊤ : ℕ∞) : WithTop ℕ∞) b := by
      exact (ContinuousLinearEquiv.contMDiff_transContinuousLinearEquiv_left
        (I := I) (e := e)).2 (hγ.busemann_contMDiff (I := I) hEnorm hd hRic)
    let hregJ : ∀ x : M, b x = 0 → ¬ Topology.Morse.IsCriticalPointAt J b x := by
      intro x _ hx
      exact mfderiv_busemann_ne_zero (I := I) g hEnorm hγ.positive_ray x
        ((hγ.busemann_contMDiff hEnorm hd hRic).contMDiffAt.mdifferentiableAt (by simp))
        ((Topology.Morse.isCriticalPointAt_transContinuousLinearEquiv_iff I e b x).1 hx)
    letI : ChartedSpace (Topology.Morse.MorseModel m)
        (Topology.Morse.LevelSetSpace b 0) :=
      Topology.Morse.manifoldLevelSetChartedSpace J b 0 hbJ hregJ
    letI : IsManifold (𝓘(ℝ, Topology.Morse.MorseModel m)) (⊤ : ℕ∞)
        (Topology.Morse.LevelSetSpace b 0) :=
      Topology.Morse.manifoldLevelSetIsManifold J b 0 hbJ hregJ
    (busemannProdDiffeomorph g hEnorm hγ hd hRic e).toEquiv =
      busemannProdEquiv g hEnorm hγ hd hRic := by
  dsimp only
  rfl

theorem busemannProdDiffeomorph_apply
    {m : ℕ} (e : E ≃L[ℝ] Topology.Morse.MorseModel (m + 1))
    (p : {x : M // busemann (I := I) γ x = 0} × ℝ) :
    let _ : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
      hEnorm.isContinuousRiemannianBundle
    let b : M → ℝ := busemann (I := I) γ
    let J : ModelWithCorners ℝ (Topology.Morse.MorseModel (m + 1)) H :=
      I.transContinuousLinearEquiv e
    letI : J.Boundaryless := by
      constructor
      change Set.range (I.transContinuousLinearEquiv e) = Set.univ
      rw [ModelWithCorners.transContinuousLinearEquiv_range, I.range_eq_univ,
        Set.image_univ]
      exact Set.range_eq_univ.mpr e.surjective
    letI : IsManifold J ((⊤ : ℕ∞) : WithTop ℕ∞) M := by
      dsimp [J]
      infer_instance
    let hbJ : ContMDiff J 𝓘(ℝ, ℝ) ((⊤ : ℕ∞) : WithTop ℕ∞) b := by
      exact (ContinuousLinearEquiv.contMDiff_transContinuousLinearEquiv_left
        (I := I) (e := e)).2 (hγ.busemann_contMDiff (I := I) hEnorm hd hRic)
    let hregJ : ∀ x : M, b x = 0 → ¬ Topology.Morse.IsCriticalPointAt J b x := by
      intro x _ hx
      exact mfderiv_busemann_ne_zero (I := I) g hEnorm hγ.positive_ray x
        ((hγ.busemann_contMDiff hEnorm hd hRic).contMDiffAt.mdifferentiableAt (by simp))
        ((Topology.Morse.isCriticalPointAt_transContinuousLinearEquiv_iff I e b x).1 hx)
    letI : ChartedSpace (Topology.Morse.MorseModel m)
        (Topology.Morse.LevelSetSpace b 0) :=
      Topology.Morse.manifoldLevelSetChartedSpace J b 0 hbJ hregJ
    letI : IsManifold (𝓘(ℝ, Topology.Morse.MorseModel m)) (⊤ : ℕ∞)
        (Topology.Morse.LevelSetSpace b 0) :=
      Topology.Morse.manifoldLevelSetIsManifold J b 0 hbJ hregJ
    (busemannProdDiffeomorph g hEnorm hγ hd hRic e).toEquiv p =
      busemannFlow g hEnorm hγ hd hRic (-p.2) p.1.1 := by
  exact (congrArg
    (fun f : ({x : M // busemann (I := I) γ x = 0} × ℝ) ≃ M => f p)
    (busemannProdDiffeomorph_toEquiv g hEnorm hγ hd hRic e)).trans
      (busemannProdEquiv_apply g hEnorm hγ hd hRic p)

end Evaluation

end DifferentialGeometry
end
end

set_option autoImplicit false

noncomputable section

open Bundle Manifold
open scoped Manifold Topology

namespace DifferentialGeometry

open Geometry.Operator
open DifferentialGeometry.Geometry.Comparison.Busemann
open DifferentialGeometry.Geometry.Comparison.BonnetMyers

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ((⊤ : ℕ∞) : WithTop ℕ∞) M] [T2Space M]
  [SigmaCompactSpace M] [ConnectedSpace M]
variable [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace in
theorem mfderiv_busemannProdDiffeomorph
    [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) (M := M) g)
    {γ : ℝ → M} (hγ : DifferentialGeometry.Geometry.Geodesic.Minimizing.Line.IsMinimizingLine (I := I) g γ)
    (hd : 2 < Module.finrank ℝ E)
    (hRic : RicciBoundedBelow (I := I) g 0)
    {m : ℕ} (e : E ≃L[ℝ] Topology.Morse.MorseModel (m + 1)) :
    let _ : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
      hEnorm.isContinuousRiemannianBundle
    let b : M → ℝ := busemann (I := I) γ
    let J : ModelWithCorners ℝ (Topology.Morse.MorseModel (m + 1)) H :=
      I.transContinuousLinearEquiv e
    letI : J.Boundaryless := by
      constructor
      change Set.range (I.transContinuousLinearEquiv e) = Set.univ
      rw [ModelWithCorners.transContinuousLinearEquiv_range, I.range_eq_univ,
        Set.image_univ]
      exact Set.range_eq_univ.mpr e.surjective
    letI : IsManifold J ((⊤ : ℕ∞) : WithTop ℕ∞) M := by
      dsimp [J]
      infer_instance
    let hbJ : ContMDiff J 𝓘(ℝ, ℝ) ((⊤ : ℕ∞) : WithTop ℕ∞) b := by
      exact (ContinuousLinearEquiv.contMDiff_transContinuousLinearEquiv_left
        (I := I) (e := e)).2 (hγ.busemann_contMDiff (I := I) hEnorm hd hRic)
    let hregJ : ∀ x : M, b x = 0 → ¬ Topology.Morse.IsCriticalPointAt J b x := by
      intro x _ hx
      exact mfderiv_busemann_ne_zero (I := I) g hEnorm hγ.positive_ray x
        ((hγ.busemann_contMDiff hEnorm hd hRic).contMDiffAt.mdifferentiableAt (by simp))
        ((Topology.Morse.isCriticalPointAt_transContinuousLinearEquiv_iff I e b x).1 hx)
    letI : ChartedSpace (Topology.Morse.MorseModel m)
        (Topology.Morse.LevelSetSpace b 0) :=
      Topology.Morse.manifoldLevelSetChartedSpace J b 0 hbJ hregJ
    letI : IsManifold (𝓘(ℝ, Topology.Morse.MorseModel m)) (⊤ : ℕ∞)
        (Topology.Morse.LevelSetSpace b 0) :=
      Topology.Morse.manifoldLevelSetIsManifold J b 0 hbJ hregJ
    let Φ := busemannProdDiffeomorph (I := I) g hEnorm hγ hd hRic e
    ∀ (z : Topology.Morse.LevelSetSpace b 0) (t : ℝ)
        (v : Topology.Morse.MorseModel m) (s : ℝ),
      mfderiv
          ((𝓘(ℝ, Topology.Morse.MorseModel m)).prod 𝓘(ℝ, ℝ)) I Φ (z, t) (v, s) =
        mfderiv I I
            (fun y : M ↦ busemannFlow (I := I) g hEnorm hγ hd hRic (-t) y) z.1
            (mfderiv (𝓘(ℝ, Topology.Morse.MorseModel m)) I
              (fun x : Topology.Morse.LevelSetSpace b 0 ↦ x.1) z v) -
          s • gradFun (I := I) g b
            (busemannFlow (I := I) g hEnorm hγ hd hRic (-t) z.1) :=
  let _ : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    hEnorm.isContinuousRiemannianBundle
  let b : M → ℝ := busemann (I := I) γ
  let J : ModelWithCorners ℝ (Topology.Morse.MorseModel (m + 1)) H :=
    I.transContinuousLinearEquiv e
  letI : J.Boundaryless := by
    constructor
    change Set.range (I.transContinuousLinearEquiv e) = Set.univ
    rw [ModelWithCorners.transContinuousLinearEquiv_range, I.range_eq_univ,
      Set.image_univ]
    exact Set.range_eq_univ.mpr e.surjective
  letI : IsManifold J ((⊤ : ℕ∞) : WithTop ℕ∞) M := by
    dsimp [J]
    infer_instance
  let hbJ : ContMDiff J 𝓘(ℝ, ℝ) ((⊤ : ℕ∞) : WithTop ℕ∞) b := by
    exact (ContinuousLinearEquiv.contMDiff_transContinuousLinearEquiv_left
      (I := I) (e := e)).2 (hγ.busemann_contMDiff (I := I) hEnorm hd hRic)
  let hregJ : ∀ x : M, b x = 0 → ¬ Topology.Morse.IsCriticalPointAt J b x := by
    intro x _ hx
    exact mfderiv_busemann_ne_zero (I := I) g hEnorm hγ.positive_ray x
        ((hγ.busemann_contMDiff hEnorm hd hRic).contMDiffAt.mdifferentiableAt (by simp))
      ((Topology.Morse.isCriticalPointAt_transContinuousLinearEquiv_iff I e b x).1 hx)
  letI : ChartedSpace (Topology.Morse.MorseModel m)
      (Topology.Morse.LevelSetSpace b 0) :=
    Topology.Morse.manifoldLevelSetChartedSpace J b 0 hbJ hregJ
  letI : IsManifold (𝓘(ℝ, Topology.Morse.MorseModel m)) (⊤ : ℕ∞)
      (Topology.Morse.LevelSetSpace b 0) :=
    Topology.Morse.manifoldLevelSetIsManifold J b 0 hbJ hregJ
  let Φ := busemannProdDiffeomorph (I := I) g hEnorm hγ hd hRic e
  by
    dsimp only
    intro z t v s
    have hΦ : ContMDiff
        ((𝓘(ℝ, Topology.Morse.MorseModel m)).prod 𝓘(ℝ, ℝ)) I
        ((⊤ : ℕ∞) : WithTop ℕ∞) Φ := Φ.contMDiff
    have hsplit := mfderiv_prod_eq_add_apply
      (I := 𝓘(ℝ, Topology.Morse.MorseModel m)) (I' := 𝓘(ℝ, ℝ)) (I'' := I)
      (f := Φ) (p := (z, t)) (v := (v, s))
      (hΦ.contMDiffAt.mdifferentiableAt (by simp))
    have hlevelJ : ContMDiff (𝓘(ℝ, Topology.Morse.MorseModel m)) J
        ((⊤ : ℕ∞) : WithTop ℕ∞)
        (fun x : Topology.Morse.LevelSetSpace b 0 ↦ x.1) :=
      Topology.Morse.contMDiff_levelSetInclusion J b 0 hbJ hregJ
    have hlevelI : ContMDiff (𝓘(ℝ, Topology.Morse.MorseModel m)) I
        ((⊤ : ℕ∞) : WithTop ℕ∞)
        (fun x : Topology.Morse.LevelSetSpace b 0 ↦ x.1) :=
      (ContinuousLinearEquiv.contMDiff_transContinuousLinearEquiv_right
        (I := I) (e := e)).1 hlevelJ
    have hflow : ContMDiff I I ((⊤ : ℕ∞) : WithTop ℕ∞)
        (fun y : M ↦ busemannFlow (I := I) g hEnorm hγ hd hRic (-t) y) := by
      exact (contMDiff_busemannFlow (I := I) g hEnorm hγ hd hRic).comp
        (contMDiff_const.prodMk contMDiff_id)
    have hhorizontal :
        mfderiv (𝓘(ℝ, Topology.Morse.MorseModel m)) I
            (fun z' : Topology.Morse.LevelSetSpace b 0 ↦ Φ (z', t)) z v =
          mfderiv I I
              (fun y : M ↦ busemannFlow (I := I) g hEnorm hγ hd hRic (-t) y) z.1
              (mfderiv (𝓘(ℝ, Topology.Morse.MorseModel m)) I
                (fun x : Topology.Morse.LevelSetSpace b 0 ↦ x.1) z v) := by
      have hcomp := mfderiv_comp_apply
        (I := 𝓘(ℝ, Topology.Morse.MorseModel m)) (I' := I) (I'' := I)
        (x := z)
        (g := fun y : M ↦ busemannFlow (I := I) g hEnorm hγ hd hRic (-t) y)
        (f := fun x : Topology.Morse.LevelSetSpace b 0 ↦ x.1)
        (hflow.contMDiffAt.mdifferentiableAt (by simp))
        (hlevelI.contMDiffAt.mdifferentiableAt (by simp)) v
      exact hcomp
    have hneg : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun r : ℝ ↦ -r) t
        (-1 : ℝ →L[ℝ] ℝ) :=
      (hasFDerivAt_id t).neg.hasMFDerivAt
    have hcurve := isMIntegralCurve_busemannFlow (I := I) g hEnorm hγ hd hRic z.1 (-t)
    have hchain := hcurve.comp t hneg
    have htime :
        mfderiv 𝓘(ℝ, ℝ) I
            (fun r : ℝ ↦ Φ (z, r)) t s =
          -s • gradFun (I := I) g b
            (busemannFlow (I := I) g hEnorm hγ hd hRic (-t) z.1) := by
      exact congrArg (fun L : ℝ →L[ℝ] E ↦ L s) hchain.mfderiv
    exact hsplit.trans ((congrArg₂ (· + ·) hhorizontal htime).trans (by
      rw [neg_smul, sub_eq_add_neg]
      rfl))

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace in
def busemannLevelMetric
    [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) (M := M) g)
    {γ : ℝ → M} (hγ : DifferentialGeometry.Geometry.Geodesic.Minimizing.Line.IsMinimizingLine (I := I) g γ)
    (hd : 2 < Module.finrank ℝ E)
    (hRic : RicciBoundedBelow (I := I) g 0)
    {m : ℕ} (e : E ≃L[ℝ] Topology.Morse.MorseModel (m + 1)) :
    let _ : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
      hEnorm.isContinuousRiemannianBundle
    let b : M → ℝ := busemann (I := I) γ
    let J : ModelWithCorners ℝ (Topology.Morse.MorseModel (m + 1)) H :=
      I.transContinuousLinearEquiv e
    letI : J.Boundaryless := by
      constructor
      change Set.range (I.transContinuousLinearEquiv e) = Set.univ
      rw [ModelWithCorners.transContinuousLinearEquiv_range, I.range_eq_univ,
        Set.image_univ]
      exact Set.range_eq_univ.mpr e.surjective
    letI : IsManifold J ((⊤ : ℕ∞) : WithTop ℕ∞) M := by
      dsimp [J]
      infer_instance
    let hbJ : ContMDiff J 𝓘(ℝ, ℝ) ((⊤ : ℕ∞) : WithTop ℕ∞) b := by
      exact (ContinuousLinearEquiv.contMDiff_transContinuousLinearEquiv_left
        (I := I) (e := e)).2 (hγ.busemann_contMDiff (I := I) hEnorm hd hRic)
    let hregJ : ∀ x : M, b x = 0 → ¬ Topology.Morse.IsCriticalPointAt J b x := by
      intro x _ hx
      exact mfderiv_busemann_ne_zero (I := I) g hEnorm hγ.positive_ray x
        ((hγ.busemann_contMDiff hEnorm hd hRic).contMDiffAt.mdifferentiableAt (by simp))
        ((Topology.Morse.isCriticalPointAt_transContinuousLinearEquiv_iff I e b x).1 hx)
    letI : ChartedSpace (Topology.Morse.MorseModel m)
        (Topology.Morse.LevelSetSpace b 0) :=
      Topology.Morse.manifoldLevelSetChartedSpace J b 0 hbJ hregJ
    letI : IsManifold (𝓘(ℝ, Topology.Morse.MorseModel m)) (⊤ : ℕ∞)
        (Topology.Morse.LevelSetSpace b 0) :=
      Topology.Morse.manifoldLevelSetIsManifold J b 0 hbJ hregJ
    SmoothRiemannianMetric (𝓘(ℝ, Topology.Morse.MorseModel m))
      (Topology.Morse.LevelSetSpace b 0) :=
  let _ : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    hEnorm.isContinuousRiemannianBundle
  let b : M → ℝ := busemann (I := I) γ
  let J : ModelWithCorners ℝ (Topology.Morse.MorseModel (m + 1)) H :=
    I.transContinuousLinearEquiv e
  letI : J.Boundaryless := by
    constructor
    change Set.range (I.transContinuousLinearEquiv e) = Set.univ
    rw [ModelWithCorners.transContinuousLinearEquiv_range, I.range_eq_univ,
      Set.image_univ]
    exact Set.range_eq_univ.mpr e.surjective
  letI : IsManifold J ((⊤ : ℕ∞) : WithTop ℕ∞) M := by
    dsimp [J]
    infer_instance
  let hbJ : ContMDiff J 𝓘(ℝ, ℝ) ((⊤ : ℕ∞) : WithTop ℕ∞) b := by
    exact (ContinuousLinearEquiv.contMDiff_transContinuousLinearEquiv_left
      (I := I) (e := e)).2 (hγ.busemann_contMDiff (I := I) hEnorm hd hRic)
  let hregJ : ∀ x : M, b x = 0 → ¬ Topology.Morse.IsCriticalPointAt J b x := by
    intro x _ hx
    exact mfderiv_busemann_ne_zero (I := I) g hEnorm hγ.positive_ray x
        ((hγ.busemann_contMDiff hEnorm hd hRic).contMDiffAt.mdifferentiableAt (by simp))
      ((Topology.Morse.isCriticalPointAt_transContinuousLinearEquiv_iff I e b x).1 hx)
  letI : ChartedSpace (Topology.Morse.MorseModel m)
      (Topology.Morse.LevelSetSpace b 0) :=
    Topology.Morse.manifoldLevelSetChartedSpace J b 0 hbJ hregJ
  letI : IsManifold (𝓘(ℝ, Topology.Morse.MorseModel m)) (⊤ : ℕ∞)
      (Topology.Morse.LevelSetSpace b 0) :=
    Topology.Morse.manifoldLevelSetIsManifold J b 0 hbJ hregJ
  letI : T2Space (Topology.Morse.LevelSetSpace b 0) := inferInstance
  let hlevelJ : ContMDiff (𝓘(ℝ, Topology.Morse.MorseModel m)) J
      ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun x : Topology.Morse.LevelSetSpace b 0 ↦ x.1) :=
    Topology.Morse.contMDiff_levelSetInclusion J b 0 hbJ hregJ
  let hlevelI : ContMDiff (𝓘(ℝ, Topology.Morse.MorseModel m)) I
      ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun x : Topology.Morse.LevelSetSpace b 0 ↦ x.1) :=
    (ContinuousLinearEquiv.contMDiff_transContinuousLinearEquiv_right
      (I := I) (e := e)).1 hlevelJ
  SmoothRiemannianMetric.pullbackOfImmersion (I := 𝓘(ℝ, Topology.Morse.MorseModel m)) (J := I) g
    (fun x : Topology.Morse.LevelSetSpace b 0 ↦ x.1) hlevelI (by
      intro z
      let Φ := busemannProdDiffeomorph (I := I) g hEnorm hγ hd hRic e
      let ι₀ : Topology.Morse.LevelSetSpace b 0 →
          Topology.Morse.LevelSetSpace b 0 × ℝ := fun x ↦ (x, 0)
      have hΦ : ContMDiff
          ((𝓘(ℝ, Topology.Morse.MorseModel m)).prod 𝓘(ℝ, ℝ)) I
          ((⊤ : ℕ∞) : WithTop ℕ∞) Φ := Φ.contMDiff
      have hι₀ : ContMDiff (𝓘(ℝ, Topology.Morse.MorseModel m))
          ((𝓘(ℝ, Topology.Morse.MorseModel m)).prod 𝓘(ℝ, ℝ))
          ((⊤ : ℕ∞) : WithTop ℕ∞) ι₀ :=
        contMDiff_id.prodMk contMDiff_const
      have hcomp := mfderiv_comp
        (I := 𝓘(ℝ, Topology.Morse.MorseModel m))
        (I' := (𝓘(ℝ, Topology.Morse.MorseModel m)).prod 𝓘(ℝ, ℝ))
        (I'' := I) (x := z) (g := Φ) (f := ι₀)
        (hΦ.contMDiffAt.mdifferentiableAt (by simp))
        (hι₀.contMDiffAt.mdifferentiableAt (by simp))
      have hfun : Φ ∘ ι₀ =
          (fun x : Topology.Morse.LevelSetSpace b 0 ↦ x.1) := by
        funext x
        change busemannFlow (I := I) g hEnorm hγ hd hRic (-(0 : ℝ)) x.1 = x.1
        rw [neg_zero, busemannFlow_zero]
      have hdiff :
          mfderiv (𝓘(ℝ, Topology.Morse.MorseModel m)) I
              (fun x : Topology.Morse.LevelSetSpace b 0 ↦ x.1) z =
            (mfderiv
              ((𝓘(ℝ, Topology.Morse.MorseModel m)).prod 𝓘(ℝ, ℝ)) I
              Φ (z, 0)).comp
              (ContinuousLinearMap.inl ℝ (Topology.Morse.MorseModel m) ℝ) := by
        rw [← hfun]
        rw [hcomp]
        congr 1
        exact mfderiv_prod_left
      rw [hdiff]
      exact ((Φ.isLocalDiffeomorph (z, 0)).mfderivToContinuousLinearEquiv
          (by simp)).injective.comp (by
            intro v w h
            exact congrArg Prod.fst h))

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace in
theorem busemannLevelMetric_inner
    [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) (M := M) g)
    {γ : ℝ → M} (hγ : DifferentialGeometry.Geometry.Geodesic.Minimizing.Line.IsMinimizingLine (I := I) g γ)
    (hd : 2 < Module.finrank ℝ E)
    (hRic : RicciBoundedBelow (I := I) g 0)
    {m : ℕ} (e : E ≃L[ℝ] Topology.Morse.MorseModel (m + 1)) :
    let _ : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
      hEnorm.isContinuousRiemannianBundle
    let b : M → ℝ := busemann (I := I) γ
    let J : ModelWithCorners ℝ (Topology.Morse.MorseModel (m + 1)) H :=
      I.transContinuousLinearEquiv e
    letI : J.Boundaryless := by
      constructor
      change Set.range (I.transContinuousLinearEquiv e) = Set.univ
      rw [ModelWithCorners.transContinuousLinearEquiv_range, I.range_eq_univ,
        Set.image_univ]
      exact Set.range_eq_univ.mpr e.surjective
    letI : IsManifold J ((⊤ : ℕ∞) : WithTop ℕ∞) M := by
      dsimp [J]
      infer_instance
    let hbJ : ContMDiff J 𝓘(ℝ, ℝ) ((⊤ : ℕ∞) : WithTop ℕ∞) b := by
      exact (ContinuousLinearEquiv.contMDiff_transContinuousLinearEquiv_left
        (I := I) (e := e)).2 (hγ.busemann_contMDiff (I := I) hEnorm hd hRic)
    let hregJ : ∀ x : M, b x = 0 → ¬ Topology.Morse.IsCriticalPointAt J b x := by
      intro x _ hx
      exact mfderiv_busemann_ne_zero (I := I) g hEnorm hγ.positive_ray x
        ((hγ.busemann_contMDiff hEnorm hd hRic).contMDiffAt.mdifferentiableAt (by simp))
        ((Topology.Morse.isCriticalPointAt_transContinuousLinearEquiv_iff I e b x).1 hx)
    letI : ChartedSpace (Topology.Morse.MorseModel m)
        (Topology.Morse.LevelSetSpace b 0) :=
      Topology.Morse.manifoldLevelSetChartedSpace J b 0 hbJ hregJ
    letI : IsManifold (𝓘(ℝ, Topology.Morse.MorseModel m)) (⊤ : ℕ∞)
        (Topology.Morse.LevelSetSpace b 0) :=
      Topology.Morse.manifoldLevelSetIsManifold J b 0 hbJ hregJ
    ∀ (z : Topology.Morse.LevelSetSpace b 0) (v w : Topology.Morse.MorseModel m),
      (busemannLevelMetric (I := I) g hEnorm hγ hd hRic e).inner z v w =
        g.inner z.1
          (mfderiv (𝓘(ℝ, Topology.Morse.MorseModel m)) I
            (fun x : Topology.Morse.LevelSetSpace b 0 ↦ x.1) z v)
          (mfderiv (𝓘(ℝ, Topology.Morse.MorseModel m)) I
            (fun x : Topology.Morse.LevelSetSpace b 0 ↦ x.1) z w) := by
  dsimp only
  intro z v w
  rfl

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace in
theorem inner_mfderiv_busemannProdDiffeomorph_inl_eq
    [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) (M := M) g)
    {γ : ℝ → M} (hγ : DifferentialGeometry.Geometry.Geodesic.Minimizing.Line.IsMinimizingLine (I := I) g γ)
    (hd : 2 < Module.finrank ℝ E)
    (hRic : RicciBoundedBelow (I := I) g 0)
    {m : ℕ} (e : E ≃L[ℝ] Topology.Morse.MorseModel (m + 1)) :
    let _ : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
      hEnorm.isContinuousRiemannianBundle
    let b : M → ℝ := busemann (I := I) γ
    let J : ModelWithCorners ℝ (Topology.Morse.MorseModel (m + 1)) H :=
      I.transContinuousLinearEquiv e
    letI : J.Boundaryless := by
      constructor
      change Set.range (I.transContinuousLinearEquiv e) = Set.univ
      rw [ModelWithCorners.transContinuousLinearEquiv_range, I.range_eq_univ,
        Set.image_univ]
      exact Set.range_eq_univ.mpr e.surjective
    letI : IsManifold J ((⊤ : ℕ∞) : WithTop ℕ∞) M := by
      dsimp [J]
      infer_instance
    let hbJ : ContMDiff J 𝓘(ℝ, ℝ) ((⊤ : ℕ∞) : WithTop ℕ∞) b := by
      exact (ContinuousLinearEquiv.contMDiff_transContinuousLinearEquiv_left
        (I := I) (e := e)).2 (hγ.busemann_contMDiff (I := I) hEnorm hd hRic)
    let hregJ : ∀ x : M, b x = 0 → ¬ Topology.Morse.IsCriticalPointAt J b x := by
      intro x _ hx
      exact mfderiv_busemann_ne_zero (I := I) g hEnorm hγ.positive_ray x
        ((hγ.busemann_contMDiff hEnorm hd hRic).contMDiffAt.mdifferentiableAt (by simp))
        ((Topology.Morse.isCriticalPointAt_transContinuousLinearEquiv_iff I e b x).1 hx)
    letI : ChartedSpace (Topology.Morse.MorseModel m)
        (Topology.Morse.LevelSetSpace b 0) :=
      Topology.Morse.manifoldLevelSetChartedSpace J b 0 hbJ hregJ
    letI : IsManifold (𝓘(ℝ, Topology.Morse.MorseModel m)) (⊤ : ℕ∞)
        (Topology.Morse.LevelSetSpace b 0) :=
      Topology.Morse.manifoldLevelSetIsManifold J b 0 hbJ hregJ
    let Φ := busemannProdDiffeomorph (I := I) g hEnorm hγ hd hRic e
    ∀ (z : Topology.Morse.LevelSetSpace b 0) (t : ℝ)
        (v w : Topology.Morse.MorseModel m),
      g.inner (Φ (z, t))
          (mfderiv
            ((𝓘(ℝ, Topology.Morse.MorseModel m)).prod 𝓘(ℝ, ℝ)) I
            Φ (z, t) (v, 0))
          (mfderiv
            ((𝓘(ℝ, Topology.Morse.MorseModel m)).prod 𝓘(ℝ, ℝ)) I
            Φ (z, t) (w, 0)) =
        (busemannLevelMetric (I := I) g hEnorm hγ hd hRic e).inner z v w :=
  let _ : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    hEnorm.isContinuousRiemannianBundle
  let b : M → ℝ := busemann (I := I) γ
  let J : ModelWithCorners ℝ (Topology.Morse.MorseModel (m + 1)) H :=
    I.transContinuousLinearEquiv e
  letI : J.Boundaryless := by
    constructor
    change Set.range (I.transContinuousLinearEquiv e) = Set.univ
    rw [ModelWithCorners.transContinuousLinearEquiv_range, I.range_eq_univ,
      Set.image_univ]
    exact Set.range_eq_univ.mpr e.surjective
  letI : IsManifold J ((⊤ : ℕ∞) : WithTop ℕ∞) M := by
    dsimp [J]
    infer_instance
  let hbJ : ContMDiff J 𝓘(ℝ, ℝ) ((⊤ : ℕ∞) : WithTop ℕ∞) b := by
    exact (ContinuousLinearEquiv.contMDiff_transContinuousLinearEquiv_left
      (I := I) (e := e)).2 (hγ.busemann_contMDiff (I := I) hEnorm hd hRic)
  let hregJ : ∀ x : M, b x = 0 → ¬ Topology.Morse.IsCriticalPointAt J b x := by
    intro x _ hx
    exact mfderiv_busemann_ne_zero (I := I) g hEnorm hγ.positive_ray x
        ((hγ.busemann_contMDiff hEnorm hd hRic).contMDiffAt.mdifferentiableAt (by simp))
      ((Topology.Morse.isCriticalPointAt_transContinuousLinearEquiv_iff I e b x).1 hx)
  letI : ChartedSpace (Topology.Morse.MorseModel m)
      (Topology.Morse.LevelSetSpace b 0) :=
    Topology.Morse.manifoldLevelSetChartedSpace J b 0 hbJ hregJ
  letI : IsManifold (𝓘(ℝ, Topology.Morse.MorseModel m)) (⊤ : ℕ∞)
      (Topology.Morse.LevelSetSpace b 0) :=
    Topology.Morse.manifoldLevelSetIsManifold J b 0 hbJ hregJ
  let Φ := busemannProdDiffeomorph (I := I) g hEnorm hγ hd hRic e
  by
    dsimp only
    intro z t v w
    have hv := mfderiv_busemannProdDiffeomorph (I := I) g hEnorm hγ hd hRic e z t v 0
    have hw := mfderiv_busemannProdDiffeomorph (I := I) g hEnorm hγ hd hRic e z t w 0
    simp only [zero_smul, sub_zero] at hv hw
    refine (congrArg₂ (fun a b ↦ g.inner (Φ (z, t)) a b) hv hw).trans ?_
    change g.inner
        (busemannFlow (I := I) g hEnorm hγ hd hRic (-t) z.1) _ _ =
      (busemannLevelMetric (I := I) g hEnorm hγ hd hRic e).inner z v w
    rw [inner_mfderiv_busemannFlow (I := I) g hEnorm hγ hd hRic]
    exact (busemannLevelMetric_inner (I := I) g hEnorm hγ hd hRic e z v w).symm

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace in
theorem inner_mfderiv_busemannProdDiffeomorph_inr_eq
    [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) (M := M) g)
    {γ : ℝ → M} (hγ : DifferentialGeometry.Geometry.Geodesic.Minimizing.Line.IsMinimizingLine (I := I) g γ)
    (hd : 2 < Module.finrank ℝ E)
    (hRic : RicciBoundedBelow (I := I) g 0)
    {m : ℕ} (e : E ≃L[ℝ] Topology.Morse.MorseModel (m + 1)) :
    let _ : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
      hEnorm.isContinuousRiemannianBundle
    let b : M → ℝ := busemann (I := I) γ
    let J : ModelWithCorners ℝ (Topology.Morse.MorseModel (m + 1)) H :=
      I.transContinuousLinearEquiv e
    letI : J.Boundaryless := by
      constructor
      change Set.range (I.transContinuousLinearEquiv e) = Set.univ
      rw [ModelWithCorners.transContinuousLinearEquiv_range, I.range_eq_univ,
        Set.image_univ]
      exact Set.range_eq_univ.mpr e.surjective
    letI : IsManifold J ((⊤ : ℕ∞) : WithTop ℕ∞) M := by
      dsimp [J]
      infer_instance
    let hbJ : ContMDiff J 𝓘(ℝ, ℝ) ((⊤ : ℕ∞) : WithTop ℕ∞) b := by
      exact (ContinuousLinearEquiv.contMDiff_transContinuousLinearEquiv_left
        (I := I) (e := e)).2 (hγ.busemann_contMDiff (I := I) hEnorm hd hRic)
    let hregJ : ∀ x : M, b x = 0 → ¬ Topology.Morse.IsCriticalPointAt J b x := by
      intro x _ hx
      exact mfderiv_busemann_ne_zero (I := I) g hEnorm hγ.positive_ray x
        ((hγ.busemann_contMDiff hEnorm hd hRic).contMDiffAt.mdifferentiableAt (by simp))
        ((Topology.Morse.isCriticalPointAt_transContinuousLinearEquiv_iff I e b x).1 hx)
    letI : ChartedSpace (Topology.Morse.MorseModel m)
        (Topology.Morse.LevelSetSpace b 0) :=
      Topology.Morse.manifoldLevelSetChartedSpace J b 0 hbJ hregJ
    letI : IsManifold (𝓘(ℝ, Topology.Morse.MorseModel m)) (⊤ : ℕ∞)
        (Topology.Morse.LevelSetSpace b 0) :=
      Topology.Morse.manifoldLevelSetIsManifold J b 0 hbJ hregJ
    let Φ := busemannProdDiffeomorph (I := I) g hEnorm hγ hd hRic e
    ∀ (z : Topology.Morse.LevelSetSpace b 0) (t s r : ℝ),
      g.inner (Φ (z, t))
          (mfderiv
            ((𝓘(ℝ, Topology.Morse.MorseModel m)).prod 𝓘(ℝ, ℝ)) I
            Φ (z, t) (0, s))
          (mfderiv
            ((𝓘(ℝ, Topology.Morse.MorseModel m)).prod 𝓘(ℝ, ℝ)) I
            Φ (z, t) (0, r)) =
        (flatModelMetric ℝ).inner t s r :=
  let _ : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    hEnorm.isContinuousRiemannianBundle
  let b : M → ℝ := busemann (I := I) γ
  let J : ModelWithCorners ℝ (Topology.Morse.MorseModel (m + 1)) H :=
    I.transContinuousLinearEquiv e
  letI : J.Boundaryless := by
    constructor
    change Set.range (I.transContinuousLinearEquiv e) = Set.univ
    rw [ModelWithCorners.transContinuousLinearEquiv_range, I.range_eq_univ,
      Set.image_univ]
    exact Set.range_eq_univ.mpr e.surjective
  letI : IsManifold J ((⊤ : ℕ∞) : WithTop ℕ∞) M := by
    dsimp [J]
    infer_instance
  let hbJ : ContMDiff J 𝓘(ℝ, ℝ) ((⊤ : ℕ∞) : WithTop ℕ∞) b := by
    exact (ContinuousLinearEquiv.contMDiff_transContinuousLinearEquiv_left
      (I := I) (e := e)).2 (hγ.busemann_contMDiff (I := I) hEnorm hd hRic)
  let hregJ : ∀ x : M, b x = 0 → ¬ Topology.Morse.IsCriticalPointAt J b x := by
    intro x _ hx
    exact mfderiv_busemann_ne_zero (I := I) g hEnorm hγ.positive_ray x
        ((hγ.busemann_contMDiff hEnorm hd hRic).contMDiffAt.mdifferentiableAt (by simp))
      ((Topology.Morse.isCriticalPointAt_transContinuousLinearEquiv_iff I e b x).1 hx)
  letI : ChartedSpace (Topology.Morse.MorseModel m)
      (Topology.Morse.LevelSetSpace b 0) :=
    Topology.Morse.manifoldLevelSetChartedSpace J b 0 hbJ hregJ
  letI : IsManifold (𝓘(ℝ, Topology.Morse.MorseModel m)) (⊤ : ℕ∞)
      (Topology.Morse.LevelSetSpace b 0) :=
    Topology.Morse.manifoldLevelSetIsManifold J b 0 hbJ hregJ
  let Φ := busemannProdDiffeomorph (I := I) g hEnorm hγ hd hRic e
  by
    dsimp only
    intro z t s r
    have hs := mfderiv_busemannProdDiffeomorph (I := I) g hEnorm hγ hd hRic e z t 0 s
    have hr := mfderiv_busemannProdDiffeomorph (I := I) g hEnorm hγ hd hRic e z t 0 r
    have hι0 :
        mfderiv (𝓘(ℝ, Topology.Morse.MorseModel m)) I
            (fun x : Topology.Morse.LevelSetSpace b 0 ↦ x.1) z
            (0 : Topology.Morse.MorseModel m) = 0 :=
      map_zero _
    have hF0 :
        mfderiv I I
            (fun y : M ↦ busemannFlow (I := I) g hEnorm hγ hd hRic (-t) y) z.1
            (0 : TangentSpace I z.1) = 0 :=
      map_zero _
    have hs' :
        mfderiv
            ((𝓘(ℝ, Topology.Morse.MorseModel m)).prod 𝓘(ℝ, ℝ)) I
            Φ (z, t) (0, s) =
          (-s) • gradFun (I := I) g b
            (busemannFlow (I := I) g hEnorm hγ hd hRic (-t) z.1) := by
      rw [hs, hι0, hF0, zero_sub, neg_smul]
    have hr' :
        mfderiv
            ((𝓘(ℝ, Topology.Morse.MorseModel m)).prod 𝓘(ℝ, ℝ)) I
            Φ (z, t) (0, r) =
          (-r) • gradFun (I := I) g b
            (busemannFlow (I := I) g hEnorm hγ hd hRic (-t) z.1) := by
      rw [hr, hι0, hF0, zero_sub, neg_smul]
    refine (congrArg₂ (fun a b ↦ g.inner (Φ (z, t)) a b) hs' hr').trans ?_
    change g.inner
        (busemannFlow (I := I) g hEnorm hγ hd hRic (-t) z.1)
        ((-s) • gradFun (I := I) g b
          (busemannFlow (I := I) g hEnorm hγ hd hRic (-t) z.1))
        ((-r) • gradFun (I := I) g b
          (busemannFlow (I := I) g hEnorm hγ hd hRic (-t) z.1)) =
      (flatModelMetric ℝ).inner t s r
    have hbI : ContMDiff I 𝓘(ℝ, ℝ) ((⊤ : ℕ∞) : WithTop ℕ∞) b :=
      hγ.busemann_contMDiff (I := I) hEnorm hd hRic
    have hunit :
        g.inner
            (busemannFlow (I := I) g hEnorm hγ hd hRic (-t) z.1)
            (gradFun (I := I) g b
              (busemannFlow (I := I) g hEnorm hγ hd hRic (-t) z.1))
            (gradFun (I := I) g b
              (busemannFlow (I := I) g hEnorm hγ hd hRic (-t) z.1)) = 1 := by
      simpa only [b, normGradSqFun] using
        normGradSqFun_busemann_eq_one (I := I) g hEnorm hγ.positive_ray
          (busemannFlow (I := I) g hEnorm hγ hd hRic (-t) z.1)
          (hbI.contMDiffAt.mdifferentiableAt (by simp))
    rw [(g.inner _).map_smul, smul_apply,
      (g.inner _ _).map_smul, smul_eq_mul, smul_eq_mul, hunit]
    simp only [flatModelMetric]
    change -s * (-r * 1) = RCLike.re (inner ℝ s r)
    have h := RCLike.inner_apply s r
    have hrw : RCLike.re (inner ℝ s r) =
        RCLike.re (r * (starRingEnd ℝ) s) :=
      congrArg RCLike.re h
    rw [hrw]
    simp
    ring

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace in
theorem inner_mfderiv_busemannProdDiffeomorph_inl_inr_eq
    [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) (M := M) g)
    {γ : ℝ → M} (hγ : DifferentialGeometry.Geometry.Geodesic.Minimizing.Line.IsMinimizingLine (I := I) g γ)
    (hd : 2 < Module.finrank ℝ E)
    (hRic : RicciBoundedBelow (I := I) g 0)
    {m : ℕ} (e : E ≃L[ℝ] Topology.Morse.MorseModel (m + 1)) :
    let _ : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
      hEnorm.isContinuousRiemannianBundle
    let b : M → ℝ := busemann (I := I) γ
    let J : ModelWithCorners ℝ (Topology.Morse.MorseModel (m + 1)) H :=
      I.transContinuousLinearEquiv e
    letI : J.Boundaryless := by
      constructor
      change Set.range (I.transContinuousLinearEquiv e) = Set.univ
      rw [ModelWithCorners.transContinuousLinearEquiv_range, I.range_eq_univ,
        Set.image_univ]
      exact Set.range_eq_univ.mpr e.surjective
    letI : IsManifold J ((⊤ : ℕ∞) : WithTop ℕ∞) M := by
      dsimp [J]
      infer_instance
    let hbJ : ContMDiff J 𝓘(ℝ, ℝ) ((⊤ : ℕ∞) : WithTop ℕ∞) b := by
      exact (ContinuousLinearEquiv.contMDiff_transContinuousLinearEquiv_left
        (I := I) (e := e)).2 (hγ.busemann_contMDiff (I := I) hEnorm hd hRic)
    let hregJ : ∀ x : M, b x = 0 → ¬ Topology.Morse.IsCriticalPointAt J b x := by
      intro x _ hx
      exact mfderiv_busemann_ne_zero (I := I) g hEnorm hγ.positive_ray x
        ((hγ.busemann_contMDiff hEnorm hd hRic).contMDiffAt.mdifferentiableAt (by simp))
        ((Topology.Morse.isCriticalPointAt_transContinuousLinearEquiv_iff I e b x).1 hx)
    letI : ChartedSpace (Topology.Morse.MorseModel m)
        (Topology.Morse.LevelSetSpace b 0) :=
      Topology.Morse.manifoldLevelSetChartedSpace J b 0 hbJ hregJ
    letI : IsManifold (𝓘(ℝ, Topology.Morse.MorseModel m)) (⊤ : ℕ∞)
        (Topology.Morse.LevelSetSpace b 0) :=
      Topology.Morse.manifoldLevelSetIsManifold J b 0 hbJ hregJ
    let Φ := busemannProdDiffeomorph (I := I) g hEnorm hγ hd hRic e
    ∀ (z : Topology.Morse.LevelSetSpace b 0) (t s : ℝ)
        (v : Topology.Morse.MorseModel m),
      g.inner (Φ (z, t))
          (mfderiv
            ((𝓘(ℝ, Topology.Morse.MorseModel m)).prod 𝓘(ℝ, ℝ)) I
            Φ (z, t) (v, 0))
          (mfderiv
            ((𝓘(ℝ, Topology.Morse.MorseModel m)).prod 𝓘(ℝ, ℝ)) I
            Φ (z, t) (0, s)) = 0 :=
  let _ : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    hEnorm.isContinuousRiemannianBundle
  let b : M → ℝ := busemann (I := I) γ
  let J : ModelWithCorners ℝ (Topology.Morse.MorseModel (m + 1)) H :=
    I.transContinuousLinearEquiv e
  letI : J.Boundaryless := by
    constructor
    change Set.range (I.transContinuousLinearEquiv e) = Set.univ
    rw [ModelWithCorners.transContinuousLinearEquiv_range, I.range_eq_univ,
      Set.image_univ]
    exact Set.range_eq_univ.mpr e.surjective
  letI : IsManifold J ((⊤ : ℕ∞) : WithTop ℕ∞) M := by
    dsimp [J]
    infer_instance
  let hbJ : ContMDiff J 𝓘(ℝ, ℝ) ((⊤ : ℕ∞) : WithTop ℕ∞) b := by
    exact (ContinuousLinearEquiv.contMDiff_transContinuousLinearEquiv_left
      (I := I) (e := e)).2 (hγ.busemann_contMDiff (I := I) hEnorm hd hRic)
  let hregJ : ∀ x : M, b x = 0 → ¬ Topology.Morse.IsCriticalPointAt J b x := by
    intro x _ hx
    exact mfderiv_busemann_ne_zero (I := I) g hEnorm hγ.positive_ray x
        ((hγ.busemann_contMDiff hEnorm hd hRic).contMDiffAt.mdifferentiableAt (by simp))
      ((Topology.Morse.isCriticalPointAt_transContinuousLinearEquiv_iff I e b x).1 hx)
  letI : ChartedSpace (Topology.Morse.MorseModel m)
      (Topology.Morse.LevelSetSpace b 0) :=
    Topology.Morse.manifoldLevelSetChartedSpace J b 0 hbJ hregJ
  letI : IsManifold (𝓘(ℝ, Topology.Morse.MorseModel m)) (⊤ : ℕ∞)
      (Topology.Morse.LevelSetSpace b 0) :=
    Topology.Morse.manifoldLevelSetIsManifold J b 0 hbJ hregJ
  let Φ := busemannProdDiffeomorph (I := I) g hEnorm hγ hd hRic e
  by
    dsimp only
    intro z t s v
    let incl : Topology.Morse.LevelSetSpace b 0 → M := fun x ↦ x.1
    let F : M → M := fun y ↦
      busemannFlow (I := I) g hEnorm hγ hd hRic (-t) y
    let u : TangentSpace I z.1 :=
      mfderiv (𝓘(ℝ, Topology.Morse.MorseModel m)) I incl z v
    have hv := mfderiv_busemannProdDiffeomorph (I := I) g hEnorm hγ hd hRic e z t v 0
    simp only [zero_smul, sub_zero] at hv
    have hs := mfderiv_busemannProdDiffeomorph (I := I) g hEnorm hγ hd hRic e z t 0 s
    have hs' :
        mfderiv
            ((𝓘(ℝ, Topology.Morse.MorseModel m)).prod 𝓘(ℝ, ℝ)) I
            Φ (z, t) (0, s) =
          (-s) • gradFun (I := I) g b (F z.1) := by
      rw [hs]
      change mfderiv I I F z.1
            (mfderiv (𝓘(ℝ, Topology.Morse.MorseModel m)) I incl z 0) -
          s • gradFun (I := I) g b (F z.1) =
        (-s) • gradFun (I := I) g b (F z.1)
      simp only [map_zero, zero_sub, neg_smul]
    have hbI : ContMDiff I 𝓘(ℝ, ℝ) ((⊤ : ℕ∞) : WithTop ℕ∞) b :=
      hγ.busemann_contMDiff (I := I) hEnorm hd hRic
    have hFI : ContMDiff I I ((⊤ : ℕ∞) : WithTop ℕ∞) F := by
      exact (contMDiff_busemannFlow (I := I) g hEnorm hγ hd hRic).comp
        (contMDiff_const.prodMk contMDiff_id)
    have hlevelJ : ContMDiff (𝓘(ℝ, Topology.Morse.MorseModel m)) J
        ((⊤ : ℕ∞) : WithTop ℕ∞) incl :=
      Topology.Morse.contMDiff_levelSetInclusion J b 0 hbJ hregJ
    have hlevelI : ContMDiff (𝓘(ℝ, Topology.Morse.MorseModel m)) I
        ((⊤ : ℕ∞) : WithTop ℕ∞) incl :=
      (ContinuousLinearEquiv.contMDiff_transContinuousLinearEquiv_right
        (I := I) (e := e)).1 hlevelJ
    have hflowValue : b ∘ F = fun y : M ↦ b y + (-t) := by
      funext y
      dsimp [b, F]
      rw [busemann_busemannFlow (I := I) g hEnorm hγ hd hRic]
    have hadd :
        mfderiv I 𝓘(ℝ, ℝ) (fun y : M ↦ b y + (-t)) z.1 =
          mfderiv I 𝓘(ℝ, ℝ) b z.1 := by
      change mfderiv I 𝓘(ℝ, ℝ) (b + fun _ : M ↦ (-t)) z.1 =
        mfderiv I 𝓘(ℝ, ℝ) b z.1
      rw [mfderiv_add
        (hbI.contMDiffAt.mdifferentiableAt (by simp)) mdifferentiableAt_const,
        mfderiv_const]
      exact add_zero _
    have hmove :
        mfderiv I 𝓘(ℝ, ℝ) b (F z.1)
            (mfderiv I I F z.1 u) =
          mfderiv I 𝓘(ℝ, ℝ) b z.1 u := by
      have hchain := mfderiv_comp_apply
        (I := I) (I' := I) (I'' := 𝓘(ℝ, ℝ))
        (x := z.1) (g := b) (f := F)
        (hbI.contMDiffAt.mdifferentiableAt (by simp))
        (hFI.contMDiffAt.mdifferentiableAt (by simp)) u
      rw [hflowValue, hadd] at hchain
      exact hchain.symm
    have hlevelValue : b ∘ incl =
        fun _ : Topology.Morse.LevelSetSpace b 0 ↦ (0 : ℝ) := by
      funext x
      exact x.property
    have hzero : mfderiv I 𝓘(ℝ, ℝ) b z.1 u = 0 := by
      have hchain := mfderiv_comp_apply
        (I := 𝓘(ℝ, Topology.Morse.MorseModel m)) (I' := I)
        (I'' := 𝓘(ℝ, ℝ)) (x := z) (g := b) (f := incl)
        (hbI.contMDiffAt.mdifferentiableAt (by simp))
        (hlevelI.contMDiffAt.mdifferentiableAt (by simp)) v
      rw [hlevelValue, mfderiv_const] at hchain
      exact hchain.symm
    refine (congrArg₂ (fun a b ↦ g.inner (Φ (z, t)) a b) hv hs').trans ?_
    change g.inner (F z.1) (mfderiv I I F z.1 u)
        ((-s) • gradFun (I := I) g b (F z.1)) = 0
    rw [(g.inner _ _).map_smul, smul_eq_mul,
      inner_gradFun_right (I := I), hmove, hzero]
    exact mul_zero _

def splitModelEquiv
    (hd : 2 < Module.finrank ℝ E) :
    E ≃L[ℝ] Topology.Morse.MorseModel
      (Module.finrank ℝ E - 1 + 1) := by
  apply ContinuousLinearEquiv.ofFinrankEq
  rw [Module.finrank_fin_fun]
  omega

private theorem inner_add_blocks
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (B : V →L[ℝ] V →L[ℝ] ℝ) (a b c d : V) (A D : ℝ)
    (hac : B a c = A) (had : B a d = 0)
    (hbc : B b c = 0) (hbd : B b d = D) :
    B (a + b) (c + d) = A + D := by
  rw [B.map_add, add_apply,
    (B a).map_add, (B b).map_add, hac, had, hbc, hbd]
  simp

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace in
theorem inner_mfderiv_busemannProdDiffeomorph
    [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) (M := M) g)
    {γ : ℝ → M} (hγ : DifferentialGeometry.Geometry.Geodesic.Minimizing.Line.IsMinimizingLine (I := I) g γ)
    (hd : 2 < Module.finrank ℝ E)
    (hRic : RicciBoundedBelow (I := I) g 0)
    {m : ℕ} (e : E ≃L[ℝ] Topology.Morse.MorseModel (m + 1)) :
    let _ : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
      hEnorm.isContinuousRiemannianBundle
    let b : M → ℝ := busemann (I := I) γ
    let J : ModelWithCorners ℝ (Topology.Morse.MorseModel (m + 1)) H :=
      I.transContinuousLinearEquiv e
    letI : J.Boundaryless := by
      constructor
      change Set.range (I.transContinuousLinearEquiv e) = Set.univ
      rw [ModelWithCorners.transContinuousLinearEquiv_range, I.range_eq_univ,
        Set.image_univ]
      exact Set.range_eq_univ.mpr e.surjective
    letI : IsManifold J ((⊤ : ℕ∞) : WithTop ℕ∞) M := by
      dsimp [J]
      infer_instance
    let hbJ : ContMDiff J 𝓘(ℝ, ℝ) ((⊤ : ℕ∞) : WithTop ℕ∞) b := by
      exact (ContinuousLinearEquiv.contMDiff_transContinuousLinearEquiv_left
        (I := I) (e := e)).2 (hγ.busemann_contMDiff (I := I) hEnorm hd hRic)
    let hregJ : ∀ x : M, b x = 0 → ¬ Topology.Morse.IsCriticalPointAt J b x := by
      intro x _ hx
      exact mfderiv_busemann_ne_zero (I := I) g hEnorm hγ.positive_ray x
        ((hγ.busemann_contMDiff hEnorm hd hRic).contMDiffAt.mdifferentiableAt (by simp))
        ((Topology.Morse.isCriticalPointAt_transContinuousLinearEquiv_iff I e b x).1 hx)
    letI : ChartedSpace (Topology.Morse.MorseModel m)
        (Topology.Morse.LevelSetSpace b 0) :=
      Topology.Morse.manifoldLevelSetChartedSpace J b 0 hbJ hregJ
    letI : IsManifold (𝓘(ℝ, Topology.Morse.MorseModel m)) (⊤ : ℕ∞)
        (Topology.Morse.LevelSetSpace b 0) :=
      Topology.Morse.manifoldLevelSetIsManifold J b 0 hbJ hregJ
    let Φ := busemannProdDiffeomorph (I := I) g hEnorm hγ hd hRic e
    ∀ (z : Topology.Morse.LevelSetSpace b 0) (t : ℝ)
        (v w : Topology.Morse.MorseModel m) (s r : ℝ),
      g.inner (Φ (z, t))
          (mfderiv ((𝓘(ℝ, Topology.Morse.MorseModel m)).prod 𝓘(ℝ, ℝ)) I
            Φ (z, t) (v, s))
          (mfderiv ((𝓘(ℝ, Topology.Morse.MorseModel m)).prod 𝓘(ℝ, ℝ)) I
            Φ (z, t) (w, r)) =
        (busemannLevelMetric (I := I) g hEnorm hγ hd hRic e).inner z v w +
          (flatModelMetric ℝ).inner t s r :=
  let _ : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    hEnorm.isContinuousRiemannianBundle
  let b : M → ℝ := busemann (I := I) γ
  let J : ModelWithCorners ℝ (Topology.Morse.MorseModel (m + 1)) H :=
    I.transContinuousLinearEquiv e
  letI : J.Boundaryless := by
    constructor
    change Set.range (I.transContinuousLinearEquiv e) = Set.univ
    rw [ModelWithCorners.transContinuousLinearEquiv_range, I.range_eq_univ,
      Set.image_univ]
    exact Set.range_eq_univ.mpr e.surjective
  letI : IsManifold J ((⊤ : ℕ∞) : WithTop ℕ∞) M := by
    dsimp [J]
    infer_instance
  let hbJ : ContMDiff J 𝓘(ℝ, ℝ) ((⊤ : ℕ∞) : WithTop ℕ∞) b := by
    exact (ContinuousLinearEquiv.contMDiff_transContinuousLinearEquiv_left
      (I := I) (e := e)).2 (hγ.busemann_contMDiff (I := I) hEnorm hd hRic)
  let hregJ : ∀ x : M, b x = 0 → ¬ Topology.Morse.IsCriticalPointAt J b x := by
    intro x _ hx
    exact mfderiv_busemann_ne_zero (I := I) g hEnorm hγ.positive_ray x
        ((hγ.busemann_contMDiff hEnorm hd hRic).contMDiffAt.mdifferentiableAt (by simp))
      ((Topology.Morse.isCriticalPointAt_transContinuousLinearEquiv_iff I e b x).1 hx)
  letI : ChartedSpace (Topology.Morse.MorseModel m)
      (Topology.Morse.LevelSetSpace b 0) :=
    Topology.Morse.manifoldLevelSetChartedSpace J b 0 hbJ hregJ
  letI : IsManifold (𝓘(ℝ, Topology.Morse.MorseModel m)) (⊤ : ℕ∞)
      (Topology.Morse.LevelSetSpace b 0) :=
    Topology.Morse.manifoldLevelSetIsManifold J b 0 hbJ hregJ
  let Φ := busemannProdDiffeomorph (I := I) g hEnorm hγ hd hRic e
  by
    dsimp only
    intro z t v w s r
    let L : Topology.Morse.MorseModel m × ℝ →L[ℝ] TangentSpace I (Φ (z, t)) :=
      mfderiv ((𝓘(ℝ, Topology.Morse.MorseModel m)).prod 𝓘(ℝ, ℝ)) I Φ (z, t)
    have hvs : L (v, s) = L (v, 0) + L (0, s) := by
      exact (congrArg L (show (v, s) = (v, 0) + (0, s) by simp)).trans
        (L.map_add (v, 0) (0, s))
    have hwr : L (w, r) = L (w, 0) + L (0, r) := by
      exact (congrArg L (show (w, r) = (w, 0) + (0, r) by simp)).trans
        (L.map_add (w, 0) (0, r))
    have hcross : g.inner (Φ (z, t)) (L (0, s)) (L (w, 0)) = 0 :=
      (g.symm _ _ _).trans
        (inner_mfderiv_busemannProdDiffeomorph_inl_inr_eq
          (I := I) g hEnorm hγ hd hRic e z t s w)
    exact (congrArg₂ (fun x y ↦ g.inner (Φ (z, t)) x y) hvs hwr).trans
      (inner_add_blocks (g.inner (Φ (z, t))) _ _ _ _ _ _
        (inner_mfderiv_busemannProdDiffeomorph_inl_eq
          (I := I) g hEnorm hγ hd hRic e z t v w)
        (inner_mfderiv_busemannProdDiffeomorph_inl_inr_eq
          (I := I) g hEnorm hγ hd hRic e z t r v)
        hcross
        (inner_mfderiv_busemannProdDiffeomorph_inr_eq
          (I := I) g hEnorm hγ hd hRic e z t s r))

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace in
theorem pullbackMetricCross_busemannProdDiffeomorph
    [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) (M := M) g)
    {γ : ℝ → M} (hγ : DifferentialGeometry.Geometry.Geodesic.Minimizing.Line.IsMinimizingLine (I := I) g γ)
    (hd : 2 < Module.finrank ℝ E)
    (hRic : RicciBoundedBelow (I := I) g 0)
    {m : ℕ} (e : E ≃L[ℝ] Topology.Morse.MorseModel (m + 1)) :
    let _ : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
      hEnorm.isContinuousRiemannianBundle
    let b : M → ℝ := busemann (I := I) γ
    let J : ModelWithCorners ℝ (Topology.Morse.MorseModel (m + 1)) H :=
      I.transContinuousLinearEquiv e
    letI : J.Boundaryless := by
      constructor
      change Set.range (I.transContinuousLinearEquiv e) = Set.univ
      rw [ModelWithCorners.transContinuousLinearEquiv_range, I.range_eq_univ,
        Set.image_univ]
      exact Set.range_eq_univ.mpr e.surjective
    letI : IsManifold J ((⊤ : ℕ∞) : WithTop ℕ∞) M := by
      dsimp [J]
      infer_instance
    let hbJ : ContMDiff J 𝓘(ℝ, ℝ) ((⊤ : ℕ∞) : WithTop ℕ∞) b := by
      exact (ContinuousLinearEquiv.contMDiff_transContinuousLinearEquiv_left
        (I := I) (e := e)).2 (hγ.busemann_contMDiff (I := I) hEnorm hd hRic)
    let hregJ : ∀ x : M, b x = 0 → ¬ Topology.Morse.IsCriticalPointAt J b x := by
      intro x _ hx
      exact mfderiv_busemann_ne_zero (I := I) g hEnorm hγ.positive_ray x
        ((hγ.busemann_contMDiff hEnorm hd hRic).contMDiffAt.mdifferentiableAt (by simp))
        ((Topology.Morse.isCriticalPointAt_transContinuousLinearEquiv_iff I e b x).1 hx)
    letI : ChartedSpace (Topology.Morse.MorseModel m)
        (Topology.Morse.LevelSetSpace b 0) :=
      Topology.Morse.manifoldLevelSetChartedSpace J b 0 hbJ hregJ
    letI : IsManifold (𝓘(ℝ, Topology.Morse.MorseModel m)) (⊤ : ℕ∞)
        (Topology.Morse.LevelSetSpace b 0) :=
      Topology.Morse.manifoldLevelSetIsManifold J b 0 hbJ hregJ
    letI : T2Space (Topology.Morse.LevelSetSpace b 0) := inferInstance
    let Φ := busemannProdDiffeomorph (I := I) g hEnorm hγ hd hRic e
    DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross
        (I := (𝓘(ℝ, Topology.Morse.MorseModel m)).prod 𝓘(ℝ, ℝ))
        (J := I) g Φ =
      SmoothRiemannianMetric.prod (I := 𝓘(ℝ, Topology.Morse.MorseModel m)) (J := 𝓘(ℝ, ℝ))
        (busemannLevelMetric (I := I) g hEnorm hγ hd hRic e)
        (flatModelMetric ℝ) :=
  let _ : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    hEnorm.isContinuousRiemannianBundle
  let b : M → ℝ := busemann (I := I) γ
  let J : ModelWithCorners ℝ (Topology.Morse.MorseModel (m + 1)) H :=
    I.transContinuousLinearEquiv e
  letI : J.Boundaryless := by
    constructor
    change Set.range (I.transContinuousLinearEquiv e) = Set.univ
    rw [ModelWithCorners.transContinuousLinearEquiv_range, I.range_eq_univ,
      Set.image_univ]
    exact Set.range_eq_univ.mpr e.surjective
  letI : IsManifold J ((⊤ : ℕ∞) : WithTop ℕ∞) M := by
    dsimp [J]
    infer_instance
  let hbJ : ContMDiff J 𝓘(ℝ, ℝ) ((⊤ : ℕ∞) : WithTop ℕ∞) b := by
    exact (ContinuousLinearEquiv.contMDiff_transContinuousLinearEquiv_left
      (I := I) (e := e)).2 (hγ.busemann_contMDiff (I := I) hEnorm hd hRic)
  let hregJ : ∀ x : M, b x = 0 → ¬ Topology.Morse.IsCriticalPointAt J b x := by
    intro x _ hx
    exact mfderiv_busemann_ne_zero (I := I) g hEnorm hγ.positive_ray x
        ((hγ.busemann_contMDiff hEnorm hd hRic).contMDiffAt.mdifferentiableAt (by simp))
      ((Topology.Morse.isCriticalPointAt_transContinuousLinearEquiv_iff I e b x).1 hx)
  letI : ChartedSpace (Topology.Morse.MorseModel m)
      (Topology.Morse.LevelSetSpace b 0) :=
    Topology.Morse.manifoldLevelSetChartedSpace J b 0 hbJ hregJ
  letI : IsManifold (𝓘(ℝ, Topology.Morse.MorseModel m)) (⊤ : ℕ∞)
      (Topology.Morse.LevelSetSpace b 0) :=
    Topology.Morse.manifoldLevelSetIsManifold J b 0 hbJ hregJ
  letI : T2Space (Topology.Morse.LevelSetSpace b 0) := inferInstance
  let Φ := busemannProdDiffeomorph (I := I) g hEnorm hγ hd hRic e
  by
    dsimp only
    apply SmoothRiemannianMetric.ext_inner
    intro p v w
    exact (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross_inner g
      (busemannProdDiffeomorph (I := I) g hEnorm hγ hd hRic e) p v w).trans
      ((inner_mfderiv_busemannProdDiffeomorph (I := I) g hEnorm hγ hd hRic e
        p.1 p.2 v.1 w.1 v.2 w.2).trans
        (SmoothRiemannianMetric.prod_inner _ _ p v w).symm)

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace in
theorem pullbackMetricCross_busemannProdDiffeomorph_finrank
    [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) (M := M) g)
    {γ : ℝ → M} (hγ : DifferentialGeometry.Geometry.Geodesic.Minimizing.Line.IsMinimizingLine (I := I) g γ)
    (hd : 2 < Module.finrank ℝ E)
    (hRic : RicciBoundedBelow (I := I) g 0) :
    let d := Module.finrank ℝ E
    let m := d - 1
    let e := splitModelEquiv (E := E) hd
    let _ : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
      hEnorm.isContinuousRiemannianBundle
    let b : M → ℝ := busemann (I := I) γ
    let J : ModelWithCorners ℝ (Topology.Morse.MorseModel (m + 1)) H :=
      I.transContinuousLinearEquiv e
    letI : J.Boundaryless := by
      constructor
      change Set.range (I.transContinuousLinearEquiv e) = Set.univ
      rw [ModelWithCorners.transContinuousLinearEquiv_range, I.range_eq_univ,
        Set.image_univ]
      exact Set.range_eq_univ.mpr e.surjective
    letI : IsManifold J ((⊤ : ℕ∞) : WithTop ℕ∞) M := by
      dsimp [J]
      infer_instance
    let hbJ : ContMDiff J 𝓘(ℝ, ℝ) ((⊤ : ℕ∞) : WithTop ℕ∞) b := by
      exact (ContinuousLinearEquiv.contMDiff_transContinuousLinearEquiv_left
        (I := I) (e := e)).2 (hγ.busemann_contMDiff (I := I) hEnorm hd hRic)
    let hregJ : ∀ x : M, b x = 0 → ¬ Topology.Morse.IsCriticalPointAt J b x := by
      intro x _ hx
      exact mfderiv_busemann_ne_zero (I := I) g hEnorm hγ.positive_ray x
        ((hγ.busemann_contMDiff hEnorm hd hRic).contMDiffAt.mdifferentiableAt (by simp))
        ((Topology.Morse.isCriticalPointAt_transContinuousLinearEquiv_iff I e b x).1 hx)
    letI : ChartedSpace (Topology.Morse.MorseModel m)
        (Topology.Morse.LevelSetSpace b 0) :=
      Topology.Morse.manifoldLevelSetChartedSpace J b 0 hbJ hregJ
    letI : IsManifold (𝓘(ℝ, Topology.Morse.MorseModel m)) (⊤ : ℕ∞)
        (Topology.Morse.LevelSetSpace b 0) :=
      Topology.Morse.manifoldLevelSetIsManifold J b 0 hbJ hregJ
    letI : T2Space (Topology.Morse.LevelSetSpace b 0) := inferInstance
    let Φ := busemannProdDiffeomorph (I := I) g hEnorm hγ hd hRic e
    DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross
        (I := (𝓘(ℝ, Topology.Morse.MorseModel m)).prod 𝓘(ℝ, ℝ))
        (J := I) g Φ =
      SmoothRiemannianMetric.prod (I := 𝓘(ℝ, Topology.Morse.MorseModel m)) (J := 𝓘(ℝ, ℝ))
        (busemannLevelMetric (I := I) g hEnorm hγ hd hRic e)
        (flatModelMetric ℝ) := by
  exact pullbackMetricCross_busemannProdDiffeomorph (I := I) g hEnorm hγ hd hRic
    (splitModelEquiv (E := E) hd)

end DifferentialGeometry
