module

public import DifferentialGeometry.Geometry.Comparison.Busemann.Ray.BusemannSmooth
public import DifferentialGeometry.Geometry.Comparison.Splitting.AffineZeroLevelMetric

public section

section

set_option autoImplicit false

noncomputable section

open Bundle Manifold MeasureTheory Set
open scoped Topology ContDiff Manifold ENNReal
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Metric.TensorInner.Tangent

namespace DifferentialGeometry.Geometry.Comparison.Splitting

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

section Distance

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [IsManifold J ∞ N]

private theorem edistOf_le_of_differential_contracting
    (g : SmoothRiemannianMetric I M) (h : SmoothRiemannianMetric J N)
    (f : M → N) (hf : ContMDiff I J ∞ f)
    (hmetric : ∀ x v, h.inner (f x) (mfderiv I J f x v) (mfderiv I J f x v) ≤
      g.inner x v v) (x y : M) :
    riemannianEDistOf (I := J) h (f x) (f y) ≤ riemannianEDistOf (I := I) g x y :=
  DifferentialGeometry.Geometry.Metric.edistOf_le_of_differential_contracting
    (g := g) (h := h) (f := f) hf hmetric x y

end Distance

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [SigmaCompactSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]

variable (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) (M := M) g)
  {b : M → ℝ} (hb : ContMDiff I 𝓘(ℝ, ℝ) ∞ b)
  (hunit : ∀ p, g.inner p (gradientFun (I := I) g b p) (gradientFun (I := I) g b p) = 1)
  (hH : ∀ p, hessFun (I := I) g b p = 0)

theorem affineZeroLevelRetraction_metric_decomposition (p₀ : {q : M // b q = 0}) :
    let _ := affineZeroLevelChartedSpace (I := I) g hEnorm hb hunit hH p₀
    let _ := affineZeroLevel_isManifold (I := I) g hEnorm hb hunit hH p₀
    ∀ (x : M) (v : TangentSpace I x),
      (affineZeroLevelMetric (I := I) g hEnorm hb hunit hH p₀).inner
        (affineZeroLevelRetraction (I := I) g hEnorm hb hunit hH x)
        (mfderiv I 𝓘(ℝ, affineFunctionKernel (I := I) b p₀.1)
          (affineZeroLevelRetraction (I := I) g hEnorm hb hunit hH) x v)
        (mfderiv I 𝓘(ℝ, affineFunctionKernel (I := I) b p₀.1)
          (affineZeroLevelRetraction (I := I) g hEnorm hb hunit hH) x v) +
        (mvfderiv (I := I) b x v) ^ 2 = g.inner x v v := by
  let _ := affineZeroLevelChartedSpace (I := I) g hEnorm hb hunit hH p₀
  let _ := affineZeroLevel_isManifold (I := I) g hEnorm hb hunit hH p₀
  change ∀ (x : M) (v : TangentSpace I x),
    (affineZeroLevelMetric (I := I) g hEnorm hb hunit hH p₀).inner
      (affineZeroLevelRetraction (I := I) g hEnorm hb hunit hH x)
      (mfderiv I 𝓘(ℝ, affineFunctionKernel (I := I) b p₀.1)
        (affineZeroLevelRetraction (I := I) g hEnorm hb hunit hH) x v)
      (mfderiv I 𝓘(ℝ, affineFunctionKernel (I := I) b p₀.1)
        (affineZeroLevelRetraction (I := I) g hEnorm hb hunit hH) x v) +
      (mvfderiv (I := I) b x v) ^ 2 = g.inner x v v
  intro x v
  let K := affineFunctionKernel (I := I) b p₀.1
  let Φ := affineFunctionZeroLevelDiffeomorph (I := I) g hEnorm hb hunit hH p₀
  let r := affineZeroLevelRetraction (I := I) g hEnorm hb hunit hH
  let z := Φ.symm x
  let Z := mfderiv I (𝓘(ℝ, K).prod 𝓘(ℝ, ℝ)) Φ.symm x v
  have hZ : Z = (mfderiv I 𝓘(ℝ, K) r x v, mvfderiv (I := I) b x v) := by
    change (mfderiv I (𝓘(ℝ, K).prod 𝓘(ℝ, ℝ)) (fun y => (r y, b y)) x) v = _
    rw [mfderiv_prodMk
      ((affineZeroLevelRetraction_contMDiff (I := I) g hEnorm hb hunit hH p₀).mdifferentiable
        (by simp) x) (hb.mdifferentiable (by simp) x)]
    rfl
  have hback := mfderiv_comp_apply x
    (Φ.contMDiff.mdifferentiable (by simp) z) (Φ.symm.contMDiff.mdifferentiable (by simp) x) v
  have hid : (Φ : {q : M // b q = 0} × ℝ → M) ∘ Φ.symm = id :=
    funext Φ.apply_symm_apply
  rw [hid, mfderiv_id] at hback
  have hm := affineFunctionZeroLevelDiffeomorph_preserves_product_metric
    (I := I) g hEnorm hb hunit hH p₀ z.1 Z.1 Z.1 z.2 Z.2 Z.2
  have hpair : (Z.1, Z.2) = Z := rfl
  rw [hpair] at hm
  have heval : g.inner (Φ z)
      (mfderiv (𝓘(ℝ, K).prod 𝓘(ℝ, ℝ)) I Φ z Z)
      (mfderiv (𝓘(ℝ, K).prod 𝓘(ℝ, ℝ)) I Φ z Z) = g.inner x v v := by
    rw [← hback]
    exact congrArg (fun q => g.inner q v v) (Φ.apply_symm_apply x)
  have hout := hm.symm.trans heval
  rw [hZ] at hout
  simpa only [z, Φ, r, K, sq] using! hout

theorem affineZeroLevelRetraction_metric_le (p₀ : {q : M // b q = 0}) :
    let _ := affineZeroLevelChartedSpace (I := I) g hEnorm hb hunit hH p₀
    let _ := affineZeroLevel_isManifold (I := I) g hEnorm hb hunit hH p₀
    ∀ (x : M) (v : TangentSpace I x),
      (affineZeroLevelMetric (I := I) g hEnorm hb hunit hH p₀).inner
        (affineZeroLevelRetraction (I := I) g hEnorm hb hunit hH x)
        (mfderiv I 𝓘(ℝ, affineFunctionKernel (I := I) b p₀.1)
          (affineZeroLevelRetraction (I := I) g hEnorm hb hunit hH) x v)
        (mfderiv I 𝓘(ℝ, affineFunctionKernel (I := I) b p₀.1)
          (affineZeroLevelRetraction (I := I) g hEnorm hb hunit hH) x v) ≤ g.inner x v v := by
  let _ := affineZeroLevelChartedSpace (I := I) g hEnorm hb hunit hH p₀
  let _ := affineZeroLevel_isManifold (I := I) g hEnorm hb hunit hH p₀
  change ∀ (x : M) (v : TangentSpace I x),
    (affineZeroLevelMetric (I := I) g hEnorm hb hunit hH p₀).inner
      (affineZeroLevelRetraction (I := I) g hEnorm hb hunit hH x)
      (mfderiv I 𝓘(ℝ, affineFunctionKernel (I := I) b p₀.1)
        (affineZeroLevelRetraction (I := I) g hEnorm hb hunit hH) x v)
      (mfderiv I 𝓘(ℝ, affineFunctionKernel (I := I) b p₀.1)
        (affineZeroLevelRetraction (I := I) g hEnorm hb hunit hH) x v) ≤ g.inner x v v
  intro x v
  have h := affineZeroLevelRetraction_metric_decomposition (I := I) g hEnorm hb hunit hH p₀ x v
  nlinarith [sq_nonneg (mvfderiv (I := I) b x v)]

theorem affineZeroLevelMetric_edist_eq (p₀ : {q : M // b q = 0}) :
    let _ := affineZeroLevelChartedSpace (I := I) g hEnorm hb hunit hH p₀
    let _ := affineZeroLevel_isManifold (I := I) g hEnorm hb hunit hH p₀
    ∀ p q : {q : M // b q = 0},
      riemannianEDistOf (I := 𝓘(ℝ, affineFunctionKernel (I := I) b p₀.1))
        (affineZeroLevelMetric (I := I) g hEnorm hb hunit hH p₀) p q = edist p.1 q.1 := by
  let _ := affineZeroLevelChartedSpace (I := I) g hEnorm hb hunit hH p₀
  let _ := affineZeroLevel_isManifold (I := I) g hEnorm hb hunit hH p₀
  change ∀ p q : {q : M // b q = 0},
    riemannianEDistOf (I := 𝓘(ℝ, affineFunctionKernel (I := I) b p₀.1))
      (affineZeroLevelMetric (I := I) g hEnorm hb hunit hH p₀) p q = edist p.1 q.1
  intro p q
  let h := affineZeroLevelMetric (I := I) g hEnorm hb hunit hH p₀
  have hambient : riemannianEDistOf (I := I) g p.1 q.1 = edist p.1 q.1 :=
    (riemannianEDistOf_eq_riemannianEDist (I := I) g hEnorm p.1 q.1).trans
      (IsRiemannianManifold.out (I := I) p.1 q.1).symm
  rw [← hambient]
  apply le_antisymm
  · have hc := edistOf_le_of_differential_contracting g h
      (affineZeroLevelRetraction (I := I) g hEnorm hb hunit hH)
      (affineZeroLevelRetraction_contMDiff (I := I) g hEnorm hb hunit hH p₀)
      (affineZeroLevelRetraction_metric_le (I := I) g hEnorm hb hunit hH p₀) p.1 q.1
    simpa only [affineZeroLevelRetraction_inclusion] using hc
  · exact edistOf_le_of_differential_contracting h g Subtype.val
      (affineZeroLevel_inclusion_contMDiff (I := I) g hEnorm hb hunit hH p₀)
      (fun x v => (affineZeroLevelMetric_inner (I := I) g hEnorm hb hunit hH p₀ x v v).symm.le)
      p q

theorem affineZeroLevelMetric_isRiemannianManifold (p₀ : {q : M // b q = 0}) :
    let _ := affineZeroLevelChartedSpace (I := I) g hEnorm hb hunit hH p₀
    let _ := affineZeroLevel_isManifold (I := I) g hEnorm hb hunit hH p₀
    let _ : RiemannianBundle
        (TangentSpace 𝓘(ℝ, affineFunctionKernel (I := I) b p₀.1) : {q : M // b q = 0} → Type _) :=
      ⟨(affineZeroLevelMetric (I := I) g hEnorm hb hunit hH p₀).toRiemannianMetric⟩
    IsRiemannianManifold 𝓘(ℝ, affineFunctionKernel (I := I) b p₀.1) {q : M // b q = 0} := by
  let _ := affineZeroLevelChartedSpace (I := I) g hEnorm hb hunit hH p₀
  let _ := affineZeroLevel_isManifold (I := I) g hEnorm hb hunit hH p₀
  let _ : RiemannianBundle
      (TangentSpace 𝓘(ℝ, affineFunctionKernel (I := I) b p₀.1) : {q : M // b q = 0} → Type _) :=
    ⟨(affineZeroLevelMetric (I := I) g hEnorm hb hunit hH p₀).toRiemannianMetric⟩
  change IsRiemannianManifold 𝓘(ℝ, affineFunctionKernel (I := I) b p₀.1) {q : M // b q = 0}
  refine ⟨fun p q => ?_⟩
  exact (affineZeroLevelMetric_edist_eq (I := I) g hEnorm hb hunit hH p₀ p q).symm

theorem affineZeroLevelMetric_complete (p₀ : {q : M // b q = 0}) :
    let _ := affineZeroLevelChartedSpace (I := I) g hEnorm hb hunit hH p₀
    let _ := affineZeroLevel_isManifold (I := I) g hEnorm hb hunit hH p₀
    let _ : SigmaCompactSpace {q : M // b q = 0} :=
      (isClosed_eq hb.continuous continuous_const).sigmaCompactSpace
    RiemannianMetricComplete (I := 𝓘(ℝ, affineFunctionKernel (I := I) b p₀.1))
      (affineZeroLevelMetric (I := I) g hEnorm hb hunit hH p₀) := by
  let _ := affineZeroLevelChartedSpace (I := I) g hEnorm hb hunit hH p₀
  let _ := affineZeroLevel_isManifold (I := I) g hEnorm hb hunit hH p₀
  let _ : SigmaCompactSpace {q : M // b q = 0} :=
    (isClosed_eq hb.continuous continuous_const).sigmaCompactSpace
  change RiemannianMetricComplete (I := 𝓘(ℝ, affineFunctionKernel (I := I) b p₀.1))
    (affineZeroLevelMetric (I := I) g hEnorm hb hunit hH p₀)
  let N := {q : M // b q = 0}
  let K := affineFunctionKernel (I := I) b p₀.1
  let h := affineZeroLevelMetric (I := I) g hEnorm hb hunit hH p₀
  let _ : IsManifold 𝓘(ℝ, K) 1 N := IsManifold.of_le (n := ∞) (by decide)
  let _ : TopologicalSpace.MetrizableSpace N := Manifold.metrizableSpace 𝓘(ℝ, K) N
  let _ : T3Space N := inferInstance
  refine ⟨?_⟩
  let _ : RiemannianBundle (TangentSpace 𝓘(ℝ, K) : N → Type _) := ⟨h.toRiemannianMetric⟩
  let _ : IsContinuousRiemannianBundle K (TangentSpace 𝓘(ℝ, K) : N → Type _) :=
    ⟨⟨h.inner, h.contMDiff.continuous, fun _ _ _ => rfl⟩⟩
  let hEM : EMetricSpace N := EMetricSpace.ofRiemannianMetric 𝓘(ℝ, K) N
  let _ : EMetricSpace N := hEM
  let _ : PseudoEMetricSpace N := hEM.toPseudoEMetricSpace
  let _ : UniformSpace N := hEM.toUniformSpace
  have hι : @Isometry N M hEM.toPseudoEMetricSpace inferInstance Subtype.val := by
    intro p q
    exact (affineZeroLevelMetric_edist_eq (I := I) g hEnorm hb hunit hH p₀ p q).symm
  have hclosed : IsClosed (Set.range (Subtype.val : N → M)) := by
    simpa only [N, Subtype.range_coe_subtype] using isClosed_eq hb.continuous continuous_const
  exact (completeSpace_iff_isComplete_range hι.isUniformInducing).2 hclosed.isComplete

end DifferentialGeometry.Geometry.Comparison.Splitting

end

end

section

set_option autoImplicit false

noncomputable section

open Bundle Manifold Set
open scoped Topology ContDiff Manifold
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Metric.TensorInner.Tangent

namespace DifferentialGeometry.Geometry.Comparison.Splitting

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [SigmaCompactSpace M] [ConnectedSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]

theorem affineFunction_splitting
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) (M := M) g)
    {b : M → ℝ} (hb : ContMDiff I 𝓘(ℝ, ℝ) ∞ b)
    (hunit : ∀ p, g.inner p (gradientFun (I := I) g b p) (gradientFun (I := I) g b p) = 1)
    (hH : ∀ p, hessFun (I := I) g b p = 0) :
    ∃ p₀ : {q : M // b q = 0},
      let _ := affineZeroLevelChartedSpace (I := I) g hEnorm hb hunit hH p₀
      let _ := affineZeroLevel_isManifold (I := I) g hEnorm hb hunit hH p₀
      let _ : SigmaCompactSpace {q : M // b q = 0} :=
        (isClosed_eq hb.continuous continuous_const).sigmaCompactSpace
      ConnectedSpace {q : M // b q = 0} ∧
      DifferentialGeometry.Geometry.IsEmbeddedSlice I (Module.finrank ℝ E - 1)
        {q : M | b q = 0} ∧
      Module.finrank ℝ (affineFunctionKernel (I := I) b p₀.1) + 1 = Module.finrank ℝ E ∧
      RiemannianMetricComplete (I := 𝓘(ℝ, affineFunctionKernel (I := I) b p₀.1))
        (affineZeroLevelMetric (I := I) g hEnorm hb hunit hH p₀) ∧
      ∃ Φ : ({q : M // b q = 0} × ℝ) ≃ₘ⟮
          𝓘(ℝ, affineFunctionKernel (I := I) b p₀.1).prod 𝓘(ℝ, ℝ), I⟯ M,
        (∀ (p : {q : M // b q = 0}) (t : ℝ),
          Φ (p, t) = affineGradientFlow (I := I) g hEnorm b p.1 t) ∧
        (∀ x : M, Φ.symm x =
          (affineZeroLevelRetraction (I := I) g hEnorm hb hunit hH x, b x)) ∧
        (∀ (p : {q : M // b q = 0})
          (v w : TangentSpace 𝓘(ℝ, affineFunctionKernel (I := I) b p₀.1) p) (t a c : ℝ),
          g.inner (Φ (p, t))
            (mfderiv (𝓘(ℝ, affineFunctionKernel (I := I) b p₀.1).prod 𝓘(ℝ, ℝ)) I
              Φ (p, t) (v, a))
            (mfderiv (𝓘(ℝ, affineFunctionKernel (I := I) b p₀.1).prod 𝓘(ℝ, ℝ)) I
              Φ (p, t) (w, c)) =
            (affineZeroLevelMetric (I := I) g hEnorm hb hunit hH p₀).inner p v w + a * c) := by
  let x₀ : M := Classical.choice (inferInstance : Nonempty M)
  let p₀ := affineZeroLevelRetraction (I := I) g hEnorm hb hunit hH x₀
  refine ⟨p₀, ?_⟩
  let _ := affineZeroLevelChartedSpace (I := I) g hEnorm hb hunit hH p₀
  let _ := affineZeroLevel_isManifold (I := I) g hEnorm hb hunit hH p₀
  let _ : SigmaCompactSpace {q : M // b q = 0} :=
    (isClosed_eq hb.continuous continuous_const).sigmaCompactSpace
  refine ⟨affineFunctionZeroLevel_connectedSpace (I := I) g hEnorm hb hunit hH,
    affineZeroLevel_isEmbeddedSlice (I := I) g hEnorm hb hunit hH,
    affineFunction_kernel_finrank (I := I) g b hunit p₀.1,
    affineZeroLevelMetric_complete (I := I) g hEnorm hb hunit hH p₀,
    affineFunctionZeroLevelDiffeomorph (I := I) g hEnorm hb hunit hH p₀, ?_, ?_, ?_⟩
  · exact affineFunctionZeroLevelDiffeomorph_apply (I := I) g hEnorm hb hunit hH p₀
  · exact affineFunctionZeroLevelDiffeomorph_symm_apply (I := I) g hEnorm hb hunit hH p₀
  · exact affineFunctionZeroLevelDiffeomorph_preserves_product_metric
      (I := I) g hEnorm hb hunit hH p₀

end DifferentialGeometry.Geometry.Comparison.Splitting

end

end

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Geometry.Comparison

open _root_.Bundle _root_.Manifold Set
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Metric.TensorInner.Tangent
open DifferentialGeometry.Geometry.Comparison.Splitting
open scoped _root_.Topology NNReal ContDiff _root_.Manifold

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [SigmaCompactSpace M] [ConnectedSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]

theorem timeZero_isometric_product_of_nonnegative_ricci_line
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) (M := M) g)
    (hRic : ∀ x : M, ∀ v : TangentSpace I x, 0 ≤ ricciTensor (I := I) g x v v)
    {gamma : ℝ → M} (hgamma : Isometry gamma) :
    let b := Busemann.Ray.busemann (fun t : ℝ≥0 => gamma t)
    ∃ hb : ContMDiff I 𝓘(ℝ, ℝ) ∞ b,
      ∃ hunit : ∀ p, g.inner p (gradientFun (I := I) g b p)
          (gradientFun (I := I) g b p) = 1,
        ∃ hH : ∀ p, hessFun (I := I) g b p = 0,
          ∃ p₀ : {q : M // b q = 0},
            let _ := affineZeroLevelChartedSpace (I := I) g hEnorm hb hunit hH p₀
            let _ := affineZeroLevel_isManifold (I := I) g hEnorm hb hunit hH p₀
            let _ : SigmaCompactSpace {q : M // b q = 0} :=
              (isClosed_eq hb.continuous continuous_const).sigmaCompactSpace
            ConnectedSpace {q : M // b q = 0} ∧
            DifferentialGeometry.Geometry.IsEmbeddedSlice I (Module.finrank ℝ E - 1)
              {q : M | b q = 0} ∧
            Module.finrank ℝ (affineFunctionKernel (I := I) b p₀.1) + 1 =
              Module.finrank ℝ E ∧
            RiemannianMetricComplete
              (I := 𝓘(ℝ, affineFunctionKernel (I := I) b p₀.1))
              (affineZeroLevelMetric (I := I) g hEnorm hb hunit hH p₀) ∧
            ∃ F : ({q : M // b q = 0} × ℝ) ≃ₘ⟮
                𝓘(ℝ, affineFunctionKernel (I := I) b p₀.1).prod 𝓘(ℝ, ℝ), I⟯ M,
              (∀ (p : {q : M // b q = 0}) (t : ℝ),
                F (p, t) = affineGradientFlow (I := I) g hEnorm b p.1 t) ∧
              (∀ x : M, F.symm x =
                (affineZeroLevelRetraction (I := I) g hEnorm hb hunit hH x, b x)) ∧
              (∀ (p : {q : M // b q = 0})
                (v w : TangentSpace 𝓘(ℝ, affineFunctionKernel (I := I) b p₀.1) p)
                (t a c : ℝ),
                g.inner (F (p, t))
                  (mfderiv (𝓘(ℝ, affineFunctionKernel (I := I) b p₀.1).prod 𝓘(ℝ, ℝ)) I
                    F (p, t) (v, a))
                  (mfderiv (𝓘(ℝ, affineFunctionKernel (I := I) b p₀.1).prod 𝓘(ℝ, ℝ)) I
                    F (p, t) (w, c)) =
                  (affineZeroLevelMetric (I := I) g hEnorm hb hunit hH p₀).inner p v w +
                    a * c) := by
  let b := Busemann.Ray.busemann (fun t : ℝ≥0 => gamma t)
  have hb : ContMDiff I 𝓘(ℝ, ℝ) ∞ b := Busemann.Ray.busemann_contMDiff g hEnorm hRic hgamma
  have hunit (p : M) :
      g.inner p (gradientFun (I := I) g b p) (gradientFun (I := I) g b p) = 1 :=
    (Busemann.Ray.opposite_busemann_gradient_unit g hEnorm hRic hgamma p).1
  have hH (p : M) : hessFun (I := I) g b p = 0 :=
    Busemann.Ray.busemann_hessian_eq_zero g hEnorm hRic hgamma p
  exact ⟨hb, hunit, hH, affineFunction_splitting g hEnorm hb hunit hH⟩

theorem timeZero_busemann_factor_finrank_two
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) (M := M) g)
    (hRic : ∀ x : M, ∀ v : TangentSpace I x, 0 ≤ ricciTensor (I := I) g x v v)
    (hdim : Module.finrank ℝ E = 3) {gamma : ℝ → M} (hgamma : Isometry gamma)
    (p : M) :
    Module.finrank ℝ (affineFunctionKernel (I := I)
      (Busemann.Ray.busemann (fun t : ℝ≥0 => gamma t)) p) = 2 := by
  let b := Busemann.Ray.busemann (fun t : ℝ≥0 => gamma t)
  have hunit (q : M) :
      g.inner q (gradientFun (I := I) g b q) (gradientFun (I := I) g b q) = 1 :=
    (Busemann.Ray.opposite_busemann_gradient_unit g hEnorm hRic hgamma q).1
  have h := affineFunction_kernel_finrank (I := I) g b hunit p
  change Module.finrank ℝ (affineFunctionKernel (I := I) b p) + 1 =
    Module.finrank ℝ E at h
  rw [hdim] at h
  exact Nat.add_right_cancel h

end DifferentialGeometry.Geometry.Comparison

end
