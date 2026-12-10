module

public import DifferentialGeometry.Geometry.Comparison.Splitting.Busemann
public import DifferentialGeometry.Geometry.Curvature.DimensionThree.CurvatureOperatorVanishing
public import DifferentialGeometry.Geometry.Curvature.DimensionThree.SurfaceProductRank

public section

set_option autoImplicit false
noncomputable section

open Bundle Manifold Set
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Metric.TensorInner.Tangent DifferentialGeometry.Geometry.Comparison.HopfRinow
open scoped Topology NNReal ContDiff Manifold ENNReal

namespace DifferentialGeometry.Geometry.Comparison.Splitting

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

universe uE uH uM
variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type uM} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]

theorem cheeger_gromoll_splitting
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    (hRic : ∀ x : M, ∀ v : TangentSpace I x, 0 ≤ ricciTensor g x v v)
    {gamma : ℝ → M}
    (hline : ∀ s t : ℝ, riemannianEDistOf g (gamma s) (gamma t) = ENNReal.ofReal |s - t|) :
    ∃ V : Submodule ℝ E, Module.finrank ℝ V + 1 = Module.finrank ℝ E ∧
      ∃ N : Type uM, ∃ top : TopologicalSpace N, letI := top
        ∃ charts : ChartedSpace V N, letI := charts
          ∃ smooth : IsManifold 𝓘(ℝ, V) ∞ N, letI := smooth
            ∃ hausdorff : T2Space N, letI := hausdorff
              ∃ sigma : SigmaCompactSpace N, letI := sigma
                ∃ connected : ConnectedSpace N, letI := connected
                  ∃ h : SmoothRiemannianMetric 𝓘(ℝ, V) N, RiemannianMetricComplete h ∧
                    ∃ Phi : (N × ℝ) ≃ₘ⟮𝓘(ℝ, V).prod 𝓘(ℝ, ℝ), I⟯ M,
                      (∀ (p : N) (v w : TangentSpace 𝓘(ℝ, V) p) (t a c : ℝ),
                        g.inner (Phi (p,t))
                          (mfderiv (𝓘(ℝ, V).prod 𝓘(ℝ, ℝ)) I Phi (p,t) (v,a))
                          (mfderiv (𝓘(ℝ, V).prod 𝓘(ℝ, ℝ)) I Phi (p,t) (w,c)) =
                            h.inner p v w + a*c) ∧
                      ∀ y : M, (Phi.symm y).2 =
                        ⨆ s : ℝ≥0, (s : ℝ) - (riemannianEDistOf g y (gamma s)).toReal := by
  classical
  have hdim : Module.finrank ℝ E ≠ 0 := by
    intro hz
    let _ : Subsingleton E := Module.finrank_zero_iff.mp hz
    let _ : Subsingleton H := I.injective.subsingleton
    let _ : DiscreteTopology H := inferInstance
    let _ : DiscreteTopology M := ChartedSpace.discreteTopology H M
    let _ : Subsingleton M := subsingleton_of_preconnected_totallyDisconnected
    have hh := hline 0 1
    rw [Subsingleton.elim (gamma 0) (gamma 1), riemannianEDistOf_self] at hh
    norm_num at hh
  let _ : NeZero (Module.finrank ℝ E) := ⟨hdim⟩
  let _ : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  let _ : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by decide)
  let _ : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  let _ : T3Space M := inferInstance
  let _ : RiemannianBundle (fun x : M => TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  let _ : IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x) :=
    ⟨⟨g.inner,g.contMDiff.continuous,fun _ _ _ => rfl⟩⟩
  let _ : EMetricSpace M := EMetricSpace.ofRiemannianMetric I M
  let _ : CompleteSpace M := hg.complete
  have hEnorm : IsMetricNorm (I := I) (M := M) g := fun x v =>
    tensor0SBundle_enorm_eq_riemannianBundle_enorm g x v
  let _ : MetricSpace M := riemMetricSpace (I := I) (M := M)
  let _ : ProperSpace M := properSpace_riemMetric hg.complete g hEnorm
  have hgamma : Isometry gamma := by
    apply Isometry.of_dist_eq
    intro s t
    rw [riemMetric_dist_eq (I := I),
      ← riemannianEDistOf_eq_riemannianEDist g hEnorm,hline,
      ENNReal.toReal_ofReal (abs_nonneg _),Real.dist_eq]
  obtain ⟨hb,hunit,hH,p0,hconn,hslice,hfactor,hcomplete,Phi,hPhi,hPhiInv,hmetric⟩ :=
    DifferentialGeometry.Geometry.Comparison.timeZero_isometric_product_of_nonnegative_ricci_line
      g hEnorm hRic hgamma
  let b := Busemann.Ray.busemann (fun t : ℝ≥0 => gamma t)
  let _ := affineZeroLevelChartedSpace g hEnorm hb hunit hH p0
  let _ := affineZeroLevel_isManifold g hEnorm hb hunit hH p0
  let _ : SigmaCompactSpace {x : M // b x = 0} :=
    (isClosed_eq hb.continuous continuous_const).sigmaCompactSpace
  refine ⟨affineFunctionKernel b p0.val,hfactor,{x : M // b x = 0},inferInstance,
    inferInstance,inferInstance,inferInstance,inferInstance,hconn,
    affineZeroLevelMetric g hEnorm hb hunit hH p0,hcomplete,Phi,hmetric,?_⟩
  intro y
  rw [hPhiInv]
  change b y = _
  unfold b Busemann.Ray.busemann Busemann.Ray.busemannApprox
  congr 1

end DifferentialGeometry.Geometry.Comparison.Splitting
section

set_option autoImplicit false
noncomputable section

open Bundle Set
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry.Geometry.Comparison

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]

theorem curvatureOperatorImageAt_finrank_le_one_of_complete_of_line
    (g : SmoothRiemannianMetric I M) (hdim : Module.finrank ℝ E = 3)
    (hcomplete : RiemannianMetricComplete g)
    (hR : ∀ x,
      metricAlgebraicCurvatureTensorAt g x ∈
        algebraicCurvatureOperatorNonnegativeCone)
    {gamma : ℝ → M}
    (hline : ∀ s t : ℝ,
      riemannianEDistOf g (gamma s) (gamma t) = ENNReal.ofReal |s - t|)
    (x : M) :
    Module.finrank ℝ
      (curvatureOperatorImageAt g x
        (metricAlgebraicCurvatureTensorAt g x)) ≤ 1 := by
  have hsec (p : M) :
      metricRm04At g p ∈ tensor04SectionalNonnegativeCone :=
    (metricRm04At_mem_tensor04SectionalNonnegativeCone_iff g p).mpr fun v w =>
      mem_algebraicSectionalNonnegativeCone.mp
        (algebraicCurvatureOperatorNonnegativeCone_le_sectionalNonnegativeCone
          (hR p)) v w
  have hRic (p : M) (v : TangentSpace I p) :
      0 ≤ ricciTensor g p v v :=
    DifferentialGeometry.Geometry.Comparison.BonnetMyers.ricci_nonneg_of_sec
      g p (hsec p) v
  obtain ⟨V, hV, N, top, charts, smooth, ht2, hsigma, hconn, h, hcomp,
      Phi, hmetric⟩ :=
    DifferentialGeometry.Geometry.Comparison.Splitting.cheeger_gromoll_splitting
      g hcomplete hRic hline
  let _ : TopologicalSpace N := top
  let _ : ChartedSpace V N := charts
  let _ : IsManifold 𝓘(ℝ, V) ∞ N := smooth
  let _ : T2Space N := ht2
  let _ : SigmaCompactSpace N := hsigma
  let _ : ConnectedSpace N := hconn
  have hdimV : Module.finrank ℝ V = 2 := by omega
  have hprod : DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross g Phi =
      h.prod (euclideanMetric (E := ℝ)) := by
    apply SmoothRiemannianMetric.ext_inner
    intro y u v
    rw [DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross_inner, SmoothRiemannianMetric.prod_inner]
    have hflat : (euclideanMetric (E := ℝ)).inner y.2 u.2 v.2 = u.2 * v.2 :=
      (DifferentialGeometry.euclideanMetric_inner y.2 u.2 v.2).trans
        (by
          change v.2 * u.2 = u.2 * v.2
          exact mul_comm _ _)
    rw [hflat]
    exact hmetric.1 y.1 u.1 v.1 y.2 u.2 v.2
  have hle :=
    DifferentialGeometry.Geometry.Curvature.DimensionThree.curvatureOperatorImageAt_finrank_pullback_prod_real_le_one
      h Phi.symm hdimV x
  rw [DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetricCross_symm_eq_iff.mp hprod] at hle
  exact hle

omit [I.Boundaryless] [SigmaCompactSpace M] [ConnectedSpace M] in
private theorem metricRm04At_eq_zero_of_finrank_image_eq_zero
    (g : SmoothRiemannianMetric I M) (x : M) (hdim : Module.finrank ℝ E = 3)
    (hzero : Module.finrank ℝ
      (curvatureOperatorImageAt g x (metricAlgebraicCurvatureTensorAt g x)) = 0) :
    metricRm04At g x = 0 := by
  let _ : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  apply DifferentialGeometry.Geometry.Curvature.DimensionThree.metricRm04At_eq_zero_of_curvatureOperatorEndomorphismAt_eq_zero
    g x hdim
  let _ : FiniteDimensional ℝ (TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) :=
    (ContinuousAlternatingMap.elementaryCovectorBasis (k := 2)
      (Module.finBasis ℝ (TangentSpace I x))).finiteDimensional_of_finite
  have hrange : Module.finrank ℝ
      (curvatureOperatorEndomorphismAt g x
        (metricAlgebraicCurvatureTensorAt g x)).range = 0 := by
    rwa [curvatureOperatorImageAt_eq_range] at hzero
  refine ContinuousLinearMap.ext fun v => ?_
  have hmem : curvatureOperatorEndomorphismAt g x
      (metricAlgebraicCurvatureTensorAt g x) v ∈
      (curvatureOperatorEndomorphismAt g x
        (metricAlgebraicCurvatureTensorAt g x)).range :=
    ⟨v, rfl⟩
  rw [Submodule.finrank_eq_zero.mp hrange] at hmem
  exact hmem

theorem curvatureOperatorImageAt_finrank_eq_one_of_metricRm04At_ne_zero_of_complete_of_line
    (g : SmoothRiemannianMetric I M) (hdim : Module.finrank ℝ E = 3)
    (hcomplete : RiemannianMetricComplete g)
    (hR : ∀ x,
      metricAlgebraicCurvatureTensorAt g x ∈
        algebraicCurvatureOperatorNonnegativeCone)
    {gamma : ℝ → M}
    (hline : ∀ s t : ℝ,
      riemannianEDistOf g (gamma s) (gamma t) = ENNReal.ofReal |s - t|)
    (x : M) (hcurv : metricRm04At g x ≠ 0) :
    Module.finrank ℝ
      (curvatureOperatorImageAt g x
        (metricAlgebraicCurvatureTensorAt g x)) = 1 := by
  have hle := curvatureOperatorImageAt_finrank_le_one_of_complete_of_line
    g hdim hcomplete hR hline x
  by_contra hne
  have hzero : Module.finrank ℝ
      (curvatureOperatorImageAt g x
        (metricAlgebraicCurvatureTensorAt g x)) = 0 := by
    omega
  exact hcurv (metricRm04At_eq_zero_of_finrank_image_eq_zero g x hdim hzero)

end DifferentialGeometry.Geometry.Comparison
end
end
