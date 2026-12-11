module

public import DifferentialGeometry.Geometry.Exponential.Intrinsic.Geodesic.Smoothness
public import DifferentialGeometry.Geometry.Geodesic.Naturality.PullbackCross

@[expose] public section

set_option autoImplicit false

noncomputable section

open Bundle Manifold Set
open scoped Bundle Manifold ContDiff Topology
open DifferentialGeometry.Geometry.Exponential.Intrinsic.Geodesic
open DifferentialGeometry.Geometry.Geodesic.Equation

namespace DifferentialGeometry.Geometry.Geodesic.Naturality

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
variable {F G N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] [NeZero (Module.finrank ℝ F)]
  [TopologicalSpace G] {J : ModelWithCorners ℝ F G} [J.Boundaryless]
  [TopologicalSpace N] [ChartedSpace G N] [IsManifold J ∞ N]
  [T2Space N] [SigmaCompactSpace N]
  [RiemannianBundle (fun x : N => TangentSpace J x)]
  [PseudoEMetricSpace N] [IsRiemannianManifold J N] [CompleteSpace N]
  [IsContinuousRiemannianBundle F (fun x : N => TangentSpace J x)]

local instance Intrinsic.innerProductSpaceTangentSpace : (x : M) → InnerProductSpace ℝ (TangentSpace I x) := fun x =>
  let hRb : RiemannianBundle (fun x : M => TangentSpace I x) := inferInstance
  InnerProductSpace.ofCoreOfTopology (hRb.g.toCore x) (hRb.g.continuousAt x)
    (hRb.g.isVonNBounded x)

local instance innerProductSpaceTangentSpace : (x : N) → InnerProductSpace ℝ (TangentSpace J x) := fun x =>
  let hRb : RiemannianBundle (fun x : N => TangentSpace J x) := inferInstance
  InnerProductSpace.ofCoreOfTopology (hRb.g.toCore x) (hRb.g.continuousAt x)
    (hRb.g.isVonNBounded x)

theorem intrinsicGeodesic_map_of_isometry
    (g : SmoothRiemannianMetric J N) (S : Diffeomorph I J M N ∞)
    (g' : SmoothRiemannianMetric I M)
    (hS : ∀ (x : M) (v w : TangentSpace I x),
      g'.inner x v w = g.inner (S x) (mfderiv I J S x v) (mfderiv I J S x w))
    (hg' : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) g') (hg : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := J) g)
    (p : M) (v : TangentSpace I p) (t : ℝ) :
    S (intrinsicGeodesic (I := I) g' hg' p v t) =
      intrinsicGeodesic (I := J) g hg (S p) (mfderiv I J S p v) t := by
  let gS : SmoothRiemannianMetric I M := DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross g S
  have hmetric : gS = g' := by
    apply SmoothRiemannianMetric.ext_inner
    intro x v w
    rw [DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross_inner]
    exact (hS x v w).symm
  let Γ : ℝ → M := intrinsicGeodesic (I := I) g' hg' p v
  have hΓ : ContMDiff 𝓘(ℝ, ℝ) I ∞ Γ :=
    intrinsicGeodesic_contMDiff (I := I) g' hg' p v
  have hgeo' : IsGeodesic (I := I) gS Γ := by
    rw [hmetric]
    exact intrinsicGeodesic_isGeodesic (I := I) g' hg' p v
  have hgeo : IsGeodesic (I := J) g (fun s => S (Γ s)) :=
    geodesic_mapCross (I := I) (J := J) g S Γ hΓ hgeo'
  have heq : (fun s => S (Γ s)) =
      intrinsicGeodesic (I := J) g hg (S p) (mfderiv I J S p v) := by
    apply isGeodesic_eq_of_initial (I := J) g hgeo
      (intrinsicGeodesic_isGeodesic (I := J) g hg _ _)
      (S.contMDiff.continuous.comp (intrinsicGeodesic_continuous (I := I) g' hg' p v))
      (intrinsicGeodesic_continuous (I := J) g hg _ _)
    · simp only [Γ, intrinsicGeodesic_zero]
    · rw [intrinsicGeodesic_mfderiv_zero]
      have hc := mfderiv_comp_apply (I := 𝓘(ℝ, ℝ)) (I' := I) (I'' := J)
        (g := (S : M → N)) (f := Γ) 0
        (S.contMDiff.mdifferentiableAt (by simp))
        (hΓ.mdifferentiableAt (by simp)) (1 : ℝ)
      change (mfderiv 𝓘(ℝ, ℝ) J (S ∘ Γ) 0 1 : F) =
        (mfderiv I J S (Γ 0) (mfderiv 𝓘(ℝ, ℝ) I Γ 0 1) : F) at hc
      have hzero : Γ 0 = p := intrinsicGeodesic_zero (I := I) g' hg' p v
      have hvzero : (mfderiv 𝓘(ℝ, ℝ) I Γ 0 1 : E) = v :=
        intrinsicGeodesic_mfderiv_zero (I := I) g' hg' p v
      have hvmap := congrArg
        (fun w : E => (mfderiv I J S (Γ 0) w : F)) hvzero
      have hcfinal := hc.trans hvmap
      let D : M → E → F := fun x w => mfderiv I J S x w
      have hbase : D (Γ 0) = D p := congrArg D hzero
      exact hcfinal.trans (congrFun hbase v)
  exact congrFun heq t

end DifferentialGeometry.Geometry.Geodesic.Naturality
