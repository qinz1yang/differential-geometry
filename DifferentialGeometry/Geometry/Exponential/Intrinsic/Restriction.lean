module

public import DifferentialGeometry.Geometry.Exponential.Intrinsic.Framed.Coordinates
public import DifferentialGeometry.Geometry.Geodesic.Naturality.OpenSubtype

public section

set_option autoImplicit false

noncomputable section

open Bundle Manifold
open scoped Manifold ContDiff

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace

namespace DifferentialGeometry.Geometry.Exponential.Intrinsic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

variable [PseudoEMetricSpace M] [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]

theorem intrinsicGeodesic_restrictOpen
    (g : SmoothRiemannianMetric I M) (hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm g)
    (U : TopologicalSpace.Opens M) [SigmaCompactSpace U]
    [RiemannianBundle (fun x : U => TangentSpace I x)]
    [IsRiemannianManifold I U] [hcompleteU : CompleteSpace U]
    [IsContinuousRiemannianBundle E (fun x : U => TangentSpace I x)]
    (hUEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (g.restrictOpen U))
    (x : U) (v : TangentSpace I x) (t : ℝ) :
    (Geodesic.intrinsicGeodesic (I := I) (M := U) (g.restrictOpen U) hUEnorm x v t : M) =
      Geodesic.intrinsicGeodesic g hEnorm (x : M) (mfderiv I I (Subtype.val : U → M) x v) t := by
  let γ := Geodesic.intrinsicGeodesic (I := I) (M := U) (g.restrictOpen U) hUEnorm x v
  have hγgeo : Geodesic.Equation.IsGeodesic g (fun t => (γ t : M)) :=
    (Geodesic.Naturality.geodesic_open_iff g U γ).mp
      (Geodesic.intrinsicGeodesic_isGeodesic (g.restrictOpen U) hUEnorm x v)
  have hγcont : Continuous γ :=
    Geodesic.intrinsicGeodesic_continuous (g.restrictOpen U) hUEnorm x v
  have hγ0 : γ 0 = x := Geodesic.intrinsicGeodesic_zero (g.restrictOpen U) hUEnorm x v
  let w := mfderiv I I (Subtype.val : U → M) x v
  have heq := Geodesic.isGeodesic_eq_of_initial g hγgeo
    (Geodesic.intrinsicGeodesic_isGeodesic g hEnorm (x : M) w)
    (continuous_subtype_val.comp hγcont)
    (Geodesic.intrinsicGeodesic_continuous g hEnorm (x : M) w)
    ((congrArg Subtype.val hγ0).trans (Geodesic.intrinsicGeodesic_zero g hEnorm (x : M) w).symm)
    (show (mfderiv 𝓘(ℝ, ℝ) I (fun t => (γ t : M)) 0 1 : E) =
      (mfderiv 𝓘(ℝ, ℝ) I (Geodesic.intrinsicGeodesic g hEnorm (x : M) w) 0 1 : E) from by
      have hc' := congrArg (fun L : ℝ →L[ℝ] E => L 1)
        (DifferentialGeometry.mfderiv_subtypeVal_comp (I := 𝓘(ℝ, ℝ)) (J := I) γ 0)
      have hvU : (mfderiv 𝓘(ℝ, ℝ) I γ 0 1 : E) = (v : E) :=
        Geodesic.intrinsicGeodesic_mfderiv_zero (g.restrictOpen U) hUEnorm x v
      have hvM : (mfderiv 𝓘(ℝ, ℝ) I (Geodesic.intrinsicGeodesic g hEnorm (x : M) w) 0 1 : E) =
          (w : E) := Geodesic.intrinsicGeodesic_mfderiv_zero g hEnorm (x : M) w
      exact hc'.trans (hvU.trans ((mfderiv_subtype_val_apply U x v).symm.trans hvM.symm)))
  exact congrFun heq t

theorem expMapIntrinsic_restrictOpen
    (g : SmoothRiemannianMetric I M) (hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm g)
    (U : TopologicalSpace.Opens M) [SigmaCompactSpace U]
    [RiemannianBundle (fun x : U => TangentSpace I x)]
    [IsRiemannianManifold I U] [hcompleteU : CompleteSpace U]
    [IsContinuousRiemannianBundle E (fun x : U => TangentSpace I x)]
    (hUEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (g.restrictOpen U))
    (x : U) (v : TangentSpace I x) :
    (Geodesic.expMapIntrinsic (I := I) (M := U) (g.restrictOpen U) hUEnorm x v : M) =
      Geodesic.expMapIntrinsic g hEnorm (x : M) (mfderiv I I (Subtype.val : U → M) x v) := by
  exact intrinsicGeodesic_restrictOpen g hEnorm U hUEnorm x v 1

end DifferentialGeometry.Geometry.Exponential.Intrinsic

namespace DifferentialGeometry.Geometry.Exponential.Intrinsic

open DifferentialGeometry.Geometry.Exponential.Intrinsic.Geodesic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
  [PseudoEMetricSpace M] [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]

theorem intrinsicFramedExp_restrictOpen
    (g : SmoothRiemannianMetric I M) (hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm g)
    (U : TopologicalSpace.Opens M) [SigmaCompactSpace U]
    [RiemannianBundle (fun x : U => TangentSpace I x)]
    [IsRiemannianManifold I U] [CompleteSpace U]
    [IsContinuousRiemannianBundle E (fun x : U => TangentSpace I x)]
    (hUEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (g.restrictOpen U)) (x : U) (v : E) :
    (Framed.Coordinates.intrinsicFramedExp (I := I) (M := U) (g.restrictOpen U) hUEnorm x v : M) =
      Framed.Coordinates.intrinsicFramedExp g hEnorm (x : M) v := by
  have hfU := Framed.intrinsicFrame_apply (g.restrictOpen U) hUEnorm x v
  have hfM := Framed.intrinsicFrame_apply g hEnorm (x : M) v
  have hexp := expMapIntrinsic_restrictOpen g hEnorm U hUEnorm x
    (NormalCoordinates.normalFrame (g.restrictOpen U) x v)
  have hv : mfderiv I I (Subtype.val : U → M) x (NormalCoordinates.normalFrame (g.restrictOpen U) x v) =
      NormalCoordinates.normalFrame g (x : M) v :=
    (mfderiv_subtype_val_apply U x _).trans (NormalCoordinates.normalFrame_restrictOpen g U x v)
  exact (congrArg Subtype.val hfU).trans
    (hexp.trans ((congrArg (expMapIntrinsic g hEnorm (x : M)) hv).trans hfM.symm))

end DifferentialGeometry.Geometry.Exponential.Intrinsic

end
