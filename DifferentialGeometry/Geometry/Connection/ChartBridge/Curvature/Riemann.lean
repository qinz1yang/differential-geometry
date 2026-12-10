module

public import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Sections
public import DifferentialGeometry.Geometry.Curvature.Riemann.Defs
public import DifferentialGeometry.Analysis.Multilinear.Alternating.Trilinear

@[expose] public section

open DifferentialGeometry.Geometry.Curvature

noncomputable section

open Bundle Manifold Set FiberBundle NormedSpace
open scoped Manifold Topology ContDiff

namespace DifferentialGeometry
namespace Geometry
namespace Connection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M]


def chartRiemannLin (g : SmoothRiemannianMetric I M) (x : M) :
    TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] TangentSpace I x where
  toFun v := {
    toFun := fun w => {
      toFun := fun u =>
        ∑ i : Fin (Module.finrank ℝ E),
          ∑ j : Fin (Module.finrank ℝ E),
            ∑ k : Fin (Module.finrank ℝ E),
              ∑ l : Fin (Module.finrank ℝ E),
                ((DifferentialGeometry.Geometry.Coordinates.Frame.centeredChartTangentBasis (I := I) x).repr u i *
                    (DifferentialGeometry.Geometry.Coordinates.Frame.centeredChartTangentBasis (I := I) x).repr v j *
                    (DifferentialGeometry.Geometry.Coordinates.Frame.centeredChartTangentBasis (I := I) x).repr w k *
                    chartRiemannTensor (I := I) g x i j k l (extChartAt I x x)) •
                  ((DifferentialGeometry.Geometry.Coordinates.Frame.centeredChartTangentBasis (I := I) x) l : TangentSpace I x)
      map_add' := fun u₁ u₂ => by
        classical
        have hrepr : (DifferentialGeometry.Geometry.Coordinates.Frame.centeredChartTangentBasis (I := I) x).repr (u₁ + u₂) =
            (DifferentialGeometry.Geometry.Coordinates.Frame.centeredChartTangentBasis (I := I) x).repr u₁ + (DifferentialGeometry.Geometry.Coordinates.Frame.centeredChartTangentBasis (I := I) x).repr u₂ := map_add _ _ _
        simp only [hrepr]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun j _ => ?_)
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun k _ => ?_)
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun l _ => ?_)
        simp only [Finsupp.coe_add, Pi.add_apply]
        rw [show ((((DifferentialGeometry.Geometry.Coordinates.Frame.centeredChartTangentBasis (I := I) x).repr u₁) i + ((DifferentialGeometry.Geometry.Coordinates.Frame.centeredChartTangentBasis (I := I) x).repr u₂) i) *
              ((DifferentialGeometry.Geometry.Coordinates.Frame.centeredChartTangentBasis (I := I) x).repr v) j * ((DifferentialGeometry.Geometry.Coordinates.Frame.centeredChartTangentBasis (I := I) x).repr w) k *
              chartRiemannTensor (I := I) g x i j k l (extChartAt I x x)) =
            (((DifferentialGeometry.Geometry.Coordinates.Frame.centeredChartTangentBasis (I := I) x).repr u₁) i * ((DifferentialGeometry.Geometry.Coordinates.Frame.centeredChartTangentBasis (I := I) x).repr v) j *
                ((DifferentialGeometry.Geometry.Coordinates.Frame.centeredChartTangentBasis (I := I) x).repr w) k *
                chartRiemannTensor (I := I) g x i j k l (extChartAt I x x)) +
            (((DifferentialGeometry.Geometry.Coordinates.Frame.centeredChartTangentBasis (I := I) x).repr u₂) i * ((DifferentialGeometry.Geometry.Coordinates.Frame.centeredChartTangentBasis (I := I) x).repr v) j *
                ((DifferentialGeometry.Geometry.Coordinates.Frame.centeredChartTangentBasis (I := I) x).repr w) k *
                chartRiemannTensor (I := I) g x i j k l (extChartAt I x x)) from by ring]
        exact add_smul _ _ _
      map_smul' := fun c u => by
        classical
        have hrepr : (DifferentialGeometry.Geometry.Coordinates.Frame.centeredChartTangentBasis (I := I) x).repr (c • u) =
            c • (DifferentialGeometry.Geometry.Coordinates.Frame.centeredChartTangentBasis (I := I) x).repr u := map_smul _ _ _
        simp only [hrepr]
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl (fun j _ => ?_)
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl (fun k _ => ?_)
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl (fun l _ => ?_)
        simp only [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
        rw [show (c * ((DifferentialGeometry.Geometry.Coordinates.Frame.centeredChartTangentBasis (I := I) x).repr u) i * ((DifferentialGeometry.Geometry.Coordinates.Frame.centeredChartTangentBasis (I := I) x).repr v) j *
                ((DifferentialGeometry.Geometry.Coordinates.Frame.centeredChartTangentBasis (I := I) x).repr w) k *
                chartRiemannTensor (I := I) g x i j k l (extChartAt I x x)) =
              c * (((DifferentialGeometry.Geometry.Coordinates.Frame.centeredChartTangentBasis (I := I) x).repr u) i * ((DifferentialGeometry.Geometry.Coordinates.Frame.centeredChartTangentBasis (I := I) x).repr v) j *
                ((DifferentialGeometry.Geometry.Coordinates.Frame.centeredChartTangentBasis (I := I) x).repr w) k *
                chartRiemannTensor (I := I) g x i j k l (extChartAt I x x)) from by ring]
        exact mul_smul _ _ _
    }
    map_add' := fun w₁ w₂ => by
      classical
      ext u
      have hrepr : (DifferentialGeometry.Geometry.Coordinates.Frame.centeredChartTangentBasis (I := I) x).repr (w₁ + w₂) =
          (DifferentialGeometry.Geometry.Coordinates.Frame.centeredChartTangentBasis (I := I) x).repr w₁ + (DifferentialGeometry.Geometry.Coordinates.Frame.centeredChartTangentBasis (I := I) x).repr w₂ := map_add _ _ _
      change (∑ i, ∑ j, ∑ k, ∑ l,
              (((DifferentialGeometry.Geometry.Coordinates.Frame.centeredChartTangentBasis (I := I) x).repr u) i *
                  ((DifferentialGeometry.Geometry.Coordinates.Frame.centeredChartTangentBasis (I := I) x).repr v) j *
                  ((DifferentialGeometry.Geometry.Coordinates.Frame.centeredChartTangentBasis (I := I) x).repr (w₁ + w₂)) k *
                  chartRiemannTensor (I := I) g x i j k l (extChartAt I x x)) •
                ((DifferentialGeometry.Geometry.Coordinates.Frame.centeredChartTangentBasis (I := I) x) l : TangentSpace I x)) =
          (∑ i, ∑ j, ∑ k, ∑ l,
              (((DifferentialGeometry.Geometry.Coordinates.Frame.centeredChartTangentBasis (I := I) x).repr u) i *
                  ((DifferentialGeometry.Geometry.Coordinates.Frame.centeredChartTangentBasis (I := I) x).repr v) j *
                  ((DifferentialGeometry.Geometry.Coordinates.Frame.centeredChartTangentBasis (I := I) x).repr w₁) k *
                  chartRiemannTensor (I := I) g x i j k l (extChartAt I x x)) •
                ((DifferentialGeometry.Geometry.Coordinates.Frame.centeredChartTangentBasis (I := I) x) l : TangentSpace I x)) +
          (∑ i, ∑ j, ∑ k, ∑ l,
              (((DifferentialGeometry.Geometry.Coordinates.Frame.centeredChartTangentBasis (I := I) x).repr u) i *
                  ((DifferentialGeometry.Geometry.Coordinates.Frame.centeredChartTangentBasis (I := I) x).repr v) j *
                  ((DifferentialGeometry.Geometry.Coordinates.Frame.centeredChartTangentBasis (I := I) x).repr w₂) k *
                  chartRiemannTensor (I := I) g x i j k l (extChartAt I x x)) •
                ((DifferentialGeometry.Geometry.Coordinates.Frame.centeredChartTangentBasis (I := I) x) l : TangentSpace I x))
      simp only [hrepr]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun l _ => ?_)
      simp only [Finsupp.coe_add, Pi.add_apply]
      rw [show (((DifferentialGeometry.Geometry.Coordinates.Frame.centeredChartTangentBasis (I := I) x).repr u) i * ((DifferentialGeometry.Geometry.Coordinates.Frame.centeredChartTangentBasis (I := I) x).repr v) j *
              (((DifferentialGeometry.Geometry.Coordinates.Frame.centeredChartTangentBasis (I := I) x).repr w₁) k + ((DifferentialGeometry.Geometry.Coordinates.Frame.centeredChartTangentBasis (I := I) x).repr w₂) k) *
              chartRiemannTensor (I := I) g x i j k l (extChartAt I x x)) =
            (((DifferentialGeometry.Geometry.Coordinates.Frame.centeredChartTangentBasis (I := I) x).repr u) i * ((DifferentialGeometry.Geometry.Coordinates.Frame.centeredChartTangentBasis (I := I) x).repr v) j *
                ((DifferentialGeometry.Geometry.Coordinates.Frame.centeredChartTangentBasis (I := I) x).repr w₁) k *
                chartRiemannTensor (I := I) g x i j k l (extChartAt I x x)) +
            (((DifferentialGeometry.Geometry.Coordinates.Frame.centeredChartTangentBasis (I := I) x).repr u) i * ((DifferentialGeometry.Geometry.Coordinates.Frame.centeredChartTangentBasis (I := I) x).repr v) j *
                ((DifferentialGeometry.Geometry.Coordinates.Frame.centeredChartTangentBasis (I := I) x).repr w₂) k *
                chartRiemannTensor (I := I) g x i j k l (extChartAt I x x)) from by ring]
      exact add_smul _ _ _
    map_smul' := fun c w => by
      classical
      ext u
      have hrepr : (DifferentialGeometry.Geometry.Coordinates.Frame.centeredChartTangentBasis (I := I) x).repr (c • w) =
          c • (DifferentialGeometry.Geometry.Coordinates.Frame.centeredChartTangentBasis (I := I) x).repr w := map_smul _ _ _
      change (∑ i, ∑ j, ∑ k, ∑ l,
              (((DifferentialGeometry.Geometry.Coordinates.Frame.centeredChartTangentBasis (I := I) x).repr u) i *
                  ((DifferentialGeometry.Geometry.Coordinates.Frame.centeredChartTangentBasis (I := I) x).repr v) j *
                  ((DifferentialGeometry.Geometry.Coordinates.Frame.centeredChartTangentBasis (I := I) x).repr (c • w)) k *
                  chartRiemannTensor (I := I) g x i j k l (extChartAt I x x)) •
                ((DifferentialGeometry.Geometry.Coordinates.Frame.centeredChartTangentBasis (I := I) x) l : TangentSpace I x)) =
          c • (∑ i, ∑ j, ∑ k, ∑ l,
              (((DifferentialGeometry.Geometry.Coordinates.Frame.centeredChartTangentBasis (I := I) x).repr u) i *
                  ((DifferentialGeometry.Geometry.Coordinates.Frame.centeredChartTangentBasis (I := I) x).repr v) j *
                  ((DifferentialGeometry.Geometry.Coordinates.Frame.centeredChartTangentBasis (I := I) x).repr w) k *
                  chartRiemannTensor (I := I) g x i j k l (extChartAt I x x)) •
                ((DifferentialGeometry.Geometry.Coordinates.Frame.centeredChartTangentBasis (I := I) x) l : TangentSpace I x))
      simp only [hrepr]
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl (fun l _ => ?_)
      simp only [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
      rw [show (((DifferentialGeometry.Geometry.Coordinates.Frame.centeredChartTangentBasis (I := I) x).repr u) i * ((DifferentialGeometry.Geometry.Coordinates.Frame.centeredChartTangentBasis (I := I) x).repr v) j *
              (c * ((DifferentialGeometry.Geometry.Coordinates.Frame.centeredChartTangentBasis (I := I) x).repr w) k) *
              chartRiemannTensor (I := I) g x i j k l (extChartAt I x x)) =
            c * (((DifferentialGeometry.Geometry.Coordinates.Frame.centeredChartTangentBasis (I := I) x).repr u) i * ((DifferentialGeometry.Geometry.Coordinates.Frame.centeredChartTangentBasis (I := I) x).repr v) j *
                ((DifferentialGeometry.Geometry.Coordinates.Frame.centeredChartTangentBasis (I := I) x).repr w) k *
                chartRiemannTensor (I := I) g x i j k l (extChartAt I x x)) from by ring]
      exact mul_smul _ _ _
  }
  map_add' := fun v₁ v₂ => by
    classical
    ext w u
    have hrepr : (DifferentialGeometry.Geometry.Coordinates.Frame.centeredChartTangentBasis (I := I) x).repr (v₁ + v₂) =
        (DifferentialGeometry.Geometry.Coordinates.Frame.centeredChartTangentBasis (I := I) x).repr v₁ + (DifferentialGeometry.Geometry.Coordinates.Frame.centeredChartTangentBasis (I := I) x).repr v₂ := map_add _ _ _
    change (∑ i, ∑ j, ∑ k, ∑ l,
            (((DifferentialGeometry.Geometry.Coordinates.Frame.centeredChartTangentBasis (I := I) x).repr u) i *
                ((DifferentialGeometry.Geometry.Coordinates.Frame.centeredChartTangentBasis (I := I) x).repr (v₁ + v₂)) j *
                ((DifferentialGeometry.Geometry.Coordinates.Frame.centeredChartTangentBasis (I := I) x).repr w) k *
                chartRiemannTensor (I := I) g x i j k l (extChartAt I x x)) •
              ((DifferentialGeometry.Geometry.Coordinates.Frame.centeredChartTangentBasis (I := I) x) l : TangentSpace I x)) =
        (∑ i, ∑ j, ∑ k, ∑ l,
            (((DifferentialGeometry.Geometry.Coordinates.Frame.centeredChartTangentBasis (I := I) x).repr u) i *
                ((DifferentialGeometry.Geometry.Coordinates.Frame.centeredChartTangentBasis (I := I) x).repr v₁) j *
                ((DifferentialGeometry.Geometry.Coordinates.Frame.centeredChartTangentBasis (I := I) x).repr w) k *
                chartRiemannTensor (I := I) g x i j k l (extChartAt I x x)) •
              ((DifferentialGeometry.Geometry.Coordinates.Frame.centeredChartTangentBasis (I := I) x) l : TangentSpace I x)) +
        (∑ i, ∑ j, ∑ k, ∑ l,
            (((DifferentialGeometry.Geometry.Coordinates.Frame.centeredChartTangentBasis (I := I) x).repr u) i *
                ((DifferentialGeometry.Geometry.Coordinates.Frame.centeredChartTangentBasis (I := I) x).repr v₂) j *
                ((DifferentialGeometry.Geometry.Coordinates.Frame.centeredChartTangentBasis (I := I) x).repr w) k *
                chartRiemannTensor (I := I) g x i j k l (extChartAt I x x)) •
              ((DifferentialGeometry.Geometry.Coordinates.Frame.centeredChartTangentBasis (I := I) x) l : TangentSpace I x))
    simp only [hrepr]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun l _ => ?_)
    simp only [Finsupp.coe_add, Pi.add_apply]
    rw [show (((DifferentialGeometry.Geometry.Coordinates.Frame.centeredChartTangentBasis (I := I) x).repr u) i *
            (((DifferentialGeometry.Geometry.Coordinates.Frame.centeredChartTangentBasis (I := I) x).repr v₁) j + ((DifferentialGeometry.Geometry.Coordinates.Frame.centeredChartTangentBasis (I := I) x).repr v₂) j) *
            ((DifferentialGeometry.Geometry.Coordinates.Frame.centeredChartTangentBasis (I := I) x).repr w) k *
            chartRiemannTensor (I := I) g x i j k l (extChartAt I x x)) =
          (((DifferentialGeometry.Geometry.Coordinates.Frame.centeredChartTangentBasis (I := I) x).repr u) i * ((DifferentialGeometry.Geometry.Coordinates.Frame.centeredChartTangentBasis (I := I) x).repr v₁) j *
              ((DifferentialGeometry.Geometry.Coordinates.Frame.centeredChartTangentBasis (I := I) x).repr w) k *
              chartRiemannTensor (I := I) g x i j k l (extChartAt I x x)) +
          (((DifferentialGeometry.Geometry.Coordinates.Frame.centeredChartTangentBasis (I := I) x).repr u) i * ((DifferentialGeometry.Geometry.Coordinates.Frame.centeredChartTangentBasis (I := I) x).repr v₂) j *
              ((DifferentialGeometry.Geometry.Coordinates.Frame.centeredChartTangentBasis (I := I) x).repr w) k *
              chartRiemannTensor (I := I) g x i j k l (extChartAt I x x)) from by ring]
    exact add_smul _ _ _
  map_smul' := fun c v => by
    classical
    ext w u
    have hrepr : (DifferentialGeometry.Geometry.Coordinates.Frame.centeredChartTangentBasis (I := I) x).repr (c • v) =
        c • (DifferentialGeometry.Geometry.Coordinates.Frame.centeredChartTangentBasis (I := I) x).repr v := map_smul _ _ _
    change (∑ i, ∑ j, ∑ k, ∑ l,
            (((DifferentialGeometry.Geometry.Coordinates.Frame.centeredChartTangentBasis (I := I) x).repr u) i *
                ((DifferentialGeometry.Geometry.Coordinates.Frame.centeredChartTangentBasis (I := I) x).repr (c • v)) j *
                ((DifferentialGeometry.Geometry.Coordinates.Frame.centeredChartTangentBasis (I := I) x).repr w) k *
                chartRiemannTensor (I := I) g x i j k l (extChartAt I x x)) •
              ((DifferentialGeometry.Geometry.Coordinates.Frame.centeredChartTangentBasis (I := I) x) l : TangentSpace I x)) =
        c • (∑ i, ∑ j, ∑ k, ∑ l,
            (((DifferentialGeometry.Geometry.Coordinates.Frame.centeredChartTangentBasis (I := I) x).repr u) i *
                ((DifferentialGeometry.Geometry.Coordinates.Frame.centeredChartTangentBasis (I := I) x).repr v) j *
                ((DifferentialGeometry.Geometry.Coordinates.Frame.centeredChartTangentBasis (I := I) x).repr w) k *
                chartRiemannTensor (I := I) g x i j k l (extChartAt I x x)) •
              ((DifferentialGeometry.Geometry.Coordinates.Frame.centeredChartTangentBasis (I := I) x) l : TangentSpace I x))
    simp only [hrepr]
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl (fun l _ => ?_)
    simp only [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
    rw [show (((DifferentialGeometry.Geometry.Coordinates.Frame.centeredChartTangentBasis (I := I) x).repr u) i * (c * ((DifferentialGeometry.Geometry.Coordinates.Frame.centeredChartTangentBasis (I := I) x).repr v) j) *
            ((DifferentialGeometry.Geometry.Coordinates.Frame.centeredChartTangentBasis (I := I) x).repr w) k *
            chartRiemannTensor (I := I) g x i j k l (extChartAt I x x)) =
          c * (((DifferentialGeometry.Geometry.Coordinates.Frame.centeredChartTangentBasis (I := I) x).repr u) i * ((DifferentialGeometry.Geometry.Coordinates.Frame.centeredChartTangentBasis (I := I) x).repr v) j *
              ((DifferentialGeometry.Geometry.Coordinates.Frame.centeredChartTangentBasis (I := I) x).repr w) k *
              chartRiemannTensor (I := I) g x i j k l (extChartAt I x x)) from by ring]
    exact mul_smul _ _ _

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] in
@[simp] lemma chartRiemannLin_apply (g : SmoothRiemannianMetric I M) (x : M)
    (v w u : TangentSpace I x) :
    chartRiemannLin (I := I) g x v w u =
      ∑ i : Fin (Module.finrank ℝ E),
        ∑ j : Fin (Module.finrank ℝ E),
          ∑ k : Fin (Module.finrank ℝ E),
            ∑ l : Fin (Module.finrank ℝ E),
              ((DifferentialGeometry.Geometry.Coordinates.Frame.centeredChartTangentBasis (I := I) x).repr u i *
                  (DifferentialGeometry.Geometry.Coordinates.Frame.centeredChartTangentBasis (I := I) x).repr v j *
                  (DifferentialGeometry.Geometry.Coordinates.Frame.centeredChartTangentBasis (I := I) x).repr w k *
                  chartRiemannTensor (I := I) g x i j k l (extChartAt I x x)) •
                ((DifferentialGeometry.Geometry.Coordinates.Frame.centeredChartTangentBasis (I := I) x) l : TangentSpace I x) := rfl

def chartRiemannCLM (g : SmoothRiemannianMetric I M) (x : M) :
    TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x :=
  haveI : T2Space (TangentSpace I x) := inferInstanceAs (T2Space E)
  haveI : FiniteDimensional ℝ (TangentSpace I x) := inferInstanceAs (FiniteDimensional ℝ E)
  let outer : TangentSpace I x →ₗ[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I
    x :=
    { toFun := fun v =>
        let mid : TangentSpace I x →ₗ[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x :=
          { toFun := fun w =>
              LinearMap.toContinuousLinearMap (chartRiemannLin (I := I) g x v w)
            map_add' := fun w₁ w₂ => by
              ext u; change chartRiemannLin (I := I) g x v (w₁ + w₂) u = _
              rw [map_add]; rfl
            map_smul' := fun c w => by
              ext u; change chartRiemannLin (I := I) g x v (c • w) u = _
              rw [map_smul]; rfl }
        LinearMap.toContinuousLinearMap mid
      map_add' := fun v₁ v₂ => by
        ext w u
        change chartRiemannLin (I := I) g x (v₁ + v₂) w u = _
        rw [map_add]; rfl
      map_smul' := fun c v => by
        ext w u
        change chartRiemannLin (I := I) g x (c • v) w u = _
        rw [map_smul]; rfl }
  LinearMap.toContinuousLinearMap outer

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] in
@[simp] theorem chartRiemannCLM_apply_eq_chartRiemannLin
    (g : SmoothRiemannianMetric I M) (x : M)
    (v w u : TangentSpace I x) :
    chartRiemannCLM (I := I) g x v w u = chartRiemannLin (I := I) g x v w u := rfl

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] in
theorem chartRiemannCLM_apply (g : SmoothRiemannianMetric I M) (x : M)
    (v w u : TangentSpace I x) :
    chartRiemannCLM (I := I) g x v w u =
      ∑ i : Fin (Module.finrank ℝ E),
        ∑ j : Fin (Module.finrank ℝ E),
          ∑ k : Fin (Module.finrank ℝ E),
            ∑ l : Fin (Module.finrank ℝ E),
              ((DifferentialGeometry.Geometry.Coordinates.Frame.centeredChartTangentBasis (I := I) x).repr u i *
                  (DifferentialGeometry.Geometry.Coordinates.Frame.centeredChartTangentBasis (I := I) x).repr v j *
                  (DifferentialGeometry.Geometry.Coordinates.Frame.centeredChartTangentBasis (I := I) x).repr w k *
                  chartRiemannTensor (I := I) g x i j k l (extChartAt I x x)) •
                ((DifferentialGeometry.Geometry.Coordinates.Frame.centeredChartTangentBasis (I := I) x) l : TangentSpace I x) :=
  chartRiemannLin_apply (I := I) g x v w u

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [T2Space M]
    [BoundarylessManifold I M] in
theorem chart_riemann_clm_model_apply (g : SmoothRiemannianMetric I M) (x : M)
    (v w u : E) :
    DifferentialGeometry.Geometry.Coordinates.Frame.centeredChartTangentEquiv (I := I) x
        (chartRiemannCLM (I := I) g x
          ((DifferentialGeometry.Geometry.Coordinates.Frame.centeredChartTangentEquiv (I := I) x).symm v)
          ((DifferentialGeometry.Geometry.Coordinates.Frame.centeredChartTangentEquiv (I := I) x).symm w)
          ((DifferentialGeometry.Geometry.Coordinates.Frame.centeredChartTangentEquiv (I := I) x).symm u)) =
      ∑ i : Fin (Module.finrank ℝ E),
        ∑ j : Fin (Module.finrank ℝ E),
          ∑ k : Fin (Module.finrank ℝ E),
            ∑ l : Fin (Module.finrank ℝ E),
              ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).repr u i *
                  (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).repr v j *
                  (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).repr w k *
                  chartRiemannTensor (I := I) g x i j k l (extChartAt I x x)) •
                (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) l := by
  rw [chartRiemannCLM_apply]
  simp only [map_sum, map_smul, DifferentialGeometry.Geometry.Coordinates.Frame.centeredChartTangentBasis_repr,
    DifferentialGeometry.Geometry.Coordinates.Frame.centeredChartTangentBasis_apply, ContinuousLinearEquiv.apply_symm_apply]

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] in
theorem chartRiemannCLM_basis_apply (g : SmoothRiemannianMetric I M) (x : M)
    (i j k : Fin (Module.finrank ℝ E)) :
    chartRiemannCLM (I := I) g x
        ((DifferentialGeometry.Geometry.Coordinates.Frame.centeredChartTangentBasis (I := I) x) j) ((DifferentialGeometry.Geometry.Coordinates.Frame.centeredChartTangentBasis (I := I) x) k)
        ((DifferentialGeometry.Geometry.Coordinates.Frame.centeredChartTangentBasis (I := I) x) i) =
      ∑ l : Fin (Module.finrank ℝ E),
        chartRiemannTensor (I := I) g x i j k l (extChartAt I x x) •
          ((DifferentialGeometry.Geometry.Coordinates.Frame.centeredChartTangentBasis (I := I) x) l : TangentSpace I x) := by
  classical
  rw [chartRiemannCLM_apply]
  have hkron :
      ∑ i' : Fin (Module.finrank ℝ E),
        ∑ j' : Fin (Module.finrank ℝ E),
          ∑ k' : Fin (Module.finrank ℝ E),
            ∑ l : Fin (Module.finrank ℝ E),
              (((DifferentialGeometry.Geometry.Coordinates.Frame.centeredChartTangentBasis (I := I) x).repr ((DifferentialGeometry.Geometry.Coordinates.Frame.centeredChartTangentBasis (I := I) x) i)) i' *
                  ((DifferentialGeometry.Geometry.Coordinates.Frame.centeredChartTangentBasis (I := I) x).repr ((DifferentialGeometry.Geometry.Coordinates.Frame.centeredChartTangentBasis (I := I) x) j)) j' *
                  ((DifferentialGeometry.Geometry.Coordinates.Frame.centeredChartTangentBasis (I := I) x).repr ((DifferentialGeometry.Geometry.Coordinates.Frame.centeredChartTangentBasis (I := I) x) k)) k' *
                  chartRiemannTensor (I := I) g x i' j' k' l (extChartAt I x x)) •
                ((DifferentialGeometry.Geometry.Coordinates.Frame.centeredChartTangentBasis (I := I) x) l : TangentSpace I x) =
      ∑ i' : Fin (Module.finrank ℝ E),
        ∑ j' : Fin (Module.finrank ℝ E),
          ∑ k' : Fin (Module.finrank ℝ E),
            ∑ l : Fin (Module.finrank ℝ E),
              ((if i = i' then (1 : ℝ) else 0) *
                  (if j = j' then (1 : ℝ) else 0) *
                  (if k = k' then (1 : ℝ) else 0) *
                  chartRiemannTensor (I := I) g x i' j' k' l (extChartAt I x x)) •
                ((DifferentialGeometry.Geometry.Coordinates.Frame.centeredChartTangentBasis (I := I) x) l : TangentSpace I x) := by
    refine Finset.sum_congr rfl (fun i' _ => ?_)
    refine Finset.sum_congr rfl (fun j' _ => ?_)
    refine Finset.sum_congr rfl (fun k' _ => ?_)
    refine Finset.sum_congr rfl (fun l _ => ?_)
    rw [Module.Basis.repr_self_apply, Module.Basis.repr_self_apply, Module.Basis.repr_self_apply]
  rw [hkron]
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · rw [Finset.sum_eq_single k]
      · refine Finset.sum_congr rfl (fun l _ => ?_)
        simp
      · intro k' _ hk_ne
        refine Finset.sum_eq_zero (fun l _ => ?_)
        have hkk' : ¬ k = k' := fun h => hk_ne h.symm
        simp only [hkk', ite_false, mul_zero, zero_mul, zero_smul]
      · intro hk; exact absurd (Finset.mem_univ _) hk
    · intro j' _ hj_ne
      refine Finset.sum_eq_zero (fun k' _ => Finset.sum_eq_zero (fun l _ => ?_))
      have hjj' : ¬ j = j' := fun h => hj_ne h.symm
      simp only [hjj', ite_false, mul_zero, zero_mul, zero_smul]
    · intro hj; exact absurd (Finset.mem_univ _) hj
  · intro i' _ hi_ne
    refine Finset.sum_eq_zero (fun j' _ =>
      Finset.sum_eq_zero (fun k' _ => Finset.sum_eq_zero (fun l _ => ?_)))
    have hii' : ¬ i = i' := fun h => hi_ne h.symm
    simp only [hii', ite_false, zero_mul, zero_smul]
  · intro hi; exact absurd (Finset.mem_univ _) hi

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] in
theorem chartRiemannCLM_repr_basis (g : SmoothRiemannianMetric I M) (x : M)
    (i j k l : Fin (Module.finrank ℝ E)) :
    ((DifferentialGeometry.Geometry.Coordinates.Frame.centeredChartTangentBasis (I := I) x).repr
        (chartRiemannCLM (I := I) g x
          ((DifferentialGeometry.Geometry.Coordinates.Frame.centeredChartTangentBasis (I := I) x) j) ((DifferentialGeometry.Geometry.Coordinates.Frame.centeredChartTangentBasis (I := I) x) k)
          ((DifferentialGeometry.Geometry.Coordinates.Frame.centeredChartTangentBasis (I := I) x) i))) l =
      chartRiemannTensor (I := I) g x i j k l (extChartAt I x x) := by
  classical
  rw [chartRiemannCLM_basis_apply]
  rw [map_sum]
  rw [Finsupp.coe_finsetSum]
  rw [Finset.sum_apply]
  rw [Finset.sum_eq_single l]
  · rw [LinearEquiv.map_smul, Finsupp.smul_apply,
        Module.Basis.repr_self_apply, smul_eq_mul, ite_eq_left rfl, mul_one]
  · intro l' _ hl_ne
    rw [LinearEquiv.map_smul, Finsupp.smul_apply,
        Module.Basis.repr_self_apply, smul_eq_mul]
    have h_neg : ¬ l' = l := hl_ne
    rw [ite_eq_right h_neg, mul_zero]
  · intro hl; exact absurd (Finset.mem_univ _) hl

omit [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem chartRiemannCLM_antisymm_jk (g : SmoothRiemannianMetric I M) (x : M)
    (v w u : TangentSpace I x) :
    chartRiemannCLM (I := I) g x v w u = - chartRiemannCLM (I := I) g x w v u := by
  rw [chartRiemannCLM_apply, chartRiemannCLM_apply]
  exact DifferentialGeometry.Analysis.Multilinear.Alternating.trilinear_antisymm_of_coeff_antisymm
    (DifferentialGeometry.Geometry.Coordinates.Frame.centeredChartTangentBasis (I := I) x)
    (fun i j k l => chartRiemannTensor (I := I) g x i j k l (extChartAt I x x))
    (fun i j k l => chartRiemannTensor_antisymm_jk (I := I) g x i j k l (extChartAt I x x))
    v w u

omit [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem chartRiemannCLM_basis_antisymm_jk (g : SmoothRiemannianMetric I M) (x : M)
    (i j k : Fin (Module.finrank ℝ E)) :
    chartRiemannCLM (I := I) g x
        ((DifferentialGeometry.Geometry.Coordinates.Frame.centeredChartTangentBasis (I := I) x) j) ((DifferentialGeometry.Geometry.Coordinates.Frame.centeredChartTangentBasis (I := I) x) k)
        ((DifferentialGeometry.Geometry.Coordinates.Frame.centeredChartTangentBasis (I := I) x) i) =
      - chartRiemannCLM (I := I) g x
          ((DifferentialGeometry.Geometry.Coordinates.Frame.centeredChartTangentBasis (I := I) x) k) ((DifferentialGeometry.Geometry.Coordinates.Frame.centeredChartTangentBasis (I := I) x) j)
          ((DifferentialGeometry.Geometry.Coordinates.Frame.centeredChartTangentBasis (I := I) x) i) :=
  chartRiemannCLM_antisymm_jk (I := I) g x
    ((DifferentialGeometry.Geometry.Coordinates.Frame.centeredChartTangentBasis (I := I) x) j) ((DifferentialGeometry.Geometry.Coordinates.Frame.centeredChartTangentBasis (I := I) x) k) ((DifferentialGeometry.Geometry.Coordinates.Frame.centeredChartTangentBasis (I := I) x) i)

omit [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem chartRiemannCLM_diag (g : SmoothRiemannianMetric I M) (x : M)
    (v u : TangentSpace I x) :
    chartRiemannCLM (I := I) g x v v u = 0 := by
  have h : chartRiemannCLM (I := I) g x v v u = -chartRiemannCLM (I := I) g x v v u :=
    chartRiemannCLM_antisymm_jk (I := I) g x v v u
  set a := chartRiemannCLM (I := I) g x v v u with ha_def
  have h_add : a + a = 0 := by
    nth_rewrite 1 [h]
    rw [neg_add_cancel]
  have h_two_smul : (2 : ℝ) • a = a + a := by
    rw [show (2 : ℝ) = 1 + 1 from by norm_num, add_smul, one_smul]
  have h_smul_zero : (2 : ℝ) • a = 0 := h_two_smul.trans h_add
  have htwo : (2 : ℝ) ≠ 0 := by norm_num
  exact (smul_eq_zero.mp h_smul_zero).resolve_left htwo

omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
theorem riemannOp_chartBasis_eq_riemannSec (g : SmoothRiemannianMetric I M) (x : M)
    {X : Fin (Module.finrank ℝ E) → Π b : M, TangentSpace I b}
    (hX : ∀ i, ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (T% (X i)))
    (hXx : ∀ i, X i x = (DifferentialGeometry.Geometry.Coordinates.Frame.centeredChartTangentBasis (I := I) x) i)
    (i j k : Fin (Module.finrank ℝ E)) :
    riemannOp (cov := leviCivitaConnection (I := I) g) x
        ((DifferentialGeometry.Geometry.Coordinates.Frame.centeredChartTangentBasis (I := I) x) j) ((DifferentialGeometry.Geometry.Coordinates.Frame.centeredChartTangentBasis (I := I) x) k)
        ((DifferentialGeometry.Geometry.Coordinates.Frame.centeredChartTangentBasis (I := I) x) i) =
      riemannSec (leviCivitaConnection (I := I) g) (X j) (X k) (X i) x := by
  rw [show ((DifferentialGeometry.Geometry.Coordinates.Frame.centeredChartTangentBasis (I := I) x) j : TangentSpace I x) = X j x from (hXx j).symm,
      show ((DifferentialGeometry.Geometry.Coordinates.Frame.centeredChartTangentBasis (I := I) x) k : TangentSpace I x) = X k x from (hXx k).symm,
      show ((DifferentialGeometry.Geometry.Coordinates.Frame.centeredChartTangentBasis (I := I) x) i : TangentSpace I x) = X i x from (hXx i).symm]
  exact riemannOp_apply_smooth (cov := leviCivitaConnection (I := I) g) (hX j) (hX k) (hX i)

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] in
omit [SigmaCompactSpace M] [T2Space M] in
theorem riemannSec_chartBasis_swap (g : SmoothRiemannianMetric I M) (x : M)
    (X : Fin (Module.finrank ℝ E) → Π b : M, TangentSpace I b)
    (i j k : Fin (Module.finrank ℝ E)) :
    riemannSec (leviCivitaConnection (I := I) g) (X j) (X k) (X i) x =
      - riemannSec (leviCivitaConnection (I := I) g) (X k) (X j) (X i) x :=
  riemannSec_swap (cov := leviCivitaConnection (I := I) g) (X j) (X k) (X i) x

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] in
omit [SigmaCompactSpace M] [T2Space M] in
theorem riemannSec_chartBasis_diag (g : SmoothRiemannianMetric I M) (x : M)
    (X : Π b : M, TangentSpace I b) (Z : Π b : M, TangentSpace I b) :
    riemannSec (leviCivitaConnection (I := I) g) X X Z x = 0 :=
  riemannSec_self_eq_zero (cov := leviCivitaConnection (I := I) g) X Z x

omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
theorem riemannOp_basis_antisymm_jk (g : SmoothRiemannianMetric I M) (x : M)
    (i j k : Fin (Module.finrank ℝ E)) :
    riemannOp (cov := leviCivitaConnection (I := I) g) x
        ((DifferentialGeometry.Geometry.Coordinates.Frame.centeredChartTangentBasis (I := I) x) j) ((DifferentialGeometry.Geometry.Coordinates.Frame.centeredChartTangentBasis (I := I) x) k)
        ((DifferentialGeometry.Geometry.Coordinates.Frame.centeredChartTangentBasis (I := I) x) i) =
      - riemannOp (cov := leviCivitaConnection (I := I) g) x
          ((DifferentialGeometry.Geometry.Coordinates.Frame.centeredChartTangentBasis (I := I) x) k) ((DifferentialGeometry.Geometry.Coordinates.Frame.centeredChartTangentBasis (I := I) x) j)
          ((DifferentialGeometry.Geometry.Coordinates.Frame.centeredChartTangentBasis (I := I) x) i) :=
  riemannOp_swap (cov := leviCivitaConnection (I := I) g) x
    ((DifferentialGeometry.Geometry.Coordinates.Frame.centeredChartTangentBasis (I := I) x) j) ((DifferentialGeometry.Geometry.Coordinates.Frame.centeredChartTangentBasis (I := I) x) k) ((DifferentialGeometry.Geometry.Coordinates.Frame.centeredChartTangentBasis (I := I) x) i)

end Connection
end Geometry
end DifferentialGeometry
