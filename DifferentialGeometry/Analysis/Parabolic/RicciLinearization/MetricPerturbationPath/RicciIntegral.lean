import DifferentialGeometry.Geometry.Metric.Construction.ConvexCombination
import DifferentialGeometry.Geometry.Metric.Family.ChartCurvature.JointSmoothness
import DifferentialGeometry.Geometry.Connection.ChartBridge.Curvature.BasisBracket
import DifferentialGeometry.Geometry.Connection.ChartBridge.Curvature.Ricci
import DifferentialGeometry.Geometry.Operator.DirectionalDerivative

noncomputable section

open Bundle Manifold Set Filter
open scoped Manifold Topology ContDiff BigOperators

namespace DifferentialGeometry
namespace Analysis
namespace Parabolic
namespace TensorSpectral

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [BoundarylessManifold I M] [T2Space M]

noncomputable def convexCombPathMetric (g₀ g₁ : SmoothRiemannianMetric I M) (s : ℝ) :
    SmoothRiemannianMetric I M :=
  g₀.convexComb g₁ (fun _ : M => 1 - max 0 (min s 1)) contMDiff_const (by
    intro x
    have hle : max 0 (min s 1) ≤ 1 := max_le zero_le_one (min_le_right _ _)
    have hge : 0 ≤ max 0 (min s 1) := le_max_left _ _
    change 0 ≤ 1 - max 0 (min s 1) ∧ 1 - max 0 (min s 1) ≤ 1
    constructor <;> linarith)

private lemma convexCombPathMetric_clamp {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) :
    max 0 (min s 1) = s := by
  rw [min_eq_left hs.2.le, max_eq_right hs.1.le]

omit [I.Boundaryless] [BoundarylessManifold I M] [T2Space M] in
private lemma convexCombPathMetric_chartGramFamilyJointSmoothOn
    (g₀ g₁ : SmoothRiemannianMetric I M) (α : M) :
    chartGramFamilyJointSmoothOn (I := I) (convexCombPathMetric g₀ g₁) α (Set.Ioo 0 1) := by
  intro i j s₀ y₀ hs hy
  have hmem : Set.Ioo (0 : ℝ) 1 ×ˢ (Set.univ : Set E) ∈ nhds (s₀, y₀) :=
    (isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨hs, Set.mem_univ y₀⟩
  have heq : (fun p : ℝ × E =>
        chartGramOnE (I := I) (convexCombPathMetric g₀ g₁ p.1) α i j p.2)
      =ᶠ[nhds (s₀, y₀)] (fun p : ℝ × E =>
        (1 - p.1) * chartGramOnE (I := I) g₀ α i j p.2 +
          p.1 * chartGramOnE (I := I) g₁ α i j p.2) := by
    filter_upwards [hmem] with p hp
    have hclamp : max 0 (min p.1 1) = p.1 := convexCombPathMetric_clamp hp.1
    rw [chartGramOnE_def, DifferentialGeometry.Tensor.Coordinates.chartGramMatrix_apply,
      chartGramOnE_def, DifferentialGeometry.Tensor.Coordinates.chartGramMatrix_apply,
      chartGramOnE_def, DifferentialGeometry.Tensor.Coordinates.chartGramMatrix_apply,
      convexCombPathMetric, DifferentialGeometry.convexComb_inner, hclamp]
    simp only [smul_eq_mul]
    ring
  refine ContDiffAt.congr_of_eventuallyEq ?_ heq
  have hsnd : ContDiffAt ℝ ∞ (Prod.snd : ℝ × E → E) (s₀, y₀) := contDiffAt_snd
  have h₀ : ContDiffAt ℝ ∞ (fun p : ℝ × E => chartGramOnE (I := I) g₀ α i j p.2)
      (s₀, y₀) :=
    ContDiffAt.comp (s₀, y₀)
      (((chartGramOnE_contDiffOn (I := I) g₀ α i j).mono interior_subset).contDiffAt
        (isOpen_interior.mem_nhds hy)) hsnd
  have h₁ : ContDiffAt ℝ ∞ (fun p : ℝ × E => chartGramOnE (I := I) g₁ α i j p.2)
      (s₀, y₀) :=
    ContDiffAt.comp (s₀, y₀)
      (((chartGramOnE_contDiffOn (I := I) g₁ α i j).mono interior_subset).contDiffAt
        (isOpen_interior.mem_nhds hy)) hsnd
  exact ((contDiffAt_const.sub contDiffAt_fst).mul h₀).add (contDiffAt_fst.mul h₁)

theorem differentiableAt_ricciTensor_convexCombPath
    (g₀ g₁ : SmoothRiemannianMetric I M) {s₀ : ℝ} (hs₀ : s₀ ∈ Set.Ioo (0 : ℝ) 1)
    (x : M) (v w : TangentSpace I x) :
    DifferentiableAt ℝ
      (fun s : ℝ => ricciTensor (I := I) (convexCombPathMetric g₀ g₁ s) x v w) s₀ := by
  classical
  have hG := convexCombPathMetric_chartGramFamilyJointSmoothOn (I := I) (M := M) g₀ g₁ x
  have hy : extChartAt I x x ∈ interior (extChartAt I x).target :=
    DifferentialGeometry.Integral.DivergenceTheorem.extChartAt_target_subset_interior_of_boundaryless (I := I) x (mem_extChartAt_target x)
  have hchart : ContDiffAt ℝ ∞
      (fun s : ℝ => ∑ i : Fin (Module.finrank ℝ E), ∑ k : Fin (Module.finrank ℝ E),
        ((DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x).repr v) k *
          ((DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x).repr w) i *
          chartRicciTensor (I := I) (convexCombPathMetric g₀ g₁ s) x i k
            (extChartAt I x x)) s₀ := by
    refine ContDiffAt.sum (fun i _ => ContDiffAt.sum (fun k _ => ?_))
    have hjoint := chartRicciTensor_joint_contDiffAt (I := I)
      (convexCombPathMetric g₀ g₁) x hG i k hs₀ hy
    have hcomp : ContDiffAt ℝ ∞
        (fun s : ℝ => chartRicciTensor (I := I) (convexCombPathMetric g₀ g₁ s) x i k
          (extChartAt I x x)) s₀ := by
      convert ContDiffAt.comp (f := fun s : ℝ => (s, extChartAt I x x))
        (g := fun r : ℝ × E => chartRicciTensor (I := I) (convexCombPathMetric g₀ g₁ r.1) x i k r.2)
        s₀ hjoint (contDiffAt_id.prodMk (contDiffAt_const (c := extChartAt I x x))) using 1
      ext s
      rfl
    exact contDiffAt_const.mul hcomp
  have heq : (fun s : ℝ => ricciTensor (I := I) (convexCombPathMetric g₀ g₁ s) x v w)
      =ᶠ[nhds s₀] (fun s : ℝ =>
        ∑ i : Fin (Module.finrank ℝ E), ∑ k : Fin (Module.finrank ℝ E),
          ((DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x).repr v) k *
            ((DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x).repr w) i *
            chartRicciTensor (I := I) (convexCombPathMetric g₀ g₁ s) x i k
              (extChartAt I x x)) := by
    filter_upwards [Filter.univ_mem] with s _
    exact ricciTensor_eq_chartRicciSwap_of_basis_identity (I := I)
      (convexCombPathMetric g₀ g₁ s) x
      (chartRiemannBasisIdentity_LeviCivita (I := I) _ x) v w
  exact (hchart.differentiableAt (by simp)).congr_of_eventuallyEq heq

end TensorSpectral
end Parabolic
end Analysis
end DifferentialGeometry
