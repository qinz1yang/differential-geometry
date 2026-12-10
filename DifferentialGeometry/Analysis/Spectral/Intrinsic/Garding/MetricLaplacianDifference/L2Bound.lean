module

public import DifferentialGeometry.Analysis.Spectral.Intrinsic.Garding.MetricLaplacianDifference.TimeDependence
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.GroupWithZero.Nat
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Analysis.InnerProductSpace.Completion
import all Mathlib.Analysis.Normed.Group.Completion
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.Normed.Group.Uniform
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Basic.FunLike.Equiv
import all Mathlib.Data.Set.Image
import all Mathlib.Order.Notation
import all Mathlib.Topology.Algebra.Group.Defs
import all Mathlib.Topology.Algebra.UniformMulAction
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.Metrizable.Basic

@[expose] public section

open DifferentialGeometry.Geometry.Operator

noncomputable section
set_option backward.isDefEq.respectTransparency false

open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold Topology ContDiff ENNReal BigOperators

namespace DifferentialGeometry
namespace Analysis
namespace Spectral

open DifferentialGeometry.Analysis.Integration.L2.Hilbert

open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Analysis.Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.Regularity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
  [FiniteDimensional Real E] [NeZero (Module.finrank Real E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [CompactSpace M] [I.Boundaryless]
  [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

noncomputable def Intrinsic.Garding.MetricLaplacianDifference.scalarL2ToH0
    (g : SmoothRiemannianMetric I M) :
    TensorL2 0 0 g →ₗᵢ[Real]
      Tensor.SobolevScale.TensorHs (I := I) (M := M) g 0 0 0 :=
  (Tensor.SobolevScale.tensorHsZeroEquivL2 (I := I) (M := M)
    (tensorResolventL2_isCompactOperator
      (I := I) (M := M) g 0 0)).symm.toLinearIsometry

noncomputable def lapDiff
    {D : TimeInterval.RealTimeInterval}
    (g_fam : ℝ → SmoothRiemannianMetric I M)
    (T : D.RegularTime) (s : Real) :
    Tensor.SobolevScale.TensorHs (I := I) (M := M) (g_fam (T : Real)) 0 0 2 →L[Real]
      Tensor.SobolevScale.TensorHs (I := I) (M := M) (g_fam (T : Real)) 0 0 0 :=
  (Intrinsic.Garding.MetricLaplacianDifference.scalarL2ToH0 (I := I) (M := M)
    (g_fam (T : Real))).toContinuousLinearMap.comp
      (lapDiffL2 (I := I) (M := M) g_fam T s)

omit [BoundarylessManifold I M] in
@[simp] theorem lapDiff_apply
    {D : TimeInterval.RealTimeInterval}
    (g_fam : ℝ → SmoothRiemannianMetric I M)
    (T : D.RegularTime) (s : Real)
    (v : Tensor.SobolevScale.TensorHs (I := I) (M := M) (g_fam (T : Real)) 0 0 2) :
    lapDiff (I := I) (M := M) g_fam T s v =
      (Tensor.SobolevScale.tensorHsZeroEquivL2 (I := I) (M := M)
        (tensorResolventL2_isCompactOperator
          (I := I) (M := M) (g_fam (T : Real)) 0 0)).symm
        (lapDiffL2 (I := I) (M := M) g_fam T s v) :=
  rfl

omit [BoundarylessManifold I M] in
theorem lapDiff_norm_eq_lapDiffL2
    {D : TimeInterval.RealTimeInterval}
    (g_fam : ℝ → SmoothRiemannianMetric I M)
    (T : D.RegularTime) (s : Real) :
    ‖lapDiff (I := I) (M := M) g_fam T s‖ =
      ‖lapDiffL2 (I := I) (M := M) g_fam T s‖ := by
  unfold lapDiff
  exact (Intrinsic.Garding.MetricLaplacianDifference.scalarL2ToH0 (I := I) (M := M)
    (g_fam (T : Real))).norm_toContinuousLinearMap_comp

omit [BoundarylessManifold I M] in
theorem lapDiff_continuousOn_of_lapDiffL2
    {D : TimeInterval.RealTimeInterval}
    (g_fam : ℝ → SmoothRiemannianMetric I M)
    (T : D.RegularTime) {S : Set Real}
    (hcont : ContinuousOn
      (fun s : Real => lapDiffL2 (I := I) (M := M) g_fam T s) S) :
    ContinuousOn
      (fun s : Real => lapDiff (I := I) (M := M) g_fam T s) S := by
  change ContinuousOn
    (fun s : Real =>
      (Intrinsic.Garding.MetricLaplacianDifference.scalarL2ToH0 (I := I) (M := M)
        (g_fam (T : Real))).toContinuousLinearMap.comp
          (lapDiffL2 (I := I) (M := M) g_fam T s)) S
  let post :
      (Tensor.SobolevScale.TensorHs (I := I) (M := M) (g_fam (T : Real)) 0 0 2 →L[Real]
          TensorL2 0 0 (g_fam (T : Real))) →L[Real]
        (Tensor.SobolevScale.TensorHs (I := I) (M := M) (g_fam (T : Real)) 0 0 2 →L[Real]
          Tensor.SobolevScale.TensorHs (I := I) (M := M) (g_fam (T : Real)) 0 0 0) :=
    (ContinuousLinearMap.compL Real
      (Tensor.SobolevScale.TensorHs (I := I) (M := M) (g_fam (T : Real)) 0 0 2)
      (TensorL2 0 0 (g_fam (T : Real)))
      (Tensor.SobolevScale.TensorHs (I := I) (M := M) (g_fam (T : Real)) 0 0 0))
      (Intrinsic.Garding.MetricLaplacianDifference.scalarL2ToH0 (I := I) (M := M)
        (g_fam (T : Real))).toContinuousLinearMap
  exact post.continuous.comp_continuousOn hcont

theorem eventually_lapDiff_apply_scalarH2Core
    {D : TimeInterval.RealTimeInterval}
    (g_fam : ℝ → SmoothRiemannianMetric I M)
    (hG : DifferentialGeometry.Geometry.Metric.Family.MetricFamilySmoothOn (I := I) (M := M) D g_fam)
    (T : D.RegularTime) :
    ∀ᶠ s in nhds (0 : Real),
      ∀ v : ScalarH2Core (I := I) (M := M) (g_fam (T : Real)),
        Tensor.SobolevScale.tensorHsZeroEquivL2 (I := I) (M := M)
            (tensorResolventL2_isCompactOperator
              (I := I) (M := M) (g_fam (T : Real)) 0 0)
            (lapDiff (I := I) (M := M) g_fam T s v.1) =
          lapDiffCore (I := I) (M := M) (g_fam (T : Real))
            (g_fam ((T : Real) - s)) v := by
  filter_upwards [eventually_lapDiffL2_apply_scalarH2Core (I := I) (M := M) g_fam hG T] with s hs
  intro v
  rw [lapDiff_apply, LinearIsometryEquiv.apply_symm_apply, hs v]

theorem lapDiff_graph_mem_closure
    {D : TimeInterval.RealTimeInterval}
    (g_fam : ℝ → SmoothRiemannianMetric I M)
    (hG : DifferentialGeometry.Geometry.Metric.Family.MetricFamilySmoothOn (I := I) (M := M) D g_fam)
    (T : D.RegularTime) :
    ∀ᶠ s in nhds (0 : Real),
      ∀ u : Tensor.SobolevScale.TensorHs (I := I) (M := M)
          (g_fam (T : Real)) 0 0 2,
        (u,
            Tensor.SobolevScale.tensorHsZeroEquivL2 (I := I) (M := M)
              (tensorResolventL2_isCompactOperator
                (I := I) (M := M) (g_fam (T : Real)) 0 0)
              (lapDiff (I := I) (M := M) g_fam T s u)) ∈
          closure
            (Set.range fun
              v : ScalarH2Core (I := I) (M := M)
                  (g_fam (T : Real)) =>
                ((v.1 : Tensor.SobolevScale.TensorHs (I := I) (M := M)
                    (g_fam (T : Real)) 0 0 2),
                  lapDiffCore (I := I) (M := M)
                    (g_fam (T : Real))
                    (g_fam ((T : Real) - s)) v)) := by
  filter_upwards [eventually_lapDiff_apply_scalarH2Core (I := I) (M := M) g_fam hG T] with s hs
  intro u
  let J := Tensor.SobolevScale.tensorHsZeroEquivL2 (I := I) (M := M)
    (tensorResolventL2_isCompactOperator
      (I := I) (M := M) (g_fam (T : Real)) 0 0)
  let graph :
      Tensor.SobolevScale.TensorHs (I := I) (M := M) (g_fam (T : Real)) 0 0 2 →
        Tensor.SobolevScale.TensorHs (I := I) (M := M) (g_fam (T : Real)) 0 0 2 ×
          TensorL2 0 0 (g_fam (T : Real)) :=
    fun w => (w, J (lapDiff (I := I) (M := M) g_fam T s w))
  have hgraph : Continuous graph :=
    continuous_id.prodMk
      (J.continuous.comp
        (lapDiff (I := I) (M := M) g_fam T s).continuous)
  have hu :
      u ∈ closure
        (ScalarH2Core (I := I) (M := M) (g_fam (T : Real)) :
          Set (Tensor.SobolevScale.TensorHs (I := I) (M := M)
            (g_fam (T : Real)) 0 0 2)) :=
    Tensor.SobolevScale.TensorHs.mem_closure_finiteSupportSubmodule (I := I) (M := M) u
  have hmem := mem_closure_image hgraph.continuousAt hu
  rw [Set.image_eq_range] at hmem
  change graph u ∈ closure
    (Set.range fun
      v : ScalarH2Core (I := I) (M := M) (g_fam (T : Real)) =>
        ((v.1 : Tensor.SobolevScale.TensorHs (I := I) (M := M)
            (g_fam (T : Real)) 0 0 2),
          lapDiffCore (I := I) (M := M) (g_fam (T : Real))
            (g_fam ((T : Real) - s)) v))
  refine closure_mono ?_ hmem
  rintro _ ⟨x, rfl⟩
  let v : ScalarH2Core (I := I) (M := M) (g_fam (T : Real)) :=
    ⟨x.1, x.2⟩
  refine ⟨v, Prod.ext rfl ?_⟩
  exact (hs v).symm

omit [BoundarylessManifold I M] in
theorem lapDiff_pairing_mem_closure
    {D : TimeInterval.RealTimeInterval}
    (g_fam : ℝ → SmoothRiemannianMetric I M)
    (T : D.RegularTime) (s : Real)
    (u : Tensor.SobolevScale.TensorHs (I := I) (M := M)
      (g_fam (T : Real)) 0 0 2)
    (w : ScalarH2Core (I := I) (M := M) (g_fam (T : Real)))
    (hgraph :
      (u,
          Tensor.SobolevScale.tensorHsZeroEquivL2 (I := I) (M := M)
            (tensorResolventL2_isCompactOperator
              (I := I) (M := M) (g_fam (T : Real)) 0 0)
            (lapDiff (I := I) (M := M) g_fam T s u)) ∈
        closure
          (Set.range fun
            v : ScalarH2Core (I := I) (M := M)
                (g_fam (T : Real)) =>
              ((v.1 : Tensor.SobolevScale.TensorHs (I := I) (M := M)
                  (g_fam (T : Real)) 0 0 2),
                lapDiffCore (I := I) (M := M)
                  (g_fam (T : Real))
                  (g_fam ((T : Real) - s)) v))) :
    (u,
        inner Real
          (Tensor.SobolevScale.tensorHsZeroEquivL2 (I := I) (M := M)
            (tensorResolventL2_isCompactOperator
              (I := I) (M := M) (g_fam (T : Real)) 0 0)
            (lapDiff (I := I) (M := M) g_fam T s u))
          (Integration.L2.SmoothSections.SmoothCcTensor.toL2
            (tensorHsSmoothRepr (I := I) (M := M) w.1 w.2))) ∈
      closure
        (Set.range fun
          v : ScalarH2Core (I := I) (M := M)
              (g_fam (T : Real)) =>
            ((v.1 : Tensor.SobolevScale.TensorHs (I := I) (M := M)
                (g_fam (T : Real)) 0 0 2),
              ∫ x, (ΔG (I := I) (g_fam ((T : Real) - s))
                      ⟨reprScalar0 (I := I) (M := M) v.1 v.2,
                        reprScalar0_smooth (I := I) (M := M) v.1 v.2⟩ x -
                    ΔG (I := I) (g_fam (T : Real))
                      ⟨reprScalar0 (I := I) (M := M) v.1 v.2,
                        reprScalar0_smooth (I := I) (M := M) v.1 v.2⟩ x) *
                  reprScalar0 (I := I) (M := M) w.1 w.2 x
                ∂(riemannianVolumeMeasure (I := I) (M := M)
                  (g_fam (T : Real))))) := by
  let J := Tensor.SobolevScale.tensorHsZeroEquivL2 (I := I) (M := M)
    (tensorResolventL2_isCompactOperator
      (I := I) (M := M) (g_fam (T : Real)) 0 0)
  let test : TensorL2 0 0 (g_fam (T : Real)) :=
    Integration.L2.SmoothSections.SmoothCcTensor.toL2
      (tensorHsSmoothRepr (I := I) (M := M) w.1 w.2)
  let eval :
      (Tensor.SobolevScale.TensorHs (I := I) (M := M) (g_fam (T : Real)) 0 0 2 ×
          TensorL2 0 0 (g_fam (T : Real))) →
        Tensor.SobolevScale.TensorHs (I := I) (M := M) (g_fam (T : Real)) 0 0 2 × Real :=
    fun p => (p.1, inner Real p.2 test)
  have heval : Continuous eval :=
    continuous_fst.prodMk
      (((innerSL Real).flip test).continuous.comp continuous_snd)
  have hmem := mem_closure_image heval.continuousAt hgraph
  change eval (u, J (lapDiff (I := I) (M := M) g_fam T s u)) ∈
    closure
      (Set.range fun
        v : ScalarH2Core (I := I) (M := M) (g_fam (T : Real)) =>
          ((v.1 : Tensor.SobolevScale.TensorHs (I := I) (M := M)
              (g_fam (T : Real)) 0 0 2),
            ∫ x, (ΔG (I := I) (g_fam ((T : Real) - s))
                    ⟨reprScalar0 (I := I) (M := M) v.1 v.2,
                      reprScalar0_smooth (I := I) (M := M) v.1 v.2⟩ x -
                  ΔG (I := I) (g_fam (T : Real))
                    ⟨reprScalar0 (I := I) (M := M) v.1 v.2,
                      reprScalar0_smooth (I := I) (M := M) v.1 v.2⟩ x) *
                reprScalar0 (I := I) (M := M) w.1 w.2 x
              ∂(riemannianVolumeMeasure (I := I) (M := M)
                (g_fam (T : Real)))))
  refine closure_mono ?_ hmem
  rintro _ ⟨_, ⟨v, rfl⟩, rfl⟩
  refine ⟨v, Prod.ext rfl ?_⟩
  simpa only [eval, test] using
    (lapDiffCore_pair (I := I) (M := M)
      (g_fam (T : Real)) (g_fam ((T : Real) - s)) v w).symm

theorem lapDiff_norm_bound
    {D : TimeInterval.RealTimeInterval}
    (g_fam : ℝ → SmoothRiemannianMetric I M)
    (hG : DifferentialGeometry.Geometry.Metric.Family.MetricFamilySmoothOn (I := I) (M := M) D g_fam)
    (T : D.RegularTime) :
    ∃ omega : Real → Real,
      Tendsto omega (nhds 0) (nhds 0) ∧
      ∀ᶠ s in nhds (0 : Real),
        ∀ v : Tensor.SobolevScale.TensorHs (I := I) (M := M)
            (g_fam (T : Real)) 0 0 2,
          (Function.support v.coeff).Finite →
            ‖lapDiff (I := I) (M := M) g_fam T s v‖ ≤
              omega s * ‖v‖ := by
  obtain ⟨omega, homega, hbound⟩ :=
    lapDiffL2_norm_bound (I := I) (M := M) g_fam hG T
  refine ⟨omega, homega, ?_⟩
  filter_upwards [hbound] with s hs
  intro v hv
  simpa only [lapDiff_apply,
    LinearIsometryEquiv.norm_map] using hs v hv

theorem lapDiff_norm_tendsto_zero
    {D : TimeInterval.RealTimeInterval}
    (g_fam : ℝ → SmoothRiemannianMetric I M)
    (hG : DifferentialGeometry.Geometry.Metric.Family.MetricFamilySmoothOn (I := I) (M := M) D g_fam)
    (T : D.RegularTime) :
    Tendsto (fun s : Real => ‖lapDiff (I := I) (M := M) g_fam T s‖)
      (nhds 0) (nhds 0) := by
  have heq :
      (fun s : Real => ‖lapDiff (I := I) (M := M) g_fam T s‖) =
        fun s : Real => ‖lapDiffL2 (I := I) (M := M) g_fam T s‖ := by
    funext s
    exact lapDiff_norm_eq_lapDiffL2 (I := I) (M := M) g_fam T s
  rw [heq]
  exact lapDiffL2_norm_tendsto_zero (I := I) (M := M) g_fam hG T

end Spectral
end Analysis
end DifferentialGeometry

end
