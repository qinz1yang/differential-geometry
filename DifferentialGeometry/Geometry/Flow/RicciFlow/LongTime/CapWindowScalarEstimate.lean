module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Extinction.Families.SlabScalarLowerBarrier
public import DifferentialGeometry.Geometry.Curvature.OpenEmbeddingPullback
public import DifferentialGeometry.Geometry.Curvature.Metric.OpenEmbeddingPullback
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.History.RawSurgery
import all DifferentialGeometry.Geometry.Metric.Sphere.Isometry.KillingHopf
import all Mathlib.Geometry.Manifold.LocalDiffeomorph

public section

set_option autoImplicit false

noncomputable section

open Set Filter
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.RicciFlow
open DifferentialGeometry.RicciFlow.Surgery.Topology
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow.LongTime

theorem scalar_ge_of_lapR {N : Type} [TopologicalSpace N] [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace N]
    [IsManifold Background.ThreeModel ∞ N] [T2Space N] (c B T : ℝ) (hT : 0 ≤ T)
    (S : SolutionBasic.SolutionFamily (I := Background.ThreeModel) (M := N))
    (hS : IsSolutionOn (I := Background.ThreeModel) S (Analysis.TimeInterval.RealTimeInterval.closed 0 T hT)) (y : N)
    (hlap : ∀ t ∈ Icc 0 T, |DifferentialGeometry.Geometry.Operator.Family.laplacianAt (I := Background.ThreeModel) (Family.flowG (I := Background.ThreeModel) S) t
        (S.scalar t) y| ≤ c * Real.sqrt (CurvatureOperator.Derivatives.curvDerivNormSq (I := Background.ThreeModel)
          2 (S.metric t) y))
    (hB : ∀ t ∈ Icc 0 T, CurvatureOperator.Derivatives.curvDerivNormSq (I := Background.ThreeModel) 2
        (S.metric t) y ≤ B)
    (hc : 0 ≤ c) :
    S.scalar 0 y - c * Real.sqrt B * T ≤ S.scalar T y := by
  have hevol := scalarEvolutionEquationOn_of_isSolutionOn (I := Background.ThreeModel) S hS
  set κ : ℝ := c * Real.sqrt B with hκ
  let g : ℝ → ℝ := fun t => S.scalar t y + κ * t
  have hcarr : (Analysis.TimeInterval.RealTimeInterval.closed 0 T hT).carrier = Icc 0 T := rfl
  have hcont : ContinuousOn g (Icc 0 T) := by
    have h1 : ContinuousOn (fun t : ℝ => S.scalar t y) (Icc 0 T) := by
      have h := hS.scalarCont.comp (f := fun t : ℝ => (t, y))
        (s := Icc 0 T) (by fun_prop) (fun t ht => ⟨ht, mem_univ _⟩)
      exact h
    exact h1.add (by fun_prop)
  have hderiv : ∀ t ∈ Ioo 0 T, HasDerivAt g
      (DifferentialGeometry.Geometry.Operator.Family.laplacianAt (I := Background.ThreeModel) (Family.flowG (I := Background.ThreeModel) S) t (S.scalar t) y +
        2 * Family.ricciNorm (I := Background.ThreeModel) S t y + κ) t := by
    intro t ht
    have h := hevol ⟨t, ht⟩ y
    have h' : HasDerivAt (fun s : ℝ => S.scalar s y) _ t :=
      h.hasDerivAt (Icc_mem_nhds ht.1 ht.2)
    exact h'.add ((hasDerivAt_id t).const_mul κ |>.congr_deriv (by simp))
  have hmono : MonotoneOn g (Icc 0 T) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 T) hcont
    · intro t ht
      rw [interior_Icc] at ht
      exact (hderiv t ht).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      rw [(hderiv t ht).deriv]
      have hl := (abs_le.mp ((hlap t ⟨ht.1.le, ht.2.le⟩))).1
      have hs : c * Real.sqrt (CurvatureOperator.Derivatives.curvDerivNormSq (I := Background.ThreeModel) 2
          (S.metric t) y) ≤ κ := by
        rw [hκ]
        exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hB t ⟨ht.1.le, ht.2.le⟩)) hc
      have hric : 0 ≤ Family.ricciNorm (I := Background.ThreeModel) S t y := by
        have hfr : Module.finrank ℝ DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace = 3 := by simp [DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace]
        have h := ricciNorm_ge_scalar_sq_div_finrank S t y
        rw [hfr] at h
        have : (0 : ℝ) ≤ (1 / ((3 : ℕ) : ℝ)) * S.scalar t y ^ 2 := by positivity
        linarith
      linarith
  have h := hmono ⟨le_rfl, hT⟩ ⟨hT, le_rfl⟩ hT
  simp only [g] at h
  linarith

end DifferentialGeometry.RicciFlow.LongTime

end


set_option autoImplicit false

noncomputable section

open Set Filter
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.RicciFlow
open scoped Manifold ContDiff Topology NNReal ENNReal

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

variable {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric} {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {δ : ℝ → ℝ}

theorem cap_scalar_lower {M : Type} {N : Type*} [TopologicalSpace M] [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace M]
    [IsManifold DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ M] [T2Space M] [SigmaCompactSpace M]
    [TopologicalSpace N] [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace N] [IsManifold DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ N] [T2Space N]
    (c : ℝ) (hc : 0 < c)
    (hlap : ∀ (N : Type) [TopologicalSpace N] [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace N]
      [IsManifold DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ N] [T2Space N]
      {D : Analysis.TimeInterval.RealTimeInterval} (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (M := N)),
      IsSolutionOn (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) S D →
      ∀ (t : ℝ) (x : N), t ∈ D.carrier →
        |DifferentialGeometry.Geometry.Operator.Family.laplacianAt (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (DifferentialGeometry.Geometry.Metric.Family.flowG (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) S) t (S.scalar t) x| ≤
          c * Real.sqrt (DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Derivatives.curvDerivNormSq
            (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) 2 (S.metric t) x))
    (B T q : ℝ) (hT : 0 ≤ T) (hq : 0 < q)
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (M := M))
    (hS : IsSolutionOn (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) S (Analysis.TimeInterval.RealTimeInterval.closed 0 T hT)) (z : M)
    (hinit : 1 / 2 ≤ S.scalar 0 z)
    (hB : ∀ t ∈ Icc 0 T, CurvatureOperator.Derivatives.curvDerivNormSq (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) 2
        (S.metric t) z ≤ B)
    (L : SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel N) (f : M → N)
    (hf : IsLocalDiffeomorph DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ f) (hinj : Function.Injective f)
    (hfinal : ∀ y (v w : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel y), (S.metric T).inner y v w =
      q * L.inner (f y) (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel f y v) (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel f y w)) :
    c * Real.sqrt B * T ≤ 1 / 4 → q / 4 ≤ metricScalarAt L (f z) := by
  intro hsmall
  have hode := scalar_ge_of_lapR c B T hT S hS z
    (fun t ht => hlap M S hS t z ht) hB hc.le
  have hscal : S.scalar T z = metricScalarAt L (f z) / q := by
    change metricScalarAt (S.metric T) z = _
    exact scalar_eq_of_scaled_inner_local _ L f hf hinj hq hfinal z
  have h4 : 1 / 4 ≤ metricScalarAt L (f z) / q := by linarith
  have := (le_div_iff₀ hq).mp h4
  linarith

theorem one_le_transitionEnd : 1 ≤ DifferentialGeometry.Geometry.Neck.transitionEnd := by
  unfold DifferentialGeometry.Geometry.Neck.transitionEnd DifferentialGeometry.Topology.ThreeManifold.EventData.standardCapShift
  have h2 : Real.sqrt 2 < 2 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have h0 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have h3 : 3 / 2 < Real.pi / Real.sqrt 2 := by
    rw [lt_div_iff₀ h0]; nlinarith [Real.pi_gt_three]
  linarith

end DifferentialGeometry.RicciFlow.LongTime
