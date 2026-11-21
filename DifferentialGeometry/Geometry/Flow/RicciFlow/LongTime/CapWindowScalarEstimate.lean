module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Extinction.Families.SlabScalarLowerBarrier
public import DifferentialGeometry.Geometry.Curvature.OpenEmbeddingPullback
public import DifferentialGeometry.Geometry.Curvature.Metric.OpenEmbeddingPullback
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.History.RawSurgery
import all DifferentialGeometry.Geometry.Metric.Sphere.Isometry.KillingHopf
import all Mathlib.Geometry.Manifold.LocalDiffeomorph

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Filter
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.RicciFlow
open DifferentialGeometry.RicciFlow.Surgery.Topology
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow.LongTime

theorem scalar_ge_of_lapR {N : Type} [TopologicalSpace N] [ChartedSpace ThreeSpace N]
    [IsManifold ThreeModel ∞ N] [T2Space N] (c B T : ℝ) (hT : 0 ≤ T)
    (S : SolutionOn (I := ThreeModel) (M := N) (RealTimeInterval.closed 0 T hT))
    (hS : IsSolutionOn (I := ThreeModel) S) (y : N)
    (hlap : ∀ t ∈ Icc 0 T, |laplacianAt (I := ThreeModel) (flowG (I := ThreeModel) S) t
        (S.scalar t) y| ≤ c * Real.sqrt (CheegerGromovCompactness.curvDerivNormSq (I := ThreeModel)
          2 (S.base.metric t) y))
    (hB : ∀ t ∈ Icc 0 T, CheegerGromovCompactness.curvDerivNormSq (I := ThreeModel) 2
        (S.base.metric t) y ≤ B)
    (hc : 0 ≤ c) :
    S.scalar 0 y - c * Real.sqrt B * T ≤ S.scalar T y := by
  have hevol := scalarEvolutionEquationOn_of_isSolutionOn (I := ThreeModel) S hS
  set κ : ℝ := c * Real.sqrt B with hκ
  let g : ℝ → ℝ := fun t => S.scalar t y + κ * t
  have hcarr : (RealTimeInterval.closed 0 T hT).carrier = Icc 0 T := rfl
  have hcont : ContinuousOn g (Icc 0 T) := by
    have h1 : ContinuousOn (fun t : ℝ => S.scalar t y) (Icc 0 T) := by
      have h := hS.scalarCont.comp (f := fun t : ℝ => (t, y))
        (s := Icc 0 T) (by fun_prop) (fun t ht => ⟨ht, mem_univ _⟩)
      exact h
    exact h1.add (by fun_prop)
  have hderiv : ∀ t ∈ Ioo 0 T, HasDerivAt g
      (laplacianAt (I := ThreeModel) (flowG (I := ThreeModel) S) t (S.scalar t) y +
        2 * ricciNorm (I := ThreeModel) S t y + κ) t := by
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
      have hs : c * Real.sqrt (CheegerGromovCompactness.curvDerivNormSq (I := ThreeModel) 2
          (S.base.metric t) y) ≤ κ := by
        rw [hκ]
        exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hB t ⟨ht.1.le, ht.2.le⟩)) hc
      have hric : 0 ≤ ricciNorm (I := ThreeModel) S t y := by
        have hfr : Module.finrank ℝ ThreeSpace = 3 := by simp [ThreeSpace]
        have h := ricciNorm_ge_scalar_sq_div_finrank (D := RealTimeInterval.closed 0 T hT) S t y
        rw [hfr] at h
        have : (0 : ℝ) ≤ (1 / ((3 : ℕ) : ℝ)) * S.scalar t y ^ 2 := by positivity
        linarith
      linarith
  have h := hmono ⟨le_rfl, hT⟩ ⟨hT, le_rfl⟩ hT
  simp only [g] at h
  linarith

end DifferentialGeometry.RicciFlow.LongTime

end

open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

set_option autoImplicit false

noncomputable section

open Set Filter
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.RicciFlow
open scoped Manifold ContDiff Topology NNReal ENNReal

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

variable {P : OrientedThreeStage.{u}} {g : P.Metric} {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {δ : ℝ → ℝ}

theorem cap_scalar_lower {M : Type} {N : Type*} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
    [IsManifold ThreeModel ∞ M] [T2Space M] [SigmaCompactSpace M]
    [TopologicalSpace N] [ChartedSpace ThreeSpace N] [IsManifold ThreeModel ∞ N] [T2Space N]
    (c : ℝ) (hc : 0 < c)
    (hlap : ∀ (N : Type) [TopologicalSpace N] [ChartedSpace ThreeSpace N]
      [IsManifold ThreeModel ∞ N] [T2Space N]
      {D : RealTimeInterval} (S : SolutionOn (I := ThreeModel) (M := N) D),
      IsSolutionOn (I := ThreeModel) S →
      ∀ (t : ℝ) (x : N), t ∈ D.carrier →
        |laplacianAt (I := ThreeModel) (flowG (I := ThreeModel) S) t (S.scalar t) x| ≤
          c * Real.sqrt (DifferentialGeometry.CheegerGromovCompactness.curvDerivNormSq
            (I := ThreeModel) 2 (S.base.metric t) x))
    (B T q : ℝ) (hT : 0 ≤ T) (hq : 0 < q)
    (S : SolutionOn (I := ThreeModel) (M := M) (RealTimeInterval.closed 0 T hT))
    (hS : IsSolutionOn (I := ThreeModel) S) (z : M)
    (hinit : 1 / 2 ≤ S.scalar 0 z)
    (hB : ∀ t ∈ Icc 0 T, CheegerGromovCompactness.curvDerivNormSq (I := ThreeModel) 2
        (S.base.metric t) z ≤ B)
    (L : SmoothRiemannianMetric ThreeModel N) (f : M → N)
    (hf : IsLocalDiffeomorph ThreeModel ThreeModel ∞ f) (hinj : Function.Injective f)
    (hfinal : ∀ y (v w : TangentSpace ThreeModel y), (S.base.metric T).inner y v w =
      q * L.inner (f y) (mfderiv ThreeModel ThreeModel f y v) (mfderiv ThreeModel ThreeModel f y w)) :
    c * Real.sqrt B * T ≤ 1 / 4 → q / 4 ≤ metricScalarAt L (f z) := by
  intro hsmall
  have hode := scalar_ge_of_lapR c B T hT S hS z
    (fun t ht => hlap M S hS t z ht) hB hc.le
  have hscal : S.scalar T z = metricScalarAt L (f z) / q := by
    change metricScalarAt (S.base.metric T) z = _
    exact scalar_eq_of_scaled_inner_local _ L f hf hinj hq hfinal z
  have h4 : 1 / 4 ≤ metricScalarAt L (f z) / q := by linarith
  have := (le_div_iff₀ hq).mp h4
  linarith

theorem one_le_transitionEnd : 1 ≤ StandardCap.transitionEnd := by
  unfold StandardCap.transitionEnd Surgery.Topology.standardCapShift
  have h2 : Real.sqrt 2 < 2 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have h0 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have h3 : 3 / 2 < Real.pi / Real.sqrt 2 := by
    rw [lt_div_iff₀ h0]; nlinarith [Real.pi_gt_three]
  linarith

end DifferentialGeometry.RicciFlow.LongTime
